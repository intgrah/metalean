/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Driver
public import Init.Data.Erased
public import Std.Data.HashSet.Basic

public import Metalean.Checker.Frontend.Intrinsic.Loader
public import Metalean.Checker.SafeFast.Infer

@[expose] public section

namespace Metalean.Checker.Frontend.SafeFast

open Intrinsic Checker.Shared Checker.SafeFast

section

variable {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)

def checkRule [Shortcuts E] : Acceleration.Rule.Check E Option := fun hΓ x y t => do
  let .isTrue h := decideDefeq hE hΓ x y t | none
  pure ⟨⟨hΓ, h⟩⟩

def checkTerm : Acceleration.Check E Option := fun hΓ x t => do
  let .isTrue _ h := checkValue hE hΓ x t | none
  pure ⟨h.2⟩

def inferTerm : Acceleration.Infer E Option := fun hΓ x => do
  let .isTrue t h := infer hE hΓ x | none
  pure ⟨t, h⟩

end

def prepareExpr := prepare fun st => intern st (checkTerm st.wf) (inferTerm st.wf) checkRule

def checkAxiom (st : State) (c : EConst) : Option (Addition st.env) := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let _ := st.shortcuts (checkTerm st.wf)
  let .isTrue u ht := checkIsType st.wf .nil t | none
  return ⟨.axiom t, .axiom ⟨u, ht⟩, c.name, none⟩

def checkBody (st : State) (c : EConst) (value : EExpr) (opaqueBody requireProp : Bool) :
    Option (Addition st.env) := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let e ← translateClosed st c.levelParams value
  let _ := st.shortcuts (checkTerm st.wf)
  let .isTrue u h := checkValue st.wf .nil e t | none
  if requireProp ∧ u ≠ .zero then none
  if opaqueBody then
    return ⟨.opaque t, .opaque h.2 ⟨u, h.1⟩, c.name, none⟩
  return ⟨.def t e, .def ⟨u, h.1⟩ h.2, c.name, some (c.levelParams, value)⟩

def checkBlockEntry (st : State) (I : EInductive) : Option State := do
  let st ← I.types.foldlM (fun s t => prepareExpr s t.type) st
  let st ← I.ctors.foldlM (fun s c => prepareExpr s c.type) st
  let _ := st.shortcuts (checkTerm st.wf)
  let _ : TermChecker st.env := ⟨checkIsType, checkAgainst⟩
  stepInductive st I

open Driver (Declarations DriverM)

inductive Body where
  | axiom
  | definition (value : EExpr)
  | opaque (value : EExpr) (requireProp : Bool)

structure Work where
  source : Driver.Declaration
  constant : EConst
  body : Body
  after : Nat

def Work.run (st : State) (w : Work) : Option (Addition st.env) :=
  match w.body with
  | .axiom => checkAxiom st w.constant
  | .definition v => checkBody st w.constant v false false
  | .opaque v p => checkBody st w.constant v true p

@[noinline] def Work.runSnoc (w : Work) (ζ : Sigs) (sig : Sig)
    (env : Env (ζ.snoc sig)) (wf : EnvWF env) (numbers : Option (Acceleration.Nat.Numbers env))
    (table : Table) (literals : Std.HashMap Literal Nat)
    (payloads : Std.HashMap Nat (String ⊕ ByteArray)) (definitions : Export.Definitions) :
    Option (Addition env) :=
  w.run ⟨env, wf, numbers, table, literals, payloads, definitions⟩

def Work.runLocal (w : Work) : (st : State) → Option (Addition st.env)
  | @State.mk (.snoc ζ sig) env wf numbers table literals payloads definitions =>
    w.runSnoc ζ sig env wf numbers table literals payloads definitions
  | st => w.run st

structure Queue where
  names : Std.HashMap Lean.Name Nat := ∅
  items : Array Work := #[]

structure Dependencies where
  seen : Std.HashSet EExpr := ∅
  literals : Array Literal := #[]
  after : Nat := 0

@[inline] def Dependencies.visit (e : EExpr) (f : StateM Dependencies Unit) :
    StateM Dependencies Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  f

def Dependencies.bind (q : Queue) (name : Lean.Name) : StateM Dependencies Unit :=
  modify fun s => { s with after := max s.after (q.names.getD name 0) }

def Dependencies.literal (l : Literal) : StateM Dependencies Unit :=
  modify fun s => { s with literals := s.literals.push l }

def dependencies (q : Queue) : EExpr → StateM Dependencies Unit
  | .const name _ => Dependencies.bind q name
  | e@(.app a b) | e@(.lam a b) | e@(.forallE a b) =>
    Dependencies.visit e do dependencies q a; dependencies q b
  | e@(.letE t a b) =>
    Dependencies.visit e do dependencies q t; dependencies q a; dependencies q b
  | e@(.proj name _ a) => Dependencies.visit e do Dependencies.bind q name; dependencies q a
  | .natLit k => Dependencies.literal (.nat k)
  | .stringLit s => Dependencies.literal (.str s)
  | .byteArrayLit bs => Dependencies.literal (.bytes bs)
  | .sort .. | .bvar .. => pure ()

def Queue.push (q : Queue) (w : Work) : Queue :=
  ⟨q.names.insert w.constant.name (q.items.size + 1), q.items.push w⟩

structure Pending {ζ : Sigs} (E : Env ζ) where
  scope : Sigs
  base : Erased (Env scope)
  pre : Nonempty (Env.Prefix base.out E)
  task : Task (Option (Except IO.Error (Option (Addition base.out))))

abbrev Work.Result (st : State) (w : Work) :=
  {a : Option (Addition st.env) // a = none → w.runLocal st = none}

def Work.check (ds : Declarations) (st : State) (w : Work) : IO (w.Result st) := do
  let start ← IO.monoNanosNow
  let a := w.runLocal st
  ds.log w.source start
  return ⟨a, id⟩

def submit (ds : Declarations) (st : State) (w : Work) : BaseIO (Pending st.env) := do
  let task ← ds.pool.submit (Subtype.val <$> w.check ds st).toBaseIO
  return ⟨st.ζ, .mk st.env, by rw [Erased.out_mk]; exact ⟨.refl⟩, by
    rw [Erased.out_mk]
    exact task⟩

def Pending.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (h : Nonempty (Env.Prefix E₁ E₂)) (p : Pending E₁) : Pending E₂ :=
  ⟨p.scope, p.base, p.pre.elim fun hp => h.elim fun hq => ⟨hp.trans hq⟩, p.task⟩

structure Batch where
  st : State
  jobs : Array (Option (Pending st.env))

def Work.result (ds : Declarations) (st : State) (w : Work) :
    Option (Pending st.env) → IO (w.Result st)
  | none => w.check ds st
  | some p => do
    let some r ← IO.wait p.task | throw (.userError "declaration task cancelled")
    match r with
    | .error e => throw e
    | .ok none => w.check ds st
    | .ok (some a) => return ⟨some (a.map p.pre), by simp⟩

@[noinline] def Batch.advance (ds : Declarations) (q : Queue) (i : Nat)
    (hi : i < q.items.size) (batch : Batch) : DriverM Batch := do
  let ⟨st, jobs⟩ := batch
  let mut jobs := jobs
  let w := q.items[i]
  if q.items.any (·.after ≤ i) (i + 1) then
    for hj : j in [i:q.items.size] do
      let work := q.items[j]
      if work.after == i then
        jobs := jobs.setIfInBounds j (some (← submit ds st work))
  let some a := (← w.result ds st jobs[i]?.join).val | Driver.reject w.source.line
  let some ⟨next, pre⟩ := install st a checkRule | Driver.reject w.source.line
  return ⟨next, (jobs.setIfInBounds i none).map (·.map (Pending.map pre))⟩

def flush (ds : Declarations) (st : State) (q : Queue) : DriverM State := do
  let mut batch : Batch := ⟨st, Array.replicate q.items.size none⟩
  for h : i in [:q.items.size] do
    batch ← batch.advance ds q i h.upper
  return batch.st

def Dependencies.prepare (deps : Dependencies) (st : State) : Option State :=
  deps.literals.foldlM (fun s => intern s (checkTerm s.wf) (inferTerm s.wf) checkRule) st

def check (ds : Declarations) : DriverM State := do
  let mut st := State.initial
  let mut q : Queue := {}
  for d in ds do
    let body? := dispatch (fun c => some (c, Body.axiom))
      (fun c v _ => some (c, Body.definition v))
      (fun c v p => some (c, Body.opaque v p)) (fun _ _ => none) (fun _ => none) d.decl
    if q.items.size ≥ 128 || body?.isNone then
      st ← flush ds st q
      q := {}
    if let some (c, body) := body? then
      let deps := ((do
        dependencies q c.type
        match body with
        | .axiom => pure ()
        | .definition v | .opaque v _ => dependencies q v) : StateM Dependencies Unit).run {} |>.2
      if let some next := deps.prepare st then
        st := next
        q := q.push ⟨d, c, body, deps.after⟩
      else
        st ← flush ds st q
        let some next := deps.prepare st | Driver.reject d.line
        st := next
        q := Queue.push {} ⟨d, c, body, 0⟩
    else
      let start ← IO.monoNanosNow
      let some next := dispatch (fun _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
        (stepQuot st) (checkBlockEntry st) d.decl | Driver.reject d.line
      st := next
      ds.log d start
  flush ds st q

end Metalean.Checker.Frontend.SafeFast

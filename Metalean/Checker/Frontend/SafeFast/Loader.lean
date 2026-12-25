/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Driver
public import Init.Data.Erased
public import Std.Data.HashSet.Basic
public import Std.Data.TreeSet.Basic

public import Metalean.Checker.Frontend.Intrinsic.Loader
public import Metalean.Checker.SafeFast.Infer

@[expose] public section

namespace Metalean.Checker.Frontend.SafeFast

open Intrinsic Checker.Shared Checker.SafeFast

section

variable {ζ : Sigs} {E : Env ζ} (hE : E ⊢ ok)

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

def checkAxiom (st : State) (c : EConst) : Option (Addition st.env) := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let _ := st.shortcuts (checkTerm st.wf)
  let .isTrue u ht := Cache.run (fun _ => checkIsTypeM st.wf .nil t) st.hints | none
  return ⟨.axiom t, .axiom ⟨u, ht⟩, c.name, none⟩

def checkBody (st : State) (c : EConst) (value : EExpr) (opaqueBody requireProp : Bool) :
    Option (Addition st.env) := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let e ← translateClosed st c.levelParams value
  let _ := st.shortcuts (checkTerm st.wf)
  let .isTrue u h := checkValue st.wf .nil e t st.hints | none
  if requireProp ∧ u ≠ .zero then none
  if opaqueBody then
    return ⟨.opaque t, .opaque h.2 ⟨u, h.1⟩, c.name, none⟩
  return ⟨.def t e, .def ⟨u, h.1⟩ h.2, c.name, some (c.levelParams, value)⟩

def checkBlockEntry (st : State) (I : EInductive) :
    Option {next : State // Nonempty (Env.Prefix st.env next.env)} :=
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

def Work.run (st : State) (w : Work) : Option (Addition st.env) :=
  match w.body with
  | .axiom => checkAxiom st w.constant
  | .definition v => checkBody st w.constant v false false
  | .opaque v p => checkBody st w.constant v true p

@[noinline] def Work.runSnoc (w : Work) (ζ : Sigs) (sig : Sig)
    (env : Env (ζ.snoc sig)) (wf : env ⊢ ok) (numbers : Option (Acceleration.Nat.Numbers env))
    (table : Table) (literals : Std.HashMap Literal Nat)
    (payloads : Std.HashMap Nat (String ⊕ ByteArray)) (definitions : Export.Definitions)
    (hints : PArray Export.Hints) :
    Option (Addition env) :=
  w.run ⟨env, wf, numbers, table, literals, payloads, definitions, hints⟩

def Work.runLocal (w : Work) : (st : State) → Option (Addition st.env)
  | @State.mk (.snoc ζ sig) env wf numbers table literals payloads definitions hints =>
    w.runSnoc ζ sig env wf numbers table literals payloads definitions hints
  | st => w.run st

inductive Item where
  | constant (w : Work)
  | block (source : Driver.Declaration) (I : EInductive)

def Item.names : Item → List Lean.Name
  | .constant w => [w.constant.name]
  | .block _ I => I.types.map (·.name) ++ I.ctors.map (·.name) ++ I.recs.map (·.name)

def Item.registers : Item → Bool
  | .constant ⟨_, c, .definition _⟩ => Acceleration.Nat.Numbers.registers c.name
  | .constant _ => false
  | .block _ I => I.types.any (·.name == ``Nat)

structure Queue where
  names : Std.HashMap Lean.Name Nat := ∅
  items : Array Item := #[]
  costs : Array Nat := #[]
  waiting : Array Nat := #[]
  users : Std.HashMap Nat (Array Nat) := ∅

structure Dependencies where
  seen : Std.HashSet EExpr := ∅
  literals : Array Literal := #[]
  after : Std.HashSet Nat := ∅
  external : Std.HashSet Lean.Name := ∅

@[inline] def Dependencies.visit (e : EExpr) (f : StateM Dependencies Unit) :
    StateM Dependencies Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  f

def Dependencies.bind (q : Queue) (name : Lean.Name) : StateM Dependencies Unit :=
  match q.names[name]? with
  | some i => modify fun s => { s with after := s.after.insert i }
  | none => modify fun s => { s with external := s.external.insert name }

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

def Item.collect (q : Queue) : Item → StateM Dependencies Unit
  | .constant w => do
    dependencies q w.constant.type
    match w.body with
    | .axiom => pure ()
    | .definition v | .opaque v _ => dependencies q v
  | .block _ I => do
    for t in I.types do dependencies q t.type
    for c in I.ctors do dependencies q c.type
    for t in I.types do modify fun s => { s with external := s.external.erase t.name }

def Queue.push (q : Queue) (deps : Dependencies) (item : Item) : Queue :=
  let i := q.items.size
  { names := item.names.foldl (fun names name => names.insert name i) q.names
    items := q.items.push item
    costs := q.costs.push (deps.seen.size + 1)
    waiting := q.waiting.push deps.after.size
    users := deps.after.fold (fun users j => users.alter j fun js =>
      some ((js.getD #[]).push i)) q.users }

def Queue.priorities (q : Queue) : DriverM (Array Nat) := do
  let mut costs := q.costs
  for k in [:costs.size] do
    let i := costs.size - 1 - k
    if let some users := q.users[i]? then
      let mut longest := 0
      for j in users do
        let some c := costs[j]? | throwThe IO.Error (.userError "invalid dependency index")
        longest := max longest c
      costs := costs.modify i (· + longest)
  return costs

structure Job where
  scope : Sigs
  base : Erased (Env scope)
  task : Task (Option (Except IO.Error (Option (Addition base.out))))

abbrev Pending {ζ : Sigs} (E : Env ζ) :=
  {p : Job // Nonempty (Env.Prefix p.base.out E)}

structure Jobs {ζ : Sigs} (E : Env ζ) where
  slots : Array (Option Job)
  valid : ∀ p, some p ∈ slots → Nonempty (Env.Prefix p.base.out E)

namespace Jobs

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'}

def set (jobs : Jobs E) (i : Nat) (job : Option (Pending E)) : Jobs E where
  slots := jobs.slots.setIfInBounds i (job.map Subtype.val)
  valid := by
    intro p hp
    rcases Array.mem_or_eq_of_mem_setIfInBounds hp with h | h
    · exact jobs.valid p h
    · obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp h.symm
      exact q.property

def lookup (jobs : Jobs E) (i : Nat) : Option (Pending E) := do
  let ⟨some p, h⟩ ← jobs.slots[i]?.attach | none
  return ⟨p, jobs.valid p (Array.mem_of_getElem? h)⟩

def map (jobs : Jobs E) (pre : Nonempty (Env.Prefix E E')) : Jobs E' where
  slots := jobs.slots
  valid p h := (jobs.valid p h).elim fun hp => pre.elim fun hq => ⟨hp.trans hq⟩

end Jobs

abbrev Work.Result (st : State) (w : Work) :=
  {a : Option (Addition st.env) // a = none → w.runLocal st = none}

def Work.check (ds : Declarations) (st : State) (w : Work) : IO (w.Result st) := do
  if !ds.verbose then return ⟨w.runLocal st, id⟩
  let start ← IO.monoNanosNow
  let a := w.runLocal st
  ds.log w.source start
  return ⟨a, id⟩

def submit (ds : Declarations) (done : Std.Channel.Sync Nat) (st : State) (i : Nat)
    (w : Work) : BaseIO (Pending st.env) := do
  let task ← ds.pool.submit do
    let r ← (Subtype.val <$> w.check ds st).toBaseIO
    done.send i
    return r
  return ⟨⟨st.ζ, .mk st.env, by
    rw [Erased.out_mk]
    exact task⟩, by simp only [eq_mpr_eq_cast, Erased.out_mk]; exact ⟨.refl⟩⟩

structure Batch where
  st : State
  jobs : Jobs st.env

def Work.result (ds : Declarations) (st : State) (w : Work) :
    Option (Pending st.env) → IO (w.Result st)
  | none => w.check ds st
  | some ⟨p, pre⟩ => do
    let some r ← IO.wait p.task | throw (.userError "declaration task cancelled")
    match r with
    | .error e => throw e
    | .ok none => w.check ds st
    | .ok (some a) => return ⟨some (a.map pre), by simp⟩

@[noinline] def Batch.advance (ds : Declarations) (q : Queue) (i : Nat)
    (batch : Batch) : DriverM Batch := do
  let ⟨st, jobs⟩ := batch
  let some item := q.items[i]? | throwThe IO.Error (.userError "invalid declaration index")
  match item with
  | .block d I =>
    let start ← IO.monoNanosNow
    let some ⟨next, pre⟩ := checkBlockEntry st I | Driver.reject d.line
    ds.log d start
    return ⟨next, (jobs.set i none).map pre⟩
  | .constant w =>
    let some a := (← w.result ds st (jobs.lookup i)).val | Driver.reject w.source.line
    let hint := match w.source.decl with
      | .def _ _ _ h => h
      | _ => .opaque
    let some ⟨next, pre⟩ := install st a checkRule hint | Driver.reject w.source.line
    return ⟨next, (jobs.set i none).map pre⟩

def flush (ds : Declarations) (st : State) (q : Queue) : DriverM State := do
  if q.items.isEmpty then return st
  let done ← Std.Channel.Sync.new
  let mut batch : Batch := ⟨st, ⟨Array.replicate q.items.size none, by simp⟩⟩
  let mut waiting := q.waiting
  let costs ← q.priorities
  let mut ready : Std.TreeSet (Nat × Nat) lexOrd.compare := ∅
  for i in [:q.items.size] do
    if waiting[i]? == some 0 then
      let some cost := costs[i]? | throwThe IO.Error (.userError "missing declaration cost")
      ready := ready.insert (cost, i)
  let mut active := 0
  for _ in [:q.items.size] do
    let mut localJob := none
    for _ in [active:ds.pool.workers] do
      let some p := ready.max? | break
      ready := ready.erase p
      let j := p.2
      let some item := q.items[j]? | throwThe IO.Error (.userError "invalid declaration index")
      if let .constant w := item then
        if ds.pool.workers > 1 && (active != 0 || !ready.isEmpty) &&
            q.costs[j]?.getD 0 > 8 then
          let ⟨st, jobs⟩ := batch
          batch := ⟨st, jobs.set j (some (← submit ds done st j w))⟩
          active := active + 1
          continue
      localJob := some j
      break
    let i ← match localJob with
      | some j => pure j
      | none => do
        if active == 0 then throwThe IO.Error (.userError "cyclic declaration dependencies")
        active := active - 1
        done.recv
    batch ← batch.advance ds q i
    if let some users := q.users[i]? then
      for j in users do
        if hj : j < waiting.size then
          let n := waiting[j]
          waiting := waiting.set j (n - 1)
          if n == 1 then
            let some cost := costs[j]? | throwThe IO.Error (.userError "missing declaration cost")
            ready := ready.insert (cost, j)
        else throwThe IO.Error (.userError "invalid dependency index")
  return batch.st

def Dependencies.prepare (deps : Dependencies) (st : State) : Option State :=
  deps.literals.foldlM (fun s => intern s (checkTerm s.wf) (inferTerm s.wf) checkRule) st

def check (ds : Declarations) : DriverM State := do
  let mut st := State.initial
  let mut q : Queue := {}
  for d in ds do
    let item? := dispatch (fun c => some (Item.constant ⟨d, c, .axiom⟩))
      (fun c v _ => some (.constant ⟨d, c, .definition v⟩))
      (fun c v p => some (.constant ⟨d, c, .opaque v p⟩))
      (fun _ _ => none) (fun I => some (.block d I)) d.decl
    let register := item?.any Item.registers
    if q.items.size ≥ 8192 || item?.isNone || register then
      st ← flush ds st q
      q := {}
    if let some item := item? then
      for name in item.names do
        if q.names.contains name || st.table.contains name then Driver.reject d.line
      let deps := (item.collect q).run {} |>.2
      for name in deps.external do
        unless st.table.contains name do Driver.reject d.line
      if let some next := deps.prepare st then
        st := next
        q := q.push deps item
      else
        st ← flush ds st q
        let some next := deps.prepare st | Driver.reject d.line
        st := next
        q := Queue.push {} { deps with after := ∅ } item
      if register then
        st ← flush ds st q
        q := {}
    else
      let start ← IO.monoNanosNow
      let some next := dispatch (fun _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
        (stepQuot st) (fun _ => none) d.decl | Driver.reject d.line
      st := next
      ds.log d start
  flush ds st q

end Metalean.Checker.Frontend.SafeFast

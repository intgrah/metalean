/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Basic
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Metalean.Checker.Export

structure ExprRef where
  idx : Nat
deriving DecidableEq, Inhabited, Hashable, Repr

inductive ExprNode where
  | bvar (i : Nat)
  | sort (l : ELevel)
  | const (name : Lean.Name) (levels : List ELevel)
  | app (f a : ExprRef)
  | lam (t b : ExprRef)
  | forallE (t b : ExprRef)
  | letE (t v b : ExprRef)
  | proj (name : Lean.Name) (idx : Nat) (e : ExprRef)
  | natLit (n : Nat)
  | stringLit (s : String)
  | byteArrayLit (bs : ByteArray)
  | mdata (e : ExprRef)
deriving DecidableEq, Hashable

def ExprNode.Below (n : Nat) : ExprNode → Prop
  | .app f a => f.idx < n ∧ a.idx < n
  | .lam t b | .forallE t b => t.idx < n ∧ b.idx < n
  | .letE t v b => t.idx < n ∧ v.idx < n ∧ b.idx < n
  | .proj _ _ e | .mdata e => e.idx < n
  | .bvar _ | .sort _ | .const .. | .natLit _ | .stringLit _ | .byteArrayLit _ => True

instance (k : Nat) (e : ExprNode) : Decidable (e.Below k) := by
  cases e <;> simp only [ExprNode.Below] <;> infer_instance

def Source.width : Nat := 1073741824

@[macro_inline] def Source.decode (extra : Array ExprNode) (w : Nat) : Option ExprNode :=
  let x := w / 8
  let a : ExprRef := ⟨x / Source.width⟩
  let b : ExprRef := ⟨x % Source.width⟩
  match w % 8 with
  | 0 => some (.app a b)
  | 1 => some (.lam a b)
  | 2 => some (.forallE a b)
  | 3 => some (.bvar x)
  | 4 => some (.mdata ⟨x⟩)
  | _ => extra[x]?

structure Source where
  code : Array Nat := #[]
  extra : Array ExprNode := #[]
  valid : ∀ i w, code[i]? = some w → ∃ e, Source.decode extra w = some e ∧ e.Below i

namespace Source

def empty : Source :=
  { valid := by simp }

@[inline] def get? (s : Source) (i : ExprRef) : Option ExprNode := do
  decode s.extra (← s.code[i.idx]?)

@[inline] def packedBVar? (s : Source) (i : ExprRef) : Option Nat := do
  let w ← s.code[i.idx]?
  if w % 8 == 3 then return w / 8
  none

@[inline] def packedApp? (s : Source) (i : ExprRef) : Option (ExprRef × ExprRef) := do
  let w ← s.code[i.idx]?
  if w % 8 == 0 then
    let x := w / 8
    return (⟨x / width⟩, ⟨x % width⟩)
  none

theorem get?_of_packedBVar? {s : Source} {i : ExprRef} {j : Nat}
    (h : s.packedBVar? i = some j) : s.get? i = some (.bvar j) := by
  have ⟨w, hw, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · next ht =>
    cases he
    simp [get?, hw, decode, eq_of_beq ht]
  cases he

theorem get?_of_packedApp? {s : Source} {i f x : ExprRef}
    (h : s.packedApp? i = some (f, x)) : s.get? i = some (.app f x) := by
  have ⟨w, hw, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · next ht =>
    cases he
    simp [get?, hw, decode, eq_of_beq ht]
  cases he

def Extends (s₂ s₁ : Source) : Prop :=
  ∀ i e, s₁.get? i = some e → s₂.get? i = some e

theorem Extends.refl (s : Source) : s.Extends s := fun _ _ => id

theorem Extends.trans {s₁ s₂ s₃ : Source} (h₂ : s₃.Extends s₂) (h₁ : s₂.Extends s₁) :
    s₃.Extends s₁ :=
  fun i e h => h₂ i e (h₁ i e h)

theorem extends_code {code : Array Nat} {extra₁ extra₂ : Array ExprNode} {w : Nat}
    {valid₁ valid₂} (hold : ∀ i e, decode extra₁ i = some e → decode extra₂ i = some e) :
    Extends ⟨code.push w, extra₂, valid₂⟩ ⟨code, extra₁, valid₁⟩ := by
  intro i e h
  have ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨v, ?_, hold v e hd⟩
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  simp [Array.getElem?_push, Nat.ne_of_lt hl, hv]

theorem below {s : Source} {i : ExprRef} {e : ExprNode} (h : s.get? i = some e) :
    e.Below i.idx := by
  have ⟨w, hw, he⟩ := Option.bind_eq_some_iff.mp h
  have ⟨_, hd, hb⟩ := s.valid _ _ hw
  exact Option.some.inj (hd.symm.trans he) ▸ hb

theorem decode_push {extra : Array ExprNode} {w : Nat} {e : ExprNode}
    (h : decode extra w = some e) (v : ExprNode) : decode (extra.push v) w = some e := by
  unfold decode at h ⊢
  split at h <;> rename_i he <;> simp_all
  have := (Array.getElem?_eq_some_iff.mp h).1
  simp [Array.getElem?_push, Nat.ne_of_lt this, h]

@[inline] def push (s : Source) (e : ExprNode) (he : e.Below s.code.size)
    (w : Nat) (extra : Array ExprNode) (hw : decode extra w = some e)
    (hold : ∀ i v, decode s.extra i = some v → decode extra i = some v) : Source where
  code := s.code.push w
  extra
  valid := by
    intro i u h
    rw [Array.getElem?_push] at h
    split at h
    · next hi =>
      cases h
      exact hi.symm ▸ ⟨e, hw, he⟩
    have ⟨v, hv, hl⟩ := s.valid i u h
    exact ⟨v, hold _ _ hv, hl⟩

@[inline] def pushExtra (s : Source) (e : ExprNode) (h : e.Below s.code.size) : Source :=
  s.push e h (8 * s.extra.size + 5) (s.extra.push e)
    (by simp [decode, Nat.mul_add_div]) fun _ _ hd => decode_push hd e

theorem extends_push {s : Source} {e : ExprNode} {he w extra hw hold} :
    (s.push e he w extra hw hold).Extends s :=
  extends_code hold

@[inline] def add (s : Source) : {e : ExprNode // e.Below s.code.size} → Source
  | ⟨.app f a, h⟩ =>
    if ha : a.idx < width then
      s.push (.app f a) h (8 * (width * f.idx + a.idx) + 0) s.extra
        (by unfold width at ha
            simp [decode, Nat.mul_add_div, width, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha])
        fun _ _ => id
    else s.pushExtra (.app f a) h
  | ⟨.lam t b, h⟩ =>
    if hb : b.idx < width then
      s.push (.lam t b) h (8 * (width * t.idx + b.idx) + 1) s.extra
        (by unfold width at hb
            simp [decode, Nat.mul_add_div, width, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb])
        fun _ _ => id
    else s.pushExtra (.lam t b) h
  | ⟨.forallE t b, h⟩ =>
    if hb : b.idx < width then
      s.push (.forallE t b) h (8 * (width * t.idx + b.idx) + 2) s.extra
        (by unfold width at hb
            simp [decode, Nat.mul_add_div, width, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb])
        fun _ _ => id
    else s.pushExtra (.forallE t b) h
  | ⟨.bvar i, h⟩ =>
    s.push (.bvar i) h (8 * i + 3) s.extra (by simp [decode, Nat.mul_add_div]) fun _ _ => id
  | ⟨.mdata i, h⟩ =>
    s.push (.mdata i) h (8 * i.idx + 4) s.extra (by simp [decode, Nat.mul_add_div]) fun _ _ => id
  | ⟨e, h⟩ => s.pushExtra e h

theorem extends_add (s : Source) (e : {e : ExprNode // e.Below s.code.size}) :
    (s.add e).Extends s := by
  have ⟨e, h⟩ := e
  delta add
  cases e <;> dsimp only
  all_goals try split
  all_goals exact extends_push

variable (s : Source)

@[inline] def view (i : ExprRef) : Option {e : ExprNode // e.Below i.idx} :=
  match h : s.get? i with
  | none => none
  | some (.mdata e) => go e (below h)
  | some n => some ⟨n, below h⟩
where
  go (e : ExprRef) (he : e.idx < i.idx) : Option {v : ExprNode // v.Below i.idx} :=
    match h : s.get? e with
    | none => none
    | some (.mdata x) => go x (Nat.lt_trans (below h) he)
    | some v =>
      some ⟨v, by
        have hv := below h
        cases v <;> simp only [ExprNode.Below] at hv ⊢ <;> omega⟩
  termination_by e.idx
  decreasing_by exact below h

def spine (i : ExprRef) : Option (ExprNode × Array ExprRef) :=
  go [] i
where
  go (args : List ExprRef) (x : ExprRef) : Option (ExprNode × Array ExprRef) := do
    let ⟨n, _hn⟩ ← s.view x
    match _h : n with
    | .app f a => go (a :: args) f
    | _ => return (n, args.toArray)
  termination_by x.idx
  decreasing_by
    rw [_h] at _hn
    exact _hn.1

def lambdas (i : ExprRef) : Option (Nat × ExprRef) :=
  go 0 i
where
  go (k : Nat) (x : ExprRef) : Option (Nat × ExprRef) := do
    let ⟨n, _hn⟩ ← s.view x
    match _h : n with
    | .lam _ b => go (k + 1) b
    | _ => return (k, x)
  termination_by x.idx
  decreasing_by
    rw [_h] at _hn
    exact _hn.2

def expand (i : ExprRef) : StateT (Std.HashMap ExprRef EExpr) Option EExpr := do
  if let some e := (← get)[i]? then return e
  let e ← match _hn : s.get? i with
    | none => failure
    | some (.bvar k) => pure (EExpr.bvar k)
    | some (.sort l) => pure (.sort l)
    | some (.const name ls) => pure (.const name ls)
    | some (.app f a) => do pure (.app (← expand f) (← expand a))
    | some (.lam t b) => do pure (.lam (← expand t) (← expand b))
    | some (.forallE t b) => do pure (.forallE (← expand t) (← expand b))
    | some (.letE t v b) => do pure (.letE (← expand t) (← expand v) (← expand b))
    | some (.proj name j x) => do pure (.proj name j (← expand x))
    | some (.natLit n) => pure (.natLit n)
    | some (.stringLit str) => pure (.stringLit str)
    | some (.byteArrayLit bs) => pure (.byteArrayLit bs)
    | some (.mdata x) => expand x
  modify fun m => m.insert i e
  return e
termination_by i.idx
decreasing_by
  all_goals
    have hb := below _hn
    simp only [ExprNode.Below] at hb
    omega

def expr (i : ExprRef) : Option EExpr :=
  (s.expand i).run' ∅

def constant (c : EConst ExprRef) : Option EConst := do
  return ⟨c.name, c.levelParams, ← s.expr c.type⟩

def block (I : EInductive ExprRef) : Option EInductive := do
  let types ← I.types.mapM fun t => do
    return EInductiveType.mk t.name t.levelParams (← s.expr t.type) t.numParams t.ctors
      t.isUnsafe t.isImpredicative t.isK t.hasProjections t.hasEta t.hasLargeElim
  let ctors ← I.ctors.mapM fun c => do
    return ECtor.mk c.name (← s.expr c.type) c.isUnsafe
  let recs ← I.recs.mapM fun r => do
    let rules ← r.rules.mapM fun q => do
      return ERecursorRule.mk q.ctor q.nfields (← s.expr q.rhs)
    return ERecursor.mk (← s.constant r.toEConst) r.isUnsafe r.k r.numIndices r.numMinors
      r.numMotives r.numParams rules r.all
  return ⟨types, ctors, recs⟩

def entry : EEntry ExprRef → Option EEntry
  | .axiom c b => do pure (.axiom (← s.constant c) b)
  | .def c v safety h => do pure (.def (← s.constant c) (← s.expr v) safety h)
  | .theorem c v => do pure (.theorem (← s.constant c) (← s.expr v))
  | .opaque c v b => do pure (.opaque (← s.constant c) (← s.expr v) b)
  | .quot kind c => do pure (.quot kind (← s.constant c))
  | .inductive I => do pure (.inductive (← s.block I))

variable {s₁ s₂ : Source} {i : ExprRef}

theorem Extends.view (h : s₂.Extends s₁) {u : {e : ExprNode // e.Below i.idx}}
    (hv : s₁.view i = some u) : s₂.view i = some u := by
  have go (e : ExprRef) (he : e.idx < i.idx) (hv : Source.view.go s₁ i e he = some u) :
      Source.view.go s₂ i e he = some u := by
    induction e using (measure ExprRef.idx).wf.induction with
    | h e ih =>
      rw [Source.view.go] at hv ⊢
      split at hv
      · cases hv
      · next x hx =>
        have hi := ih x (below hx) (Nat.lt_trans (below hx) he) hv
        have := h _ _ hx
        split <;> grind
      next n hn =>
        have := h _ _ hn
        cases hv
        split <;> grind
  rw [Source.view] at hv ⊢
  split at hv
  · cases hv
  · next e he =>
    have hi := go e (below he) hv
    have := h _ _ he
    split <;> grind
  next n hn =>
    have := h _ _ hn
    cases hv
    split <;> grind

theorem Extends.lambdas (h : s₂.Extends s₁) {n : Nat} {b : ExprRef}
    (hl : s₁.lambdas i = some (n, b)) : s₂.lambdas i = some (n, b) := by
  have go (k : Nat) (e : ExprRef) (hl : Source.lambdas.go s₁ k e = some (n, b)) :
      Source.lambdas.go s₂ k e = some (n, b) := by
    induction e using (measure ExprRef.idx).wf.induction generalizing k with
    | h e ih =>
      rw [Source.lambdas.go] at hl ⊢
      have ⟨⟨v, hv⟩, hn, hc⟩ := Option.bind_eq_some_iff.mp hl
      refine Option.bind_eq_some_iff.mpr ⟨_, h.view hn, ?_⟩
      dsimp only at hc ⊢
      split at hc <;> simp_all
      exact ih _ hv.2 _ hc
  exact go 0 i hl

theorem Extends.spine (h : s₂.Extends s₁) {n : ExprNode} {xs : Array ExprRef}
    (hf : s₁.spine i = some (n, xs)) : s₂.spine i = some (n, xs) := by
  have go (args : List ExprRef) (e : ExprRef)
      (hf : Source.spine.go s₁ args e = some (n, xs)) :
      Source.spine.go s₂ args e = some (n, xs) := by
    induction e using (measure ExprRef.idx).wf.induction generalizing args with
    | h e ih =>
      rw [Source.spine.go] at hf ⊢
      have ⟨⟨v, hv⟩, hn, hc⟩ := Option.bind_eq_some_iff.mp hf
      refine Option.bind_eq_some_iff.mpr ⟨_, h.view hn, ?_⟩
      dsimp only at hc ⊢
      split at hc <;> simp_all
      exact ih _ hv.1 _ hc
  exact go [] i hf

end Source

end Metalean.Checker.Export

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

/-- `Decidable.isFalse` or `Decidable.isTrue` -/
@[fexpr_unfold]
protected def FExpr.Decidable.ofBool (D : Decide.Consts) (v : Bool) (p h : FExpr) : FExpr :=
  .ctor D.Decidable 0 v.toNat #[] #[p] #[] #[h] #[]

namespace Decide.Inductive

variable (F : FEnv) (hints : PArray Export.Hints)

def decidableProof (d : FExpr) : OptionT BaseIO FExpr := do
  let ⟨r, _⟩ ← (whnf F 0 hints {} #[] d).eval
  match r with
  | .ctor _ _ _ _ _ _ #[q] _ => pure q
  | _ => failure

namespace Dite

variable (D : Decide.Consts)

def congr := accel_rule% D
  (fun (P : Prop) (d : Decidable P) (t : P → Nat) (e : ¬P → Nat) => @dite Nat P d t e)

def lit (v : Bool) : Schema :=
  schema% (P : prop) (h : cond v P (FExpr.Not D P))
      (t : .forallE P (nat D.Nat)) (e : .forallE (FExpr.Not D P) (nat D.Nat)) ⊢
    FExpr.dite D (nat D.Nat) P (FExpr.Decidable.ofBool D v P h) t e ≡ .app (cond v t e) h :
    nat D.Nat

structure Spec : Prop where
  congr : Schema.Spec F (congr D)
  lit : ∀ v, Schema.Spec F (lit D v)

def check : OptionT BaseIO (PLift (Spec F D)) := do
  let ⟨hc⟩ ← Schema.check F hints (congr D)
  let ⟨hl⟩ ← checkBools fun v => Schema.check F hints (lit D v)
  pure ⟨hc, hl⟩

variable {F D} {ζ : Sigs} {E : Env ζ}

theorem Spec.reduces (h : Spec F D) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    {P d p t e : FExpr} (v : Bool) (hP : FEq E P P prop)
    (ht : FEq E t t (.forallE P (nat D.Nat)))
    (he : FEq E e e (.forallE (FExpr.Not D P) (nat D.Nat))) :
    FEq E d (FExpr.Decidable.ofBool D v P p) (FExpr.Decidable D P) →
    FEq E p p (cond v P (FExpr.Not D P)) →
    FEq E (FExpr.dite D (nat D.Nat) P d t e) (.app (cond v t e) p) (nat D.Nat) := by
  intro hd hp
  apply_schema c₁ := h.congr using hP, hd, ht, he
  have hlit := h.lit v
  cases v <;>
  · apply_schema c₂ := hlit using hP, hp, ht, he
    exact c₁.trans c₂

end Dite

def Evaluates (D : Decide.Consts) (P d : FExpr) (v : Bool) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    FEq E P P prop ∧ ∃ p, FEq E d (FExpr.Decidable.ofBool D v P p) (FExpr.Decidable D P) ∧
      FEq E p p (cond v P (FExpr.Not D P))

theorem Evaluates.reduces {F : FEnv} {D : Decide.Consts} {P d : FExpr} {v : Bool}
    (h : Evaluates F D P d v) (hd : Dite.Spec F D) : Reduces F D P d v := by
  intro _ _ hF hE _ _ ht he
  have ⟨hP, p, hdec, hp⟩ := h hF hE
  exact ⟨p, hp, hd.reduces hF hE v hP ht he hdec hp⟩

structure Decision where
  C : Decide.BoolConsts
  relation (x y : FExpr) : FExpr
  negative (β : FExpr) : FExpr
  branch (P β yes no : FExpr) : FExpr
  decision : Nat
  yes : Nat
  no : Nat
  witness (v : Bool) : FExpr
  instRelation : ∀ args x y, (relation x y).instFVars args =
    relation (x.instFVars args) (y.instFVars args) := by intros; fexpr_simp
  instNegative : ∀ args β, (negative β).instFVars args =
    negative (β.instFVars args) := by intros; fexpr_simp
  instBranch : ∀ args P β y n, (branch P β y n).instFVars args =
    branch (P.instFVars args) (β.instFVars args) (y.instFVars args) (n.instFVars args) := by
      intros
      fexpr_simp

namespace Decision

variable (R : Decision) (pos : Nat)

@[fexpr_unfold]
def positive (β : FExpr) := FExpr.Eq R.C (bool R.C.Bool) β (boolLit R.C.Bool true)

@[fexpr_unfold]
def yesTy (P β : FExpr) := FExpr.forallE (R.positive β) P

@[fexpr_unfold]
def noTy (P β : FExpr) := FExpr.forallE (R.negative β) (FExpr.Not R.C P)

def propType := schema% (x : nat R.C.Nat) (y : nat R.C.Nat) ⊢ R.relation x y : prop

def unfold := schema% (x : nat R.C.Nat) (y : nat R.C.Nat) ⊢
  op₂ R.decision x y ≡ R.branch (R.relation x y) (op₂ pos x y) (op₂ R.yes x y) (op₂ R.no x y) :
  FExpr.Decidable R.C (R.relation x y)

def yesType := schema% (x : nat R.C.Nat) (y : nat R.C.Nat) ⊢
  op₂ R.yes x y : R.yesTy (R.relation x y) (op₂ pos x y)

def noType := schema% (x : nat R.C.Nat) (y : nat R.C.Nat) ⊢
  op₂ R.no x y : R.noTy (R.relation x y) (op₂ pos x y)

def yesCongr := schema% (P : prop) (β : bool R.C.Bool) ⊢ R.yesTy P β : prop

def noCongr := schema% (P : prop) (β : bool R.C.Bool) ⊢ R.noTy P β : prop

def branchCongr := schema% (P : prop) (β : bool R.C.Bool)
    (y : R.yesTy P β) (n : R.noTy P β) ⊢
  R.branch P β y n : FExpr.Decidable R.C P

@[fexpr_unfold]
def evidence (v : Bool) :=
  cond v (R.positive (boolLit R.C.Bool v)) (R.negative (boolLit R.C.Bool v))

def witnessType (v : Bool) := schema% ⊢ R.witness v : R.evidence v

def branchLit (v : Bool) := schema% (P : prop)
    (y : R.yesTy P (boolLit R.C.Bool v)) (n : R.noTy P (boolLit R.C.Bool v))
    (r : R.evidence v) ⊢
  R.branch P (boolLit R.C.Bool v) y n ≡ FExpr.Decidable.ofBool R.C v P (.app (cond v y n) r) :
  FExpr.Decidable R.C P

def proofType (v : Bool) := schema% (P : prop)
    (y : R.yesTy P (boolLit R.C.Bool v)) (n : R.noTy P (boolLit R.C.Bool v))
    (r : R.evidence v) ⊢
  .app (cond v y n) r : cond v P (FExpr.Not R.C P)

attribute [local simp ↓] instRelation instNegative instBranch
attribute [local simp high] instRelation instNegative instBranch

def verify {op : Nat → Nat → Bool} (hop : OpSpec F op (R.C.Nat, R.C.Nat, R.C.Bool) pos) :
    OptionT BaseIO (PLift (∀ a b,
      Evaluates F R.C (R.relation (.natLit R.C.Nat a) (.natLit R.C.Nat b))
        (op₂ R.decision (.natLit R.C.Nat a) (.natLit R.C.Nat b)) (op a b))) := do
  let ⟨hn⟩ ← R.C.natSpec F
  let ⟨hp⟩ ← Schema.check F hints R.propType
  let ⟨hu⟩ ← Schema.check F hints (R.unfold pos)
  let ⟨hy⟩ ← Schema.check F hints (R.yesType pos)
  let ⟨hn'⟩ ← Schema.check F hints (R.noType pos)
  let ⟨hyt⟩ ← Schema.check F hints R.yesCongr
  let ⟨hnt⟩ ← Schema.check F hints R.noCongr
  let ⟨hc⟩ ← Schema.check F hints R.branchCongr
  let ⟨hw⟩ ← checkBools fun v => Schema.check F hints (R.witnessType v)
  let ⟨hl⟩ ← checkBools fun v => Schema.check F hints (R.branchLit v)
  let ⟨ht⟩ ← checkBools fun v => Schema.check F hints (R.proofType v)
  pure ⟨by
    intro a b _ _ hF hE
    have ha := FEq.natLit hF hn a
    have hb := FEq.natLit hF hn b
    have hβ := hop.eq hF hE a b
    apply_schema hP := hp using ha, hb
    apply_schema hyes := hy using ha, hb
    apply_schema hno := hn' using ha, hb
    apply_schema c₁ := hu using ha, hb
    generalize op a b = v at hβ ⊢
    apply_schema ty := hyt using hP, hβ
    apply_schema tn := hnt using hP, hβ
    apply_schema c₂ := hc using hP, hβ, hyes, hno
    have hr := Schema.Spec.closed (hw v) hF hE
    have hy' := hyes.conv ty
    have hn'' := hno.conv tn
    have hLit := hl v
    have hProof := ht v
    cases v <;>
    · apply_schema c₃ := hLit using hP, hy', hn'', hr
      apply_schema hq := hProof using hP, hy', hn'', hr
      exact ⟨hP, _, c₁.trans (c₂.trans c₃), hq⟩⟩

end Decision

end Decide.Inductive

end Metalean.Checker.UnsafeFast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Nat.Fuel

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

open Frontend (Table)

structure NatFix.Consts extends toFuel : Fuel.Consts, Decide.EqNatConsts, Decide.EqBoolConsts where
  protected PSigma : ℕ
  protected «PSigma.casesOn» : ℕ
  protected «WellFounded.Nat.fix.go» : ℕ
  protected «WellFounded.Nat.eager» : ℕ
  protected «Nat.lt_of_lt_of_le» : ℕ
  protected «Nat.le_of_lt_succ» : ℕ

def NatFix.Consts.resolve (t : Table) : Option NatFix.Consts := do
  pure {
    toFuel := ← Fuel.Consts.resolve t
    instDecidableEqNat := ← t.const ``instDecidableEqNat
    Bool := ← t.ind ``Bool
    instDecidableEqBool := ← t.const ``instDecidableEqBool
    PSigma := ← t.ind ``PSigma
    «PSigma.casesOn» := ← t.const ``PSigma.casesOn
    «WellFounded.Nat.fix.go» := ← t.const ``WellFounded.Nat.fix.go
    «WellFounded.Nat.eager» := ← t.const ``WellFounded.Nat.eager
    «Nat.lt_of_lt_of_le» := ← t.const ``Nat.lt_of_lt_of_le
    «Nat.le_of_lt_succ» := ← t.const ``Nat.le_of_lt_succ
  }

instance : CoeOut NatFix.Consts Fuel.Consts := ⟨NatFix.Consts.toFuel⟩

instance : CoeOut NatFix.Consts Decide.EqNatConsts := ⟨NatFix.Consts.toEqNatConsts⟩

instance : CoeOut NatFix.Consts Decide.EqBoolConsts := ⟨NatFix.Consts.toEqBoolConsts⟩

namespace FExpr

variable (C : NatFix.Consts)

@[fexpr_unfold] protected def WellFounded.Nat.eager (n : FExpr) : FExpr :=
  .app (.const C.«WellFounded.Nat.eager» #[]) n

end FExpr

namespace NatFix

scoped notation "Σℕ" => (_ : Nat) ×' Nat

scoped notation "μ₀" =>
  fun x : (_ : Nat) ×' Nat => PSigma.casesOn (motive := fun _ => Nat) x fun m _ => m

variable (F : FEnv) (C : Consts)

@[fexpr_unfold]
def sig := accel_expr% C (Σℕ)

@[fexpr_unfold]
def pair (m n : FExpr) : FExpr :=
  .ctor C.PSigma 0 0 #[.succ .zero, .succ .zero]
    #[nat C.Nat] #[(1, .app (.lam (nat C.Nat) (nat C.Nat)) (.bvar 0))] #[m] #[n]

@[fexpr_unfold]
def measure := accel_expr% C (μ₀)

/-- `a < b` -/
@[fexpr_unfold]
def lt (a b : FExpr) : FExpr :=
  FExpr.Nat.le C (succ C.Nat a) b

@[fexpr_unfold]
def μ (x : FExpr) : FExpr :=
  .app (measure C) x

/-- `(y : (_ : Nat) ×' Nat) → μ y < μ x → Nat` -/
@[fexpr_unfold]
def recTy (x : FExpr) : FExpr :=
  .forallE (sig C) (.forallE (lt C (μ C (.bvar 0)) (μ C x)) (nat C.Nat))

local macro "StepFn" : term => `(∀ x : Σℕ, (∀ y : Σℕ, μ₀ y < μ₀ x → Nat) → Nat)

@[fexpr_unfold]
def funTy := accel_expr% C StepFn

@[fexpr_unfold]
def go (G fuel x h : FExpr) : FExpr :=
  .appList (.const C.«WellFounded.Nat.fix.go» #[.succ .zero, .succ .zero])
    [sig C, .lam (sig C) (nat C.Nat), measure C, G, fuel, x, h]

/-- `dite P d (fun _ => x) (fun _ => y)` at `Nat` -/
@[fexpr_unfold]
def cdite (P d x y : FExpr) : FExpr :=
  FExpr.dite C (nat C.Nat) P d (.lam P x) (.lam (FExpr.Not C P) y)

/-- `if _ : t = true then x else y` at `Nat` -/
@[fexpr_unfold]
def ifTrue (t x y : FExpr) : FExpr :=
  cdite C (FExpr.Eq C (bool C.Bool) t (boolLit C.Bool true))
    (FExpr.instDecidableEqBool C t (boolLit C.Bool true)) x y

recursion_rules C
  (fun (G : StepFn) (k : Nat) (x : Σℕ) (hx : μ₀ x < k.succ) =>
    @WellFounded.Nat.fix.go Σℕ (fun _ => Nat) μ₀ G k.succ x hx =
      G x (fun y hy => @WellFounded.Nat.fix.go Σℕ (fun _ => Nat) μ₀ G k y
        (@Nat.lt_of_lt_of_le (μ₀ y) (μ₀ x) k hy (Nat.le_of_lt_succ hx))))

def goCongr := accel_rule% C
  (fun (G : StepFn) (k : Nat) (x : Σℕ) (h : μ₀ x < k) =>
    @WellFounded.Nat.fix.go Σℕ (fun _ => Nat) μ₀ G k x h)

def pairCongr := accel_rule% C (fun m n : Nat => (⟨m, n⟩ : Σℕ))

def ltCongr := accel_rule% C (fun (x : Σℕ) (k : Nat) => μ₀ x < k)

def ltMeasure := accel_eq% C (fun m n k : Nat => (μ₀ ⟨m, n⟩ < k) = (m < k))

def eagerUnfold (beq : Nat) : Schema :=
  schema% (x : nat C.Nat) ⊢
    FExpr.WellFounded.Nat.eager C x ≡ ifTrue C (op₂ beq x x) x x : nat C.Nat

def eagerCongr := accel_rule% C (fun x => WellFounded.Nat.eager x)

def cditeCongr := accel_rule% C
  (fun (P : Prop) [Decidable P] (x y : Nat) => if _ : P then x else y)

def constLamType : Schema :=
  schema% (P : prop) (x : nat C.Nat) ⊢ .lam P x : .forallE P (nat C.Nat)

def constBeta : Schema :=
  schema% (P : prop) (x : nat C.Nat) (p : P) ⊢ .app (.lam P x) p ≡ x : nat C.Nat

def notType := accel_rule% C (fun P : Prop => ¬P)

def eqNatType := accel_rule% C (fun a b : Nat => a = b)

def eqBoolType := accel_rule% C (fun a b : Bool => a = b)

def decEqBoolType := accel_rule% C (fun a b : Bool => instDecidableEqBool a b)

def trueType := accel_rule% C true

def funType (G : FExpr) : Schema :=
  schema% ⊢ G : funTy C

def unfold (pos : Nat) (G : FExpr) : Schema :=
  schema% (m : nat C.Nat) (n : nat C.Nat)
      (π : lt C m (FExpr.WellFounded.Nat.eager C (succ C.Nat m))) ⊢
    op₂ pos m n ≡ go C G (FExpr.WellFounded.Nat.eager C (succ C.Nat m)) (pair C m n) π : nat C.Nat

variable (hints : PArray Export.Hints)

structure Spec (beq : Nat) : Prop where
  goStep : Schema.Spec F (goStep C)
  recursionType : Schema.Spec F (recursionType C)
  recursionBeta : Schema.Spec F (recursionBeta C)
  recProofType : Schema.Spec F (recProofType C)
  goCongr : Schema.Spec F (goCongr C)
  pairCongr : Schema.Spec F (pairCongr C)
  ltCongr : Schema.Spec F (ltCongr C)
  ltMeasure : Schema.Spec F (ltMeasure C)
  eagerUnfold : Schema.Spec F (eagerUnfold C beq)
  eagerCongr : Schema.Spec F (eagerCongr C)
  cditeCongr : Schema.Spec F (cditeCongr C)
  constLamType : Schema.Spec F (constLamType C)
  constBeta : Schema.Spec F (constBeta C)
  notType : Schema.Spec F (notType C)
  eqNatType : Schema.Spec F (eqNatType C)
  eqBoolType : Schema.Spec F (eqBoolType C)
  decEqBoolType : Schema.Spec F (decEqBoolType C)
  trueType : Schema.Spec F (trueType C)

def check (beq : Nat) : OptionT BaseIO (PLift (Spec F C beq)) := do
  let test := Schema.check F hints
  pure ⟨(← test (goStep C)).down, (← test (recursionType C)).down,
    (← test (recursionBeta C)).down, (← test (recProofType C)).down,
    (← test (goCongr C)).down, (← test (pairCongr C)).down,
    (← test (ltCongr C)).down, (← test (ltMeasure C)).down,
    (← test (eagerUnfold C beq)).down, (← test (eagerCongr C)).down,
    (← test (cditeCongr C)).down, (← test (constLamType C)).down,
    (← test (constBeta C)).down, (← test (notType C)).down,
    (← test (eqNatType C)).down, (← test (eqBoolType C)).down,
    (← test (decEqBoolType C)).down, (← test (trueType C)).down⟩

structure FixSpec (pos : Nat) (G : FExpr) : Prop where
  funType : Schema.Spec F (funType C G)
  unfold : Schema.Spec F (unfold C pos G)

def checkFix (pos : Nat) (G : FExpr) : OptionT BaseIO (PLift (FixSpec F C pos G)) := do
  let ⟨ht⟩ ← Schema.check F hints (funType C G)
  let ⟨hu⟩ ← Schema.check F hints (unfold C pos G)
  pure ⟨ht, hu⟩

variable {ζ : Sigs} (E : Env ζ)

def BodyEval (G : FExpr) (f : Nat → Nat → Nat) : Prop :=
  FEq E G G (funTy C) →
  ∀ a b R,
  FEq E R R (recTy C (pair C (.natLit C.Nat a) (.natLit C.Nat b))) →
  (∀ ⦃y hy : FExpr⦄ ⦃a' b' : Nat⦄, a' < a →
    FEq E y (pair C (.natLit C.Nat a') (.natLit C.Nat b')) (sig C) →
    FEq E hy hy (lt C (μ C y) (μ C (pair C (.natLit C.Nat a) (.natLit C.Nat b)))) →
    FEq E (.appList R [y, hy]) (.natLit C.Nat (f a' b')) (nat C.Nat)) →
  FEq E (.appList G [pair C (.natLit C.Nat a) (.natLit C.Nat b), R])
    (.natLit C.Nat (f a b)) (nat C.Nat)

section

variable {F C E} {beq : Nat} (h : Spec F C beq) (hF : FEnv.Denotes F E) (hE : E ⊢ ok)
  (hn : NatSpec F C.Nat)

include h hF hE in
theorem Spec.cditeReduce {P d x y : FExpr} {holds : Bool}
    (hr : Decide.Reduces F C P d holds) (hp : FEq E P P prop)
    (hx : FEq E x x (nat C.Nat)) (hy : FEq E y y (nat C.Nat)) :
    FEq E (cdite C P d x y) (cond holds x y) (nat C.Nat) := by
  apply_schema ht := h.constLamType using hp, hx
  apply_schema hnp := h.notType using hp
  apply_schema he := h.constLamType using hnp, hy
  have ⟨q, hq, c⟩ := hr hF hE ht he
  cases holds with
  | false =>
    apply_schema c' := h.constBeta using hnp, hy, hq
    exact c.trans c'
  | true =>
    apply_schema c' := h.constBeta using hp, hx, hq
    exact c.trans c'

include h hF hE hn in
theorem Spec.ifZeroEval (hd : Decide.DecEqNat F C) (a : Nat) {x y : FExpr} {m n : Nat}
    (hx : FEq E x (.natLit C.Nat m) (nat C.Nat)) (hy : FEq E y (.natLit C.Nat n) (nat C.Nat)) :
    FEq E (cdite C (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat 0))
      (FExpr.instDecidableEqNat C (.natLit C.Nat a) (.natLit C.Nat 0)) x y)
      (.natLit C.Nat (if a = 0 then m else n)) (nat C.Nat) := by
  apply_schema hp := h.eqNatType using FEq.natLit hF hn a, FEq.natLit hF hn 0
  have c := h.cditeReduce hF hE (hd a 0) hp hx.left hy.left
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    rw [beq_iff_eq.mpr ha, Bool.cond_true] at c
    exact c.trans hx
  · rw [ite_eq_right ha]
    rw [beq_eq_false_iff_ne.mpr ha, Bool.cond_false] at c
    exact c.trans hy

include h hF hE in
theorem Spec.ifTrueEval (hdb : Decide.DecEqBool F C) {t x y : FExpr} {v : Bool} {m n : Nat}
    (ht : FEq E t (boolLit C.Bool v) (bool C.Bool))
    (hx : FEq E x (.natLit C.Nat m) (nat C.Nat)) (hy : FEq E y (.natLit C.Nat n) (nat C.Nat)) :
    FEq E (ifTrue C t x y) (.natLit C.Nat (cond v m n)) (nat C.Nat) := by
  have htrue := Schema.Spec.closed h.trueType hF hE
  apply_schema hp := h.eqBoolType using ht, htrue
  apply_schema hd := h.decEqBoolType using ht, htrue
  apply_schema c₁ := h.cditeCongr using hp, hd, hx.left, hy.left
  have c₂ := h.cditeReduce hF hE (hdb v true) hp.symm.left hx.left hy.left
  cases v
  · exact c₁.trans (c₂.trans hy)
  · exact c₁.trans (c₂.trans hx)

include h hF hE hn in
theorem Spec.goSucc {G x q : FExpr} (hg : FEq E G G (funTy C)) (hx : FEq E x x (sig C))
    (k : Nat) (hq : FEq E q q (lt C (μ C x) (.natLit C.Nat (k + 1)))) :
    ∃ R : FExpr, FEq E R R (recTy C x) ∧
      FEq E (go C G (.natLit C.Nat (k + 1)) x q) (.appList G [x, R]) (nat C.Nat) ∧
      ∀ ⦃y₁ y₂ r : FExpr⦄, FEq E y₁ y₂ (sig C) →
        FEq E r r (lt C (μ C y₁) (μ C x)) →
        ∃ s : FExpr, FEq E s s (lt C (μ C y₂) (.natLit C.Nat k)) ∧
          FEq E (.appList R [y₁, r]) (go C G (.natLit C.Nat k) y₂ s) (nat C.Nat) := by
  have hk := FEq.natLit hF hn k
  have hk₁ := (FEq.succLit hF hn k).symm
  apply_schema hlt := h.ltCongr using hx, hk₁
  have hq' := hq.conv hlt
  apply_schema c₀ := h.goCongr using hg, hk₁, hx, hq
  apply_schema c₁ := h.goStep using hg, hk, hx, hq'
  apply_schema hr := h.recursionType using hg, hk, hx, hq'
  refine ⟨_, hr, c₀.trans c₁, fun y₁ y₂ r hy hr => ?_⟩
  apply_schema hs := h.recProofType using hk, hx, hq', hy.left, hr
  apply_schema hlt' := h.ltCongr using hy, hk
  apply_schema c₂ := h.recursionBeta using hg, hk, hx, hq', hy.left, hr
  apply_schema c₃ := h.goCongr using hg, hk, hy, hs
  exact ⟨_, hs.conv hlt', c₂.trans c₃⟩

include h hF hE hn in
theorem Spec.goEval {G : FExpr} {f : Nat → Nat → Nat} (hg : FEq E G G (funTy C))
    (hbody : BodyEval C E G f)
    (k a b : Nat) (q : FExpr) (hak : a < k)
    (hq : FEq E q q (lt C (μ C (pair C (.natLit C.Nat a) (.natLit C.Nat b))) (.natLit C.Nat k))) :
    FEq E (go C G (.natLit C.Nat k) (pair C (.natLit C.Nat a) (.natLit C.Nat b)) q)
      (.natLit C.Nat (f a b))
      (nat C.Nat) := by
  induction k generalizing a b q with
  | zero => omega
  | succ k ih =>
    have ha := FEq.natLit hF hn a
    have hb := FEq.natLit hF hn b
    apply_schema hp := h.pairCongr using ha, hb
    have ⟨R, hr, c₁, hrec⟩ := h.goSucc hF hE hn hg hp k hq
    have c₂ := hbody hg a b R hr fun y r a' b' ha' hy hr =>
      have ⟨s, hs, c⟩ := hrec hy hr
      c.trans (ih a' b' s (Nat.lt_of_lt_of_le ha' (Nat.le_of_lt_succ hak)) hs)
    exact c₁.trans c₂

variable (hf : Fuel.Spec F C) (hdb : Decide.DecEqBool F C)
  (hbeq : OpSpec F Nat.beq (C.Nat, C.Nat, C.Bool) beq)

include h hF hE hn hdb hbeq in
theorem Spec.eagerLit (k : Nat) :
    FEq E (FExpr.WellFounded.Nat.eager C (.natLit C.Nat k)) (.natLit C.Nat k) (nat C.Nat) := by
  have hk := FEq.natLit hF hn k
  have hβ : FEq E (op₂ beq (.natLit C.Nat k) (.natLit C.Nat k))
      (boolLit C.Bool (Nat.beq k k)) (FExpr.bool C.Bool) := hbeq.eq hF hE k k
  rw [Nat.beq_refl] at hβ
  apply_schema c := h.eagerUnfold using hk
  exact c.trans (h.ifTrueEval hF hE hdb hβ hk hk)

include h hf hF hE hn hdb hbeq in
theorem Spec.fixEval {pos : Nat} {G : FExpr} {f : Nat → Nat → Nat}
    (hfix : FixSpec F C pos G) (hbody : BodyEval C E G f) (a b : Nat) :
    FEq E (op₂ pos (.natLit C.Nat a) (.natLit C.Nat b)) (.natLit C.Nat (f a b)) (nat C.Nat) := by
  have ha := FEq.natLit hF hn a
  have hb := FEq.natLit hF hn b
  have hg := Schema.Spec.closed hfix.funType hF hE
  have hsa := FEq.succLit hF hn a
  apply_schema hs := h.eagerCongr using hsa
  have hs := hs.trans (h.eagerLit hF hE hn hdb hbeq (a + 1))
  apply_schema hπ₀ := hf.ltSuccSelfType using ha
  apply_schema hlt₁ := hf.ltCongr using ha, hsa.trans hs.symm
  have hπ := hπ₀.conv hlt₁
  apply_schema hp := h.pairCongr using ha, hb
  have hG := hg.instFVars
  apply_schema c₁ := hfix.unfold using ha, hb, hπ unfolding hG
  apply_schema hm := h.ltMeasure using ha, hb, hs.left
  have hπ' := hπ.conv hm.symm
  apply_schema c₂ := h.goCongr using hg, hs, hp, hπ'
  apply_schema hlt₂ := h.ltCongr using hp, hs
  have c₃ := h.goEval hF hE hn hg hbody (a + 1) a b _
    (Nat.lt_succ_self a) (hπ'.conv hlt₂)
  exact c₁.trans (c₂.trans c₃)

end

end NatFix

end Metalean.Checker.UnsafeFast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Decide.Basic

@[expose] public section

namespace Metalean.Checker.Fast

open FExpr

open scoped FExpr

open Frontend (Failure Table)

namespace Fuel

accel_constants Consts extends toLeConsts : Decide.LeConsts
  [Nat.sub, Nat.lt_succ_self, Nat.div_rec_fuel_lemma] resolving []

instance : CoeOut Consts Decide.LeConsts := ⟨Consts.toLeConsts⟩

structure Rec where
  pos : Nat
  entry (x y : FExpr) : FExpr
  step (r : FExpr) : FExpr
  base (x : FExpr) : FExpr
  instFVars_entry : ∀ args x y,
    (entry x y).instFVars args = entry (x.instFVars args) (y.instFVars args) := by intros; fexpr_simp
  instFVars_step : ∀ args r,
    (step r).instFVars args = step (r.instFVars args) := by intros; fexpr_simp
  instFVars_base : ∀ args x,
    (base x).instFVars args = base (x.instFVars args) := by intros; fexpr_simp

@[fexpr_unfold]
def Rec.go (R : Rec) (y hy fuel x h : FExpr) : FExpr :=
  .appList (.const R.pos #[]) [y, hy, fuel, x, h]

end Fuel

namespace FExpr

variable (C : Fuel.Consts)

accel_builder Nat.lt_succ_self in C (x)
accel_builder Nat.div_rec_fuel_lemma in C (x y fuel hy hle h)

end FExpr

namespace Fuel

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def ltCongr : Schema :=
  schema% (x : nat C.Nat) (fuel : nat C.Nat) ⊢ FExpr.Nat.le C (succ C.Nat x) fuel : prop

def ltSuccSelfType : Schema :=
  schema% (x : nat C.Nat) ⊢
    FExpr.Nat.lt_succ_self C x : FExpr.Nat.le C (succ C.Nat x) (succ C.Nat x)

def fuelLemmaType : Schema :=
  schema% (y : nat C.Nat) (hy : FExpr.Nat.le C (.natLit C.Nat 1) y) (fuel : nat C.Nat)
      (x : nat C.Nat) (h : FExpr.Nat.le C (succ C.Nat x) (succ C.Nat fuel))
      (hle : FExpr.Nat.le C y x) ⊢
    FExpr.Nat.div_rec_fuel_lemma C x y fuel hy hle h :
    FExpr.Nat.le C (succ C.Nat (op₂ C.«Nat.sub» x y)) fuel

structure Spec : Prop where
  ltCongr : (ltCongr C).Spec F
  ltSuccSelfType : (ltSuccSelfType C).Spec F
  fuelLemmaType : (fuelLemmaType C).Spec F

def check : EIO Failure (PLift (Spec F C)) := do
  let ⟨ltCongr⟩ ← (ltCongr C).check F hints
  let ⟨ltSuccSelfType⟩ ← (ltSuccSelfType C).check F hints
  let ⟨fuelLemmaType⟩ ← (fuelLemmaType C).check F hints
  pure ⟨⟨ltCongr, ltSuccSelfType, fuelLemmaType⟩⟩

section

variable (R : Rec)

def onTrue (x y : FExpr) : FExpr :=
  .lam (FExpr.Nat.le C (.natLit C.Nat 1) y)
    (R.go y (.bvar 0) (succ C.Nat x) x (FExpr.Nat.lt_succ_self C x))

def onFalse (x y : FExpr) : FExpr :=
  .lam (FExpr.Not C (FExpr.Nat.le C (.natLit C.Nat 1) y)) (R.base x)

def stepTrue (y hy fuel x h : FExpr) : FExpr :=
  .lam (FExpr.Nat.le C y x)
    (R.step (R.go y hy fuel (op₂ C.«Nat.sub» x y)
      (FExpr.Nat.div_rec_fuel_lemma C x y fuel hy (.bvar 0) h)))

def stepFalse (y x : FExpr) : FExpr :=
  .lam (FExpr.Not C (FExpr.Nat.le C y x)) (R.base x)

def unfold : Schema :=
  schema% (x : nat C.Nat) (y : nat C.Nat) ⊢
    R.entry x y ≡
      FExpr.dite C (nat C.Nat) (FExpr.Nat.le C (.natLit C.Nat 1) y)
        (FExpr.Nat.decLe C (.natLit C.Nat 1) y) (onTrue C R x y) (onFalse C R x y) :
    nat C.Nat

def onTrueType : Schema :=
  schema% (x : nat C.Nat) (y : nat C.Nat) ⊢
    onTrue C R x y : FExpr.Nat.le C (.natLit C.Nat 1) y ⟶ nat C.Nat

def onFalseType : Schema :=
  schema% (x : nat C.Nat) (y : nat C.Nat) ⊢
    onFalse C R x y : FExpr.Not C (FExpr.Nat.le C (.natLit C.Nat 1) y) ⟶ nat C.Nat

def onTrueBeta : Schema :=
  schema% (x : nat C.Nat) (y : nat C.Nat) (p : FExpr.Nat.le C (.natLit C.Nat 1) y) ⊢
    .app (onTrue C R x y) p ≡ R.go y p (succ C.Nat x) x (FExpr.Nat.lt_succ_self C x) :
    nat C.Nat

def onFalseBeta : Schema :=
  schema% (x : nat C.Nat) (y : nat C.Nat)
      (p : FExpr.Not C (FExpr.Nat.le C (.natLit C.Nat 1) y)) ⊢
    .app (onFalse C R x y) p ≡ R.base x : nat C.Nat

def step : Schema :=
  schema% (y : nat C.Nat) (hy : FExpr.Nat.le C (.natLit C.Nat 1) y) (fuel : nat C.Nat)
      (x : nat C.Nat) (h : FExpr.Nat.le C (succ C.Nat x) (succ C.Nat fuel)) ⊢
    R.go y hy (succ C.Nat fuel) x h ≡
      FExpr.dite C (nat C.Nat) (FExpr.Nat.le C y x) (FExpr.Nat.decLe C y x)
        (stepTrue C R y hy fuel x h) (stepFalse C R y x) :
    nat C.Nat

def stepTrueType : Schema :=
  schema% (y : nat C.Nat) (hy : FExpr.Nat.le C (.natLit C.Nat 1) y) (fuel : nat C.Nat)
      (x : nat C.Nat) (h : FExpr.Nat.le C (succ C.Nat x) (succ C.Nat fuel)) ⊢
    stepTrue C R y hy fuel x h : FExpr.Nat.le C y x ⟶ nat C.Nat

def stepFalseType : Schema :=
  schema% (y : nat C.Nat) (x : nat C.Nat) ⊢
    stepFalse C R y x : FExpr.Not C (FExpr.Nat.le C y x) ⟶ nat C.Nat

def stepTrueBeta : Schema :=
  schema% (y : nat C.Nat) (hy : FExpr.Nat.le C (.natLit C.Nat 1) y) (fuel : nat C.Nat)
      (x : nat C.Nat) (h : FExpr.Nat.le C (succ C.Nat x) (succ C.Nat fuel))
      (p : FExpr.Nat.le C y x) ⊢
    .app (stepTrue C R y hy fuel x h) p ≡
      R.step (R.go y hy fuel (op₂ C.«Nat.sub» x y)
        (FExpr.Nat.div_rec_fuel_lemma C x y fuel hy p h)) :
    nat C.Nat

def stepFalseBeta : Schema :=
  schema% (y : nat C.Nat) (x : nat C.Nat) (p : FExpr.Not C (FExpr.Nat.le C y x)) ⊢
    .app (stepFalse C R y x) p ≡ R.base x : nat C.Nat

def goCongr : Schema :=
  schema% (y : nat C.Nat) (hy : FExpr.Nat.le C (.natLit C.Nat 1) y) (fuel : nat C.Nat)
      (x : nat C.Nat) (h : FExpr.Nat.le C (succ C.Nat x) fuel) ⊢
    R.go y hy fuel x h : nat C.Nat

def stepCongr : Schema :=
  schema% (r : nat C.Nat) ⊢ R.step r : nat C.Nat

structure RecSpec : Prop where
  unfold : (unfold C R).Spec F
  onTrueType : (onTrueType C R).Spec F
  onFalseType : (onFalseType C R).Spec F
  onTrueBeta : (onTrueBeta C R).Spec F
  onFalseBeta : (onFalseBeta C R).Spec F
  step : (step C R).Spec F
  stepTrueType : (stepTrueType C R).Spec F
  stepFalseType : (stepFalseType C R).Spec F
  stepTrueBeta : (stepTrueBeta C R).Spec F
  stepFalseBeta : (stepFalseBeta C R).Spec F
  goCongr : (goCongr C R).Spec F
  stepCongr : (stepCongr C R).Spec F

def checkRec : EIO Failure (PLift (RecSpec F C R)) := do
  let ⟨unfold⟩ ← (unfold C R).check F hints
  let ⟨onTrueType⟩ ← (onTrueType C R).check F hints
  let ⟨onFalseType⟩ ← (onFalseType C R).check F hints
  let ⟨onTrueBeta⟩ ← (onTrueBeta C R).check F hints
  let ⟨onFalseBeta⟩ ← (onFalseBeta C R).check F hints
  let ⟨step⟩ ← (step C R).check F hints
  let ⟨stepTrueType⟩ ← (stepTrueType C R).check F hints
  let ⟨stepFalseType⟩ ← (stepFalseType C R).check F hints
  let ⟨stepTrueBeta⟩ ← (stepTrueBeta C R).check F hints
  let ⟨stepFalseBeta⟩ ← (stepFalseBeta C R).check F hints
  let ⟨goCongr⟩ ← (goCongr C R).check F hints
  let ⟨stepCongr⟩ ← (stepCongr C R).check F hints
  pure ⟨⟨unfold, onTrueType, onFalseType, onTrueBeta, onFalseBeta, step, stepTrueType,
    stepFalseType, stepTrueBeta, stepFalseBeta, goCongr, stepCongr⟩⟩

structure Rec.Computes (f : Nat → Nat → Nat) : Prop where
  step : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
    FEnv.Denotes F E →
    NatSpec F C.Nat →
    ∀ a b, 0 < b → b ≤ a →
    FEq E (R.step (.natLit C.Nat (f (a - b) b))) (.natLit C.Nat (f a b)) (nat C.Nat)
  base : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
    FEnv.Denotes F E →
    NatSpec F C.Nat →
    ∀ a b, b = 0 ∨ a < b →
    FEq E (R.base (.natLit C.Nat a)) (.natLit C.Nat (f a b)) (nat C.Nat)

structure Eval (f : Nat → Nat → Nat) : Prop where
  natSpec : NatSpec F C.Nat
  eq : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
    FEnv.Denotes F E →
    EnvWF E →
    ∀ a b, FEq E (R.entry (.natLit C.Nat a) (.natLit C.Nat b)) (.natLit C.Nat (f a b)) (nat C.Nat)

end

section

variable {F C} {R : Rec} (hd : Decide.DecLe F C) (hf : Spec F C) (h : RecSpec F C R)
  {ζ : Sigs} {E : Env ζ} (hF : FEnv.Denotes F E) (hE : EnvWF E) (hn : NatSpec F C.Nat)
  (hsub : NatOpSpec F C.Nat C.«Nat.sub» Nat.sub) {f : Nat → Nat → Nat} (hc : R.Computes F C f)

include hd hf h hF hE hn hsub hc in
theorem RecSpec.goEval {b : Nat} (hb : 0 < b) {hy : FExpr}
    (hhy : FEq E hy hy (FExpr.Nat.le C (.natLit C.Nat 1) (.natLit C.Nat b))) {k a : Nat} (ha : a < k)
    {hfuel : FExpr}
    (hh : FEq E hfuel hfuel (FExpr.Nat.le C (succ C.Nat (.natLit C.Nat a)) (.natLit C.Nat k))) :
    FEq E (R.go (.natLit C.Nat b) hy (.natLit C.Nat k) (.natLit C.Nat a) hfuel) (.natLit C.Nat (f a b))
      (nat C.Nat) := by
  induction k generalizing a hfuel with
  | zero => omega
  | succ k ih =>
    have hb' := FEq.natLit hF hn b
    have ha' := FEq.natLit hF hn a
    have hk := FEq.natLit hF hn k
    have hk₁ := (FEq.succLit hF hn k).symm
    schema_have hlt := hf.ltCongr Fuel.ltCongr #[.natLit C.Nat a, .natLit C.Nat (k + 1)]
      #[.natLit C.Nat a, succ C.Nat (.natLit C.Nat k)] using ha', hk₁
    have hh' := hh.conv hlt
    schema_have c₀ := h.goCongr Fuel.goCongr
      #[.natLit C.Nat b, hy, .natLit C.Nat (k + 1), .natLit C.Nat a, hfuel]
      #[.natLit C.Nat b, hy, succ C.Nat (.natLit C.Nat k), .natLit C.Nat a, hfuel] using hb', hhy, hk₁, ha', hh
    schema_have c₁ := h.step Fuel.step #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel]
      #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel] using hb', hhy, hk, ha', hh'
      unfolding stepTrue, stepFalse, R.instFVars_step, R.instFVars_base
    schema_have ht := h.stepTrueType Fuel.stepTrueType
      #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel]
      #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel] using hb', hhy, hk, ha', hh'
      unfolding stepTrue, R.instFVars_step
    schema_have he := h.stepFalseType Fuel.stepFalseType #[.natLit C.Nat b, .natLit C.Nat a]
      #[.natLit C.Nat b, .natLit C.Nat a] using hb', ha' unfolding stepFalse, R.instFVars_base
    have ⟨p, hp, c₂⟩ := hd b a hF hE ht he
    by_cases hba : b ≤ a
    · simp only [hba, decide_true, Bool.cond_true] at hp c₂
      schema_have c₃ := h.stepTrueBeta Fuel.stepTrueBeta
        #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel, p]
        #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel, p]
        using hb', hhy, hk, ha', hh', hp unfolding stepTrue, R.instFVars_step
      schema_have hp' := hf.fuelLemmaType Fuel.fuelLemmaType
        #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel, p]
        #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat a, hfuel, p]
        using hb', hhy, hk, ha', hh', hp
      have hs := FEq.natOp hF hE hn hsub a b
      schema_have hlt₂ := hf.ltCongr Fuel.ltCongr
        #[op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b), .natLit C.Nat k] #[.natLit C.Nat (a - b), .natLit C.Nat k]
        using hs, hk
      have c₄ : ∀ q,
          FEq E q q
            (FExpr.Nat.le C (succ C.Nat (op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b))) (.natLit C.Nat k)) →
          FEq E
            (R.step (R.go (.natLit C.Nat b) hy (.natLit C.Nat k) (op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b)) q))
            (.natLit C.Nat (f a b)) (nat C.Nat) := by
        intro q hq
        schema_have c₅ := h.goCongr Fuel.goCongr
          #[.natLit C.Nat b, hy, .natLit C.Nat k, op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b), q]
          #[.natLit C.Nat b, hy, .natLit C.Nat k, .natLit C.Nat (a - b), q] using hb', hhy, hk, hs, hq
        schema_have c₆ := h.stepCongr Fuel.stepCongr
          #[R.go (.natLit C.Nat b) hy (.natLit C.Nat k) (op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b)) q]
          #[.natLit C.Nat (f (a - b) b)] using c₅.trans (ih (by omega) (hq.conv hlt₂))
          unfolding R.instFVars_step
        exact c₆.trans (hc.step hF hn a b hb hba)
      exact c₀.trans (c₁.trans (c₂.trans (c₃.trans (c₄ _ hp'))))
    · simp only [hba, decide_false, Bool.cond_false] at hp c₂
      schema_have c₃ := h.stepFalseBeta Fuel.stepFalseBeta #[.natLit C.Nat b, .natLit C.Nat a, p]
        #[.natLit C.Nat b, .natLit C.Nat a, p] using hb', ha', hp unfolding stepFalse, R.instFVars_base
      exact c₀.trans (c₁.trans (c₂.trans (c₃.trans
        (hc.base hF hn a b (.inr (Nat.lt_of_not_le hba))))))

include hd hf h hF hE hn hsub hc in
theorem RecSpec.eval (a b : Nat) :
    FEq E (R.entry (.natLit C.Nat a) (.natLit C.Nat b)) (.natLit C.Nat (f a b)) (nat C.Nat) := by
  have ha' := FEq.natLit hF hn a
  have hb' := FEq.natLit hF hn b
  schema_have c₁ := h.unfold Fuel.unfold #[.natLit C.Nat a, .natLit C.Nat b] #[.natLit C.Nat a, .natLit C.Nat b]
    using ha', hb' unfolding onTrue, onFalse, R.instFVars_entry, R.instFVars_base
  schema_have ht := h.onTrueType Fuel.onTrueType #[.natLit C.Nat a, .natLit C.Nat b] #[.natLit C.Nat a, .natLit C.Nat b]
    using ha', hb' unfolding onTrue
  schema_have he := h.onFalseType Fuel.onFalseType #[.natLit C.Nat a, .natLit C.Nat b] #[.natLit C.Nat a, .natLit C.Nat b]
    using ha', hb' unfolding onFalse, R.instFVars_base
  have ⟨p, hp, c₂⟩ := hd 1 b hF hE ht he
  by_cases hb : 1 ≤ b
  · simp only [hb, decide_true, Bool.cond_true] at hp c₂
    schema_have c₃ := h.onTrueBeta Fuel.onTrueBeta #[.natLit C.Nat a, .natLit C.Nat b, p]
      #[.natLit C.Nat a, .natLit C.Nat b, p] using ha', hb', hp unfolding onTrue
    have ha₁ := FEq.succLit hF hn a
    schema_have hlt := hf.ltSuccSelfType Fuel.ltSuccSelfType #[.natLit C.Nat a] #[.natLit C.Nat a] using ha'
    schema_have hlt₂ := hf.ltCongr Fuel.ltCongr #[.natLit C.Nat a, succ C.Nat (.natLit C.Nat a)]
      #[.natLit C.Nat a, .natLit C.Nat (a + 1)] using ha', ha₁
    schema_have c₄ := h.goCongr Fuel.goCongr
      #[.natLit C.Nat b, p, succ C.Nat (.natLit C.Nat a), .natLit C.Nat a, FExpr.Nat.lt_succ_self C (.natLit C.Nat a)]
      #[.natLit C.Nat b, p, .natLit C.Nat (a + 1), .natLit C.Nat a, FExpr.Nat.lt_succ_self C (.natLit C.Nat a)]
      using hb', hp, ha₁, ha', hlt
    have c₅ := h.goEval hd hf hF hE hn hsub hc hb hp (Nat.lt_succ_self a) (hlt.conv hlt₂)
    exact c₁.trans (c₂.trans (c₃.trans (c₄.trans c₅)))
  · simp only [hb, decide_false, Bool.cond_false] at hp c₂
    schema_have c₃ := h.onFalseBeta Fuel.onFalseBeta #[.natLit C.Nat a, .natLit C.Nat b, p]
      #[.natLit C.Nat a, .natLit C.Nat b, p] using ha', hb', hp unfolding onFalse, R.instFVars_base
    exact c₁.trans (c₂.trans (c₃.trans (hc.base hF hn a b (.inl (by omega)))))

end

def verify (hd : Decide.DecLe F C) (R : Rec) (sub : NatOp F Nat.sub)
    {f : Nat → Nat → Nat} (hc : R.Computes F C f) :
    EIO Failure (PLift (Eval F C R f)) := do
  let ⟨hn⟩ ← natAt F C.Nat
  let ⟨hsub⟩ ← sub.at F C.Nat
  if hs : sub.pos = C.«Nat.sub» then
    let ⟨hf⟩ ← check F C hints
    let ⟨h⟩ ← checkRec F C hints R
    pure ⟨⟨hn, fun _ _ hF hE => h.eval hd hf hF hE hn (hs ▸ hsub) hc⟩⟩
  else throw .internal

end Fuel

end Metalean.Checker.Fast

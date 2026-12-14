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

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def ltCongr := accel_rule% C (fun x fuel : Nat => x < fuel)

def ltSuccSelfType := accel_rule% C (fun x => Nat.lt_succ_self x)

def fuelLemmaType := accel_rule% C
  (fun (y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel.succ) (hle : y ≤ x) =>
    Nat.div_rec_fuel_lemma hy hle h)

schema_bundle Spec check [C] [ltCongr C, ltSuccSelfType C, fuelLemmaType C]

section

variable (R : Rec)

fuel_rules C R Nat.modCore unfold onTrue onFalse
fuel_rules C R Nat.modCore.go step stepTrue stepFalse

def goCongr : Schema :=
  schema% (y : nat C.Nat) (hy : FExpr.Nat.le C (.natLit C.Nat 1) y) (fuel : nat C.Nat)
      (x : nat C.Nat) (h : FExpr.Nat.le C (succ C.Nat x) fuel) ⊢
    R.go y hy fuel x h : nat C.Nat

def stepCongr : Schema :=
  schema% (r : nat C.Nat) ⊢ R.step r : nat C.Nat

schema_bundle RecSpec checkRec [C, R]
  [unfold C R, onTrueType C R, onFalseType C R, onTrueBeta C R, onFalseBeta C R,
   step C R, stepTrueType C R, stepFalseType C R, stepTrueBeta C R, stepFalseBeta C R,
   goCongr C R, stepCongr C R]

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
  (hsub : OpSpec F Nat.sub (C.Nat, C.Nat, C.Nat) C.«Nat.sub») {f : Nat → Nat → Nat} (hc : R.Computes F C f)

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
    apply_schema hlt := hf.ltCongr using ha', hk₁
    have hh' := hh.conv hlt
    apply_schema c₀ := h.goCongr using hb', hhy, hk₁, ha', hh
    apply_schema c₁ := h.step using hb', hhy, hk, ha', hh'
      unfolding R.instFVars_step, R.instFVars_base
    apply_schema ht := h.stepTrueType using hb', hhy, hk, ha', hh'
      unfolding R.instFVars_step
    apply_schema he := h.stepFalseType using hb', ha' unfolding R.instFVars_base
    have ⟨p, hp, c₂⟩ := hd b a hF hE ht he
    by_cases hba : b ≤ a
    · simp only [hba, decide_true, Bool.cond_true] at hp c₂
      apply_schema c₃ := h.stepTrueBeta using hb', hhy, hk, ha', hh', hp unfolding R.instFVars_step
      apply_schema hp' := hf.fuelLemmaType using hb', hhy, hk, ha', hh', hp
      have hs := hsub.eq hF hE a b
      apply_schema hlt₂ := hf.ltCongr using hs, hk
      have c₄ : ∀ q,
          FEq E q q
            (FExpr.Nat.le C (succ C.Nat (op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b))) (.natLit C.Nat k)) →
          FEq E
            (R.step (R.go (.natLit C.Nat b) hy (.natLit C.Nat k)
              (op₂ C.«Nat.sub» (.natLit C.Nat a) (.natLit C.Nat b)) q))
            (.natLit C.Nat (f a b)) (nat C.Nat) := by
        intro q hq
        apply_schema c₅ := h.goCongr using hb', hhy, hk, hs, hq
        apply_schema c₆ := h.stepCongr using c₅.trans (ih (by omega) (hq.conv hlt₂))
          unfolding R.instFVars_step
        exact c₆.trans (hc.step hF hn a b hb hba)
      exact c₀.trans (c₁.trans (c₂.trans (c₃.trans (c₄ _ hp'))))
    · simp only [hba, decide_false, Bool.cond_false] at hp c₂
      apply_schema c₃ := h.stepFalseBeta using hb', ha', hp unfolding R.instFVars_base
      exact c₀.trans (c₁.trans (c₂.trans (c₃.trans
        (hc.base hF hn a b (.inr (Nat.lt_of_not_le hba))))))

include hd hf h hF hE hn hsub hc in
theorem RecSpec.eval (a b : Nat) :
    FEq E (R.entry (.natLit C.Nat a) (.natLit C.Nat b)) (.natLit C.Nat (f a b)) (nat C.Nat) := by
  have ha' := FEq.natLit hF hn a
  have hb' := FEq.natLit hF hn b
  apply_schema c₁ := h.unfold using ha', hb' unfolding R.instFVars_entry, R.instFVars_base
  apply_schema ht := h.onTrueType using ha', hb'
  apply_schema he := h.onFalseType using ha', hb' unfolding R.instFVars_base
  have ⟨p, hp, c₂⟩ := hd 1 b hF hE ht he
  by_cases hb : 1 ≤ b
  · simp only [hb, decide_true, Bool.cond_true] at hp c₂
    apply_schema c₃ := h.onTrueBeta using ha', hb', hp
    have ha₁ := FEq.succLit hF hn a
    apply_schema hlt := hf.ltSuccSelfType using ha'
    apply_schema hlt₂ := hf.ltCongr using ha', ha₁
    apply_schema c₄ := h.goCongr using hb', hp, ha₁, ha', hlt
    have c₅ := h.goEval hd hf hF hE hn hsub hc hb hp (Nat.lt_succ_self a) (hlt.conv hlt₂)
    exact c₁.trans (c₂.trans (c₃.trans (c₄.trans c₅)))
  · simp only [hb, decide_false, Bool.cond_false] at hp c₂
    apply_schema c₃ := h.onFalseBeta using ha', hb', hp unfolding R.instFVars_base
    exact c₁.trans (c₂.trans (c₃.trans (hc.base hF hn a b (.inl (by omega)))))

end

def verify (hd : Decide.DecLe F C) (R : Rec) (sub : Op F Nat.sub)
    {f : Nat → Nat → Nat} (hc : R.Computes F C f) :
    EIO Failure (PLift (Eval F C R f)) := do
  let ⟨hn⟩ ← natAt F C.Nat
  let ⟨hsub⟩ ← sub.at F (C.Nat, C.Nat, C.Nat)
  if hs : sub.pos = C.«Nat.sub» then
    let ⟨hf⟩ ← check F C hints
    let ⟨h⟩ ← checkRec F C hints R
    pure ⟨⟨hn, fun _ _ hF hE => h.eval hd hf hF hE hn (hs ▸ hsub) hc⟩⟩
  else throw .internal

end Fuel

end Metalean.Checker.Fast

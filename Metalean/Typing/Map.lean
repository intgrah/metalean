/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Syntax.Weakening
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n : Nat} {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n}

theorem Defeq.map (pre : Env.Prefix E₁ E₂) :
    E₁[Γ] ⊢ e₁ ≡ e₂ : t →
    E₂[Γ.map pre.sigs] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs : t.map pre.sigs := by
  intro h
  have level {ι} (η : Head ζ₁ (.inductive ι)) :
      (E₁.get η).block.level = (E₂.get (η.map pre.sigs)).block.level := by
    simp [Env.get_map, Inductive.map]
  have ctor {ι} (η : Head ζ₁ (.inductive ι)) (s k) :
      ((E₁.get η).block.ctors s k).map pre.sigs =
        (E₂.get (η.map pre.sigs)).block.ctors s k := by
    simp [Env.get_map, Inductive.map]
  have allowed {ι} {η : Head ζ₁ (.inductive ι)} {l : Level ℓ} :
      (E₁.get η).block.RecAllowed l →
      (E₂.get (η.map pre.sigs)).block.RecAllowed l := by
    simp [Env.get_map]
  have large {ι} {η : Head ζ₁ (.inductive ι)} :
      (E₁.get η).block.LargeElim →
      (E₂.get (η.map pre.sigs)).block.LargeElim := by
    simp [Env.get_map]
  induction h with
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map,
      ← Entry.constType_map,
      ← Entry.defValue_map,
      ← Entry.eqHead_map, ← Entry.block_map, ← Env.get_map pre,
      level, ctor] at *
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF ih
  | indDF _ _ ihp ihi => exact .indDF ihp ihi
  | ctorDF _ _ _ _ _ _ ihp ihf ihr iht ihtr ihres =>
    exact .ctorDF ihp ihf ihr iht ihtr ihres
  | recrDF ha _ _ _ _ _ _ ihp ihm ihc ihi ihmaj ihres =>
    exact .recrDF (allowed ha) ihp ihm ihc ihi ihmaj ihres
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht₁' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht iht₁' iht₂' => exact .forallEDF iht iht₁' iht₂'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    exact .beta iht iht' ihe' ihe ihres ihinst
  | zeta _ _ _ _ iht ihv ihr ihinst => exact .zeta iht ihv ihr ihinst
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    exact .eta iht iht' ihtwk ihewk ihe
  | etaStruct hs _ _ _ ihp ihmaj ihr =>
    exact .etaStruct (Env.IsStructure.map pre hs) ihp ihmaj ihr
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hl _ _ _ _ _ _ _ _ ihp ihm ihc ihf ihr iht ih₁ ih₂ =>
    exact .iota (large hl) ihp ihm ihc ihf ihr iht ih₁ ih₂
  | quotDF _ _ ihα ihr => exact .quotDF ihα ihr
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF ihα ihr iha
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF ihα ihr ihβ ihf ihh iha
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres =>
    exact .quotIndDF ihα ihr ihβ ihf iha ihres
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
    exact .quotIota ihα ihr ihβ ihf ihh iha ih₁ ih₂
  | delta _ _ iht ihv => exact .delta iht ihv

theorem CtxWF.map (pre : Env.Prefix E₁ E₂) :
    E₁[Γ] ⊢ ok →
    E₂[Γ.map pre.sigs] ⊢ ok := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, ht.map pre⟩

end Metalean

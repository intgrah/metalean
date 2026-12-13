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
import Metalean.Meta.InductionCases

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n : Nat} {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n}

theorem Defeq.map (pre : E₁.as ⟶ E₂.as) :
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
  have ordinary {ι} (η : Head ζ₁ (.inductive ι)) (s k f) :
      (((E₁.get η).block.ctors s k).ordinary f).type.map pre.sigs =
        (((E₂.get (η.map pre.sigs)).block.ctors s k).ordinary f).type := by
    simp [Env.get_map, Inductive.map, Ctor.map, Field.map]
  have recursive {ι} (η : Head ζ₁ (.inductive ι)) (s k f) :
      (((E₁.get η).block.ctors s k).recursive f).map pre.sigs =
        ((E₂.get (η.map pre.sigs)).block.ctors s k).recursive f := by
    simp [Env.get_map, Inductive.map, Ctor.map]
  have allowed {ι} {η : Head ζ₁ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ} {l} :
      (E₁.get η).block.RecAllowed ls l →
      (E₂.get (η.map pre.sigs)).block.RecAllowed ls l := by
    simp [Env.get_map]
  induction_cases h with c =>
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map,
      ← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Entry.defValueNatTrans _).naturality_apply,
      ← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Entry.block_map, ← Env.get_map pre,
      level, ctor, ordinary, recursive] at *
    apply c <;> solve_by_elim [Env.IsStructure.map pre, allowed]

theorem CtxWF.map (pre : E₁.as ⟶ E₂.as) :
    E₁[Γ] ⊢ ok →
    E₂[Γ.map pre.sigs] ⊢ ok := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, ht.map pre⟩

end Metalean

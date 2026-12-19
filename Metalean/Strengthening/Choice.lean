/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Strengthening.Basic

import Metalean.Syntax.Substitution
import Metalean.Typing.Env
import Metalean.Typing.InstLevel

public section

namespace Metalean

open Normalisation Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {w : Embedding E Γ Δ σ}

theorem StrengthensChoice.nested {α κ : IndArity}
    {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nrecFields → FieldSig κ}
    {t : Fin κ.nsorts}
    {args : Fin κ.nnestables → FieldSig α} {b : BlockElim ζ ℓ n ⟨κ, fields⟩}
    {es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (args i)}
    (hE : EnvWF E) (ib : StrengthensBlock w b)
    (ie : ∀ i {Θ : Ctx ζ ℓ n (n + κ.arity i)} (h : E[Γ ++ Θ] ⊢ ok),
      StrengthensChoice (w.liftN h) (es i)) :
    StrengthensChoice w (.nested (t := t) b es) := by
  constructor
  intro fs F r Ξ ps fd ρ hd hΞ hΓ hps hP hm hρ
  dsimp only
  intro hq
  have ⟨u, ms, mins, qs⟩ := b
  have @RecFieldWF.nested _ _ _ _ _ _ _ _ _ _ η _ ds us ps' is hp' hargs hlevels hi := hd
  have .nested he hr hm' hc' hq' := hq
  let ls := F.args.levels
  let ls' := us{ls}
  let ps₁ := Subst.comp ps'{ls} ρ
  let B := (E.get η).block
  let Θ (i : Fin κ.nnestables) := B.inputTele ls' ps₁ i
  let a (i : Fin κ.nnestables) := (ds i){ls}.subst (ρ.liftN (κ.arity i))
  let G := Eliminator.ofLiftings η ls' ps₁
    (fun i => (a i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, mins, qs⟩
  have hB := (hE.entryWF η).block
  have hp₁ (p : Fin κ.nparams) : E[Γ] ⊢ ps₁ p : B.paramType ls' ps₁ p := by
    simpa [ps₁, ls', B] using! ((hp' p).instLevel ls).substitution hρ
  have hΓ' i := (hB.inputTele i hp₁).appendCtxWF hΓ
  have hΞ' i := (hB.inputTele i hp').appendCtxWF hΞ
  have hρ' i := hB.liftInput i hp' hρ
  have he₁ (i : Fin κ.nnestables) :
      ChoiceEq E (Γ ++ Θ i) (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _)) (a i) (a i) (es i) (es i) := by
    apply (ie i (hΓ' i)).check (hargs i) (hΞ' i)
      (hΓ' i) (params_lift hps) hP.wkN (Defeq.motives_wkN hm) (hρ' i)
    rw [Eliminator.wkN_subst]
    change ChoiceEq E (Δ ++ Ctx.substN σ (κ.arity i) (B.inputTele ls' ps₁ i)) _ _ _ _ _ _
    rw [B.inputTele_subst ls' ps₁ i σ]
    simpa [B, ls, ls', ps₁, Subst.comp_assoc] using! he i
  have hP₁ (i : Fin κ.nnestables) := by
    have ⟨h, _⟩ := (hargs i).interpret (he₁ i) hE rfl (hΞ' i) (hΓ' i)
      (params_lift hps) (params_lift hps) rfl rfl hP.wkN.params hP.wkN.inputs
      rfl (Defeq.motives_wkN hm) (hρ' i)
    rw [hlevels i, Level.inst_inst] at h
    exact h
  have ⟨hmot, hmin, hchoices⟩ := ib.check (F := G) hE hΓ ⟨hp₁, hP₁⟩
    (fun s => by simpa [G, a, ps₁, Subst.comp_assoc] using! hm' s)
    (fun s c => by simpa [G, a, ps₁, Subst.comp_assoc] using! hc' s c)
    (fun s c j => by simpa [G, a, ps₁, Subst.comp_assoc] using! hq' s c j)
  exact .nested he₁ hr hmot hmin hchoices

end Metalean

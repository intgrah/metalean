/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Model.AccessibleRecord
public import Metalean.Normalisation.Inductive.Model.AccessibleRecursor
import Metalean.Normalisation.Inductive.ProofStructure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {s : Fin ι.nsorts} {u : Level ℓ}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ms : Fin ι.nsorts → Expr ζ ℓ n} {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {a : Expr ζ ℓ n}

theorem Valid.recr (hE : EnvWF E) (h₀ : EnvWF E₀) (he : Earlier ℓ pre)
    (η : Head ζ₀ (.inductive ι)) (hd : IndFormation E ℓ (η.map pre.sigs))
    (hl : (E.get (η.map pre.sigs)).block.RecAllowed u)
    (hw : ValidSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a)) :
    E[Γ] ⊨ .recr (η.map pre.sigs) s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  constructor
  intro m Δ σ w
  have wr := hw.comp w
  rw [Inductive.recrSubst_comp] at wr
  rw [Expr.subst, Inductive.motiveResult_subst]
  by_cases hu : u = .zero
  · subst u
    exact .of_proof hE w.target (wr.recrResult hE) (wr.recrTyped hE hl)
  have hl := hl.resolve_right hu
  by_cases hz : (E.get (η.map pre.sigs)).block.level{ls} = .zero
  · exact .recrProof hE h₀ he η hd hl hu wr hz
  exact he.recrTree hE h₀ η hd hl hu hz wr

end Metalean.Normalisation

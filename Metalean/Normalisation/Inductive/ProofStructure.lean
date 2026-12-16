/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.RecordRecursor
public import Metalean.Normalisation.Inductive.Singleton
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {a : Expr ζ ℓ n}

theorem Computable.recrProof (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hc : IndFormation E ℓ (η.map pre.sigs))
    (hl : (E.get (η.map pre.sigs)).block.LargeElim) (hu : u ≠ .zero)
    (w : ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a))
    (hz : (E.get (η.map pre.sigs)).block.level{ls} = .zero) :
    E[Γ] ⊩ .recr (η.map pre.sigs) s ls u ps ms cs is a :
      Inductive.motiveResult (ms s) is a := by
  rcases proofCases hl hz s with h | ⟨c, h⟩ | ⟨_, c, h⟩
  · exact .recrEmpty w hE hu hl hz h
  · obtain rfl := h.indices_eq is
    have ⟨hp, _, _, _, ha⟩ := w.recrArgs
    refine .recrRecordProjections hE h₀ he η hc hu h w (fun hn => (hn hz).elim) ?_
    refine he.projections h₀ η h w.target hp ?_
    intro f t ht
    have hs := h.largeElim.subsingleton (ls := ls) (ν := fun _ => 0) (by simp [hz])
    simp only [hs.field_zero hz] at ht
    exact .of_proof hE w.target ht (h.projTerm_hasType (hE.entryWF _).block f w.target
      (fun p => (hp p).typed) ha.typed)
  · exact .recrSingleton hE h₀ he η hc hl hu w hz h

end Metalean.Normalisation

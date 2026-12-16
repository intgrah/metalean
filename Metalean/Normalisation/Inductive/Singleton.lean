/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.NeutralRecursor
public import Metalean.Normalisation.Inductive.Case
import Metalean.Normalisation.Inductive.CaseApplication
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {a : Expr ζ ℓ n}

theorem Computable.recrSingleton {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
    (hE : EnvWF E) (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hd : IndFormation E ℓ (η.map pre.sigs))
    (hl : (E.get (η.map pre.sigs)).block.LargeElim) (hu : u ≠ .zero)
    (w : ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a))
    (hz : (E.get (η.map pre.sigs)).block.level{ls} = .zero)
    (h : SingletonCase (E := E) (η.map pre.sigs) (s := s) c) :
    E[Γ] ⊩ .recr (η.map pre.sigs) s ls u ps ms cs is a :
      Inductive.motiveResult (ms s) is a := by
  have hI := (hE.entryWF (η.map pre.sigs)).block
  have ⟨hp, hm, hc, hi, ha⟩ := w.recrArgs
  have hj := he.target h₀ η ls s c (fs := h.fields.elim) w.target hp h.fields.elim
  choose xs hi' using fun i => (hi i).reify hE w.target
  choose ys hj' using fun i => (hj i).reify hE w.target
  by_cases hs : xs = ys
  · subst ys
    have ht := he.caseFnAt hE h₀ η s c hd hu w
    have he := transport (s := s) (c := c) (rs := h.recursive.elim) w.target hI hl hz
      (fun p => (hp p).typed) (fun t => (hm t).typed) (fun t j => (hc t j).typed)
      (fun i => (hi' i).represents hE w.target)
      (fun i => (hj' i).represents hE w.target)
      ha.typed h.fields.elim h.recursive.elim
    have hb := Computable.iotaRhs (u := u) (cs := cs) (fs := h.fields.elim) (rs := h.recursive.elim)
      hE w.target ht (hc s c) h.fields.elim h.recursive.elim h.recursive.elim
    exact (hb.conv hE w.target (w.recrResult hE) he.right).expand (.transport hz h hi' hj' rfl) he
  refine .recrNeutral w hE hu hl ?_ (.mismatch hz h hi' hj' rfl hs)
  intro j
  rw [h.unique j]
  exact h.nonstruct

end Metalean.Normalisation

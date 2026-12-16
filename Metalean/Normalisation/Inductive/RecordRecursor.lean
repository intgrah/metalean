/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Record
public import Metalean.Normalisation.Inductive.Case
import Metalean.Normalisation.Inductive.CaseApplication
import Metalean.Normalisation.Inductive.NeutralRecursor
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n} {a : Expr ζ ℓ n}

theorem Computable.recrRecordProjections (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hc : IndFormation E ℓ (η.map pre.sigs)) (hu : u ≠ .zero)
    (h : (E.get (η.map pre.sigs)).block.IsStructure s c)
    (w : let ρ := Inductive.recrSubst ps ms cs h.indices a
      ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ ρ)
    (hw : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero → E[Γ] ⊢ a whne)
    (hg : ∀ f, E[Γ] ⊩ h.projTerm (η.map pre.sigs) ls ps f a :
      h.projType (η.map pre.sigs) ls ps f a) :
    let A := Inductive.motiveResult (ms s) h.indices a
    let b := Expr.recr (η.map pre.sigs) s ls u ps ms cs h.indices a
    E[Γ] ⊩ b : A := by
  let η' := η.map pre.sigs
  let fs := fun f => h.projTerm η' ls ps f a
  have hΓ := w.target
  have hI := (hE.entryWF η').block
  have ⟨hp, hm, hcs, _, ha⟩ := w.recrArgs
  have ep := fun p => (hp p).typed
  have hf := hg
  simp only [Inductive.IsStructure.projType_eq] at hf
  by_cases hpj : ∃ f, Expr.recr η' s ls u ps ms cs h.indices a = fs f
  · have ⟨f, hpj⟩ := hpj
    have hb : E[Γ] ⊩ fs f : _ := hg f
    rw [← hpj] at hb
    exact hb.conv hE hΓ (w.recrResult hE) (w.recrTyped hE (.inl h.largeElim))
  have hb := Computable.iotaRhs (u := u) (cs := cs)
    (rs := h.recursive) hE hΓ (he.caseFnAt hE h₀ η s c hc hu w) (hcs s c) hf
    h.no_recursive.elim h.no_recursive.elim
  have hη := Defeq.etaStruct h ep ha.typed (h.rebuildTerm_hasType hI h.indices hΓ ep ha.typed)
  have heq := iota hΓ hI h.largeElim ep (fun t => (hm t).typed)
    (fun t j => (hcs t j).typed) (fun f => (hf f).typed) h.no_recursive.elim h.no_indices.elim
    hη.symm
  refine (hb.conv hE hΓ (w.recrResult hE) heq.right).expand ?_ heq
  by_cases hz : (E.get η').block.level{ls} = .zero
  · exact .proofStruct h hz
  exact .eta h hz (hw hz) fun f e => hpj ⟨f, e⟩

end Metalean.Normalisation

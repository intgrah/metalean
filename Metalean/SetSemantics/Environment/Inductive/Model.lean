/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Recursion
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Syntax.Substitution

/-! # Semantic models for inductive blocks -/

@[expose] public section

universe u

namespace Metalean

open ZFSet

namespace StrongInductiveModel

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel.{u} E₁ I ls)
  {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : SemEnv.{u} ζ₂ 0}
  {η : Head ζ₂ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (pre : E₁.as ⟶ E₂.as) (hmap : SemEnv.Agrees pre.sigs model.interp ε₂)
  {n : Nat} {γ : Slots n}

section

variable {ps : Slots ι.nparams} {values : Slots (ι.ctors s c).nfields}
  {σ : Subst ζ₂ 0 (ι.nparams + (ι.ctors s c).nfields) n}
  (hδ : model.interp[![]] ⊨ Fin.append ps values :
    (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls}))
  (hσ : (ε₂[γ]⟦σ ·⟧) = Fin.append ps values)

include hmap hδ hσ in
theorem denote_foldRec (f : Fin (ι.ctors s c).nrecFields)
    (K : {n : Nat} → Expr ζ₂ 0 n → Expr ζ₂ 0 (n + 1) → Expr ζ₂ 0 n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε₂[γ]⟦K t e⟧ = F ε₂[γ]⟦t⟧ (fun x => ε₂[γ.snoc x]⟦e⟧))
    {e : Expr ζ₂ 0 (n + (ι.ctors s c).recursiveArity f)}
    {leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet}
    (he : ∀ xs, (∀ i,
        ε₂[Fin.append γ xs]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedIndices ls σ i⟧ =
        model.interp[Fin.append (Fin.append ps values) xs]⟦(((I.ctors s c).recursive f).indices i){ls}⟧) →
      ε₂[Fin.append γ xs]⟦e⟧ = leaf (model.index s c f (Fin.append ps values) xs) xs) :
    ε₂[γ]⟦Tele.foldr K e ((((I.ctors s c).recursive f).map pre.sigs).instantiatedTelescope ls σ)⟧ =
      model.foldRec s c f (Fin.append ps values) F leaf := by
  refine Ctx.denotes_fold_subst ((I.ctors s c).recursive f).tele ls hmap K F hK
    σ γ _ hδ hσ (e := e) fun xs => he xs fun i => ?_
  rw [RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ]
  simp only [RecField.map]
  rw [← Expr.map_instL]
  exact Expr.denote_map pre.sigs hmap _ _

include hmap hδ hσ in
theorem type_denotes (f : Fin (ι.ctors s c).nrecFields)
    (hdecl : ε₂.get η ls = model.meaning) :
    ε₂[γ]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedType η ls
      (fun p => σ (p.castAdd (ι.ctors s c).nfields)) σ⟧ =
    model.foldRec s c f (Fin.append ps values) Aczel.pi (fun key _ => model.block ps key) := by
  unfold RecField.instantiatedType Ctx.pi
  apply model.denote_foldRec pre hmap hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
  intro xs his
  have hp (p : Fin ι.nparams) : ε₂[γ]⟦σ (p.castAdd (ι.ctors s c).nfields)⟧ = ps p :=
    (congrFun hσ _).trans (Fin.append_left ps values p)
  simp [Expr.denote, hp, hdecl, meaning, his, index, -Expr.denote_instL]

end

variable {ps : Fin ι.nparams → Expr ζ₂ 0 n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
  (hdecl : ε₂.get η ls = model.meaning)
  (hparamReach : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
  (hfieldsReach : (model.ordinary s c (ε₂[γ]⟦ps ·⟧)).Fits (ε₂[γ]⟦fds ·⟧))

include hmap in
theorem paramsReachable {ps₂ : Fin ι.nparams → Expr ζ₂ 0 n}
    (hps : ∀ param, ε₂[γ] ⊨ ps param ≡ ps₂ param :
      (I.map pre.sigs).paramType ls ps param) :
    model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls} := by
  intro param
  rw [← Expr.denote_map pre.sigs hmap, ← Ctx.get_map, Ctx.map_instL,
    ← Expr.denote_subst, Ctx.get_subst _ _ param param.val param.isLt rfl]
  simpa [Inductive.paramType, Inductive.map] using (hps param).mem

include hmap hparamReach in
theorem fieldSlotsReachable
    {fds₁ : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
    (hfields : ∀ f, ε₂[γ] ⊨ fds f ≡ fds₁ f :
      ((((I.map pre.sigs).ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) :
    (model.ordinary s c (ε₂[γ]⟦ps ·⟧)).Fits (ε₂[γ]⟦fds ·⟧) := by
  intro f
  simp only [Ctx.domains, ite_eq_left hparamReach]
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries, ← Expr.denote_map pre.sigs hmap,
    Expr.map_instL]
  have hf := (hfields f).mem
  rw [Expr.denote_subst, Fin.append_comp] at hf
  exact hf

include hmap hdecl hparamReach hfieldsReach in
theorem ctorValid
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n}
    (hrecFields : ∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      (((I.map pre.sigs).ctors s c).recursive f).instantiatedType η
        ls ps (Fin.append ps fds)) :
    model.Valid (ε₂[γ]⟦ps ·⟧) s c
      ((ε₂[γ]⟦fds ·⟧), (ε₂[γ]⟦recFds₁ ·⟧)) := by
  refine ⟨hfieldsReach, fun f => ?_⟩
  have hdomain := model.type_denotes pre hmap (s := s) (c := c)
    (σ := Fin.append ps fds) (γ := γ)
    (hparamReach.append (Δ := (I.ctors s c).ordinaryTele{ls}) hfieldsReach)
    (Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧) f hdecl
  simp only [Fin.append_left] at hdomain
  have hmem := (hrecFields f).mem
  simp only [Inductive.map, Ctor.map] at hmem
  rw [hdomain] at hmem
  exact hmem

include hmap in
theorem targetIndexDenotes (index : Fin (ι.nindices s)) :
    ε₂[γ]⟦((I.map pre.sigs).ctors s c).targetIndex ls ps fds index⟧ =
      model.targetValues s c (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) index := by
  simp only [Inductive.map, Ctor.map, Ctor.targetIndex, Expr.denote_subst, Fin.append_comp,
    ← Expr.map_instL]
  exact Expr.denote_map pre.sigs hmap _ _

include hmap hdecl in
theorem denote_motiveType (l : Level 0)
    (hps : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls}) (s : Fin ι.nsorts) :
    ε₂[γ]⟦(I.map pre.sigs).motiveType η ls ps l s⟧ = model.motiveType (ε₂[γ]⟦ps ·⟧) l s := by
  refine (Ctx.denote_pi_subst (I.indices s) ls hmap ps γ _ hps rfl
    (.forallE (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
      fun i => .var (i.natAdd n)) (.sort l))).trans ?_
  simp [Expr.denote, hdecl, meaning, motiveType]

include hmap hdecl in
theorem denote_caseFnType (ms : Fin ι.nsorts → Expr ζ₂ 0 n)
    (hps : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ε₂[γ]⟦(I.map pre.sigs).caseFnType η ls ps ms s c⟧ =
      model.minorType (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦ms ·⟧) s c := by
  let sig := ι.ctors s c
  let C := I.ctors s c
  let vps := (ε₂[γ]⟦ps ·⟧)
  simp only [Inductive.caseFnType, Inductive.caseTele, Ctor.fieldTele,
    Ctx.pi, Tele.foldr_append, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Inductive.map, ← Ctor.ordinaryTeleAux_map]
  change ε₂[γ]⟦(Ctx.substN ps sig.nfields (C.ordinaryTele.map pre.sigs){ls}).pi
    ((Ctx.ofTypes _).pi ((Ctx.ofTypes _).pi _))⟧ = _
  rw [Ctx.denote_pi_subst C.ordinaryTele ls hmap ps γ vps hps rfl]
  apply Domains.fold_congr Aczel.pi (fun _ _ _ h => Aczel.pi_congr h)
  intro values hv
  let δ := Fin.append vps values
  let ξ := Fin.append γ values
  have hδ := hps.append (Δ := C.ordinaryTele{ls}) hv
  rw [Expr.denote_pi_ofTypes]
  congr 1
  · funext f _
    have h := model.type_denotes pre hmap (s := s) (c := c)
      (σ := Subst.liftN ps sig.nfields) (γ := ξ) hδ (by
        rw [Expr.denote_substLiftN]
        simp [ξ]) f hdecl
    simp only [Subst.liftN_eq_append, sig, Fin.append_left] at h
    exact h
  funext fields
  rw [Expr.denote_pi_ofTypes]
  congr 1
  · funext f _
    let σ := Fin.append (sig.fieldParams ps) (sig.fieldOrdinary (n := n))
    have hσ : (ε₂[Fin.append ξ fields]⟦σ ·⟧) = δ := by
      simp [σ, Fin.append_comp, δ, ξ, vps, sig, Expr.denote, CtorSig.fieldParams,
        CtorSig.fieldOrdinary]
    change ε₂[Fin.append ξ fields]⟦(C.map pre.sigs).ihType ls ps ms f⟧ = _
    unfold Ctor.ihType Ctor.ihTypeWith RecField.ihType Ctx.pi
    apply model.denote_foldRec pre hmap hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    intro xs his
    simp [Expr.denote, -Expr.denote_instL, IndSig.applyMotive, index, ξ, CtorSig.fieldRecursive]
    congr 2
    exact funext his
  funext ihs
  have ht := model.targetIndexDenotes pre hmap (s := s) (c := c)
    (γ := Fin.append (Fin.append ξ fields) ihs)
    (ps := sig.caseParams ps) (fds := sig.caseOrdinary)
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
  simp [CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, CtorSig.fieldParams,
    CtorSig.fieldOrdinary, CtorSig.fieldRecursive, ξ, sig, Expr.denote, hdecl, meaning,
    IndSig.applyMotive]
    at ht ⊢
  congr 2
  exact funext ht

end StrongInductiveModel

end Metalean

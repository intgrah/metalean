/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Args
public import Metalean.Normalisation.Inductive.Transfer

import Metalean.SubjectReduction

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
  {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {as' : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
  {a : Expr ζ ℓ n}

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get η).block)
  (hz : (E.get η).block.level{ls} ≠ .zero)
  (hp : ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p)
  (hn : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
  (hm : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls})
  (hr : ∀ {fs : Subst ζ ℓ (ι.ctors s c).nfields n},
    (∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f) →
    ∀ j,
    let C := (E.get η).block.ctors s c
    E[Γ] ⊩ C.recursiveFieldExpr ⟨η, ls, ps, as⟩ fs j :
      .sort ((C.recursive j).level E (E.get η).block Level.param){ls})

include hE hΓ hb hz hp hn hm hr

theorem Accessible.projections (h : (E.get η).block.Projection E s c)
    (ha : E[Γ] ⊢ a : .ind η s ls ps as h.indices) (hw : E[Γ] ⊢ a whnf)
    (hx : Accessible E (fun Γ => ComputableAt E Γ) Γ η s ls ps' as' a) :
    let b := IndArgs.mk η ls ps as
    (∀ f, E[Γ] ⊩ .proj f.val a : h.projType E b f a) ∧
    (∀ j, E[Γ] ⊩ .proj ((ι.ctors s c).nfields + j.val) a : h.projRecursiveType E b j a) := by
  let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
  have hproj :
      (∀ f, (∀ g < f, E[Γ] ⊩ .proj g.val a : h.projType E b g a) →
        (E[Γ] ⊩ h.projType E b f a : .sort (((E.get η).block.ctors s c).ordinary f).level{ls}) →
        E[Γ] ⊩ .proj f.val a : h.projType E b f a) ∧
      ((∀ f, E[Γ] ⊩ .proj f.val a : h.projType E b f a) →
        ∀ j, (E[Γ] ⊩ h.projRecursiveType E b j a :
        .sort ((((E.get η).block.ctors s c).recursive j).level E (E.get η).block Level.param){ls}) →
        E[Γ] ⊩ .proj ((ι.ctors s c).nfields + j.val) a : h.projRecursiveType E b j a) := by
    cases hx with
    | neutral hh hA ht he =>
      rw [hh.unique (.refl hw)] at ht
      have ⟨_, hd, hc⟩ := hA.type_inv
      cases hc with
      | @ind _ _ _ _ _ _ qs bs is =>
        let d := IndArgs.mk η ls qs bs
        let fs := fun f : Fin (ι.ctors s c).nfields => Expr.proj f.val a
        have hn f := Neutral.projection (b := d) hE hΓ h f hd ht
        have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊢ fs f : h.projType E d f a :=
          (hn (.inl f)).typed hE hΓ
        have atField (f : Fin (ι.ctors s c).nfields) (hx : E[Γ] ⊩ fs f : h.projType E b f a) :
            ComputableAt E Γ (typeName E Γ (h.projType E d f a)) (fs f) :=
          .intro ((eq_typeName (hf f).regular).symm.trans
            (Defeq.uniqTy hE hΓ (hf f) hx.typed)) hx
        have hp' p := (hp p).typed
        have ha' i := (hm i).typed
        exact ⟨fun f ih hu => (hu.decode hE hΓ).reflectAt hE hΓ
          (h.projTerm_hasType hE (.id hΓ) f hp' ha' ha) (hn (.inl f))
          (ElimType.closed.field (b := d) hΓ he hd hz h fs f (fun g _ => hf g)
            (fun g hg => atField g (ih g hg))).2,
          fun ih j hu => (hu.decode hE hΓ).reflectAt hE hΓ
            (h.projRecursive_hasType hE (.id hΓ) j hp' ha' ha) (hn (.inr j))
            (ElimType.closed.recursive (b := d) hΓ he hd hz h fs hf (fun g => atField g (ih g)) j)⟩
    | @ctor _ _ _ d s c' _ _ _ fs rs _ _ hh hq _ _ hj ho hc =>
      obtain rfl := hh.unique (.refl hw)
      have he := h.ctor_unique c'
      subst c'
      have hB := (hE.entryWF d.head).block
      let P : CandidateFamily ζ ℓ := fun Γ => ComputableAt E Γ
      have hP : Computes E P (rank (E.get d.head).block.level{d.levels}) :=
        Computes.computable hE _
      have hfs f := (hP.ordinary (s := s) (c := c) (fs := fs) (qs := d.params)
        hB hb hΓ hz le_rfl hP hp (fun p => (hn p).defeq hE hΓ (hq p))
        (fun f => by simpa using ho (.id hΓ) f) f).1
      exact ⟨fun f _ ht => by
        have he := WHRed.proj_defeq (f := .inl f) hE hΓ
          (h.projTerm_hasType (a := b) hE (.id hΓ) f (fun p => (hp p).typed) (fun i => (hm i).typed) ha)
        exact ((hfs f).conv hE hΓ ht he.right).expand (.projCtor (f := .inl f) rfl) he,
        fun _ j ht => by
          have he := WHRed.proj_defeq (f := .inr j) hE hΓ
            (h.projRecursive_hasType (a := b) hE (.id hΓ) j (fun p => (hp p).typed) (fun i => (hm i).typed) ha)
          have hf := hc (.id hΓ) j
          simp at hf
          have hd := (ht.decode hE hΓ).fieldAccessible (a := rs j)
            hE hP hΓ ((hB.ctors s c).recursiveBound hz j)
          have hx := hd.mpr ⟨he.right, hf.conv (Defeq.uniqTy hE hΓ (hj j).typed he.right)⟩
          exact hx.expand (.projCtor (f := .inr j) rfl) he⟩
  have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊩ .proj f.val a : h.projType E b f a := by
    induction f using WellFoundedLT.induction with
    | ind f ih =>
      exact hproj.1 f ih (hb.fieldTypeAt (s := s) (c := c) (fs := fun g => .proj g.val a) hΓ hp f ih)
  exact ⟨hf, fun j => hproj.2 hf j (hr (fs := fun f => .proj f.val a) hf j)⟩

omit hr in
theorem Accessible.canonical {is : Subst ζ ℓ (ι.nindices s) n}
    (hr : ∀ {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n},
      (∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f) →
      ∀ j, (ι.fields s c j).Nonrecursive →
      let C := (E.get η).block.ctors s c
      E[Γ] ⊩ C.recursiveFieldExpr ⟨η, ls, ps, as⟩ fs j :
        .sort ((C.recursive j).level E (E.get η).block Level.param){ls})
    (ha : E[Γ] ⊢ a : .ind η s ls ps as is) (hw : E[Γ] ⊢ a whnf)
    (hx : Accessible E (fun Γ => ComputableAt E Γ) Γ η s ls ps' as' a) :
    ∃ y, E[Γ] ⊢ a ⇓ᵥ y : .ind η s ls ps as is := by
  by_cases hs : ∃ c, (E.get η).block.IsStructure E s c
  · have ⟨c, h⟩ := hs
    have he : is = h.indices := funext h.no_indices.elim
    subst is
    have ⟨hf, hj⟩ := hx.projections hE hΓ hb hz hp hn hm (fun hf j => hr hf j (h.no_recursive j))
      h.toProjection ha hw
    have ⟨_, ef⟩ := Fin.exists_forall fun f => (hf f).reify hE hΓ
    have ⟨_, er⟩ := Fin.exists_forall fun j => (hj j).reify hE hΓ
    exact ⟨_, .eta h hz ha hw hn hm ef er⟩
  push Not at hs
  cases hx with
  | neutral hh _ he =>
    obtain rfl := hh.unique (.refl hw)
    exact ⟨_, .ne .ind nofun (fun {_} _ _ _ _ _ _ _ e => by cases e; apply hs)
      he.whne he (Defeq.uniqTy hE hΓ (he.typed hE hΓ) ha) nofun⟩
  | ctor hh hq hi hf hj _ _ =>
    obtain rfl := hh.unique (.refl hw)
    exact ⟨_, .ctor hz hs ha hq hi hf hj⟩

end Metalean.Normalisation

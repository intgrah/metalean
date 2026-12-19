/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Args
public import Metalean.Normalisation.Inductive.Transfer

import Metalean.Injectivity.Inversion
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inductive
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
  {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {as' : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
  {a : Expr ζ ℓ n}

theorem TypedStep.target {A b : Expr ζ ℓ n} (h : Relation.TransGen (TypedStep E Γ A) a b) :
    E[Γ] ⊢ b : A := by
  cases h with
  | single h | tail _ h => exact h.defeq.right

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get η).block)
  (hz : (E.get η).block.level{ls} ≠ .zero)
  (hp : ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p)
  (hn : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
  (hm : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls})
  (hr : ∀ {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n},
    (∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f) →
    ∀ j, (ι.fields s c j).Nonrecursive →
    let C := (E.get η).block.ctors s c
    E[Γ] ⊩ C.recursiveFieldExpr ⟨η, ls, ps, as⟩ fs j :
      .sort ((C.recursive j).level E (E.get η).block Level.param){ls})

include hE hΓ hb hz hp hn hm hr

theorem Accessible.projections (h : (E.get η).block.IsStructure E s c)
    (ha : E[Γ] ⊢ a : .ind η s ls ps as h.indices) (hw : E[Γ] ⊢ a whnf)
    (hx : Accessible E (fun Γ => ComputableAt E Γ) Γ η s ls ps' as' a) :
    let b := IndArgs.mk η ls ps as
    (∀ f, E[Γ] ⊩ h.projTerm b f a : h.projType b f a) ∧
    (∀ j, E[Γ] ⊩ h.projRecursive b j a : h.projRecursiveType b j a) := by
  let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
  have hproj :
      (∀ f, (E[Γ] ⊩ h.projType b f a : .sort (((E.get η).block.ctors s c).ordinary f).level{ls}) →
        E[Γ] ⊩ h.projTerm b f a : h.projType b f a) ∧
      (∀ j, (E[Γ] ⊩ h.projRecursiveType b j a :
        .sort ((((E.get η).block.ctors s c).recursive j).level E (E.get η).block Level.param){ls}) →
        E[Γ] ⊩ h.projRecursive b j a : h.projRecursiveType b j a) := by
    cases hx with
    | neutral hh _ ht =>
      obtain rfl := hh.unique (.refl hw)
      have he := Defeq.uniqTy hE hΓ (ht.typed hE hΓ) ha
      exact ⟨fun f hf => (hf.decode hE hΓ).reflect hE hΓ (ht.projection h hE hΓ hz f hn hm he),
        fun j hj => (hj.decode hE hΓ).reflect hE hΓ (ht.projectionRecursive h hE hΓ hz j hn hm he)⟩
    | @ctor _ _ _ d s c' _ _ _ fs rs _ _ hh hq _ _ hj ho hc =>
      obtain rfl := hh.unique (.refl hw)
      have he := h.ctor_unique c'
      subst c'
      let P : CandidateFamily ζ ℓ := fun Γ => ComputableAt E Γ
      have hP : Computes E P (rank (E.get d.head).block.level{d.levels}) :=
        Computes.computable hE _
      have hfs f := (hP.ordinary (s := s) (c := c) (fs := fs) (qs := d.params)
        (hE.entryWF d.head).block hb hΓ hz le_rfl hP hp (fun p => (hn p).defeq hE hΓ (hq p))
        (fun f => by simpa using ho (.id hΓ) f) f).1
      exact ⟨fun f ht => by
        have hs := TypedStep.projCtor (b := b) (ls := d.levels) (ps := d.params) (as := d.inputs)
          (fs := fs) (rs := rs) hE hΓ h hz f
          (h.projTerm_hasType (a := b) hE (.id hΓ) f (fun p => (hp p).typed) (fun i => (hm i).typed) ha)
        have hd := ht.decode hE hΓ
        exact hd.expandSteps hE hΓ hd hs ((hfs f).conv hE hΓ ht (TypedStep.target hs)),
        fun j ht => by
          have hs := TypedStep.projRecursiveCtor (b := b) (ls := d.levels) (ps := d.params) (as := d.inputs)
            (fs := fs) (rs := rs) hE hΓ h hz j
            (h.projRecursive_hasType (a := b) hE (.id hΓ) j (fun p => (hp p).typed) (fun i => (hm i).typed) ha)
          have hf := hc (.id hΓ) j
          simp at hf
          have ht' := TypedStep.target hs
          have hd := ht.decode hE hΓ
          have hr := (hd.fieldAccessible hE hP hΓ
            (((hE.entryWF d.head).block.ctors s c).recursiveBound hz j)).mpr
              ⟨ht', hf.conv (Defeq.uniqTy hE hΓ (hj j).typed ht')⟩
          exact hd.expandSteps hE hΓ hd hs hr⟩
  have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊩ h.projTerm b f a : h.projType b f a := by
    induction f using WellFoundedLT.induction with
    | ind f ih =>
      exact hproj.1 f (hb.fieldTypeAt (s := s) (c := c) (fs := fun g => h.projTerm b g a) hΓ hp f ih)
  exact ⟨hf, fun j => hproj.2 j (hr (fs := fun f => h.projTerm b f a) hf j (h.no_recursive j))⟩

theorem Accessible.canonical {is : Subst ζ ℓ (ι.nindices s) n}
    (ha : E[Γ] ⊢ a : .ind η s ls ps as is) (hw : E[Γ] ⊢ a whnf)
    (hx : Accessible E (fun Γ => ComputableAt E Γ) Γ η s ls ps' as' a) :
    ∃ y, E[Γ] ⊢ a ⇓ᵥ y : .ind η s ls ps as is := by
  by_cases hs : ∃ c, (E.get η).block.IsStructure E s c
  · have ⟨c, h⟩ := hs
    have he : is = h.indices := funext h.no_indices.elim
    subst is
    have ⟨hf, hj⟩ := hx.projections hE hΓ hb hz hp hn hm hr h ha hw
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

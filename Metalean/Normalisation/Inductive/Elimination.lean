/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Recursor
import Metalean.Injectivity.Inversion
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps qs : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {a : Expr ζ ℓ n}

theorem Computable.of_recursive (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hz : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero)
    (hform : IndFormation E ℓ (η.map pre.sigs))
    (wf : ComputableSubst E ((E.get (η.map pre.sigs)).block.params ++
      ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryTele){ls} Γ
      (Fin.append ps fs))
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (r : Fin (ι.ctors s c).nrecFields) :
    let D := (E.get (η.map pre.sigs)).block
    let C := D.ctors s c
    let W := FieldDomains.ofParams E Γ D ls ps
    E[Γ] ⊢ a : C.recursiveFieldExpr (η.map pre.sigs) ls ps fs r →
    (∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      {p : Nat} {Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)},
      Initial Ξ (C.recursive r).tele{ls} →
      ∀ xs, W.recursive hσ s c (Subst.comp fs σ) r Ξ xs →
      ∃ t, E[Δ] ⊢ (a.subst σ).apps xs ↠ t) →
    (∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) xs,
      W.recursive hσ s c (Subst.comp fs σ) r (C.recursive r).tele{ls} xs →
      Accessible E (η.map pre.sigs) ls (W.map hσ) (fun p => (ps' p).rename hσ.index)
        ((ι.ctors s c).recursiveTarget r) ((a.subst σ).apps xs)) →
    E[Γ] ⊩ a : C.recursiveFieldExpr (η.map pre.sigs) ls ps fs r := by
  intro D C W ha hh hchild
  have ⟨_, hu, ht⟩ := he.recursiveField (ls := ls) hE h₀ η s c hform r
  rw [Ctor.recursiveFieldExpr_pi] at ha ⊢
  refine Computable.of_appsData hE wf (.intro (hu.not.mpr hz) (ht.subst wf)) ha ?_ ?_
  · intro m Δ σ hσ p Ξ hΞ xs w
    rw [Subst.append_comp] at w
    exact hh hσ hΞ xs w
  intro m Δ σ hσ xs w
  dsimp only
  intro ht ha
  simp only [Expr.subst, Expr.wkN_subst_append, Subst.append_comp, Fin.append_left] at ht ha w ⊢
  have hp' (p) := (hp p).map hσ
  simp only [Inductive.paramType_subst] at hp'
  rw [hform.computable hE hσ.target hz (fun p => by simpa using (wf.ordinaryArgs.1 p).map hσ) hp' ht]
  exact ⟨ha, by simpa [W] using hchild hσ xs w⟩

theorem NeutralTerms.not_ctor {η : Head ζ (.inductive ι)} {b : Expr ζ ℓ n}
    (h : NeutralTerms E Γ b)
    (hb : E[Γ] ⊢ b ↠ .ctor η s c ls ps fs rs) : False := by
  have .intro hb' hx := h
  cases hb'.unique hb
  cases hx.whne

theorem Heads.ctorForm {η : Head ζ (.inductive ι)} {A a : Expr ζ ℓ n}
    {y : Form E ℓ n .normal} {ps' : Fin ι.nparams → Form E ℓ n .normal}
    {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hs : ∀ j, ¬(E.get η).block.IsStructure s j)
    (ht : E[Γ] ⊢ A ⇓ .ind η s ls ps' is' : .sort (E.get η).block.level{ls})
    (ha : E[Γ] ⊢ a ⇓ y : A) (hh : E[Γ] ⊢ a ↠ .ctor η s c ls qs fs rs) :
    let D := (E.get η).block
    let C := D.ctors s c
    ∃ qs' fs' rs', y = .ctor η s c ls qs' fs' rs' ∧
      (∀ p, E[Γ] ⊢ qs p ⇓ qs' p : D.paramType ls qs p) ∧
      (∀ f, E[Γ] ⊢ fs f ⇓ fs' f : C.ordinaryFieldExpr ls qs fs f) ∧
      ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : C.recursiveFieldExpr η ls qs fs r := by
  have ⟨_, hc, _, hy⟩ := hh.canonical hz ht ha
  cases hc
  cases hy with
  | ctor _ _ _ hp hf hr => exact ⟨_, _, _, rfl, hp, hf, hr⟩
  | eta h => exact (hs _ h).elim
  | ne _ _ _ hn => cases hn

theorem Computable.ctorRecursive {η : Head ζ (.inductive ι)} (hE : EnvWF E)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ qs p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, let A := ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f
      E[Γ] ⊩ fs f : A)
    (ha : E[Γ] ⊩ .ctor η s c ls qs fs rs : .ind η s ls ps is)
    (r : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r := by
  have hI := (hE.entryWF η).block
  have ⟨_, _, hr⟩ := ha.typed.ctor_typed hE
  have ⟨_, ht⟩ := (hI.ctors s c).recursiveFieldExpr_congr hI.params rfl r hp
    (fun f => (hf f).typed)
  exact .defeqDF ht.symm (hr r)

variable {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}

section

variable (hE : EnvWF E)
  (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
  (hd : IndFormation E ℓ (η.map pre.sigs))
  (hl : (E.get (η.map pre.sigs)).block.LargeElim) (hu : u ≠ .zero)
  (hz : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero)

include hE h₀ he hd hl hu hz

private theorem Earlier.recrAccessible {W : FieldDomains E Γ ι}
    {ps' : Fin ι.nparams → Form E ℓ n .normal}
    (w : let ρ := Inductive.recrSubst ps ms cs is a
      ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u)
        Γ ρ)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (hw : W = FieldDomains.ofParams E Γ (E.get (η.map pre.sigs)).block ls ps)
    (tree : Accessible E (η.map pre.sigs) ls W ps' s a) :
    let A := Inductive.motiveResult (ms s) is a
    let b := Expr.recr (η.map pre.sigs) s ls u ps ms cs is a
    E[Γ] ⊩ b : A := by
  induction tree with
  | @neutral n Γ W ps' s a b A z js hh ht hn =>
    refine .recrOfHeads w hE hl hz hh fun wh => ?_
    by_cases hs : ∃ c, (E.get (η.map pre.sigs)).block.IsStructure s c
    · have ⟨c, hs⟩ := hs
      obtain rfl := hs.indices_eq is
      have ⟨hq, _, _, _, _⟩ := w.recrArgs
      exact .recrRecordProjections hE h₀ he η hd hu hs wh (fun _ => hn.whne)
        (he.reflectRecord h₀ η hs hz w.target hq hE hp ht hn)
    exact .recrNeutral wh hE hu hl (not_exists.mp hs)
      (.recr hz hn.whne fun c hc => (hs ⟨c, hc⟩).elim)
  | @ctor n Γ W ps' s c a qs fs rs _ _ hhead hq _ _ hf hpre hchild ih =>
    subst W
    have hΓ := w.target
    refine .recrOfHeads w hE hl hz hhead ?_
    intro wh
    have ⟨_, _, _, _, hb⟩ := wh.recrArgs
    have wf := hf (.id hΓ)
    simp only [FieldDomains.ofParams, Subst.comp_id, ← Ctx.instL_append] at wf
    have hfields := wf.ordinaryArgs.2
    have hps p := (hp p).defeq hE hΓ (hq p)
    have hrs r := Computable.of_recursive hE h₀ he η hz hd wf hp r
      (hb.ctorRecursive hE hps hfields r) (hpre r) (hchild r)
    refine .recrCtor hE wh hps hl hz (he.caseFnAt hE h₀ η s c hd hu wh) hfields hrs ?_
    intro r
    unfold Ctor.ihTypeWith RecField.ihType Inductive.iotaIHs RecField.iotaIH
    refine .lamTele (u := u) hE (he.recursiveSpec h₀ η ls s c r).1 wf ?_
    intro m Δ σ hσ xs wx
    have ha := (hrs r).recursive hE r hz hσ wx
    have w' := wh.recrMapAt hσ (he.recursiveIndices h₀ η r wx) ha
    have hp' p := (hp p).map hσ
    simp only [Inductive.paramType_subst] at hp'
    have hr := ih r hσ xs (by simpa [FieldDomains.ofParams] using wx) w' hp' (by simp)
    simpa [RecField.instantiatedIndices, Expr.applyBound_eq_apps] using And.intro (w'.recrResult hE) hr

theorem Earlier.recrTree
    (w : ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a)) :
    E[Γ] ⊩ .recr (η.map pre.sigs) s ls u ps ms cs is a :
      Inductive.motiveResult (ms s) is a := by
  have ⟨hp, _, _, _, ha⟩ := w.recrArgs
  choose ps' hp' using fun p => (hp p).reify hE w.target
  rw [hd.computable hE w.target hz hp hp' (ha.dataType fun ht => ht.ind_inv.1.symm ▸ hz)] at ha
  exact he.recrAccessible hE h₀ η hd hl hu hz w hp' rfl ha.rel

end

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

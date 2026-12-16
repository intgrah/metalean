/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Prefix

public section

namespace Metalean.Normalisation

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p d : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)} {Δ : Ctx ζ ℓ m d}
  {σ : Subst ζ ℓ m n} {xs : Subst ζ ℓ p n} {f : Expr ζ ℓ n}

variable (hE : EnvWF E)
include hE

private theorem Initial.prefixHead {B : Expr ζ ℓ d} (h : Initial Ξ Δ)
    (w : ComputableSubst E (Θ ++ Ξ) Γ (Fin.append σ xs))
    (hr : DataType E Γ ((Δ.pi B).subst σ))
    (hf : E[Γ] ⊩ f : (Δ.pi B).subst σ)
    (hb : ∀ {τ : Subst ζ ℓ d n}, DataType E Γ (B.subst τ) →
      E[Γ] ⊩ f.apps xs : B.subst τ → ∃ t, E[Γ] ⊢ f.apps xs ↠ t) :
    ∃ t, E[Γ] ⊢ f.apps xs ↠ t := by
  induction h with
  | refl =>
    have ⟨ht, ha⟩ := hr.apps hE w.target w.entry
    exact hb ht (ha hf)
  | @snoc _ _ A _ ih =>
    refine ih (B := .forallE A B) hr hf ?_
    intro τ ht hg
    rw [Expr.subst] at ht hg
    rw [(ht.pi_inv hE w.target).2.2] at hg
    exact hg.rel.head

theorem Computable.prefixHead {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ d}
    {is : Fin (ι.nindices s) → Expr ζ ℓ d} (h : Initial Ξ Δ)
    (w : ComputableSubst E (Θ ++ Ξ) Γ (Fin.append σ xs))
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hf : E[Γ] ⊩ f : (Δ.pi (.ind η s ls ps is)).subst σ) :
    ∃ t, E[Γ] ⊢ f.apps xs ↠ t := by
  refine h.prefixHead hE w (hf.piIndData hz) hf ?_
  intro τ _ hg
  have .intro hr ha := hg
  obtain ⟨_, _, _, _, rfl⟩ := hr.ind_inv hz
  exact ha.rel.head

end

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n m : Nat}
  {pre : E₀.as ⟶ E.as} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {a : Expr ζ ℓ n}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {ps' : Fin ι.nparams → Form E ℓ n .normal}

theorem Computable.recursiveApps {p k : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ps : Fin ι.nparams → Expr ζ ℓ p} {is : Fin (ι.nindices s) → Expr ζ ℓ (p + k)}
    {τ : Subst ζ ℓ p n} {xs : Fin k → Expr ζ ℓ n}
    (hE : EnvWF E) (hz : (E.get η).block.level{ls} ≠ .zero)
    (w : ComputableSubst E (Θ ++ Ξ) Γ (Fin.append τ xs))
    (hf : E[Γ] ⊩ a : (Ξ.pi (.ind η s ls (fun p => (ps p).wkN k) is)).subst τ) :
    E[Γ] ⊩ a.apps xs :
      .ind η s ls (fun p => (ps p).subst τ) (fun i => (is i).subst (Fin.append τ xs)) := by
  simpa using ((hf.piIndData hz).apps hE w.target w.entry).2 hf

theorem Computable.recursive (hE : EnvWF E) (r : Fin (ι.ctors s c).nrecFields)
    {xs : Fin ((ι.ctors s c).recursiveArity r) → Expr ζ ℓ m}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hσ : Embedding E Γ Δ σ)
    (hr : E[Γ] ⊩ a : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (w : ComputableSubst E
      (((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} ++
        (((E.get η).block.ctors s c).recursive r).tele{ls}) Δ
      (Fin.append (Subst.comp (Fin.append ps fs) σ) xs)) :
    let R := ((E.get η).block.ctors s c).recursive r
    let t := (ι.ctors s c).recursiveTarget r
    E[Δ] ⊩ (a.subst σ).apps xs :
      .ind η t ls (fun p => (ps p).subst σ)
        fun i => (R.indices i){ls}.subst (Fin.append (Subst.comp (Fin.append ps fs) σ) xs) := by
  rw [Subst.append_comp] at w ⊢
  have hr := hr.map hσ
  rw [Ctor.recursiveFieldExpr_subst, Ctor.recursiveFieldExpr_pi] at hr
  simpa using Computable.recursiveApps (ps := fun p => .var (p.castAdd (ι.ctors s c).nfields)) hE hz w hr

theorem Earlier.recursiveIndices (he : Earlier ℓ pre) (h₀ : EnvWF E₀) (η : Head ζ₀ (.inductive ι))
    (r : Fin (ι.ctors s c).nrecFields)
    {xs : Fin ((ι.ctors s c).recursiveArity r) → Expr ζ ℓ m}
    (w : let D := (E.get (η.map pre.sigs)).block
      let C := D.ctors s c
      ComputableSubst E ((D.params ++ C.ordinaryTele){ls} ++ (C.recursive r).tele{ls}) Δ
        (Fin.append (Subst.comp (Fin.append ps fs) σ) xs))
    (i : Fin (ι.nindices ((ι.ctors s c).recursiveTarget r))) :
    let D := (E.get (η.map pre.sigs)).block
    let R := (D.ctors s c).recursive r
    let t := (ι.ctors s c).recursiveTarget r
    let js := fun j => (R.indices j){ls}.subst (Fin.append (Subst.comp (Fin.append ps fs) σ) xs)
    E[Δ] ⊩ js i : D.indexType ls t (fun p => (ps p).subst σ) js i := by
  have hj := (he.recursiveSpec h₀ η ls s c r).2 i
  rw [Subst.append_comp] at w ⊢
  simpa using! hj.subst w

theorem Normalises.ctor {j : Fin (ι.nctors s)} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
    {T : Expr ζ ℓ n}
    {fs : Fin (ι.ctors s j).nfields → Expr ζ ℓ n}
    {rs : Fin (ι.ctors s j).nrecFields → Expr ζ ℓ n}
    {fs' : Fin (ι.ctors s j).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s j).nrecFields → Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hs : ∀ c, ¬(E.get η).block.IsStructure s c)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊢ fs f ⇓ fs' f : ((E.get η).block.ctors s j).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get η).block.ctors s j).recursiveFieldExpr η ls ps fs r)
    (ht : TypeNorm Γ (.ind η s ls ps (((E.get η).block.ctors s j).targetIndex ls ps fs))
      T (E.get η).block.level{ls} (.ind η s ls ps' is')) :
    E[Γ] ⊢ .ctor η s j ls ps fs rs ⇓ .ctor η s j ls ps' fs' rs' : T := by
  have hc := ht.defeq hE hΓ
  have ⟨_, et, ct⟩ := ht.right.type_inv
  have he := Defeq.defeqDF (hc.trans et.defeq) (.ctor_congr (c := j) (hE.entryWF η).block
    (fun p => (hp p).typed) (fun f => (hf f).typed) (fun r => (hr r).typed))
  refine .term hz et ct (.refl .ctor he) ?_
  cases ct
  exact .ctor hz hs he hp hf hr

theorem IndFormation.ctor (hE : EnvWF E) (hd : IndFormation E ℓ η)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (wf : ComputableSubst E ((E.get η).block.params ++
      ((E.get η).block.ctors s c).ordinaryTele){ls} Γ (Fin.append ps fs))
    (hr : ∀ r, E[Γ] ⊩ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r) :
    Accessible E η ls (FieldDomains.ofParams E Γ (E.get η).block ls ps) ps' s
      (.ctor η s c ls ps fs rs) := by
  have ⟨hp₀, hf⟩ := wf.ordinaryArgs
  choose fs' hf' using fun f => (hf f).reify hE wf.target
  choose rs' hr' using fun r => (hr r).reify hE wf.target
  refine .ctor (.refl .ctor) hp hf' hr' ?_ ?_ ?_
  · intro m Δ σ hσ
    have w := wf.map hσ
    rw [Subst.append_comp, Ctx.instL_append] at w
    exact w
  · intro r m Δ σ hσ p Ξ hΞ xs hx
    have ha := (hr r).map hσ
    rw [Ctor.recursiveFieldExpr_subst, Ctor.recursiveFieldExpr_pi] at ha
    exact ha.prefixHead hE hΞ hx hz
  intro r m Δ σ hσ xs Ξ hx
  have ha := (hr r).recursive hE r hz hσ (xs := xs) (by rw [Subst.append_comp]; exact hx)
  dsimp only at ha
  rw [hd.computable hE hσ.target hz (ps' := fun p => (ps' p).rename hσ.index)
    (fun p => by simpa using (hp₀ p).map hσ) (fun p => by simpa using (hp p).map hσ)
    (ha.dataType fun ht => ht.ind_inv.1.symm ▸ hz)] at ha
  simpa using ha.rel

variable (hE : EnvWF E)
include hE

theorem Computable.ctor (hi : IndFormation E ℓ η)
    (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊩ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (hj : ∀ i, let D := (E.get η).block
      let is := (D.ctors s c).targetIndex ls ps fs
      E[Γ] ⊩ is i : D.indexType ls s ps is i) :
    E[Γ] ⊩ .ctor η s c ls ps fs rs :
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) := by
  have hI := (hE.entryWF η).block
  choose ps' hp' using fun p => (hp p).reify hE hΓ
  choose is' hj' using fun i => (hj i).reify hE hΓ
  have ht := normal_ind (η := η) (s := s) (ls := ls) hp' hj'
  have he := Defeq.ctor_congr (η := η) (s := s) (c := c) (ls := ls) hI
    (fun p => (hp p).typed) (fun f => (hf f).typed) (fun r => (hr r).typed)
  by_cases hz : (E.get η).block.level{ls} = .zero
  · rw [hz] at ht
    exact .intro (Reducible.proof ht) ⟨he, trivial⟩
  exact .intro (hi.form hΓ hz hp hp' ht) ⟨he, hi.ctor hE hz hp' (.ofOrdinary _ hΓ hp hf) hr⟩

theorem Valid.ctor (hc : IndFormation E ℓ η)
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊨ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊨ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (hj : ∀ i, let D := (E.get η).block
      let is := (D.ctors s c).targetIndex ls ps fs
      E[Γ] ⊨ is i : D.indexType ls s ps is i) :
    E[Γ] ⊨ .ctor η s c ls ps fs rs :
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) := by
  constructor
  intro m Δ σ w
  have ep := fun p => (hp p).subst w
  have ef := fun f => (hf f).subst w
  have er := fun r => (hr r).subst w
  have ej := fun i => (hj i).subst w
  simp only [Inductive.paramType_subst, Ctor.ordinaryFieldExpr_subst,
    Ctor.recursiveFieldExpr_subst, Inductive.indexType_subst, Expr.subst, Ctor.targetIndex_subst]
    at ep ef er ej ⊢
  exact .ctor hE hc w.target ep ef er ej

end Metalean.Normalisation

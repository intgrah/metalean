/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Expansion
public import Metalean.Normalisation.Inductive.Formation
public import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Normalisation

open scoped CategoryTheory

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat}
  {pre : E₀.as ⟶ E.as} {Γ : Ctx ζ₀ ℓ 0 n}

structure ValidPrefix (ℓ : Nat) (pre : E₀.as ⟶ E.as) : Prop where
  valid : ∀ {n} {Γ : Ctx ζ₀ ℓ 0 n} {a A}, E₀[Γ] ⊢ ok → E₀[Γ] ⊢ a : A →
    E[Γ.map pre.sigs] ⊨ a.map pre.sigs : A.map pre.sigs

structure Earlier (ℓ : Nat) (pre : E₀.as ⟶ E.as) : Prop where
  valid : ∀ {ζ₁} {E₁ : Env ζ₁} (p : E₁.as ⟶ E₀.as), ζ₁.length < ζ₀.length →
    ValidPrefix ℓ (p ≫ pre)

theorem Validity.of_prefix (hE : EnvWF E)
    (h : ∀ {ζ₀} {E₀ : Env ζ₀} (pre : E₀.as ⟶ E.as),
      EnvWF E₀ → Earlier ℓ pre → ValidPrefix ℓ pre) : Validity E ℓ := by
  have aux {ζ₀} {E₀ : Env ζ₀} (pre : E₀.as ⟶ E.as) : ValidPrefix ℓ pre := by
    generalize hk : ζ₀.length = k
    induction k using Nat.strong_induction_on generalizing ζ₀ with
    | ind k ih =>
      apply h pre (hE.comap pre)
      exact ⟨fun p hp => ih _ (hp.trans_eq hk) (p ≫ pre) rfl⟩
  constructor
  intro n Γ a A hΓ he
  have e (t : Expr ζ ℓ n) : t.map (Env.Prefix.sigs (𝟙 E.as)) = t :=
    (Expr.functor ℓ n).map_id_apply ζ t
  have k : Γ.map (Env.Prefix.sigs (𝟙 E.as)) = Γ := (Ctx.functor ℓ 0 n).map_id_apply ζ Γ
  simpa [e, k] using (aux (𝟙 E.as)).valid hΓ he

theorem ValidPrefix.ctx (h : ValidPrefix ℓ pre) (hΓ : E₀[Γ] ⊢ ok) :
    E[Γ.map pre.sigs] ⊨ ok := by
  unfold ValidCtx Ctx.map
  refine Tele.Forall.map _ ?_ hΓ
  exact fun hΓ _ ⟨u, ha⟩ => ⟨u, h.valid hΓ ha⟩

namespace Earlier

variable (h : Earlier ℓ pre) (hE : EnvWF E₀)

include h hE

theorem value {k : Nat} (η : Head ζ₀ (.const .def k)) (ls : Fin k → Level ℓ) :
    E[.nil] ⊨ (E.get (η.map pre.sigs)).defValue{ls} :
      (E.get (η.map pre.sigs)).constType{ls} := by
  have ⟨_, _, p, _, _, hp, he, heq⟩ := hE.def_spec pre η
  rw [heq]
  simpa [Entry.map, Entry.defValue, Entry.constType] using
    (h.valid p hp).valid .nil (he.instLevel ls)

variable {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
  (s : Fin ι.nsorts)

theorem args : E[((E.get (η.map pre.sigs)).block.argTele s){ls}] ⊨ ok := by
  have ⟨_, _, p, D, hp, hd, heq⟩ := hE.block_spec pre η
  have hΓ := (hd.indices s).appendCtxWF (by simpa using hd.params.appendCtxWF .nil)
  rw [heq]
  simpa [Inductive.argTele, Inductive.map] using (h.valid p hp).ctx (hΓ.instLevel ls)

private theorem ctorSpec (c : Fin (ι.nctors s)) :
    ∃ (ζ₁ : Sigs) (E₁ : Env ζ₁) (p : E₁.as ⟶ E.as) (D : Inductive ζ₁ ι),
      ValidPrefix ℓ p ∧ CtorWF E₁ D (D.ctors s c) ∧
      E₁[D.params ++ (D.ctors s c).ordinaryTele] ⊢ ok ∧
      (E.get (η.map pre.sigs)).block = D.map p.sigs := by
  have ⟨_, _, p, D, hp, hd, heq⟩ := hE.block_spec pre η
  refine ⟨_, _, _, D, h.valid p hp, hd.ctors s c, ?_, heq⟩
  apply ((hd.ctors s c).ordinaryTeleAux _ le_rfl).appendCtxWF
  simpa using hd.params.appendCtxWF .nil

theorem fields (c : Fin (ι.nctors s)) :
    E[((E.get (η.map pre.sigs)).block.params ++
      ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryTele){ls}] ⊨ ok := by
  have ⟨_, _, _, _, hv, _, hΓ, heq⟩ := h.ctorSpec hE η s c
  rw [heq]
  simpa [Ctor.ordinaryTele, Inductive.map, Ctor.map, Field.map] using hv.ctx (hΓ.instLevel ls)

variable {Δ : Ctx ζ ℓ 0 n} (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields)
  {ps : Fin ι.nparams → Expr ζ ℓ n} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  (hΔ : E[Δ] ⊨ ok)
  (hp : ∀ p, E[Δ] ⊨ ps p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
  (hf : ∀ f, E[Δ] ⊨ fs f :
    ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryFieldExpr ls ps fs f)

theorem recursiveSpec :
    let D := (E.get (η.map pre.sigs)).block
    let R := (D.ctors s c).recursive r
    let Θ := (D.params ++ (D.ctors s c).ordinaryTele){ls} ++ R.tele{ls}
    let is := R.indices{ls}
    E[Θ] ⊨ ok ∧ ∀ i, E[Θ] ⊨ is i :
      D.indexType ls ((ι.ctors s c).recursiveTarget r)
        (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd ((ι.ctors s c).recursiveArity r)))
        is i := by
  have ⟨_, _, _, D, hpre, hc, hΓ, heq⟩ := h.ctorSpec hE η s c
  have hr := hc.recursive r
  have hΘ := (hr.tele.appendCtxWF hΓ).instLevel ls
  have hj := hr.indices
  change D.IdxWF _ _ _ _
    (fun p => .var ((p.castAdd (ι.ctors s c).nfields).castAdd ((ι.ctors s c).recursiveArity r)))
    _ at hj
  rw [heq]
  have ht := hpre.ctx hΘ
  have hi (i) := hpre.valid hΘ ((hj i).instLevel ls)
  simp only [Ctx.map_instL, Ctx.map_append, Ctor.ordinaryTeleAux_map, Ctx.instL_append]
    at ht hi ⊢
  refine ⟨ht, fun i => ?_⟩
  simpa [Ctor.ordinaryTele, Inductive.map, Ctor.map, Field.map, RecField.map, InstLevel.inst_tuple]
    using hi i

include hp hf

omit h hE in
private theorem ordinarySubst :
    let D := (E.get (η.map pre.sigs)).block
    ValidSubst E (D.params ++ (D.ctors s c).ordinaryTele){ls} Δ (Fin.append ps fs) :=
  ValidSubst.of_valid
    (Ctor.forall_ordinarySubst (motive := fun a _ => Valid E Δ a)
      (ps₂ := ps) (fds₂ := fs) le_rfl hp hf)

include hΔ in
theorem recursive :
    let D := (E.get (η.map pre.sigs)).block
    let R := (D.ctors s c).recursive r
    let Θ := Δ ++ R.instantiatedTelescope ls (Fin.append ps fs)
    let is := R.instantiatedIndices ls (Fin.append ps fs)
    E[Θ] ⊨ ok ∧ ∀ i, E[Θ] ⊨ is i :
      D.indexType ls ((ι.ctors s c).recursiveTarget r)
        (fun p => (ps p).wkN ((ι.ctors s c).recursiveArity r)) is i := by
  have w := ordinarySubst η ls s c hp hf
  have ⟨ht, hi⟩ := h.recursiveSpec hE η ls s c r
  refine ⟨ht.substN hΔ w, fun i => ?_⟩
  have hi := (hi i).substitution (w.liftN _)
  simp at hi
  exact hi

omit hp hf in
theorem target (hΔ : E[Δ] ⊢ ok)
    (hp : ∀ p, E[Δ] ⊩ ps p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (hf : ∀ f, E[Δ] ⊩ fs f :
      ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryFieldExpr ls ps fs f) (i : Fin (ι.nindices s)) :
    let D := (E.get (η.map pre.sigs)).block
    let is := (D.ctors s c).targetIndex ls ps fs
    E[Δ] ⊩ is i : D.indexType ls s ps is i := by
  have w := ComputableSubst.ofOrdinary (E.get (η.map pre.sigs)).block hΔ hp hf
  have ⟨_, _, _, D, hpre, hc, hΓ, heq⟩ := h.ctorSpec hE η s c
  have hj := hc.targetIndices
  change D.IdxWF _ _ _ _ (fun p => .var (p.castAdd (ι.ctors s c).nfields)) _ at hj
  have ht := hpre.valid (hΓ.instLevel ls) ((hj i).instLevel ls)
  rw [heq] at w ⊢
  simp only [Ctx.map_instL, Ctx.map_append, Ctor.ordinaryTeleAux_map] at ht
  have hi := ht.subst w
  simp at hi
  exact hi

theorem validTarget (i : Fin (ι.nindices s)) :
    let D := (E.get (η.map pre.sigs)).block
    let is := (D.ctors s c).targetIndex ls ps fs
    E[Δ] ⊨ is i : D.indexType ls s ps is i := by
  constructor
  intro m Θ σ w
  have ep p := (hp p).subst w
  have ef f := (hf f).subst w
  simp only [Inductive.paramType_subst, Ctor.ordinaryFieldExpr_subst,
    Inductive.indexType_subst, Ctor.targetIndex_subst] at ep ef ⊢
  exact h.target hE η ls s c w.target ep ef i

end Earlier

theorem Earlier.fieldTypeAt {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (he : Earlier ℓ pre) (h₀ : EnvWF E₀) (η : Head ζ₀ (.inductive ι))
    (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (f : Fin (ι.ctors s c).nfields)
    (hf : ∀ g < f, let C := (E.get (η.map pre.sigs)).block.ctors s c
      E[Γ] ⊩ fs g : C.ordinaryFieldExpr ls ps fs g) :
    let C := (E.get (η.map pre.sigs)).block.ctors s c
    let v := (C.ordinary f).level{ls}
    E[Γ] ⊩ C.ordinaryFieldExpr ls ps fs f : .sort v := by
  have ⟨_, _, p, D, hlt, hd, heq⟩ := h₀.block_spec pre η
  have hΔ := ((hd.ctors s c).ordinaryTeleAux f.val f.isLt.le).appendCtxWF
    (by simpa using hd.params.appendCtxWF .nil)
  have hv := he.valid p hlt
  have ht := hv.valid (hΔ.instLevel ls) (((hd.ctors s c).ordinary f).typeExact.instLevel ls)
  rw [heq] at hp hf ⊢
  simp only [Ctx.map_instL, Ctx.map_append, Ctor.ordinaryTeleAux_map] at ht
  have h := ht.subst ⟨hΓ, Ctor.forall_ordinarySubst (motive := fun a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (fds₁ := fun g => fs (g.castLE f.isLt.le))
    (fds₂ := fun g => fs (g.castLE f.isLt.le))
    f.isLt.le hp (fun g => hf (g.castLE f.isLt.le) g.isLt)⟩
  simp at h
  exact h

theorem Earlier.formation {ι : IndSig} (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι)) :
    IndFormation E ℓ (η.map pre.sigs) where
  form := by
    intro n Γ s ls ps is ps' is' D hΓ hz hp hp' hi
    have w := ComputableSubst.ofParams D hΓ hp
    have hD := (hE.entryWF (η.map pre.sigs)).block
    have ht := Defeq.indDF (η := η.map pre.sigs) (s := s) (ls := ls)
      (fun p => (hp p).typed) (fun i => (hi i).typed)
    refine .intro (.refl .ind ht) (.ind hp' hi) (.ind hz ?_ ?_)
    · intro m Δ σ hσ t c
      have hd := he.fields h₀ η ls t c
      rw [Ctx.instL_append] at hd
      exact hd.domains hE ((hD.ctors t c).ordinaryBound hz) (w.map hσ)
    · intro m Δ σ hσ t c fs hf r p Ξ hΞ
      simp only [FieldDomains.ofParams, ← Ctx.instL_append] at hf
      exact ValidCtx.domains hE (hΞ.restrict ((hD.ctors t c).recursiveBound hz r))
        ((hΞ.append _).restrict (he.recursiveSpec h₀ η ls t c r).1) hf

end Metalean.Normalisation

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Basic

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ctor : Ctor ζ ι s c}
  {ls : Fin ι.nlevels → Level ℓ} {ps ps₁ ps₂ : Subst ζ ℓ ι.nparams n}
  {fds fds₁ fds₂ : Subst ζ ℓ (ι.ctors s c).nfields n}

theorem InductiveWF.projection_field_level (h : InductiveWF E I) (hs : I.Projection E s c)
    (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level ≤ I.level := by
  cases (h.ctors s c).ordinary f |>.levelOK with
  | inl hf =>
    rcases hs.largeElim with hl | hl
    · exact hl.ordinary s c f
    · have := hl (fun _ => 0)
      simp [hf] at this
  | inr hf => exact hf

theorem CtorWF.fieldType (hctor : CtorWF E I ctor) (f : Fin (ι.ctors s c).nfields)
    {previous : Fin f.val → Expr ζ ℓ n} :
    (∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) →
    (∀ g, E[Γ] ⊢ previous g :
      ctor.fieldType ls ps (g.castLE f.isLt.le) fun i => previous (i.castLE g.isLt.le)) →
    E[Γ] ⊢ ctor.fieldType ls ps f previous : .sort (ctor.ordinary f).level{ls} := by
  intro hps hfields
  exact ((hctor.ordinary f).typeExact.instLevel ls).substitution
    (Ctor.forall_ordinarySubst f.isLt.le hps hfields)

theorem Ctor.wfOrdinaryTeleAux (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields)
    (h : ∀ f : Fin count,
      FieldWF E I (I.params ++ ctor.ordinaryTeleAux f.val (by omega))
        (ctor.ordinary (f.castLE hcount))) :
    TeleWF E I.LevelOK I.params (ctor.ordinaryTeleAux count hcount) := by
  apply TeleWF.ofEntries
  intro i
  exact ⟨_, (h i).levelOK, (h i).typeExact⟩

theorem CtorWF.ordinaryTeleAux (h : CtorWF E I ctor) (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) :
    TeleWF E I.LevelOK I.params (ctor.ordinaryTeleAux count hcount) :=
  Ctor.wfOrdinaryTeleAux count hcount fun f => h.ordinary (f.castLE hcount)

theorem CtorWF.ordinaryTele (h : CtorWF E I ctor) (ls : Fin ι.nlevels → Level ℓ) :
    TeleWF E (fun _ => True) I.params{ls} ctor.ordinaryTele{ls} :=
  (h.ordinaryTeleAux _ le_rfl).instLevel ls fun _ => trivial

theorem CtorWF.ordinaryTele_get (h : CtorWF E I ctor) (f : Fin (ι.ctors s c).nfields) :
    E[I.params ++ ctor.ordinaryTele] ⊢
      Ctx.get (Fin.natAdd ι.nparams f)
        (I.params ++ ctor.ordinaryTele) :
      .sort (ctor.ordinary f).level :=
  Ctx.get_append_ofEntries
    (us := fun i => (ctor.ordinary i).level) (fun i => (h.ordinary i).typeExact) f

theorem CtorWF.ordinaryFieldTele (h : CtorWF E I ctor)
    (hps : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) :
    TeleWF E (fun _ => True) Γ (ctor.ordinaryFieldTele ls ps) :=
  (h.ordinaryTele ls).substitution (Inductive.paramSubstEq hps).left

theorem CtorWF.boundOrdinarySubstWF (h : CtorWF E I ctor) :
    (∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) →
    E[Γ ++ ctor.ordinaryFieldTele ls ps] ⊢ ps.liftN (ι.ctors s c).nfields ⊣
      (I.params ++ ctor.ordinaryTele){ls} := by
  intro hps
  rw [Ctx.instL_append]
  exact (Inductive.paramSubstEq hps).left.liftN (h.ordinaryTele ls)

theorem CtorWF.boundOrdinary (hctor : CtorWF E I ctor) (f : Fin (ι.ctors s c).nfields) :
    (∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) →
    E[Γ ++ ctor.ordinaryFieldTele ls ps] ⊢ Expr.boundVars n (ι.ctors s c).nfields 0 f :
      ctor.ordinaryFieldExpr ls (ps.comp (Subst.wkN _))
        (Expr.boundVars n (ι.ctors s c).nfields 0) f := by
  intro hp
  have hv := hctor.boundOrdinarySubstWF hp (Fin.natAdd ι.nparams f)
  rw [Ctx.instL_append, Subst.liftN_eq_append, Ctx.get_subst_append_right, ← Ctx.entry_instL] at hv
  simpa [Ctor.ordinaryFieldExpr, Ctor.fieldType] using hv

theorem CtorWF.targetIndex (h : CtorWF E I ctor) (i : Fin (ι.nindices s)) :
    E[Γ] ⊢ Fin.append ps fds ⊣
      (I.params ++ ctor.ordinaryTele){ls} →
    E[Γ] ⊢ ctor.targetIndex ls ps fds i :
      I.indexType ls s ps
        (fun i => ctor.targetIndex ls ps fds i) i := by
  intro hσ
  simpa [Ctor.targetIndex, Subst.wkN] using
    ((h.targetIndices i).instLevel ls).substitution hσ

theorem CtorWF.targetIndex_congr (h : CtorWF E I ctor)
    (hBparams : TeleWF E (fun _ => True) .nil I.params) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
      I.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f : ctor.ordinaryFieldExpr ls ps₁ fds₁ f) →
    E[Γ] ⊢ ctor.targetIndex ls ps₁ fds₁ i ≡
      ctor.targetIndex ls ps₂ fds₂ i :
      I.indexType ls s ps₁
        (fun i => ctor.targetIndex ls ps₁ fds₁ i) i := by
  intro hps hfields
  have hsource := (h.ordinaryTeleAux _ le_rfl).appendCtxWF hBparams.ctxWF
  have hσ := Ctor.forall_ordinarySubst le_rfl hps hfields
  simpa [Ctor.targetIndex, Subst.wkN] using
    ((h.targetIndices i).instLevel ls).substitution_congr (hsource.instLevel ls) hσ

theorem CtorWF.fieldType_congr (h : CtorWF E I ctor)
    (hBparams : TeleWF E (fun _ => True) .nil I.params)
    (f : Fin (ι.ctors s c).nfields) {xs₁ xs₂ : Fin f.val → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p)
    (hfields : ∀ g, E[Γ] ⊢ xs₁ g ≡ xs₂ g :
      ctor.fieldType ls ps₁ (g.castLE f.isLt.le) fun i => xs₁ (i.castLE g.isLt.le)) :
    E[Γ] ⊢ ctor.fieldType ls ps₁ f xs₁ ≡ ctor.fieldType ls ps₂ f xs₂ :
      .sort (ctor.ordinary f).level{ls} := by
  have ht := (h.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hBparams.ctxWF
  exact ((h.ordinary f).typeExact.instLevel ls).substitution_congr (ht.instLevel ls)
    (Ctor.forall_ordinarySubst f.isLt.le hps hfields)

theorem CtorWF.ordinaryFieldExpr_congr (h : CtorWF E I ctor)
    (hBparams : TeleWF E (fun _ => True) .nil I.params)
    (f : Fin (ι.ctors s c).nfields)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p)
    (hfields : ∀ g, g < f → E[Γ] ⊢ fds₁ g ≡ fds₂ g : ctor.ordinaryFieldExpr ls ps₁ fds₁ g) :
    E[Γ] ⊢ ctor.ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ctor.ordinaryFieldExpr ls ps₂ fds₂ f : .sort (ctor.ordinary f).level{ls} :=
  h.fieldType_congr hBparams f hps fun g => hfields (g.castLE f.isLt.le) g.isLt

end Metalean

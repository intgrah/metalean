/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Join
public import Metalean.Normalisation.Inductive.Iota
import Metalean.Meta.Judgement
import Metalean.Typing.Inversion
import Metalean.Typing.Structure
import Metalean.Syntax.Structure.Projection

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A T f f₀ : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u v : Level ℓ}
  {d : Form E ℓ n .normal} {c f' : Form E ℓ (n + 1) .normal}

theorem Heads.readback {a b : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ d : .sort u)
    (ha : E[Γ] ⊢ a : A) (hh : E[Γ] ⊢ a ↠ b)
    (hc : E[Γ] ⊢ b : T → ∃ y, E[Γ] ⊢ b ⇓ᵥ y : T) :
    ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have hb := (hh.here hE hΓ ha).conv (.ofDefEq et.defeq)
  have ⟨_, hy⟩ := hc hb.defeq.right
  exact ⟨_, .term hu et ct hb hy⟩

theorem Normalises.eta {w : Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ T ↠ .forallE A B : .sort u)
    (ct : E[Γ] ⊢ .forallE A B ⇓ᵥ .forallE d c : .sort u)
    (hd : E[Γ] ⊢ A ⇓ d : .sort w)
    (hf : E[Γ] ⊢ f : T) (hf₀ : E[Γ] ⊢ f ↠ f₀)
    (hb : E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ⇓ f' : B) :
    E[Γ] ⊢ f ⇓ .lam d f' : T := by
  have hA : E[Γ] ⊢ A typ := ⟨w, hd.typed⟩
  have ef := (hf₀.here hE hΓ hf).conv (.ofDefEq et.defeq)
  have hw := ef.defeq.right.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  have ha := hw.app (CtxWF.varLast (hΓ.snoc hA))
  rw [Expr.inst_wkFrom_last] at ha
  have hs := (hf₀.map (.wk hΓ hA)).reduct.1
  simp only [Expr.subst_wk] at hs
  refine .term hu et ct ef (.lam ef.defeq.right ef.reduct.2 hd (hb.tail ?_ ha))
  exact hs.lift (fun g => Expr.app g (.var (Fin.last n))) (fun _ _ => Step.app)

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ps' : Fin ι.nparams → Form E ℓ n .normal} {a : Expr ζ ℓ n} {z : Form E ℓ n .neutral}

theorem Neutral.projection (h : (E.get η).block.IsStructure s c)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (f : Fin (ι.ctors s c).nfields)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (ht : E[Γ] ⊢ A ≡ .ind η s ls ps h.indices typ)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ h.projTerm η ls ps f a ⇓ₙₑ .proj η h ls ps' f z : h.projType η ls ps f a := by
  have hd := h.projTerm_hasType (hE.entryWF η).block f hΓ
    (fun p => (hp p).typed) (ht.conv (ha.typed hE hΓ))
  rw [h.projTerm_eq_recr]
  exact .proj h hz hp ha ht hd.regular (h.projTerm_eq_recr ..).symm

structure Readback (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (P : Candidates ζ ℓ n) : Prop where
  reify : ∀ {a}, P a → ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A
  reflect : ∀ {a z}, E[Γ] ⊢ a ⇓ₙₑ z : A → P a

section

variable {m p k : Nat} {σ : Subst ζ ℓ m n} {Ξ : Ctx ζ ℓ m (m + p)}
  {P : Args ζ ℓ n p} {Q : Subst ζ ℓ p n → Candidates ζ ℓ n} {R : Args ζ ℓ n (p + 1)}

judgement Projections (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (P : Args ζ ℓ n p)
    (xs ts : Subst ζ ℓ p n) : Prop where

  ∀ i, ∃ z, E[Γ] ⊢ xs i ⇓ₙₑ z : ts i
  ──────────────────── neutral
  Projections E Γ P xs ts

  P fs
  ∀ i, Relation.TransGen (TypedStep E Γ (ts i)) (xs i) (fs i)
  ──────────────────── ctor {fs}
  Projections E Γ P xs ts

structure FieldReadback (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ m n)
    (Ξ : Ctx ζ ℓ m (m + p)) (P : Args ζ ℓ n p) : Prop where
  read : ∀ xs,
    let ts := fun i : Fin p => (Ξ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))
    Projections E Γ P xs ts →
    P xs ∧ ∀ i, ∃ y, E[Γ] ⊢ xs i ⇓ y : ts i

private theorem Layer.expandSteps {S T : Candidates ζ ℓ n} {b B : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hs : Layer E k (Normalisation.below E k) Γ u A S)
    (ht : Layer E k (Normalisation.below E k) Γ u B T)
    (h : Relation.TransGen (TypedStep E Γ A) a b) (hb : T b) : S a := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    rw [ht.unique hE hΓ (Defeq.uniqTy hE hΓ (ht.typed hb) h.defeq.right) hs] at hb
    exact hs.expand h.step h.defeq hb
  | head h _ ih => exact hs.expand h.step h.defeq ih

theorem FieldReadback.snoc {B : Expr ζ ℓ (m + p)} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hd : ∀ xs, P xs → Layer E k (Normalisation.below E k) Γ u (B.subst (Fin.append σ xs)) (Q xs))
    (hr : ∀ xs a, R (Fin.snoc xs a) ↔ P xs ∧ Q xs a)
    (ih : FieldReadback E Γ σ Ξ P)
    (ihd : ∀ xs, P xs → Readback (E := E) Γ (B.subst (Fin.append σ xs)) (Q xs)) :
    FieldReadback E Γ σ (Ξ.snoc B) R := by
  constructor
  intro xs ts hx
  have ht : ts (Fin.last p) = B.subst (Fin.append σ (Fin.init xs)) := by
    simp [ts]
    rfl
  have hh : Projections E Γ P (Fin.init xs) (Fin.init ts) ∧
      (P (Fin.init xs) → Q (Fin.init xs) (xs (Fin.last p))) := by
    cases hx with
    | neutral h =>
      refine ⟨.neutral (fun i => h i.castSucc), fun hp => ?_⟩
      have ⟨_, ha⟩ := h (Fin.last p)
      exact (ihd _ hp).reflect (by rwa [ht] at ha)
    | @ctor fs hf h =>
      have ⟨hf, hb⟩ := (hr (Fin.init fs) (fs (Fin.last p))).mp (by simpa using hf)
      refine ⟨.ctor hf (fun i => h i.castSucc), fun hp => ?_⟩
      exact (hd _ hp).expandSteps hE hΓ (hd _ hf) (by simpa [ht] using h (Fin.last p)) hb
  have ⟨hp, hn⟩ := ih.read (Fin.init xs) (by simpa [ts, Fin.init_def] using hh.1)
  have ha := hh.2 hp
  refine ⟨by simpa using (hr _ _).mpr ⟨hp, ha⟩, ?_⟩
  intro i
  cases i using Fin.lastCases with
  | cast i => simpa [ts, Fin.init_def] using hn i
  | last => rw [ht]; exact (ihd _ hp).reify ha

end

theorem FieldReadback.projections {P : Args ζ ℓ n (ι.ctors s c).nfields}
    (h : (E.get η).block.IsStructure s c)
    (hd : FieldReadback E Γ ps ((E.get η).block.ctors s c).ordinaryTele{ls} P)
    (hx : Projections E Γ P (fun f => h.projTerm η ls ps f a) (fun f => h.projType η ls ps f a)) :
    ∀ f, ∃ y, E[Γ] ⊢ h.projTerm η ls ps f a ⇓ y : h.projType η ls ps f a := by
  have hr := hd.read (fun f => h.projTerm η ls ps f a)
  simp only [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctor.ordinaryTele, Ctor.ordinaryTeleAux,
    Ctx.entry_ofEntries] at hr
  simp only [h.projType_eq, Ctor.ordinaryFieldExpr, Ctor.fieldType] at hx ⊢
  exact (hr hx).2

theorem Accessible.record {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
    {W : FieldDomains E Γ (E.get η).block ls} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get η).block.IsStructure s c)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (et : E[Γ] ⊢ A ↠ .ind η s ls ps is : .sort (E.get η).block.level{ls})
    (ct : E[Γ] ⊢ .ind η s ls ps is ⇓ᵥ .ind η s ls ps' is' : .sort (E.get η).block.level{ls})
    (hr : FieldReadback E Γ ps ((E.get η).block.ctors s c).ordinaryTele{ls}
      (W.atExt (.id hΓ) s c).ordinary)
    (ha : Terms E Γ A (Accessible E η ls W ps' s) a) :
    ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  obtain rfl := h.indices_eq is
  have ⟨b, hh⟩ := ha.rel.head
  refine hh.readback hE hΓ hz et ct ha.typed fun hb => ?_
  have .ind hp _ := ct
  suffices Projections E Γ (W.atExt (.id hΓ) s c).ordinary
      (fun f => h.projTerm η ls ps f b) (fun f => h.projType η ls ps f b) by
    choose ys hy using hr.projections h this
    exact ⟨_, .eta h hz hb hh.reduct.2 hp hy⟩
  cases ha.rel with
  | neutral he _ hn =>
    obtain rfl := hh.unique he
    have ht := Defeq.uniqTy hE hΓ (hn.typed hE hΓ) hb
    exact .neutral fun f => ⟨_, hn.projection h hE hΓ hz f hp ht⟩
  | @ctor _ _ _ _ _ c' _ qs fs rs _ _ he _ _ _ hf =>
    obtain rfl := hh.unique he
    obtain rfl := h.ctor_unique c'
    exact .ctor (fs := fs) (by simpa using hf (.id hΓ)) fun f =>
      TypedStep.projCtor hE hΓ h hz f (h.projTerm_hasType (hE.entryWF η).block f hΓ
        (fun p => (hp p).typed) hb)

end Metalean.Normalisation

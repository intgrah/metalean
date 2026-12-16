/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Readback
import Metalean.Typing.Inversion
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a A T : Expr ζ ℓ n}
  {z : Form E ℓ n .neutral} {x y : Form E ℓ n .normal} {u v : Level ℓ}

namespace Neutral

theorem heads (h : E[Γ] ⊢ a ⇓ₙₑ z : A) : E[Γ] ⊢ a ↠ a :=
  .refl (.ne h.whne)

theorem neutral (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : NeutralTerms E Γ a :=
  .intro ha.heads ha

theorem sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hs : E[Γ] ⊢ A ↠ .sort v) (ht : E[Γ] ⊢ A ⇓ x : .sort (.succ v))
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : E[Γ] ⊢ a ⇓ .ne z : .sort v := by
  have hs := (hs.type_inv ht).1
  refine normal_type (.defeqDF hs.defeq (ha.typed hE hΓ)) (.ne ha.whne) ?_
  exact .ne .sort (by intro _ _ h; cases h) (by intros; contradiction) ha.whne ha
    (.ofDefEq hs.defeq) (by intro u hu; cases hu; exact hs)

end Neutral

theorem Rigid.canonical {Γ : Ctx ζ ℓ 0 n} (h : Rigid x) (hc : E[Γ] ⊢ T ⇓ᵥ x : .sort u)
    (he : E[Γ] ⊢ a ⇓ₙₑ z : A) (ht : E[Γ] ⊢ A ≡ T typ) :
    E[Γ] ⊢ a ⇓ᵥ .ne z : T := by
  have hw := he.whne
  cases h with
  | ne =>
    cases hc with
    | ne _ _ _ hn =>
      exact .ne (.ne hn) (by intro _ _ h; subst T; cases hn)
        (by intros; subst T; cases hn) hw he ht (by intros; subst T; cases hn)
  | quot =>
    cases hc
    exact .ne .quot nofun nofun hw he ht nofun
  | ind hs =>
    cases hc
    exact .ne .ind nofun (by intros; cases ‹Expr.ind .. = _›; apply hs)
      hw he ht nofun

theorem NeutralTerms.readback (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (hx : Rigid x) (ht : E[Γ] ⊢ A ⇓ x : .sort u)
    (ha : E[Γ] ⊢ a : A) (hn : NeutralTerms E Γ a) : ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have .intro hh hz := hn
  exact hh.readback hE hΓ hu ht ha fun ct hb =>
    ⟨_, hx.canonical ct hz (Defeq.uniqTy hE hΓ (hz.typed hE hΓ) hb)⟩

theorem NeutralTerms.form (hu : u ≠ .zero)
    (hx : Rigid x) (ht : E[Γ] ⊢ A ⇓ x : .sort u)
    (ha : E[Γ] ⊢ a ⇓ y : A) (hne : NeutralTerms E Γ a) :
    ∃ z, y = .ne z := by
  have .intro hh hn := hne
  have hw := hn.whne
  have ⟨_, hc, _, hy⟩ := hh.canonical hu ht ha
  cases hy with
  | ne => exact ⟨_, rfl⟩
  | lam => cases hc with
    | pi => cases hx
    | ne _ _ _ h => cases h
  | eta h => cases hc with
    | ind => cases hx with
      | ind hs => exact (hs _ h).elim
    | ne _ _ _ h => cases h
  | _ => cases hw

variable {k : Nat} {P : Candidates ζ ℓ n}

private structure Readback {ζ : Sigs} {E : Env ζ} (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (P : Candidates ζ ℓ n) : Prop where
  reify : ∀ {a}, P a → ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A
  reflect : ∀ {a z}, E[Γ] ⊢ a ⇓ₙₑ z : A → P a

private theorem Readback.terms (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hr : ∀ {a}, Terms E Γ A P a → ∃ y : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ y : A)
    (hf : ∀ {a z}, E[Γ] ⊢ a ⇓ₙₑ z : A → P a) :
    Readback (E := E) Γ A (Terms E Γ A P) :=
  ⟨hr, fun ha => ⟨ha.typed hE hΓ, hf ha⟩⟩

variable (hE : EnvWF E)
include hE

private theorem Layer.readback (h : Layer E k (Normalisation.below E k) Γ u A P)
    (hΓ : E[Γ] ⊢ ok) : Readback (E := E) Γ A P := by
  induction h using Layer.rec
    (motive_2 := fun Γ u A x P _ => E[Γ] ⊢ ok → E[Γ] ⊢ A ⇓ x : .sort u →
      Readback Γ A (Terms E Γ A P))
    (motive_3 := fun {_} _ _ {_} _ {_} _ _ _ => True)
  case nil | snoc => trivial
  case intro ht _ ih => exact ih hΓ ht
  case proof hΓ ht => exact .terms hE hΓ (fun ha => ⟨_, .of_proof ha.typed ht⟩) (fun _ => trivial)
  case neutral hu hΓ ht =>
    exact .terms hE hΓ (fun ha => ha.rel.readback hE hΓ hu .ne ht ha.typed) fun ha => ha.neutral
  case quot hΓ ht =>
    refine .terms hE hΓ (fun ha => ?_) fun ha => .neutral ha.neutral
    cases ha.rel with
    | neutral hn => exact hn.readback hE hΓ (Level.max_one_ne_zero _) .quot ht ha.typed
    | mk hh hα hr hb =>
      refine hh.readback hE hΓ (Level.max_one_ne_zero _) ht ha.typed ?_
      intro T ct hm
      cases ct
      exact ⟨_, .quotMk hα hr hb hm⟩
  case ind Γ ι η s ls ps is A W _ hu _ _ _ hr _ _ hΓ ht =>
    refine .terms hE hΓ (fun {a} ha => ?_) fun ha => .neutral ha.heads ht ha
    by_cases hs : ∃ c, (E.get η).block.IsStructure s c
    · have ⟨c, hs⟩ := hs
      simpa using (hr hs).atExt (.id hΓ)
        ⟨ha.typed.substitution (Embedding.id hΓ).typed, ha.rel.map (.id hΓ)⟩
    have hs := not_exists.mp hs
    cases ha.rel with
    | neutral hh _ hn =>
      exact NeutralTerms.readback hE hΓ hu (.ind hs) ht ha.typed (.intro hh hn)
    | ctor hh hp hf hr =>
      refine hh.readback hE hΓ hu ht ha.typed ?_
      intro T ct hm
      cases ct
      exact ⟨_, .ctor hu hs hm hp hf hr⟩
  case sort _ hs hΓ ht =>
    rw [below_eq]
    refine .terms hE hΓ (fun ha => ?_) fun ha => Reducible.neutral (ha.sort hE hΓ hs ht)
    have ⟨_, hr⟩ := ha.rel
    have ⟨_, hn⟩ := hr.typeNorm
    exact ⟨_, hn.of_sort ht⟩
  case pi n Γ u v T A B d c P Q hv hπ hd _ ihd ihc hΓ ht =>
    apply Readback.terms hE hΓ
    · intro f hf
      have hd₀ := hd (.id hΓ)
      simp only [Expr.subst_id] at hd₀
      have ⟨_, ha⟩ := hd₀.typeNorm
      obtain rfl := hπ.domain ht ha
      let hw := Embedding.wk hΓ ⟨u, ha.typed⟩
      have hx := (ihd hw hw.target).reflect (a := .var (Fin.last n)) (z := .var (Fin.last n))
        (by simpa [Expr.subst_wk] using Neutral.var (hw.target.get (Fin.last n)))
      have ⟨_, hb⟩ := (ihc hw _ hx hw.target).reify (hf.rel.app hw hx)
      have ⟨_, hh⟩ := hf.rel.head
      exact ⟨_, .eta hE hΓ hv ht hπ ha hf.typed hh (by simpa [Expr.subst_wk] using hb)⟩
    intro f z hf
    refine ⟨⟨_, hf.heads⟩, fun {_ _ _} hσ {a} ha => ?_⟩
    have ⟨_, hn⟩ := (ihd hσ hσ.target).reify ha
    have hr := (hπ.type_inv ht).1.map hσ
    rw [Expr.subst] at hr
    have ⟨_, _, _, hb, _⟩ := hr.defeq.right.forallE_ty_inv
    have he := Neutral.app (hf.map hσ) hr hn ⟨_, hb.inst_congr hn.typed⟩
    rw [Expr.inst_subst_lift] at he
    exact (ihc hσ a ha hσ.target).reflect he

theorem Layer.reify (hΓ : E[Γ] ⊢ ok)
    (h : Layer E k (Normalisation.below E k) Γ u A P) (ha : P a) :
    ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A :=
  (h.readback hE hΓ).reify ha

theorem Layer.reflect (hΓ : E[Γ] ⊢ ok) (h : Layer E k (Normalisation.below E k) Γ u A P)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : P a :=
  (h.readback hE hΓ).reflect ha

end Metalean.Normalisation

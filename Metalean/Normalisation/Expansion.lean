/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Validity
import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a a' b A A' B : Expr ζ ℓ n} {u v : Level ℓ}
  {R : Candidates ζ ℓ n} {x : Form E ℓ n .normal}

theorem NeutralTerms.expand (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A)
    (h : NeutralTerms E Γ a') :
    NeutralTerms E Γ a := by
  have .intro ha hz := h
  exact .intro (.step hs he ha) hz

theorem QuotTerms.expand {η : Head ζ .quot} {α r : Form E ℓ n .normal}
    (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A)
    (h : QuotTerms E Γ η u α r R a') : QuotTerms E Γ η u α r R a := by
  cases h with
  | neutral h => exact .neutral (h.expand hs he)
  | mk ha hd hr hb hp => exact .mk (.step hs he ha) hd hr hb hp

theorem Normalises.expandType {y : Form E ℓ n .normal} (he : E[Γ] ⊢ A ≡ A' : .sort u)
    (hs : E[Γ] ⊢ A ↝ A') (ht : E[Γ] ⊢ A' ⇓ x : .sort u)
    (ha : E[Γ] ⊢ a ⇓ y : A') : E[Γ] ⊢ a ⇓ y : A := by
  cases ha with
  | proof ha hr hc =>
    obtain rfl := ht.level_unique (hr.normal_type hc)
    exact .proof (.defeqDF he.symm ha) (.step hs he hr) hc
  | term hu hr hc ha hn =>
    obtain rfl := ht.level_unique (hr.normal_type hc)
    exact .term hu (.step hs he hr) hc ha hn

theorem Shape.expand {L : Lower ζ ℓ k} (hs : E[Γ] ⊢ A ↝ A')
    (he : E[Γ] ⊢ A ≡ A' : .sort u) (ht : E[Γ] ⊢ A' ⇓ x : .sort u)
    (h : Shape E k L Γ u A' x R) : Shape E k L Γ u A x R := by
  cases h with
  | proof => exact .proof
  | neutral hu => exact .neutral hu
  | sort hv ha => exact .sort hv (.step hs he ha)
  | pi hv ha hd hc => exact .pi hv (.step hs he ha) hd hc
  | quot ha hd => exact .quot (.step hs he ha) hd
  | ind hu hp ho hr hv =>
    refine .ind hu hp ho hr (fun h => ⟨?_⟩)
    intro m Δ σ hσ a ha
    have he := he.substitution hσ.typed
    rw [Terms.conv (.ofDefEq he)] at ha
    have ⟨_, ha⟩ := (hv h).atExt hσ ha
    exact ⟨_, Normalises.expandType he (hs.map hσ) (ht.map hσ) ha⟩

theorem Reducible.expand (hs : E[Γ] ⊢ A ↝ A') (he : E[Γ] ⊢ A ≡ A' : .sort u)
    (h : Reducible E Γ u A' R) : ∃ S, Reducible E Γ u A S := by
  have .intro ht h := h
  exact ⟨_, .intro (ht.expand hs he) (h.expand hs he ht)⟩

theorem Layer.expand (h : Layer E k (Normalisation.below E k) Γ u A R)
    (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A) (ha : R a') : R a := by
  induction h using Layer.rec
    (motive_2 := fun Γ u A x R _ => E[Γ] ⊢ A ⇓ x : .sort u →
      ∀ {a a'}, E[Γ] ⊢ a ↝ a' → E[Γ] ⊢ a ≡ a' : A → R a' → R a)
    (motive_3 := fun {_} _ _ {_} _ {_} _ _ _ => True) with
  | nil | snoc => trivial
  | intro ht _ ih => exact ⟨he.left, ih ht hs he ha.rel⟩
  | proof => trivial
  | neutral _ _ hs he ha | quot _ _ _ _ hs he ha | ind _ _ _ _ _ _ _ _ hs he ha =>
    exact ha.expand hs he
  | sort _ hsort ht hs he ha =>
    rw [below_eq] at ha ⊢
    have ⟨_, hr⟩ := ha
    exact hr.expand hs (.defeqDF (hsort.type_inv ht).1.defeq he)
  | pi _ hπ hd _ _ ih ht hs he hf =>
    have ⟨_, hh⟩ := hf.head
    refine ⟨⟨_, .step hs he hh⟩, ?_⟩
    intro m Δ σ hσ a ha
    have hπ := (hπ.type_inv ht).1.map hσ
    have happ := (Defeq.defeqDF hπ.defeq (he.substitution hσ.typed)).app ((hd hσ).typed ha)
    rw [Expr.inst_subst_lift] at happ
    exact ih hσ a ha (.app (hs.map hσ)) happ (hf.app hσ ha)

theorem Computable.expand (hs : E[Γ] ⊢ a ↝ a')
    (he : E[Γ] ⊢ a ≡ a' : A) (h : E[Γ] ⊩ a' : A) :
    E[Γ] ⊩ a : A := by
  have .intro ht ha := h
  exact .intro ht (Layer.expand ht hs he ha)

theorem Computable.expandHeads {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (f : Expr ζ ℓ n → Expr ζ ℓ n)
    (hs : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : T)
    (hc : ∀ {d e}, E[Γ] ⊢ d ↝ e → E[Γ] ⊢ d ≡ e : T → E[Γ] ⊢ e ≡ b : T →
      E[Γ] ⊢ f d ↝ f e ∧ E[Γ] ⊢ f d ≡ f e : A)
    (h : E[Γ] ⊩ f b : A) : E[Γ] ⊩ f a : A := by
  induction hs with
  | refl => exact h
  | step hs he hr ih =>
    have he := he.retype hE hΓ ha
    have ⟨hs, hd⟩ := hc hs he (hr.here hE hΓ he.right).defeq
    exact (ih he.right hc h).expand hs hd

variable (hE : EnvWF E)
include hE

theorem Computable.lam {B e : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (hd : E[Γ] ⊩ A : .sort u)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ a, E[Δ] ⊩ a : A.subst σ →
      E[Δ] ⊩ B.subst (σ.extend a) : .sort v ∧
      E[Δ] ⊩ e.subst (σ.extend a) : B.subst (σ.extend a)) :
    E[Γ] ⊩ .forallE A B : .sort (.imax u v) ∧
    E[Γ] ⊩ .lam A e : .forallE A B := by
  have ht := Computable.forallE (B := B) hE hΓ hd fun hσ a ha => (he hσ a ha).1
  refine ⟨ht, ?_⟩
  let hw := Embedding.wk hΓ ⟨_, hd.typed⟩
  have ⟨hc, hb⟩ := he hw (.var (Fin.last n)) (by simpa [Expr.subst_wk] using Computable.last hE hΓ hd)
  simp only [Subst.extend_wk, Expr.subst_id] at hc hb
  have hl := Defeq.lamDF hd.typed hc.typed hc.typed hb.typed hb.typed
  by_cases hz : v = .zero
  · rw [(Level.imax_eq_zero_iff u v).mpr hz] at ht
    exact .of_proof hE hΓ ht hl
  have hπ := DataType.intro ((Level.imax_eq_zero_iff u v).not.mpr hz) ht
  rw [(hπ.pi_inv hE hΓ).2.2]
  refine ⟨hl, ⟨_, .refl .lam⟩, ?_⟩
  intro m Δ σ hσ a ha
  have hβ := (hb.typed.substitution (hσ.typed.lift ⟨_, hd.typed⟩)).beta_inst ha.typed
  rw [← Expr.inst_subst_lift]
  exact Computable.expand .beta hβ (by simpa [Expr.inst_subst_lift] using (he hσ a ha).2)

namespace Valid

theorem of_proof (he : E[Γ] ⊢ a : A) (ht : E[Γ] ⊨ A : .prop) : E[Γ] ⊨ a : A :=
  ⟨fun w => .of_proof hE w.target (ht.subst w) (he.substitution w.typed)⟩

theorem lam {e C : Expr ζ ℓ (n + 1)}
    (hd : E[Γ] ⊨ A : .sort u) (hc : E[Γ.snoc A] ⊨ C : .sort v)
    (he : E[Γ.snoc A] ⊨ e : C) :
    E[Γ] ⊨ .lam A e : .forallE A C := by
  refine ⟨fun w => (Computable.lam (v := v) hE w.target (hd.subst w) ?_).2⟩
  intro l Θ ρ hρ a ha
  rw [Expr.subst_subst] at ha
  have wa := (w.map hρ).snoc ha
  simpa using And.intro (hc.subst wa) (he.subst wa)

theorem eta {f : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)}
    (hd : E[Γ] ⊨ A : .sort u) (hc : E[Γ.snoc A] ⊨ C : .sort v)
    (hf : E[Γ] ⊨ f : .forallE A C) :
    E[Γ] ⊨ .lam A (.app f.wk (.var (Fin.last n))) : .forallE A C := by
  apply hd.lam hE hc
  constructor
  intro m Δ σ w
  rw [← Subst.extend_wk_comp σ] at w ⊢
  have ⟨w', ha⟩ := w.of_snoc
  have ht := hc.subst w
  rw [← Expr.inst_subst_lift _ C] at ht
  simpa [Expr.inst_subst_lift, Expr.wk_subst] using
    Computable.app hE w.target ((hd.forallE hE hc).subst w') ht (hf.subst w') ha

omit hE

theorem expand (he : E[Γ] ⊢ a ≡ a' : A)
    (hs : ∀ {m} (Δ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m), E[Δ] ⊢ a.subst σ ↝ a'.subst σ)
    (h : E[Γ] ⊨ a' : A) : E[Γ] ⊨ a : A :=
  ⟨fun w => (h.subst w).expand (hs _ _) (he.substitution w.typed)⟩

theorem inst {e C : Expr ζ ℓ (n + 1)} (he : E[Γ.snoc A] ⊨ e : C)
    (ha : E[Γ] ⊨ a : A) : E[Γ] ⊨ e.inst a : C.inst a := by
  refine ⟨fun w => ?_⟩
  simpa [Expr.inst_subst, Expr.inst_subst_lift] using he.subst (w.snoc (ha.subst w))

theorem zeta {e : Expr ζ ℓ (n + 1)}
    (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a : A) (hB : E[Γ] ⊢ B : .sort v)
    (he : E[Γ] ⊢ e.inst a : B) (h : E[Γ] ⊨ e.inst a : B) :
    E[Γ] ⊨ .letE A a e : B := by
  apply h.expand (.zeta hA ha hB he)
  intro m Δ σ
  rw [Expr.inst_subst]
  exact .zeta

theorem delta {η : Head ζ (.const .def k)} {ls : Fin k → Level ℓ}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u)
    (he : E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed)
    (h : E[Γ] ⊨ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed) :
    E[Γ] ⊨ .const η ls : (E.get η).constType{ls}.wkClosed := by
  apply h.expand (.delta ht he)
  intro m Δ σ
  rw [Expr.wkClosed_subst]
  exact .delta

theorem wkClosed {a A : Expr ζ ℓ 0} (h : E[.nil] ⊨ a : A) :
    E[Γ] ⊨ a.wkClosed : A.wkClosed := by
  induction Γ with
  | nil => exact h
  | snoc _ C ih => exact ih.wk C

theorem constDef {η : Head ζ (.const .def k)} {ls : Fin k → Level ℓ} (hE : EnvWF E)
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u)
    (h : E[.nil] ⊨ (E.get η).defValue{ls} : (E.get η).constType{ls}) :
    E[Γ] ⊨ .const η ls : (E.get η).constType{ls}.wkClosed :=
  h.wkClosed.delta ht (h.typed hE .nil).wkClosed

end Valid

end Metalean.Normalisation

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Recursor
import Metalean.Typing.Inductive
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u v : Level ℓ} {a b : Expr ζ ℓ n}

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}

section

variable {A T : Expr ζ ℓ n}

theorem Computable.expandHeads (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (f : Expr ζ ℓ n → Expr ζ ℓ n)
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

theorem Computable.expandRecr (hE : EnvWF E) {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hl : (E.get η).block.LargeElim)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hm : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hc : ∀ t j, E[Γ] ⊢ cs t j : (E.get η).block.caseFnType η ls ps ms t j)
    (hj : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hs : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : .ind η s ls ps is)
    (h : E[Γ] ⊩ .recr η s ls u ps ms cs is b : Inductive.motiveResult (ms s) is b) :
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is b := by
  refine h.expandHeads hE hΓ (Expr.recr η s ls u ps ms cs is) hs ha ?_
  intro d e hs he hb
  exact ⟨.recr hz hs, .defeqDF
    (Inductive.motiveResult_congr (hm s) hj (he.trans hb)) (.recr (.inl hl) hp hm hc hj he)⟩

end

theorem Computable.heads (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (ha : E[Γ] ⊩ a : .ind η s ls ps is)
    (hh : E[Γ] ⊢ a ↠ b) :
    E[Γ] ⊩ b : .ind η s ls ps is := by
  have .intro hr ha := ha
  obtain ⟨_, _, _, _, rfl⟩ := hr.ind_inv hz
  exact .intro hr ⟨(hh.here hE hΓ ha.typed).defeq.right, ha.rel.heads hh⟩

variable {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  (w : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
    (Inductive.recrSubst ps ms cs is a))

include w

theorem ComputableSubst.recrAt {t : Fin ι.nsorts} {js : Fin (ι.nindices t) → Expr ζ ℓ n}
    (hj : ∀ i, let D := (E.get η).block
      E[Γ] ⊩ js i : D.indexType ls t ps js i)
    (hb : E[Γ] ⊩ b : .ind η t ls ps js) :
    ComputableSubst E ((E.get η).block.recrTele η t ls u) Γ
      (Inductive.recrSubst ps ms cs js b) := by
  have ⟨hp, hm, hc, _, _⟩ := w.recrArgs
  exact ⟨w.target, Inductive.forall_recrSubst (motive := fun _ a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (ms₂ := ms) (mins₂ := cs) (is₂ := js) (maj₂ := b) hp hm hc hj hb⟩

theorem ComputableSubst.recrMapAt {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    {t : Fin ι.nsorts} {js : Fin (ι.nindices t) → Expr ζ ℓ m} {b : Expr ζ ℓ m}
    (hσ : Embedding E Γ Δ σ)
    (hj : ∀ i, let D := (E.get η).block
      E[Δ] ⊩ js i : D.indexType ls t (fun p => (ps p).subst σ) js i)
    (hb : E[Δ] ⊩ b : .ind η t ls (fun p => (ps p).subst σ) js) :
    ComputableSubst E ((E.get η).block.recrTele η t ls u) Δ
      (Inductive.recrSubst (fun p => (ps p).subst σ) (fun s => (ms s).subst σ)
        (fun s c => (cs s c).subst σ) js b) := by
  have w := w.map hσ
  rw [Inductive.recrSubst_comp] at w
  exact w.recrAt hj hb

theorem Computable.recrOfHeads (hE : EnvWF E)
    (hl : (E.get η).block.LargeElim) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hh : E[Γ] ⊢ a ↠ b)
    (h : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
      (Inductive.recrSubst ps ms cs is b) →
      E[Γ] ⊩ .recr η s ls u ps ms cs is b : Inductive.motiveResult (ms s) is b) :
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  have hΓ := w.target
  have ⟨hp, hm, hc, hj, ha⟩ := w.recrArgs
  have he := h (w.recrAt hj (ha.heads hE hΓ hz hh))
  exact (he.expandRecr hE hΓ hl hz (fun p => (hp p).typed) (fun t => (hm t).typed)
    (fun t c => (hc t c).typed) (fun i => (hj i).typed) hh ha.typed).conv hE hΓ
    (w.recrResult hE) (w.recrTyped hE (.inl hl))

end Metalean.Normalisation

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Iota
public import Metalean.Normalisation.Join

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

theorem Neutral.projection {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {is : Subst ζ ℓ (ι.nindices s) n}
    {a : Expr ζ ℓ n} {z : Form E ℓ n .neutral}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get b.head).block.Projection E s c)
    (f : (ι.ctors s c).Field)
    (ht : E[Γ] ⊢ A ↠ b.ind s is : .sort u) (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ .proj f.index a ⇓ₙₑ .proj f.index z : h.projectionType E b f a := by
  rw [h.indices_eq is] at ht
  have ⟨hp, hi, _⟩ := Defeq.ind_typed (a := b) hE hΓ ht.defeq.right
  have hd := h.projection_hasType hE (.id hΓ) f hp hi (.defeqDF ht.defeq (ha.typed hE hΓ))
  cases b
  exact .proj h rfl ha ht hd.regular

structure Readback (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (P : Candidates ζ ℓ n) : Prop where
  reify : ∀ {a}, P a → ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A
  reflect : ∀ {a z}, E[Γ] ⊢ a ⇓ₙₑ z : A → P a

end Metalean.Normalisation

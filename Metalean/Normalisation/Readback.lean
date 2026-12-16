/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Stability
import Metalean.Typing.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A T f f₀ : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u v : Level ℓ}
  {d : Form E ℓ n .normal} {c f' : Form E ℓ (n + 1) .normal}

theorem Heads.readback {a b : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (ht : E[Γ] ⊢ A ⇓ d : .sort u) (ha : E[Γ] ⊢ a : A) (hh : E[Γ] ⊢ a ↠ b)
    (hc : ∀ {T}, E[Γ] ⊢ T ⇓ᵥ d : .sort u → E[Γ] ⊢ b : T →
      ∃ y, E[Γ] ⊢ b ⇓ᵥ y : T) :
    ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have ⟨_, et, ct⟩ := ht.type_inv
  have hb := (hh.here hE hΓ ha).conv (.ofDefEq et.defeq)
  have ⟨_, hy⟩ := hc ct hb.defeq.right
  exact ⟨_, .term hu et ct hb hy⟩

theorem Heads.type_inv (h : E[Γ] ⊢ f ↠ f₀)
    (hf : E[Γ] ⊢ f ⇓ d : .sort u) :
    (E[Γ] ⊢ f ↠ f₀ : .sort u) ∧ E[Γ] ⊢ f₀ ⇓ᵥ d : .sort u := by
  have ⟨_, hr, hc⟩ := hf.type_inv
  obtain rfl := reduct_unique hr.reduct.1 hr.reduct.2 h.reduct.1 h.reduct.2
  exact ⟨hr, hc⟩

theorem Normalises.eta (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hv : v ≠ .zero)
    (ht : E[Γ] ⊢ T ⇓ .forallE d c : .sort (.imax u v))
    (hπ : E[Γ] ⊢ T ↠ .forallE A B) (hd : E[Γ] ⊢ A ⇓ d : .sort u)
    (hf : E[Γ] ⊢ f : T) (hf₀ : E[Γ] ⊢ f ↠ f₀)
    (hb : E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ⇓ f' : B) :
    E[Γ] ⊢ f ⇓ .lam d f' : T := by
  have hA : E[Γ] ⊢ A typ := ⟨u, hd.typed⟩
  have ⟨et, ct⟩ := hπ.type_inv ht
  have hu := (Level.imax_eq_zero_iff u v).not.mpr hv
  have ef := (hf₀.here hE hΓ hf).conv (.ofDefEq et.defeq)
  have hw := ef.defeq.right.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  have ha := hw.app (CtxWF.varLast (hΓ.snoc hA))
  rw [Expr.inst_wkFrom_last] at ha
  have hs := (hf₀.map (.wk hΓ hA)).reduct.1
  simp only [Expr.subst_wk] at hs
  refine .term hu et ct ef (.lam ef.defeq.right ef.reduct.2 hd (hb.tail ?_ ha))
  exact hs.lift (fun g => Expr.app g (.var (Fin.last n))) (fun _ _ => Step.app)

theorem Heads.domain {d' : Form E ℓ n .normal}
    (hπ : E[Γ] ⊢ T ↠ .forallE A B)
    (ht : E[Γ] ⊢ T ⇓ .forallE d c : .sort (.imax u v))
    (hd : E[Γ] ⊢ A ⇓ d' : .sort u) : d = d' := by
  have hc := (hπ.type_inv ht).2
  generalize Level.imax u v = w at hc
  cases hc with
  | pi ha =>
    obtain rfl := ha.level_unique hd
    exact ha.unique hd

end Metalean.Normalisation

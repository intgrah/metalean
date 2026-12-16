/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Telescope
public import Metalean.Normalisation.Inductive.Model.FieldBounds
public import Metalean.Typing.Env.Defs
import Metalean.Injectivity.Inversion

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p k : Nat}

theorem Initial.valid {Ξ : Ctx ζ ℓ m (m + p)} {Δ : Ctx ζ ℓ m n}
    {Θ : Ctx ζ ℓ 0 m} (h : Initial Ξ Δ)
    (hv : E[Θ ++ Δ] ⊨ ok) : E[Θ ++ Ξ] ⊨ ok := by
  induction h with
  | refl => exact hv
  | snoc _ ih =>
    have .snoc hv _ := hv
    exact ih hv

variable {Γ : Ctx ζ ℓ 0 n} {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)} {σ : Subst ζ ℓ m n}

theorem ValidCtx.domains (hE : EnvWF E) (ht : TeleWF E (fun u => rank u ≤ k) Θ Ξ)
    (h : E[Θ ++ Ξ] ⊨ ok) (wf : ComputableSubst E Θ Γ σ) :
    Domains E k (Normalisation.below E k) Γ k σ Ξ
      (fun xs => ComputableSubst E (Θ ++ Ξ) Γ (Fin.append σ xs)) := by
  induction Ξ using Tele.addInduction with
  | nil => exact .nil fun _ => by simpa using wf
  | snoc p Ξ A ih =>
    have .snoc ht hb := ht
    have .snoc h ha := h
    have ⟨u, hu, hA⟩ := hb
    refine .snoc (Q := fun xs => Computable E Γ (A.subst (Fin.append σ xs))) hu (ih ht h) ?_ ?_
    · intro xs w
      have hA := hA.substitution w.typed
      have hr := ha.subst w
      obtain rfl := (Defeq.uniqTy hE w.target hA hr.typed).sort_inj hE w.target
      exact (hr.decode hE w.target).mono hu
    intro xs a
    rw [Fin.append_snoc, ← Subst.extend]
    exact ⟨fun w => w.of_snoc, fun ⟨w, ha⟩ => w.snoc ha⟩

variable {ι : IndSig} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {Δ : Ctx ζ ℓ 0 m}

def FieldDomains.ofParams (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (D : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) :
    FieldDomains E Γ ι where
  ordinary := fun {_ Δ σ} _ s c fs =>
    let ρ := Subst.comp ps σ
    ComputableSubst E (D.params{ls} ++ (D.ctors s c).ordinaryTele{ls}) Δ
      (Fin.append ρ fs)
  recursive := fun {_ Δ σ} _ s c fs _ {_} Ξ xs =>
    let C := D.ctors s c
    let ρ := Fin.append (Subst.comp ps σ) fs
    ComputableSubst E ((D.params ++ C.ordinaryTele){ls} ++ Ξ) Δ
      (Fin.append ρ xs)

@[simp] theorem FieldDomains.ofParams_map {σ : Subst ζ ℓ n m}
    (hσ : Embedding E Γ Δ σ) (D : Inductive ζ ι) :
    (FieldDomains.ofParams E Γ D ls ps).map hσ =
      FieldDomains.ofParams E Δ D ls (Subst.comp ps σ) := by
  simp [FieldDomains.map, FieldDomains.ofParams, Subst.comp_assoc]

end Metalean.Normalisation

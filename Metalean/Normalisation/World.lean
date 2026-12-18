/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax
public import Metalean.Typing.Telescope
public import Mathlib.Data.Set.Image

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m p}
  {A : Expr ζ ℓ n}

structure Extension (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) where
  index (i : Var n) : Var m
  inj : Function.Injective index
  var : ∀ i, σ i = .var (index i)
  typed : E[Δ] ⊢ σ ⊣ Γ
  target : E[Δ] ⊢ ok

namespace Extension

instance : Subsingleton (Extension E Γ Δ σ) where
  allEq h₁ h₂ := by
    have hi : h₁.index = h₂.index :=
      funext fun i => Expr.var.inj ((h₁.var i).symm.trans (h₂.var i))
    cases h₁
    cases h₂
    cases hi
    rfl

def id (hΓ : E[Γ] ⊢ ok) : Extension E Γ Γ Subst.id :=
  ⟨Ren.id, Function.injective_id, fun _ => rfl, .id hΓ, hΓ⟩

@[simp] theorem rename_id {Δ : Ctx ζ ℓ 0 n} {k} (h : Extension E Γ Δ Subst.id)
    (x : Form E ℓ n k) : x.rename h.index = x := by
  have hi : h.index = Ren.id := funext fun i => Expr.var.inj (h.var i).symm
  simp [hi]

def wk (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A typ) : Extension E Γ (Γ.snoc A) Subst.wk :=
  ⟨Fin.castSucc, Fin.castSucc_injective _, fun _ => rfl, .wk A hΓ, .snoc hΓ hA⟩

def comp (hσ : Extension E Γ Δ σ) (hτ : Extension E Δ Θ τ) :
    Extension E Γ Θ (σ.comp τ) where
  index := Ren.comp hτ.index hσ.index
  inj := hτ.inj.comp hσ.inj
  var := fun i => by rw [Subst.comp, hσ.var]; exact hτ.var _
  typed := SubstWF.comp hσ.typed hτ.typed
  target := hτ.target

@[simp] theorem rename_comp {k} (hσ : Extension E Γ Δ σ) (hτ : Extension E Δ Θ τ)
    (x : Form E ℓ n k) :
    x.rename (hσ.comp hτ).index = (x.rename hσ.index).rename hτ.index :=
  (x.rename_rename hτ.index hσ.index).symm

def snoc {D : Expr ζ ℓ m} (hσ : Extension E Γ Δ σ)
    (h : E[Δ] ⊢ A.subst σ ≡ D typ) :
    Extension E (Γ.snoc A) (Δ.snoc D) σ.lift where
  index := Ren.lift hσ.index
  inj := lift_injective hσ.inj
  var := fun i => by
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [hσ.var]
  typed := .snocConv h fun i => by
    cases i using Fin.lastCases with
    | last => simpa using CtxWF.varLast (hσ.target.snoc h.left)
    | cast i => simpa using (hσ.typed i).wk (A.subst σ)
  target := .snoc hσ.target h.right

def liftN {k : Nat} (hσ : Extension E Γ Δ σ) (Ξ : Ctx ζ ℓ n (n + k))
    (hΞ : E[Δ ++ Ξ.substN σ k] ⊢ ok) :
    Extension E (Γ ++ Ξ) (Δ ++ Ξ.substN σ k) (σ.liftN k) where
  index := Ren.liftN hσ.index k
  inj := liftN_injective hσ.inj k
  var := fun i => congrFun ((congrArg (Subst.liftN · k) (funext hσ.var)).trans
    (Subst.liftN_vars hσ.index k)) i
  typed := by
    induction Ξ using Tele.addInduction with
    | nil => exact hσ.typed
    | snoc k Ξ t ih =>
      have .snoc hΔ ht := hΞ
      intro v
      cases v using Fin.lastCases with
      | last => simpa [Subst.liftN, Ctx.substN] using! CtxWF.varLast hΞ
      | cast v => simpa [Subst.liftN, Ctx.substN] using! (ih hΔ v).wk (t.subst (σ.liftN k))
  target := hΞ

def conv {Δ' : Ctx ζ ℓ 0 m} (hσ : Extension E Γ Δ σ)
    (hΔ : E[Δ'] ⊢ ok) (h : E[Δ'] ⊢ Subst.id ⊣ Δ) : Extension E Γ Δ' σ where
  index := hσ.index
  inj := hσ.inj
  var := hσ.var
  typed := by simpa using hσ.typed.comp h
  target := hΔ

end Extension

structure Embedding (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) extends Extension E Γ Δ σ where
  get : ∀ i, Δ.get (index i) = (Γ.get i).subst σ

namespace Embedding

theorem renames (hσ : Embedding E Γ Δ σ) : Subst.Renames Γ Δ σ :=
  fun i => ⟨hσ.index i, hσ.var i, hσ.get i⟩

instance : Subsingleton (Embedding E Γ Δ σ) where
  allEq h₁ h₂ := by
    have he := Subsingleton.elim h₁.toExtension h₂.toExtension
    cases h₁
    cases h₂
    cases he
    rfl

def id (hΓ : E[Γ] ⊢ ok) : Embedding E Γ Γ Subst.id :=
  ⟨.id hΓ, fun i => by simp [Extension.id, Ren.id]⟩

def comp (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    Embedding E Γ Θ (σ.comp τ) :=
  ⟨hσ.toExtension.comp hτ.toExtension, fun i => by
    simp [Extension.comp, Ren.comp, hτ.get, hσ.get]⟩

@[simp] theorem toExtension_comp (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    (hσ.comp hτ).toExtension = hσ.toExtension.comp hτ.toExtension :=
  rfl

def wk (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A typ) :
    Embedding E Γ (Γ.snoc A) Subst.wk :=
  ⟨.wk hΓ hA, fun i => by simp [Extension.wk, Expr.subst_wk]⟩

def wkN {k : Nat} {Ξ : Ctx ζ ℓ n (n + k)} (h : E[Γ ++ Ξ] ⊢ ok) :
    Embedding E Γ (Γ ++ Ξ) (Subst.wkN k) where
  index := Fin.castAdd k
  inj := Fin.castAdd_injective n k
  var _ := rfl
  typed := fun i => by
    have hv := h.var (i.castAdd k)
    rw [Ctx.get_append, Expr.wkN_eq_subst] at hv
    exact hv
  target := h
  get := fun i => (Ctx.get_append Γ Ξ i).trans ((Γ.get i).wkN_eq_subst k)

def snoc (hσ : Embedding E Γ Δ σ) (hA : E[Γ] ⊢ A typ) :
    Embedding E (Γ.snoc A) (Δ.snoc (A.subst σ)) σ.lift := by
  refine ⟨hσ.toExtension.snoc (hA.substitution hσ.typed).typeEq, fun i => ?_⟩
  cases i using Fin.lastCases <;> simp [Extension.snoc, hσ.get]

def liftN {k : Nat} {Ξ : Ctx ζ ℓ n (n + k)} (hσ : Embedding E Γ Δ σ)
    (h : E[Γ ++ Ξ] ⊢ ok) :
    Embedding E (Γ ++ Ξ) (Δ ++ Ξ.substN σ k) (σ.liftN k) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Ξ t ih => exact (ih h.init).snoc h.last

end Embedding

end Metalean.Normalisation

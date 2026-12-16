/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Denotation
public import Metalean.Typing.Telescope
public import Mathlib.Data.Set.Image

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m p}
  {A B : Expr ζ ℓ n} {u : Level ℓ} {x : Form E ℓ n .normal}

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

def snocConv (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ) :
    Extension E (Γ.snoc A) (Γ.snoc B) Subst.id :=
  ⟨Ren.id, Function.injective_id, fun _ => rfl,
    .snocConv he (.id (.snoc hΓ he.left)), .snoc hΓ he.right⟩

def snocDenote {Δ : Ctx ζ ℓ 0 n} (h : Extension E Γ Δ Subst.id)
    (hA : E[Γ] ⊢ A typ) (hd : Represents Γ A (.sort u) x) :
    Extension E (Γ.snoc A) (Δ.snoc (x.denote Δ)) Subst.id :=
  ⟨Ren.id, Function.injective_id, fun _ => rfl,
    hd.snoc hA h.typed, h.target.snoc ⟨_, (hd.sound h.typed).right⟩⟩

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

def drop {σ : Subst ζ ℓ (n + 1) m} (hσ : Extension E (Γ.snoc A) Δ σ) :
    Extension E Γ Δ (Subst.wk.comp σ) where
  index i := hσ.index i.castSucc
  inj := hσ.inj.comp (Fin.castSucc_injective _)
  var := fun i => hσ.var i.castSucc
  typed := SubstEq.wk_comp hσ.typed
  target := hσ.target

def snoc {D : Expr ζ ℓ m} (hσ : Extension E Γ Δ σ) (hA : E[Γ] ⊢ A typ)
    (h : E[Δ] ⊢ A.subst σ ≡ D typ) :
    Extension E (Γ.snoc A) (Δ.snoc D) σ.lift where
  index := Ren.lift hσ.index
  inj := lift_injective hσ.inj
  var := fun i => by
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [hσ.var]
  typed := .snocConv h (SubstEq.lift hA hσ.typed)
  target := .snoc hσ.target h.right

theorem subst_injective (hσ : Extension E Γ Δ σ) : Function.Injective (Expr.subst σ) := by
  intro a b he
  let τ : Subst ζ ℓ m n := Function.extend hσ.index Subst.id (fun _ => a)
  have hc : σ.comp τ = Subst.id := by
    funext i
    rw [Subst.comp, hσ.var, Expr.subst]
    exact hσ.inj.extend_apply Subst.id (fun _ => a) i
  simpa [hc] using congrArg (Expr.subst τ) he

end Extension

structure Embedding (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) extends Extension E Γ Δ σ where
  get : ∀ i, Δ.get (index i) = (Γ.get i).subst σ

namespace Embedding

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

@[simp] theorem toExtension_comp {p} {Θ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p}
    (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    (hσ.comp hτ).toExtension = hσ.toExtension.comp hτ.toExtension :=
  rfl

def wk (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A typ) :
    Embedding E Γ (Γ.snoc A) Subst.wk :=
  ⟨.wk hΓ hA, fun i => by simp [Extension.wk, Expr.subst_wk]⟩

def snoc (hσ : Embedding E Γ Δ σ) (hA : E[Γ] ⊢ A typ) :
    Embedding E (Γ.snoc A) (Δ.snoc (A.subst σ)) σ.lift := by
  refine ⟨hσ.toExtension.snoc hA (hA.substitution hσ.typed).typeEq, fun i => ?_⟩
  cases i using Fin.lastCases <;> simp [Extension.snoc, hσ.get]

end Embedding

end Metalean.Normalisation

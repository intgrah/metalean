/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.TypeEq

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat}

/-- An interpretation assigns semantic equality judgements to terms and to choices. -/
structure Interpretation (E : Env ζ) (ℓ : Nat) where
  /-- `E[Γ] ⊨[M] a ≡ b : A` means that `a` and `b` are semantically equal at `A`. -/
  termEq : ∀ {n}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop
  /-- The choices agree in the interpretation of the two eliminators. -/
  choiceEq : ∀ {n}, Ctx ζ ℓ 0 n → ∀ {ι : IndSig}, Eliminator ζ ℓ n ι →
    Eliminator ζ ℓ n ι → ∀ {d : FieldSig ι.toIndArity}, PosField ζ ℓ n d →
    PosField ζ ℓ n d → FieldElim ζ ℓ n d → FieldElim ζ ℓ n d → Prop

namespace Interpretation

variable (M : Interpretation E ℓ) {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n}

/-- `E[Γ] ⊨[M] a : A` is the diagonal judgement `E[Γ] ⊨[M] a ≡ a : A`. -/
def term (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Prop :=
  M.termEq Γ a a A

/-- `E[Γ] ⊨[M] A typ` means that `A` is valid at some sort. -/
def type (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) : Prop :=
  ∃ u, M.term Γ A (.sort u)

/-- `E[Γ] ⊨[M] A ≡ B typ` is a nonempty chain of valid equalities at possibly different sorts. -/
def typeEq (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  Relation.TransGen fun A B => ∃ u, M.termEq Γ A B (.sort u)

/--
`E[Γ] ⊨[M] ok` means that each declaration of `Γ` has a valid type in the preceding context.
-/
def context (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Γ.Forall fun Γ A => M.type Γ A

/-- `E[Δ] ⊨[M] σ ⊣ Γ` assigns each variable of `Γ` a valid term in `Δ` at its substituted type. -/
def substitution (Δ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  ∀ i, M.term Δ (σ i) ((Γ.get i).subst σ)

@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨[" M "] " a:51 " ≡ " b:51 " : " A:lead =>
    termEq (E := E) M Γ a b A
@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨[" M "] " a:51 " : " A:lead =>
    term (E := E) M Γ a A
@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨[" M "] " A:51 " ≡ " B:51 " typ" =>
    typeEq (E := E) M Γ A B
@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨[" M "] " A:51 " typ" => type (E := E) M Γ A
@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨[" M "] " "ok" => context (E := E) M Γ
@[inherit_doc] scoped notation:65 E "[" Δ "]" " ⊨[" M "] " σ:51 " ⊣ " Γ:51 =>
    substitution (E := E) M Δ σ Γ

@[inherit_doc] scoped notation:65
  E "[" Γ "]" " ⊨[" M "] " "[" F₁ "; " fd₁ "] " q₁:66 " ≡ " "[" F₂ "; " fd₂ "] " q₂:66 =>
  choiceEq (M : Interpretation E _) Γ F₁ F₂ fd₁ fd₂ q₁ q₂

def holds {n} {Γ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ n} (_ : E[Γ] ⊢ a ≡ b : A) : Prop :=
  M.termEq Γ a b A

def holdsChoice {n} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {f₁ f₂ : PosField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d}
    (_ : E[Γ] ⊢ [F₁; f₁] q₁ ≡ [F₂; f₂] q₂) : Prop :=
  E[Γ] ⊨[M] [F₁; f₁] q₁ ≡ [F₂; f₂] q₂

/-- Every derivable term equality is valid in `M`. -/
def Sound : Prop :=
  ∀ ⦃n⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃a b A : Expr ζ ℓ n⦄,
  E[Γ] ⊢ a ≡ b : A →
  E[Γ] ⊨[M] a ≡ b : A

namespace Sound

variable {M} (h : M.Sound)
include h

theorem term :
    E[Γ] ⊢ a : A →
    E[Γ] ⊨[M] a : A :=
  fun ht => h ht

theorem type :
    E[Γ] ⊢ A typ →
    E[Γ] ⊨[M] A typ :=
  fun ⟨u, hu⟩ => ⟨u, h.term hu⟩

theorem typeEq :
    E[Γ] ⊢ A ≡ B typ →
    E[Γ] ⊨[M] A ≡ B typ :=
  Relation.TransGen.mono (fun _ _ ⟨u, hu⟩ => ⟨u, h hu⟩) _ _

theorem context :
    E[Γ] ⊢ ok →
    E[Γ] ⊨[M] ok :=
  Tele.Forall.mono fun _ ht => h.type ht

theorem substitution {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} :
    E[Δ] ⊢ σ ⊣ Γ →
    E[Δ] ⊨[M] σ ⊣ Γ :=
  fun hσ i => h.term (hσ i)

end Sound

end Interpretation

end Metalean

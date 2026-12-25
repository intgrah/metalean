/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Ctx

@[expose] public section

namespace Metalean

variable {ζ : Sigs}
  {ℓ n m cut cutPos d a b k nsorts nparams nfields : Nat}
  {ι : IndSig} {s : Fin ι.nsorts}

namespace Subst

def wkFrom (cut : Nat) : Subst ζ ℓ n (n + 1) := fun v => .var (Ren.wkFrom cut v)

end Subst

namespace Ctx

def wkFrom {ζ : Sigs} {ℓ a : Nat} (cut : Nat) {b : Nat} :
    Ctx ζ ℓ a b → Ctx ζ ℓ (a + 1) (b + 1)
  | .nil => .nil
  | .snoc Γ A => .snoc (wkFrom cut Γ) (A.wkFrom cut)

def insert (Γ : Ctx ζ ℓ 0 cut) (t : Expr ζ ℓ cut)
    (Δ : Ctx ζ ℓ cut n) : Ctx ζ ℓ 0 (n + 1) :=
  Γ.snoc t ++ Δ.wkFrom cut

end Ctx

namespace Expr

theorem wkFrom_eq_subst (cut : Nat) (e : Expr ζ ℓ n) :
    e.wkFrom cut = e.subst (Subst.wkFrom cut) :=
  (subst_vars _ e).symm

theorem wkN_eq_subst (e : Expr ζ ℓ n) (k : Nat) :
    e.wkN k = e.subst fun v => .var (Ren.wkN k v) := by
  simp [wkN_eq_rename]

@[simp] theorem wkFrom_var (cut : Nat) (v : Var n) :
    (Expr.var v : Expr ζ ℓ n).wkFrom cut =
      if v.val < cut then .var v.castSucc else .var v.succ := by
  simp [wkFrom, Ren.wkFrom]
  split <;> rfl

@[simp] theorem wkFrom_wkFrom (h : cut ≤ d) (e : Expr ζ ℓ n) :
    (e.wkFrom d).wkFrom cut = (e.wkFrom cut).wkFrom (d + 1) := by
  simp [wkFrom, Ren.wkFrom_comm h]

@[simp] theorem subst_wkFrom (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) :
    (e.subst σ).wkFrom cut = e.subst fun v => (σ v).wkFrom cut := by
  simp [wkFrom]
  congr 1

theorem wkClosed_of_rename {f : (n : Nat) → Expr ζ ℓ n}
    (hf : ∀ {m k : Nat} (ρ : Ren m k), (f m).rename ρ = f k) :
    (n : Nat) → (f 0).wkClosed (n := n) = f n
  | 0 => rfl
  | n + 1 => by
    rw [wkClosed, wkClosed_of_rename hf n]
    exact hf _

@[simp] theorem wkFrom_sort (l : Level ℓ) :
    (Expr.sort l : Expr ζ ℓ n).wkFrom cut = .sort l := rfl

@[simp] theorem wkFrom_lam (h : cut ≤ n) (t : Expr ζ ℓ n)
    (e' : Expr ζ ℓ (n + 1)) :
    (Expr.lam t e').wkFrom cut = Expr.lam (t.wkFrom cut) (e'.wkFrom cut) := by
  simp [wkFrom, Ren.wkFrom_lift cut h]

@[simp] theorem wkFrom_forallE (h : cut ≤ n) (t : Expr ζ ℓ n)
    (e' : Expr ζ ℓ (n + 1)) :
    (Expr.forallE t e').wkFrom cut =
      Expr.forallE (t.wkFrom cut) (e'.wkFrom cut) := by
  simp [wkFrom, Ren.wkFrom_lift cut h]

@[simp] theorem wk_wkFrom (h : cut ≤ n) (e : Expr ζ ℓ n) :
    e.wk.wkFrom cut = (e.wkFrom cut).wk :=
  wkFrom_wkFrom h e

theorem wkFrom_subst (σ : Subst ζ ℓ (m + 1) n) (e : Expr ζ ℓ m) :
    (e.wkFrom cut).subst σ =
      e.subst fun v => σ (Ren.wkFrom cut v) := by
  simp [wkFrom]
  congr 1

@[simp] theorem wkFrom_ind (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i))
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    (Expr.ind η s ls ps as is).wkFrom cutPos =
      .ind η s ls (fun i => (ps i).wkFrom cutPos)
        (fun i => (as i).rename ((Ren.wkFrom cutPos).liftN _))
        fun i => (is i).wkFrom cutPos := rfl

@[simp] theorem wkFrom_quot (η : Head ζ .init_quot) (l : Level ℓ)
    (α r : Expr ζ ℓ n) :
    (Expr.quot η l α r).wkFrom cutPos =
      .quot η l (α.wkFrom cutPos) (r.wkFrom cutPos) := rfl

end Expr

namespace Ctx

@[simp] theorem get_append (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + k))
    (v : Var n) :
    Ctx.get (v.castAdd k) (Γ ++ Δ) = (Γ.get v).wkN k := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    rw [Tele.append_snoc, Expr.wkN, ← ih]
    exact get_castSucc _ _ (v.castAdd k)

theorem get_insert (Γ₀ : Ctx ζ ℓ 0 cutPos) (t : Expr ζ ℓ cutPos)
    {n : Nat} (Δ : Ctx ζ ℓ cutPos n) (v : Var n) :
    Ctx.get (Ren.wkFrom cutPos v) (Γ₀.insert t Δ) =
      (Ctx.get v (Γ₀ ++ Δ)).wkFrom cutPos := by
  induction Δ with
  | nil => rw [Ren.wkFrom_of_lt v v.isLt]; exact get_castSucc Γ₀ t v
  | snoc Δ A ih =>
    rw [insert, Ctx.wkFrom, Tele.append_snoc, Tele.append_snoc, ← Ren.wkFrom_lift _ Δ.le]
    unfold insert at ih
    cases v using Fin.lastCases <;> simp [Expr.wk_wkFrom Δ.le, ih]

end Ctx

@[simp] theorem Expr.var_wk {ℓ n : Nat} (v : Var n) : (Expr.var v : Expr ζ ℓ n).wk =
    .var v.castSucc := by
  simp [Expr.wk, Expr.wkFrom]

end Metalean

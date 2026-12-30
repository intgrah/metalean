/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Expr

@[expose] public section

namespace Metalean.Expr

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat}

def apps {k} (η : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) : Expr ζ ℓ n :=
  Fin.foldl k (fun η i => .app η (args i)) η

@[simp] theorem apps_zero (η : Expr ζ ℓ n) (args : Fin 0 → Expr ζ ℓ n) :
    η.apps args = η :=
  Fin.foldl_zero ..

theorem apps_eq_self_of_zero (h : k = 0) (η : Expr ζ ℓ n)
    (args : Fin k → Expr ζ ℓ n) :
    η.apps args = η := by
  subst k
  rfl

theorem apps_eq_appList (f : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) :
    f.apps args = f.appList (List.ofFn args) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, Expr.appList_cons]
    exact ih _ _

theorem appList_append (f : Expr ζ ℓ n) (xs ys : List (Expr ζ ℓ n)) :
    f.appList (xs ++ ys) = (f.appList xs).appList ys :=
  List.foldl_append

theorem apps_last (η : Expr ζ ℓ n) (args : Fin (k + 1) → Expr ζ ℓ n) :
    η.apps args = (η.apps fun i => args i.castSucc).app (args (Fin.last k)) :=
  Fin.foldl_succ_last ..

theorem apps_inj {f₁ f₂ : Expr ζ ℓ n} {xs₁ xs₂ : Fin k → Expr ζ ℓ n}
    (h : f₁.apps xs₁ = f₂.apps xs₂) : f₁ = f₂ ∧ xs₁ = xs₂ := by
  induction k with
  | zero => exact ⟨h, Subsingleton.elim _ _⟩
  | succ k ih =>
    rw [apps_last, apps_last] at h
    have ⟨he, hx⟩ := Expr.app.inj h
    have ⟨hf, hs⟩ := ih he
    refine ⟨hf, funext fun i => ?_⟩
    cases i using Fin.lastCases with
    | last => exact hx
    | cast i => exact congrFun hs i

theorem apps_append (e : Expr ζ ℓ n) (args₁ : Fin k → Expr ζ ℓ n)
    (args₂ : Fin m → Expr ζ ℓ n) :
    e.apps (Fin.append args₁ args₂) = (e.apps args₁).apps args₂ := by
  simp [apps, Fin.foldl_add]

theorem apps_hom (f : Expr ζ₁ ℓ n → Expr ζ₂ ℓ' m)
    (h : ∀ e a, f (e.app a) = (f e).app (f a))
    (e : Expr ζ₁ ℓ n) (args : Fin k → Expr ζ₁ ℓ n) :
    f (e.apps args) = (f e).apps fun i => f (args i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [apps_last, apps_last, h, ih]

@[simp, map_simps] theorem map_apps (pre : ζ₁ ≤ ζ₂)
    (η : Expr ζ₁ ℓ n) (args : Fin k → Expr ζ₁ ℓ n) :
    (η.apps args).map pre =
      (η.map pre).apps fun i => (args i).map pre :=
  apps_hom (map pre) (fun _ _ => rfl) η args

@[simp, instL_simps] theorem instL_apps (ls : Param ℓ → Level ℓ')
    (η : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) :
    (η.apps args){ls} = η{ls}.apps args{ls} :=
  apps_hom (instL ls) (fun _ _ => rfl) η args

theorem applyBound_eq_apps (e : Expr ζ ℓ n) (k : Nat) :
    e.applyBound k = (e.wkN k).apps fun i : Fin k => .var (Fin.natAdd n i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [applyBound, ih, apps_hom wk (fun _ _ => rfl), apps_last]
    congr 2
    simp! [wk, wkFrom]

end Metalean.Expr

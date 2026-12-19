/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.Syntax.Inductive.Iota.Substitution

public section

namespace Metalean

open ZFSet

variable {ζ : Sigs} {ℓ n k : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {γ : Slots n} {f : ZFSet}

theorem Ctx.apps_mem (Δ : Ctx ζ ℓ n (n + k)) {xs : Slots k} {e : Expr ζ ℓ (n + k)}
    (hf : f ∈ ε[ν; γ]⟦Δ.pi e⟧)
    (hx : ∀ i, xs i ∈ ε[ν; Fin.append γ (fun j => xs (j.castLE i.isLt.le))]⟦Δ.proj i⟧) :
    Aczel.apps f xs ∈ ε[ν; Fin.append γ xs]⟦e⟧ := by
  induction Δ using Tele.addInduction with
  | nil => simpa [Ctx.pi, Aczel.apps] using hf
  | snoc k Δ t ih =>
    have hp := ih (xs := Fin.init xs) (e := .forallE t e) hf
      (fun i => by simpa [Fin.init] using hx i.castSucc)
    have hlast := hx (Fin.last k)
    rw [Ctx.proj_last] at hlast
    rw [← Fin.snoc_init_self xs, Aczel.apps_snoc, Fin.append_snoc]
    exact Aczel.app_mem hp hlast

theorem Ctx.apps_lam (Δ : Ctx ζ ℓ n (n + k)) {xs : Slots k} (e : Expr ζ ℓ (n + k))
    (hx : ∀ i, xs i ∈ ε[ν; Fin.append γ (fun j => xs (j.castLE i.isLt.le))]⟦Δ.proj i⟧) :
    Aczel.apps ε[ν; γ]⟦Δ.lam e⟧ xs = ε[ν; Fin.append γ xs]⟦e⟧ := by
  induction Δ using Tele.addInduction with
  | nil => simp [Ctx.lam, Aczel.apps]
  | snoc k Δ t ih =>
    have hp := ih (xs := Fin.init xs) (.lam t e)
      (fun i => by simpa [Fin.init] using hx i.castSucc)
    have hlast := hx (Fin.last k)
    rw [Ctx.proj_last] at hlast
    rw [← Fin.snoc_init_self xs, Aczel.apps_snoc, Fin.append_snoc, Ctx.lam, Tele.foldr_snoc]
    exact (congrArg (Aczel.app · (xs (Fin.last k))) hp).trans (Aczel.app_lam hlast)

theorem Lifting.interleave_mem (as : Fin k → Lifting ζ ℓ n) {xs ys : Slots k}
    (hx : ∀ j, xs j ∈ ε[ν; γ]⟦(as j).type⟧)
    (hy : ∀ j, ys j ∈ ε[ν; γ.snoc (xs j)]⟦(as j).predicate⟧) :
    ∀ i : Fin (2 * k), Fin.interleave xs ys i ∈
      ε[ν; Fin.append γ (fun j => Fin.interleave xs ys (j.castLE i.isLt.le))]⟦(Lifting.tele as).proj i⟧ := by
  intro i
  cases i using Fin.interleaveCases with
  | left j =>
    rw [Fin.interleave_left, Ctx.proj_eq_entry, Lifting.tele_entry_field]
    simp only [Lifting.subst]
    rw [Expr.denote_subst, Subst.denote_wkN]
    exact hx j
  | right j =>
    rw [Fin.interleave_right, Ctx.proj_eq_entry, Lifting.tele_entry_hyp]
    let zs : Slots (2 * j.val + 1) := fun p => Fin.interleave xs ys (p.castLE (by omega))
    change ys j ∈ ε[ν; Fin.append γ zs]⟦(as j).predicate.subst (Subst.wkN (2 * j.val)).lift⟧
    have hlast : zs (Fin.last (2 * j.val)) = xs j := Fin.interleave_left xs ys j
    rw [← Fin.snoc_init_self zs, Fin.append_snoc, Expr.denote_subst, Expr.denote_substLift,
      Subst.denote_wkN, hlast]
    exact hy j

theorem Lifting.apps_mem (as : Fin k → Lifting ζ ℓ n)
    {xs ys : Slots k} {e : Expr ζ ℓ (n + 2 * k)}
    (hf : f ∈ ε[ν; γ]⟦(Lifting.tele as).pi e⟧)
    (hx : ∀ j, xs j ∈ ε[ν; γ]⟦(as j).type⟧)
    (hy : ∀ j, ys j ∈ ε[ν; γ.snoc (xs j)]⟦(as j).predicate⟧) :
    Aczel.apps f (Fin.interleave xs ys) ∈ ε[ν; Fin.append γ (Fin.interleave xs ys)]⟦e⟧ :=
  Ctx.apps_mem (Lifting.tele as) hf (Lifting.interleave_mem as hx hy)

end Metalean

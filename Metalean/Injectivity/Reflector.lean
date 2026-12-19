/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Fields

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat}

variable (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

open scoped Classical in
def reflect (r : Projection ζ ℓ n) (s : Expr ζ ℓ n) (x : V ζ ℓ n) :
    Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne _ => x
  | .sort l => if l.rel then x else decodeProp E x
  | .pi A B d f => lam A (bind E Γ A fun t => .ofFun fun y =>
    let a := r t (d, y)
    r (name E Γ (B.inst t) (.app s t)) (f t a, app x t a))
  | .ind (ι := ι) b i _ f g =>
    let I := (E.get b.head).block
    if I.level{b.levels}.rel then
      if h : ∃ c, I.Projection E i c then
        let p := h.choose_spec
        let fs := fun j : Fin (ι.ctors i h.choose).nfields => Expr.proj j.val s
        let ts := fun j => name E Γ (p.projType E b j s) (fs j)
        let us := fun j => name E Γ (p.projRecursiveType E b j s)
          (.proj ((ι.ctors i h.choose).nfields + j.val) s)
        let types := fun j => f h.choose j (fun k => fs (k.castLE j.isLt.le))
        let xs := fun j => (unpack (unpack x).components).field j fun z => pack (.ne (.proj j.val z))
        let ys := fun j => (unpack (unpack x).components).recField j fun z =>
          pack (.ne (.proj ((ι.ctors i h.choose).nfields + j.val) z))
        let vs := projectField r ts types xs
        withFields E b.head i h.choose (unpack x).major
          (pack (.ctor b i h.choose ts us vs fun j => r (us j) (g h.choose j fs vs, ys j)))
      else x
    else ⊥
  | .quot .. => x
  | _ => ⊥

def next (r : Projection ζ ℓ n) (s : Expr ζ ℓ n) (c x : V ζ ℓ n) : V ζ ℓ n :=
  reflect E Γ r s x (unpack c)

@[fun_prop] theorem ωScottContinuous_next {W : Type} [OmegaCompletePartialOrder W]
    (s : Expr ζ ℓ n) {r : W → Projection ζ ℓ n} {c v : W → V ζ ℓ n}
    (hr : ωScottContinuous r) (hc : ωScottContinuous c) (hv : ωScottContinuous v) :
    ωScottContinuous fun w => next E Γ (r w) s (c w) (v w) := by
  refine (ωScottContinuous.fromProd
    (f := fun p : W × Layer ζ ℓ n (V ζ ℓ n) => reflect E Γ (r p.1) s (v p.1) p.2) ?_ ?_).comp
    (f := fun w => (w, unpack (c w))) (by fun_prop)
  · intro w
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
    all_goals simp only [reflect]
    all_goals repeat' split
    all_goals fun_prop
  · intro l
    cases l <;> simp only [reflect]
    all_goals repeat' split
    all_goals fun_prop

def advance : Projection ζ ℓ n →𝒄 Projection ζ ℓ n :=
  .ofFun fun r s => .ofFun fun p => next E Γ r s p.1 p.2

def project : Projection ζ ℓ n := ContinuousHom.leastFix (advance E Γ)

theorem project_unfold (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    project E Γ s (c, x) = next E Γ (project E Γ) s c x :=
  congrArg (fun r : Projection ζ ℓ n => r s (c, x)) (ContinuousHom.leastFix_eq (advance E Γ))

@[simp] theorem project_ne (s : Expr ζ ℓ n) (z : Layer.Spine ζ ℓ n) (x : V ζ ℓ n) :
    project E Γ s (pack (.ne z), x) = x := by
  rw [project_unfold, next, unpack_pack]
  rfl

private theorem next_idempotent (r : Projection ζ ℓ n)
    (h : ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
    (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    next E Γ r s c (next E Γ r s c x) = next E Γ r s c x := by
  unfold next
  cases unpack c with
  | pi A B d f =>
    apply congrArg (lam A)
    apply bind_ext
    intro t ht hn y
    simp [reflect, bind_typed _ ht, hn, h]
  | ind b i is f g =>
    simp only [reflect]
    split
    · split
      · simp only [withFields]
        split <;> simp [Layer.components, Layer.major, projectField_idempotent r h, h]
      · rfl
    · rfl
  | sort => simp only [reflect]; split <;> simp
  | _ => rfl

@[simp] theorem project_idempotent (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    project E Γ s (c, project E Γ s (c, x)) = project E Γ s (c, x) := by
  revert s c x
  apply ContinuousHom.leastFix_induction (advance E Γ)
    (P := fun r => ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
  · exact fun _ _ _ => rfl
  · exact next_idempotent E Γ
  · intro a ih s c x
    exact ContinuousHom.eq_ωSup (f := .ofFun fun r : Projection ζ ℓ n => r s (c, r s (c, x)))
      (g := .ofFun fun r => r s (c, x)) a fun i => ih i s c x

theorem project_decodeProp (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    project E Γ s (decodeProp E c, x) = ⊥ := by
  revert s c x
  apply ContinuousHom.leastFix_induction (advance E Γ)
    (P := fun r => ∀ s c x, r s (decodeProp E c, x) = ⊥)
  · exact fun _ _ _ => rfl
  · intro r ih s c x
    simp only [advance, ContinuousHom.ofFun_apply, next]
    rw [decodeProp_unfold E c]
    cases unpack c with
    | pi A B d f =>
      rw [restrict, pi, unpack_pack, reflect]
      refine Eq.trans (congrArg (lam A) ?_) (lam_bot A)
      ext t y : 2
      unfold bind
      split
      · exact ih _ _ _
      · rfl
    | ind b i is f g =>
      by_cases h : (E.get b.head).block.level{b.levels} = .zero <;> simp [restrict, reflect, h]
    | _ => simp [restrict, reflect]
  · intro a ih s c x
    exact ContinuousHom.eq_ωSup (f := .ofFun fun r : Projection ζ ℓ n => r s (decodeProp E c, x))
      (g := .const ⊥) a fun i => ih i s c x

end Metalean

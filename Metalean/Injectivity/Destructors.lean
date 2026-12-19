/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Domain
public import Metalean.Level.Quot.Relevance
public import Metalean.Typing.Names

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

abbrev Body (ζ : Sigs) (ℓ n : Nat) := Expr ζ ℓ n → V ζ ℓ n →𝒄 V ζ ℓ n

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {X : Type} [OmegaCompletePartialOrder X]

def Layer.major : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .record x _ => x
  | x => pack x

def Layer.components : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .record _ xs => xs
  | x => pack x

@[fun_prop] theorem Layer.ωScottContinuous_major :
    ωScottContinuous (major (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  apply ωScottContinuous_of_cases major pack_bot <;> intros <;> fun_prop [major, Function.uncurry]

@[fun_prop] theorem Layer.ωScottContinuous_components :
    ωScottContinuous (components (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  apply ωScottContinuous_of_cases components pack_bot <;> intros <;> fun_prop [components, Function.uncurry]

def withFields {ι : IndSig} (E : Env ζ) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (x y : V ζ ℓ n) : V ζ ℓ n :=
  if (E.get η).block.Projection E s c ∧ ¬(E.get η).block.IsStructure E s c then
    pack (.record x y)
  else y

@[fun_prop] theorem ωScottContinuous_withFields {ι : IndSig} (E : Env ζ)
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) {x y : X → V ζ ℓ n} (hx : ωScottContinuous x) (hy : ωScottContinuous y) :
    ωScottContinuous fun w => withFields E η s c (x w) (y w) := by
  simp only [withFields]
  split <;> fun_prop

@[simp] theorem components_withFields_ctor {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs gs xs ys} (x : V ζ ℓ n) :
    (unpack (withFields E η s c x (pack (.ctor b s c fs gs xs ys)))).components =
      pack (.ctor b s c fs gs xs ys) := by
  simp only [withFields]
  split <;> rw [unpack_pack] <;> rfl

@[simp] theorem major_withFields_ctor {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs gs xs ys} :
    let x := pack (.ctor b s c fs gs xs ys)
    (unpack (withFields E η s c x x)).major = x := by
  simp only [withFields]
  split <;> rw [unpack_pack] <;> rfl

def Layer.apply : Layer ζ ℓ n (V ζ ℓ n) → Body ζ ℓ n
  | .ne z => fun t => .const (pack (.ne (.app z t)))
  | .lam _ f => f
  | _ => ⊥

def app (f : V ζ ℓ n) : Body ζ ℓ n := (unpack f).apply

@[simp] theorem app_ne (z : Layer.Spine ζ ℓ n) (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    app (pack (.ne z)) t x = pack (.ne (.app z t)) := by
  rw [app, unpack_pack]
  rfl

def pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (d : V ζ ℓ n) (f : Body ζ ℓ n) : V ζ ℓ n :=
  pack (.pi A B d f)

open scoped Classical in
def lam (A : Expr ζ ℓ n) (f : Body ζ ℓ n) : V ζ ℓ n :=
  if f = ⊥ then ⊥ else pack (.lam A f)

@[simp] theorem app_lam (A : Expr ζ ℓ n) (f : Body ζ ℓ n) : app (lam A f) = f := by
  unfold lam
  split
  · subst f
    rw [app, unpack_bot]
    rfl
  · simp [app, Layer.apply]

@[simp] theorem lam_bot (A : Expr ζ ℓ n) : lam A ⊥ = ⊥ := by simp [lam]

@[fun_prop] theorem ωScottContinuous_pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1))
    {d : X → V ζ ℓ n} {f : X → Body ζ ℓ n} (hd : ωScottContinuous d) (hf : ωScottContinuous f) :
    ωScottContinuous fun x => pi A B (d x) (f x) := by fun_prop [pi]

@[fun_prop] theorem ωScottContinuous_lam (A : Expr ζ ℓ n) :
    ωScottContinuous (lam A) := by
  apply ωScottContinuous.strict (f := fun f => pack (.lam A f))
  fun_prop

@[fun_prop] theorem ωScottContinuous_app :
    ωScottContinuous (app (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  refine ωScottContinuous.comp (g := Layer.apply) ?_ (by fun_prop)
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [Layer.apply, Function.uncurry]

open scoped Classical in
def bind (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (f : Body ζ ℓ n) (t : Expr ζ ℓ n) :
    V ζ ℓ n →𝒄 V ζ ℓ n :=
  if E[Γ] ⊢ t : A then f (name E Γ A t) else ⊥

theorem bind_typed {A t : Expr ζ ℓ n} (f : Body ζ ℓ n) (h : E[Γ] ⊢ t : A) :
    bind E Γ A f t = f (name E Γ A t) := ite_eq_left h

theorem bind_ext {A : Expr ζ ℓ n} {f g : Body ζ ℓ n}
    (h : ∀ t, E[Γ] ⊢ t : A → name E Γ A t = t → ∀ x, f t x = g t x) :
    bind E Γ A f = bind E Γ A g := by
  ext t x : 2
  unfold bind
  split
  · rename_i ht
    exact h _ (eq_name ht).right (name_eq (IsType.typeEq ht.regular) (eq_name ht)).symm x
  · rfl

@[fun_prop] theorem ωScottContinuous_bind (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    {f : X → Body ζ ℓ n} (hf : ∀ u d, ωScottContinuous fun x => f x u d) :
    ωScottContinuous fun x => bind E Γ A (f x) := by
  apply ωScottContinuous.of_apply₂
  intro t
  unfold bind
  split <;> fun_prop

end Metalean

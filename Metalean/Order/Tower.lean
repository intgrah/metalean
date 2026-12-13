/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Order.OmegaCompletePartialOrder

@[expose] public section

namespace OmegaCompletePartialOrder

structure EmbeddingProjection (X Y : Type*) [OmegaCompletePartialOrder X]
    [OmegaCompletePartialOrder Y] where
  embed : X →𝒄 Y
  project : Y →𝒄 X
  project_embed : ∀ x, project (embed x) = x
  embed_project : ∀ y, embed (project y) ≤ y

structure Tower where
  stage : Nat → Type
  [order (n : Nat) : OmegaCompletePartialOrder (stage n)]
  step (n : Nat) : EmbeddingProjection (stage n) (stage (n + 1))

attribute [instance] Tower.order

namespace Tower

variable (S : Tower)

def tail : Tower where
  stage n := S.stage (n + 1)
  order n := S.order (n + 1)
  step n := S.step (n + 1)

def fromZero (S : Tower) : (j : Nat) → S.stage 0 →𝒄 S.stage j
  | 0 => .id
  | j + 1 => (fromZero S.tail j).comp (S.step 0).embed

def between (S : Tower) : (i j : Nat) → S.stage i →𝒄 S.stage j
  | 0 => S.fromZero
  | i + 1 => fun
    | 0 => (S.step 0).project.comp (between S.tail i 0)
    | j + 1 => between S.tail i j

@[simp] theorem between_self (i : Nat) : S.between i i = .id := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih => exact ih S.tail

@[simp] theorem between_project (i j : Nat) (x : S.stage i) :
    (S.step j).project (S.between i (j + 1) x) = S.between i j x := by
  induction j generalizing S i with
  | zero =>
    cases i with
    | zero => exact (S.step 0).project_embed x
    | succ => rfl
  | succ j ih =>
    cases i with
    | zero => exact ih S.tail 0 ((S.step 0).embed x)
    | succ i => exact ih S.tail i x

theorem between_embed (i j : Nat) (x : S.stage i) :
    S.between (i + 1) j ((S.step i).embed x) = S.between i j x := by
  induction i generalizing S j with
  | zero =>
    cases j with
    | zero => exact (S.step 0).project_embed x
    | succ => rfl
  | succ i ih =>
    cases j with
    | zero => exact congrArg (S.step 0).project (ih S.tail 0 x)
    | succ j => exact ih S.tail j x

def Limit := {x : (i : Nat) → S.stage i // ∀ i, (S.step i).project (x (i + 1)) = x i}

@[ext] lemma Limit.ext {x y : S.Limit} (h : ∀ i, x.val i = y.val i) : x = y := by
  unfold Limit
  ext i
  exact h i

instance : OmegaCompletePartialOrder S.Limit :=
  .subtype _ fun c h i => by
    change (S.step i).project (ωSup _) = ωSup _
    refine ((S.step i).project.continuous _).trans (congrArg ωSup ?_)
    exact Chain.ext (funext fun j => h (c j) ⟨j, rfl⟩ i)

def project (i : Nat) : S.Limit →𝒄 S.stage i where
  toFun x := x.val i
  monotone' _ _ h := h i
  map_ωSup' _ := rfl

theorem agree_below {x y : S.Limit} {i j : Nat} (h : i ≤ j) (e : x.val j = y.val j) :
    x.val i = y.val i := by
  induction h with
  | refl => exact e
  | step _ ih => exact ih ((x.property _).symm.trans ((congrArg _ e).trans (y.property _)))

def embed (i : Nat) : S.stage i →𝒄 S.Limit where
  toFun x := ⟨fun j => S.between i j x, by simp⟩
  monotone' _ _ h j := (S.between i j).monotone h
  map_ωSup' c := by ext j; exact (S.between i j).continuous c

theorem project_embed (i : Nat) (x : S.stage i) : S.project i (S.embed i x) = x := by
  change S.between i i x = x
  simp

@[simp] theorem embed_step (i : Nat) (x : S.stage i) :
    S.embed (i + 1) ((S.step i).embed x) = S.embed i x := by
  ext j
  exact S.between_embed i j x

theorem embed_project_le (i : Nat) (x : S.Limit) : S.embed i (S.project i x) ≤ x := by
  intro j
  change S.between i j (x.val i) ≤ x.val j
  induction i generalizing S j with
  | zero =>
    induction j generalizing S with
    | zero => exact le_rfl
    | succ j ih =>
      let y : S.tail.Limit := ⟨fun n => x.val (n + 1), fun n => x.property (n + 1)⟩
      refine le_trans ((S.tail.between 0 j).monotone ?_) (ih S.tail y)
      rw [← x.property 0]
      exact (S.step 0).embed_project _
  | succ i ih =>
    let y : S.tail.Limit := ⟨fun n => x.val (n + 1), fun n => x.property (n + 1)⟩
    cases j with
    | zero => exact ((S.step 0).project.monotone (ih S.tail y 0)).trans_eq (x.property 0)
    | succ j => exact ih S.tail y j

def approximants (x : S.Limit) : Chain S.Limit where
  toFun i := S.embed i (S.project i x)
  monotone' := monotone_nat_of_le_succ fun i => by
    rw [← S.embed_step i]
    apply (S.embed (i + 1)).monotone
    change (S.step i).embed (x.val i) ≤ x.val (i + 1)
    rw [← x.property i]
    exact (S.step i).embed_project _

theorem sup_approximants (x : S.Limit) : ωSup (S.approximants x) = x := by
  apply le_antisymm (ωSup_le _ _ fun i => S.embed_project_le i x)
  intro i
  exact (S.project_embed i _).ge.trans (le_ωSup (S.approximants x) i i)

end Tower

end OmegaCompletePartialOrder

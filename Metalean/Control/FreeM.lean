/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin

/-!
# Free monad
-/

@[expose] public section

universe u v w

inductive FreeM (Q : Type u → Type v) (α : Type u) : Type (max (u + 1) v) where
  | done (a : α)
  | call {β : Type u} (q : Q β) (f : β → FreeM Q α)
  | invalid

namespace FreeM

variable {Q : Type u → Type v} {α β : Type u}

protected def bind (f : α → FreeM Q β) : FreeM Q α → FreeM Q β
  | .done a => f a
  | .call q k => .call q fun b => (k b).bind f
  | .invalid => .invalid

instance : Monad (FreeM Q) where
  pure := .done
  bind p f := p.bind f

def of (q : Q α) : FreeM Q α := .call q .done

instance : LawfulMonad (FreeM Q) := LawfulMonad.mk'
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun p f g => by
    induction p with
    | done | invalid => rfl
    | call q k ih => exact congrArg (call q) (funext ih))
  (id_map := fun p => by
    induction p with
    | done | invalid => rfl
    | call q k ih => exact congrArg (call q) (funext ih))

def lift {m : Type u → Type w} [Monad m]
    (f : ∀ {β}, Q β → m β) (fail : ∀ {β : Type u}, m β) :
    FreeM Q α → m α
  | .done a => pure a
  | .call q k => f q >>= fun b => lift f fail (k b)
  | .invalid => fail

@[simp] theorem lift_of {m : Type u → Type w} [Monad m] [LawfulMonad m]
    (f : ∀ {β}, Q β → m β) (fail : ∀ {β : Type u}, m β) (q : Q α) :
    lift (m := m) f fail (of q) = f q := by
  simp [lift, of]

abbrev Body (Q : Type u → Type v) := ∀ {α}, Q α → FreeM Q α

inductive Returns (body : Body Q) {α : Type u} : FreeM Q α → α → Prop where
  | done {a} :
    Returns body (.done a) a
  | call {β : Type u} {q : Q β} {f : β → FreeM Q α} {a} :
    Returns body (body q >>= f) a →
    Returns body (.call q f) a

variable {body : Body Q} {p : FreeM Q α} {a : α} {b : β}

theorem Returns.bind {f : α → FreeM Q β} (hp : Returns body p a)
    (hf : Returns body (f a) b) : Returns body (p >>= f) b := by
  induction hp with
  | done => exact hf
  | call _ ih =>
    have h := ih hf
    rw [bind_assoc] at h
    exact .call h

theorem Returns.ite_true {r : Prop} [Decidable r] {m₁ m₂ : FreeM Q α} (hr : r) :
    Returns body m₁ a →
    Returns body (if r then m₁ else m₂) a := by
  simp [hr]

theorem Returns.ite_false {r : Prop} [Decidable r] {m₁ m₂ : FreeM Q α} (hr : ¬r) :
    Returns body m₂ a →
    Returns body (if r then m₁ else m₂) a := by
  simp [hr]

theorem Returns.of {q : Q α} (h : Returns body (body q) a) : Returns body (FreeM.of q) a :=
  .call (show Returns body (body q >>= pure) a by simpa using h)

theorem Returns.seq {f : FreeM Q (α → β)} {g : α → β}
    (hf : Returns body f g) (ha : Returns body p a) : Returns body (f <*> p) (g a) :=
  Returns.bind (f := fun g => p >>= fun a => pure (g a)) hf (Returns.bind ha .done)

theorem Returns.map (f : α → β) (h : Returns body p a) : Returns body (f <$> p) (f a) :=
  Returns.bind (f := fun a => pure (f a)) h .done

theorem Returns.mapM {n : Nat} {δ : Fin n → Type u} {f : (i : Fin n) → FreeM Q (δ i)}
    {xs : (i : Fin n) → δ i} (h : ∀ i, Returns body (f i) (xs i)) :
    Returns body (Fin.mapM f) xs := by
  induction n with
  | zero =>
    rw [Fin.mapM]
    rw [show xs = fun i => i.elim0 from funext fun i => i.elim0]
    exact .done
  | succ n ih =>
    rw [Fin.mapM]
    have h₁ := ih (δ := fun i => δ i.succ) (f := fun i => f i.succ)
      (xs := fun i => xs i.succ) fun i => h i.succ
    refine Eq.mp (congrArg (Returns body _) ?_) (.seq (.map _ (h 0)) h₁)
    funext i
    cases i using Fin.cases <;> rfl

private inductive Subcall (body : Body Q) : FreeM Q α → FreeM Q α → Prop where
  | call {β : Type u} {q : Q β} {f : β → FreeM Q α} : Subcall body (body q >>= f) (.call q f)

private theorem Returns.acc (h : Returns body p a) : Acc (Subcall body) p := by
  induction h with
  | done => exact .intro _ fun _ h => nomatch h
  | call _ ih => exact .intro _ fun _ h => by cases h; exact ih

theorem Returns.unique {a' : α} (h : Returns body p a) (h' : Returns body p a') :
    a = a' := by
  induction h with
  | done => cases h'; rfl
  | call _ ih => cases h' with | call h' => exact ih h'

private def eval (body : Body Q) (p : FreeM Q α) (h : ∃ a, Returns body p a) :
    {a // Returns body p a} := by
  let D := {p : FreeM Q α // ∃ a, Returns body p a}
  have wf : WellFounded (InvImage (Subcall body) (Subtype.val : D → _)) :=
    ⟨fun p => InvImage.accessible _ p.property.choose_spec.acc⟩
  refine wf.fix (C := fun p => {a // Returns body p.val a}) ?_ ⟨p, h⟩
  intro ⟨p, hp⟩ rec
  cases p with
  | done a => exact ⟨a, .done⟩
  | invalid => exact False.elim (by have ⟨_, h⟩ := hp; cases h)
  | call q f =>
    have hs : ∃ a, Returns body (body q >>= f) a := by
      have ⟨a, ha⟩ := hp
      cases ha with | call h => exact ⟨a, h⟩
    let r := rec ⟨_, hs⟩ .call
    exact ⟨r.val, .call r.property⟩

@[no_expose] def run (body : Body Q) (p : FreeM Q α) {P : α → Prop}
    (h : ∃ a, Returns body p a ∧ P a) :
    {a // P a} :=
  let r := eval body p (h.imp fun _ h => h.1)
  ⟨r.val, by
    have ⟨a, hr, ha⟩ := h
    exact r.property.unique hr ▸ ha⟩

end FreeM

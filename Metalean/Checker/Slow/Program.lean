/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Slow

inductive Program (Q : Type → Type 1) (α : Type) : Type 1 where
  | done (a : α)
  | call {β : Type} (q : Q β) (f : β → Program Q α)
  | invalid

namespace Program

variable {Q : Type → Type 1} {α β γ : Type}

protected def bind (f : α → Program Q β) : Program Q α → Program Q β
  | .done a => f a
  | .call q k => .call q fun b => (k b).bind f
  | .invalid => .invalid

instance : Monad (Program Q) where
  pure := .done
  bind p f := p.bind f

def ask (q : Q α) : Program Q α := .call q .done

theorem assoc (p : Program Q α) (f : α → Program Q β) (g : β → Program Q γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  induction p with
  | done | invalid => rfl
  | call q k ih => exact congrArg (call q) (funext ih)

theorem bind_done (p : Program Q α) : (p >>= done) = p := by
  induction p with
  | done | invalid => rfl
  | call q k ih => exact congrArg (call q) (funext ih)

abbrev Body (Q : Type → Type 1) := ∀ {α}, Q α → Program Q α

judgement Returns (body : Body Q) {α : Type} : Program Q α → α → Prop where

  ──────────────────── done {a}
  Returns body (.done a) a

  Returns body (body q >>= f) a
  ──────────────────── call {β : Type} {q : Q β} {f : β → Program Q α} {a}
  Returns body (.call q f) a

variable {body : Body Q} {p : Program Q α} {a : α} {b : β}

theorem Returns.bind {f : α → Program Q β} (hp : Returns body p a)
    (hf : Returns body (f a) b) : Returns body (p >>= f) b := by
  induction hp with
  | done => exact hf
  | call _ ih =>
    have h := ih hf
    rw [assoc] at h
    exact .call h

theorem Returns.ask {q : Q α} (h : Returns body (body q) a) : Returns body (ask q) a :=
  .call (by rw [bind_done]; exact h)

theorem Returns.seq {f : Program Q (α → β)} {g : α → β}
    (hf : Returns body f g) (ha : Returns body p a) : Returns body (f <*> p) (g a) :=
  Returns.bind (f := fun g => p >>= fun a => pure (g a)) hf (Returns.bind ha .done)

theorem Returns.map (f : α → β) (h : Returns body p a) : Returns body (f <$> p) (f a) :=
  Returns.bind (f := fun a => pure (f a)) h .done

theorem Returns.mapM {n : Nat} {δ : Fin n → Type} {f : (i : Fin n) → Program Q (δ i)}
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

private inductive Subcall (body : Body Q) : Program Q α → Program Q α → Prop where
  | call {β : Type} {q : Q β} {f : β → Program Q α} : Subcall body (body q >>= f) (.call q f)

private theorem Returns.acc (h : Returns body p a) : Acc (Subcall body) p := by
  induction h with
  | done => exact .intro _ fun _ h => nomatch h
  | call _ ih => exact .intro _ fun _ h => by cases h; exact ih

theorem Returns.unique {a' : α} (h : Returns body p a) (h' : Returns body p a') :
    a = a' := by
  induction h with
  | done => cases h'; rfl
  | call _ ih => cases h' with | call h' => exact ih h'

private def eval (body : Body Q) (p : Program Q α) (h : ∃ a, Returns body p a) :
    {a // Returns body p a} := by
  let D := {p : Program Q α // ∃ a, Returns body p a}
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

@[no_expose] def run (body : Body Q) (p : Program Q α) {P : α → Prop}
    (h : ∃ a, Returns body p a ∧ P a) :
    {a // P a} :=
  let r := eval body p (h.imp fun _ h => h.1)
  ⟨r.val, by
    have ⟨a, hr, ha⟩ := h
    exact r.property.unique hr ▸ ha⟩

end Program

end Metalean.Checker.Slow

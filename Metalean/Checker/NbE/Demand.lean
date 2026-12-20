/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin

@[expose] public section

namespace Metalean.Checker.NbE

inductive Demand (Q : Type → Type 1) (α : Type) where
  | pure (a : α)
  | ask {β : Type} (q : Q β) (next : Thunk β → Demand Q α)
  | invalid

namespace Demand

variable {Q : Type → Type 1} {α β : Type}

protected def bind (f : α → Demand Q β) : Demand Q α → Demand Q β
  | .pure a => f a
  | .ask q next => .ask q fun r => (next r).bind f
  | .invalid => .invalid

instance : Monad (Demand Q) where
  pure := .pure
  bind p f := p.bind f

def now (q : Q α) : Demand Q α := .ask q fun t => .pure t.get

def later (q : Q α) : Demand Q (Fin 1 → α) := .ask q fun t => .pure fun _ => t.get

abbrev Body (Q : Type → Type 1) := ∀ {α : Type}, Q α → Demand Q α

inductive Returns (body : Body Q) : {α : Type} → Demand Q α → α → Prop where
  | pure {α : Type} {a : α} : Returns body (.pure a) a
  | ask {α β : Type} {q : Q β} {f : Thunk β → Demand Q α} {b : β} {a : α} :
    Returns body (body q) b →
    Returns body (f (Thunk.pure b)) a →
    Returns body (.ask q f) a

variable {body : Body Q} {p : Demand Q α} {a : α} {b : β}

theorem Returns.bind {f : α → Demand Q β} (hp : Returns body p a)
    (hf : Returns body (f a) b) : Returns body (p >>= f) b := by
  induction hp with
  | pure => exact hf
  | ask h _ _ ih => exact .ask h (ih hf)

theorem Returns.now {q : Q α} (h : Returns body (body q) a) : Returns body (now q) a :=
  .ask h .pure

theorem Returns.later {q : Q α} (h : Returns body (body q) a) :
    Returns body (later q) (fun _ => a) :=
  .ask h .pure

theorem Returns.map (f : α → β) (h : Returns body p a) : Returns body (f <$> p) (f a) :=
  Returns.bind (f := fun a => .pure (f a)) h .pure

theorem Returns.seq {f : Demand Q (α → β)} {g : α → β}
    (hf : Returns body f g) (ha : Returns body p a) : Returns body (f <*> p) (g a) :=
  Returns.bind (f := fun g => g <$> p) hf (.map g ha)

variable {k : Nat} {δ : Fin k → Type}

theorem Returns.mapM {f : (i : Fin k) → Demand Q (δ i)} {xs : (i : Fin k) → δ i}
    (h : ∀ i, Returns body (f i) (xs i)) : Returns body (Fin.mapM f) xs := by
  induction k with
  | zero =>
    rw [Fin.mapM, show xs = fun i => i.elim0 from funext fun i => i.elim0]
    exact .pure
  | succ k ih =>
    rw [Fin.mapM]
    have hs := ih (δ := fun i => δ i.succ) (f := fun i => f i.succ)
      (xs := fun i => xs i.succ) fun i => h i.succ
    refine Eq.mp (congrArg (Returns body _) ?_) (.seq (.map _ (h 0)) hs)
    funext i
    cases i using Fin.cases <;> rfl

def collect (qs : (i : Fin k) → Q (δ i)) : Demand Q ((i : Fin k) → δ i) := do
  let xs ← Fin.mapM fun i => later (qs i)
  pure fun i => xs i 0

theorem Returns.collect {qs : (i : Fin k) → Q (δ i)} {xs : (i : Fin k) → δ i}
    (h : ∀ i, Returns body (body (qs i)) (xs i)) : Returns body (collect qs) xs :=
  .bind (.mapM fun i => (h i).later) .pure

theorem Returns.unique {a' : α} (h : Returns body p a) (h' : Returns body p a') :
    a = a' := by
  induction h with
  | pure => cases h'; rfl
  | ask _ _ ih₁ ih₂ =>
    cases h' with
    | ask h₁ h₂ =>
      obtain rfl := ih₁ h₁
      exact ih₂ h₂

abbrev Job (Q : Type → Type 1) := Σ α, Demand Q α

inductive Child (body : Body Q) : Job Q → Job Q → Prop where
  | request {α β : Type} {q : Q β} {f : Thunk β → Demand Q α} :
    Child body ⟨_, body q⟩ ⟨_, .ask q f⟩
  | next {α β : Type} {q : Q β} {f : Thunk β → Demand Q α} {b : β} :
    Returns body (body q) b →
    Child body ⟨_, f (Thunk.pure b)⟩ ⟨_, .ask q f⟩

theorem Returns.acc (h : Returns body p a) : Acc (Child body) ⟨_, p⟩ := by
  induction h with
  | pure => exact .intro _ fun _ h => nomatch h
  | ask hb _ ih₁ ih₂ =>
    refine .intro _ fun _ h => ?_
    cases h with
    | request => exact ih₁
    | next h =>
      obtain rfl := hb.unique h
      exact ih₂

def run (body : Body Q) (p : Demand Q α) (h : ∃ a, Returns body p a) :
    {a // Returns body p a} := by
  let D := {j : Job Q // ∃ a, Returns body j.2 a}
  have wf : WellFounded (InvImage (Child body) (Subtype.val : D → _)) :=
    ⟨fun j => InvImage.accessible _ j.property.choose_spec.acc⟩
  refine wf.fix (C := fun j => {a // Returns body j.val.2 a}) ?_ ⟨⟨_, p⟩, h⟩
  intro ⟨⟨α, p⟩, hp⟩ rec
  change ∃ a, Returns body p a at hp
  cases p with
  | invalid => exact False.elim (by have ⟨_, h⟩ := hp; cases h)
  | pure a => exact ⟨a, .pure⟩
  | @ask β q f =>
    have hq : ∃ b, Returns body (body q) b := by
      have ⟨_, h⟩ := hp
      cases h with | ask hb _ => exact ⟨_, hb⟩
    let t : Thunk {b // Returns body (body q) b} :=
      ⟨fun _ => rec ⟨⟨_, body q⟩, hq⟩ Child.request⟩
    let b : Thunk β := ⟨fun _ => t.get.val⟩
    have hb : Returns body (body q) b.get := t.get.property
    have hf : ∃ a, Returns body (f b) a := by
      have ⟨a, h⟩ := hp
      cases h with
      | ask h₁ h₂ =>
        obtain rfl := hb.unique h₁
        exact ⟨a, h₂⟩
    let r := rec ⟨⟨_, f b⟩, hf⟩ (Child.next hb)
    exact ⟨r.val, .ask hb r.property⟩

end Demand

end Metalean.Checker.NbE

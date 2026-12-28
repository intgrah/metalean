/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Intrinsic.Source
public import Metalean.Control.Guard
public import Metalean.Level.Quot
public import Metalean.Syntax.Reduction

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Acceleration.Intrinsic

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

local instance (u : Level ℓ) : Decidable (u = .zero) :=
  decidable_of_iff _ (Level.eval_eq_zero_iff (fun _ => Nat.one_ne_zero) u)

def leafIndex {n : Nat} {α : IndArity} {t : Fin α.nsorts} (i : Fin (α.nindices t)) :
    PosField ζ ℓ n (.leaf t) → Expr ζ ℓ n
  | .leaf is => is i

def recursiveCall {n : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
    (F : Eliminator ζ ℓ n ι) (x : Expr ζ ℓ n) :
    (q : FieldElim ζ ℓ n d) → ∀ fd : Thunk (PosField ζ ℓ n d),
      {y // (fd.get.interpret E F q).value.inst x = y}
  | .skip => fun _ => ⟨x, by simp [PosField.skip, Lifting.const, Expr.inst]⟩
  | .leaf (s := t) => fun fd => ⟨F.apply t (fun i => leafIndex i fd.get) x, by
      cases fd.get with
      | leaf is =>
        rw [PosField.interpret, Lifting.ofEliminator]
        have h : Subst.comp (fun i => (is i).wk) (Subst.id.extend x) = is :=
          funext fun i => Expr.inst_wk (is i) x
        simp [Expr.inst, h, leafIndex]⟩
  | _ => fun _ => ⟨_, rfl⟩

def projStep {n : Nat} (idx : Nat) :
    (maj : Expr ζ ℓ n) → Option {e : Expr ζ ℓ n // E ⊢ .proj idx maj ⤳ e}
  | .ctor (ι := ι) _ s c _ _ _ _ _ =>
    match h : (ι.ctors s c).field? idx with
    | some f => by
      obtain rfl := CtorSig.index_of_field? h
      exact some ⟨_, .proj⟩
    | none => none
  | _ => none

def quotIotaStep {n : Nat} (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ)
    (α r β f h : Expr ζ ℓ n) : (a : Expr ζ ℓ n) →
    Option {e : Expr ζ ℓ n // E ⊢ .quotLift η l₁ l₂ α r β f h a ⤳ e}
  | .quotMk η' _ _ _ _ => do
    let ⟨rfl⟩ ← guardProof (η' = η)
    pure ⟨_, .quotIota⟩
  | _ => none

theorem spineRed {n : Nat} {x y : Expr ζ ℓ n} (args : List (Expr ζ ℓ n)) (h : E ⊢ x ⤳* y) :
    E ⊢ x.appList args ⤳* y.appList args := by
  induction args generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (WHRedS.frame (.app a) h)

def reducibleSpine {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => reducibleSpine f
  | .lam .. | .letE .. => true
  | _ => false

def consume {ζ₀ : Sigs} {ℓ₀ n m : Nat} (s : Source ζ ℓ ζ₀ ℓ₀) (σ : Subst ζ ℓ m n) :
    (e : Expr ζ₀ ℓ₀ m) → ∀ args, {y // E ⊢ (s.apply σ e).appList args ⤳* y}
  | .lam t b => fun
    | [] => ⟨_, .refl⟩
    | a :: args =>
      let ⟨y, h⟩ := consume s (σ.extend a) b args
      ⟨y, by
        rw [Source.apply, ← Expr.inst_subst_lift] at h
        cases s <;> exact (spineRed E args (.single .beta)).trans h⟩
  | .app (.lam _ b) a => fun args =>
    let ⟨τ, ht⟩ := Source.extend σ ⟨fun _ => s.apply σ a⟩
    let ⟨y, h⟩ := consume s τ b args
    ⟨y, by
      rw [ht, Source.apply, ← Expr.inst_subst_lift] at h
      cases s <;> exact (spineRed E args (.single .beta)).trans h⟩
  | .app f a => fun args =>
    if reducibleSpine f then
      let ⟨y, h⟩ := consume s σ f (s.apply σ a :: args)
      ⟨y, by cases s <;> exact h⟩
    else ⟨_, .refl⟩
  | .letE t v b => fun args =>
    let ⟨τ, ht⟩ := Source.extend σ ⟨fun _ => s.apply σ v⟩
    let ⟨y, h⟩ := consume s τ b args
    ⟨y, by
      rw [ht, Source.apply, ← Expr.inst_subst_lift] at h
      cases s <;> exact (spineRed E args (.single .zeta)).trans h⟩
  | e => fun _ => ⟨_, .refl⟩

theorem fieldsRed {n k : Nat} {x y : Expr ζ ℓ n} (fs : Subst ζ ℓ k n) (h : E ⊢ x ⤳ y) :
    E ⊢ x.apps fs ⤳* y.apps fs := by
  induction k with
  | zero => exact .single h
  | succ k ih =>
    rw [Expr.apps_last, Expr.apps_last]
    exact WHRedS.frame (.app _) (ih _)

def consumeFields {m n : Nat} (args : List (Expr ζ ℓ n)) (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    ∀ {k}, (fs : Subst ζ ℓ k n) →
      {y // E ⊢ ((Source.localType.apply σ e).apps fs).appList args ⤳* y}
  | 0 => fun _ => consume E .localType σ e args
  | k + 1 => fun fs =>
    match e with
    | .lam _ b =>
      let ⟨τ, ht⟩ := Source.extend σ ⟨fun _ => fs 0⟩
      let ⟨y, h⟩ := consumeFields args τ b (fun i : Fin k => fs i.succ)
      ⟨y, by
        rw [ht, Source.apply, ← Expr.inst_subst_lift] at h
        rw [Expr.apps, Fin.foldl_succ]
        exact (spineRed E args (fieldsRed E (fun i : Fin k => fs i.succ) .beta)).trans h⟩
    | _ => ⟨_, .refl⟩

def iotaRhs {n : Nat} {ι : IndSig} (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.ctors s c).nfields n)
    (xs : Subst ζ ℓ (ι.ctors s c).nposFields n) (args : List (Expr ζ ℓ n)) :
    {y // E ⊢ (F.iotaRhs E s c fs xs).appList args ⤳* y} :=
  let σ := Fin.append Subst.id fs
  let ih := fun j => recursiveCall E F (xs j) ((F.choices s c j).subst σ)
    ⟨fun _ => (F.args.posField E s c j).subst σ⟩
  let fields := Fin.append fs (Fin.interleave xs fun j => (ih j).val)
  let minor := F.minor s c
  have he : F.iotaRhs E s c fs xs = minor.apps fields := by
    have h : F.iotaIH E s c fs xs = fun j => (ih j).val := by
      funext j
      rw [Eliminator.iotaIH, Eliminator.field, PosField.interpret_subst,
        Eliminator.subst_subst, Subst.wkN_comp_append, Eliminator.subst_id]
      exact (ih j).property
    rw [Eliminator.iotaRhs, h, Expr.apps_append]
  if minor matches .lam .. then
    let ⟨y, h⟩ := consumeFields E args Subst.id minor fields
    ⟨y, by rw [he]; simpa [Source.apply, Source.instantiate] using h⟩
  else ⟨(minor.apps fields).appList args, by rw [he]; exact .refl⟩

def iotaStep {n : Nat} {ι : IndSig} (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (args : List (Expr ζ ℓ n)) (maj : Expr ζ ℓ n)
    (exactProofParams := true) : Option {e // E ⊢ (F.apply s is maj).appList args ⤳* e} :=
  match maj with
  | .ctor η t c ls ps as fs xs => do
    let ⟨rfl⟩ ← sameHead F.args.head η
    let ⟨rfl⟩ ← guardProof (F.args.head = η)
    let ⟨rfl⟩ ← guardProof (s = t)
    if exactProofParams then
      guard ((E.find F.args.head).entry.block.level{F.args.levels} ≠ .zero ∨ F.args =
        ⟨F.args.head, ls, ps, as⟩)
    let ⟨y, h⟩ := iotaRhs E F s c fs xs args
    pure ⟨y, (spineRed E args (.single .iota)).trans h⟩
  | _ => none

def betaStep {n : Nat} (t : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    (args : List (Expr ζ ℓ n)) → Option {y // E ⊢ (.lam t b : Expr ζ ℓ n).appList args ⤳* y}
  | [] => none
  | a :: args =>
    let ⟨y, h⟩ := consume E .localType (Subst.id.extend a) b args
    some ⟨y, (spineRed E args (.single .beta)).trans h⟩

def spineStep {n : Nat} (args : List (Expr ζ ℓ n)) :
    (e : Expr ζ ℓ n) → Option {y // E ⊢ e.appList args ⤳* y}
  | .app f a => spineStep (a :: args) f
  | .lam t b => betaStep E t b args
  | .const (kind := .def) η ls =>
    let d := E.find η
    let ⟨y, h⟩ := consume E (.constant d.pre ls) Fin.elim0 d.entry.defValue args
    some ⟨y, by
      simp only [Source.apply, Source.instantiate, Expr.subst_closed, ← Entry.defValue_map] at h
      exact (spineRed E args (.single .delta)).trans h⟩
  | .proj idx maj =>
    ((projStep E idx maj).map fun ⟨_, h⟩ => ⟨_, spineRed E args (.single h)⟩) <|>
      (spineStep [] maj).map fun ⟨_, h⟩ => ⟨_, spineRed E args (WHRedS.frame (.proj idx) h)⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, mins, qs⟩ is maj =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, mins, qs⟩
    if u = .zero then none
    else iotaStep E F s is args maj <|>
      if (E.find η).entry.block.level{ls} = .zero then none
      else (spineStep [] maj).map fun ⟨_, h⟩ =>
        ⟨_, spineRed E args (WHRedS.frame (.recr F s is) h)⟩
  | .letE _ v b =>
    let ⟨y, h⟩ := consume E .localType (Subst.id.extend v) b args
    some ⟨y, (spineRed E args (.single .zeta)).trans h⟩
  | .quotLift η l₁ l₂ α r β f h a =>
    ((quotIotaStep E η l₁ l₂ α r β f h a).map fun ⟨_, ha⟩ => ⟨_, spineRed E args (.single ha)⟩) <|>
      (spineStep [] a).map fun ⟨_, ha⟩ =>
        ⟨_, spineRed E args (WHRedS.frame (.quotLift η l₁ l₂ α r β f h) ha)⟩
  | _ => none

def headStep {n : Nat} (x : Expr ζ ℓ n) : Option {y // E ⊢ x ⤳* y} :=
  spineStep E [] x

end Metalean.Checker.Acceleration.Intrinsic

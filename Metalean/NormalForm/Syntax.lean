/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context

import Metalean.Meta.DeriveDecEq

@[expose] public section

namespace Metalean.Normalisation

inductive Kind where
  | normal
  | neutral

variable {ζ : Sigs}

mutual

inductive Form (E : Env ζ) (ℓ : Nat) : (n : Nat) → Kind → Type where
  | proof {n} : Form E ℓ n .normal → Form E ℓ n .normal
  | sort {n} : Level ℓ → Form E ℓ n .normal
  | forallE {n} :
    Form E ℓ n .normal → Form E ℓ (n + 1) .normal → Form E ℓ n .normal
  | lam {n} :
    Form E ℓ n .normal → Form E ℓ (n + 1) .normal → Form E ℓ n .normal
  | ind {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal)
    (is : Fin (ι.nindices s) → Form E ℓ n .normal) :
    Form E ℓ n .normal
  | ctor {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal)
    (fs : Fin (ι.ctors s c).nfields → Form E ℓ n .normal)
    (rs : Fin (ι.ctors s c).nrecFields → Form E ℓ n .normal) :
    Form E ℓ n .normal
  | quot {n} (η : Head ζ .quot) (u : Level ℓ)
    (α r : Form E ℓ n .normal) :
    Form E ℓ n .normal
  | quotMk {n} (η : Head ζ .quot) (u : Level ℓ)
    (α r a : Form E ℓ n .normal) :
    Form E ℓ n .normal
  | ne {n} : Form E ℓ n .neutral → Form E ℓ n .normal
  | var {n} : Var n → Form E ℓ n .neutral
  | const {n k kind} (η : Head ζ (.const kind k)) (ls : Fin k → Level ℓ) :
    kind ≠ .def → Form E ℓ n .neutral
  | app {n} :
    Form E ℓ n .neutral → Form E ℓ n .normal → Form E ℓ n .neutral
  | proj {n ι} (η : Head ζ (.inductive ι)) {s c}
    (h : (E.get η).block.IsStructure E s c)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal)
    (f : Fin (ι.ctors s c).nfields)
    (a : Form E ℓ n .neutral) :
    Form E ℓ n .neutral
  | projRecursive {n ι} (η : Head ζ (.inductive ι)) {s c}
    (h : (E.get η).block.IsStructure E s c)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal)
    (j : Fin (ι.ctors s c).nrecFields)
    (a : Form E ℓ n .neutral) :
    Form E ℓ n .neutral
  | recr {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal)
    (vs : Fin ι.nnestables → Level ℓ)
    (preds sections : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i + 1) .normal)
    (b : Form.BlockElim E ℓ n ι)
    (is : Fin (ι.nindices s) → Form E ℓ n .normal)
    (a : Form E ℓ n .normal) :
    Form E ℓ n .neutral
  | quotLift {n} (η : Head ζ .quot) (u v : Level ℓ)
    (α r β f h : Form E ℓ n .normal) (a : Form E ℓ n .neutral) :
    Form E ℓ n .neutral
deriving DecidableEq

inductive Form.Choice (E : Env ζ) (ℓ : Nat) : Nat → {α : IndArity} → FieldSig α → Type where
  | skip {n : Nat} {α : IndArity} {d : FieldSig α} :
    Form.Choice E ℓ n d
  | pi {n : Nat} {α : IndArity} {d : FieldSig α} (body : Form.Choice E ℓ (n + 1) d) :
    Form.Choice E ℓ n (.pi d)
  | leaf {n : Nat} {α : IndArity} {s : Fin α.nsorts} :
    Form.Choice E ℓ n (.leaf s)
  | input {n : Nat} {α : IndArity} {i : Fin α.nnestables} :
    Form.Choice E ℓ n (.input i)
  | nested {n : Nat} {α κ : IndArity} {fields} {t : Fin κ.nsorts}
    {args : Fin κ.nnestables → FieldSig α} (b : Form.BlockElim E ℓ n ⟨κ, fields⟩)
    (es : (i : Fin κ.nnestables) → Form.Choice E ℓ (n + κ.arity i) (args i)) :
    Form.Choice E ℓ n (.nested κ fields t args)
deriving DecidableEq

inductive Form.BlockElim (E : Env ζ) (ℓ : Nat) : Nat → IndSig → Type where
  | mk {n : Nat} {ι : IndSig} (u : Level ℓ)
    (ms : Fin ι.nsorts → Form E ℓ n .normal)
    (cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Form E ℓ n .normal)
    (qs : (t : Fin ι.nsorts) → (c : Fin (ι.nctors t)) → (j : Fin (ι.ctors t c).nrecFields) →
      Form.Choice E ℓ (n + (ι.ctors t c).nfields) (ι.fields t c j)) :
    Form.BlockElim E ℓ n ι
deriving DecidableEq

end

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Kind}

mutual

@[simp] def Form.rename {n m : Nat} (ρ : Ren n m) {k : Kind} : Form E ℓ n k → Form E ℓ m k
  | .proof p => .proof (p.rename ρ)
  | .sort u => .sort u
  | .forallE a b => .forallE (a.rename ρ) (b.rename ρ.lift)
  | .lam a b => .lam (a.rename ρ) (b.rename ρ.lift)
  | .ind η s ls ps as is => .ind η s ls (fun p => (ps p).rename ρ)
    (fun i => (as i).rename (ρ.liftN _)) (fun i => (is i).rename ρ)
  | .ctor η s c ls ps as fs rs => .ctor η s c ls (fun p => (ps p).rename ρ)
    (fun i => (as i).rename (ρ.liftN _))
    (fun f => (fs f).rename ρ) (fun r => (rs r).rename ρ)
  | .quot η u α r => .quot η u (α.rename ρ) (r.rename ρ)
  | .quotMk η u α r a => .quotMk η u (α.rename ρ) (r.rename ρ) (a.rename ρ)
  | .ne a => .ne (a.rename ρ)
  | .var i => .var (ρ i)
  | .const η ls h => .const η ls h
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .proj η h ls ps as f a => .proj η h ls (fun p => (ps p).rename ρ)
    (fun i => (as i).rename (ρ.liftN _)) f (a.rename ρ)
  | .projRecursive η h ls ps as j a => .projRecursive η h ls (fun p => (ps p).rename ρ)
    (fun i => (as i).rename (ρ.liftN _)) j (a.rename ρ)
  | .recr η s ls ps as vs preds sections b is a => .recr η s ls
    (fun p => (ps p).rename ρ) (fun i => (as i).rename (ρ.liftN _)) vs
    (fun i => (preds i).rename (ρ.liftN _).lift) (fun i => (sections i).rename (ρ.liftN _).lift)
    (b.rename ρ) (fun i => (is i).rename ρ) (a.rename ρ)
  | .quotLift η u v α r β f h a => .quotLift η u v (α.rename ρ) (r.rename ρ)
    (β.rename ρ) (f.rename ρ) (h.rename ρ) (a.rename ρ)

@[simp] def Form.Choice.rename {n m : Nat} (ρ : Ren n m) {α : IndArity} {d : FieldSig α} :
    Form.Choice E ℓ n d → Form.Choice E ℓ m d
  | .skip => .skip
  | .pi q => .pi (q.rename ρ.lift)
  | .leaf => .leaf
  | .input => .input
  | .nested b es => .nested (b.rename ρ) fun i => (es i).rename (ρ.liftN _)

@[simp] def Form.BlockElim.rename {n m : Nat} (ρ : Ren n m) {ι : IndSig} :
    Form.BlockElim E ℓ n ι → Form.BlockElim E ℓ m ι
  | ⟨u, ms, cs, qs⟩ =>
    ⟨u, fun t => (ms t).rename ρ, fun t c => (cs t c).rename ρ,
      fun t c j => (qs t c j).rename (ρ.liftN _)⟩

end

@[simp] theorem Form.rename_id (x : Form E ℓ n k) : x.rename Ren.id = x := by
  induction x using Form.rec
    (motive_3 := fun _ _ b => b.rename Ren.id = b)
    (motive_2 := fun _ _ _ q => q.rename Ren.id = q) <;> simp [Ren.id, *]

@[simp] theorem Form.Choice.rename_id {α : IndArity} {d : FieldSig α} (q : Form.Choice E ℓ n d) :
    q.rename Ren.id = q := by
  induction q using Form.Choice.rec
    (motive_3 := fun _ _ b => b.rename Ren.id = b)
    (motive_1 := fun _ _ x => x.rename Ren.id = x) <;> simp [Ren.id, *]

@[simp] theorem Form.rename_rename {m p : Nat} (ρ₂ : Ren m p) (ρ₁ : Ren n m)
    (x : Form E ℓ n k) : (x.rename ρ₁).rename ρ₂ = x.rename (ρ₂.comp ρ₁) := by
  induction x using Form.rec
    (motive_3 := fun _ _ b => ∀ {m p} (ρ₂ : Ren m p) ρ₁,
      (b.rename ρ₁).rename ρ₂ = b.rename (ρ₂.comp ρ₁))
    (motive_2 := fun _ _ _ q => ∀ {m p} (ρ₂ : Ren m p) ρ₁,
      (q.rename ρ₁).rename ρ₂ = q.rename (ρ₂.comp ρ₁)) generalizing m p <;> simp [*]
  case var => rfl

theorem lift_injective {m : Nat} {ρ : Ren n m} (hρ : Function.Injective ρ) :
    Function.Injective ρ.lift := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [hρ.eq_iff]
  exact fun h => (Fin.castSucc_ne_last _ h.symm).elim

theorem liftN_injective {m : Nat} {ρ : Ren n m} (hρ : Function.Injective ρ) (count : Nat) :
    Function.Injective (ρ.liftN count) := by
  induction count with
  | zero => exact hρ
  | succ _ ih => exact lift_injective ih

theorem Form.rename_injective {m : Nat} {ρ : Ren n m} (hρ : Function.Injective ρ) :
    Function.Injective (rename ρ : Form E ℓ n k → Form E ℓ m k) := by
  intro x y h
  induction x using Form.rec
    (motive_3 := fun _ _ b => ∀ {m} {ρ : Ren _ m}, Function.Injective ρ →
      ∀ {y}, b.rename ρ = BlockElim.rename ρ y → b = y)
    (motive_2 := fun _ _ _ q => ∀ {m} {ρ : Ren _ m}, Function.Injective ρ →
      ∀ {y}, q.rename ρ = Choice.rename ρ y → q = y) generalizing m
  case' skip | pi | leaf | input | nested | mk => rename_i m ρ hρ y h
  case skip | leaf | input => cases y <;> simp_all
  all_goals
    cases y <;> simp only [rename, Choice.rename, BlockElim.rename] at h <;> injection h
  all_goals
    subst_vars
    congr 1
  all_goals
    simp only [heq_eq_eq, funext_iff] at *
    intros
    solve_by_elim [lift_injective, liftN_injective]

noncomputable def witness (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (p : Expr ζ ℓ n) : Expr ζ ℓ n :=
  Classical.epsilon fun e => E[Γ] ⊢ e : p

mutual

noncomputable def Form.denote {n : Nat} {k : Kind} (Γ : Ctx ζ ℓ 0 n) :
    Form E ℓ n k → Expr ζ ℓ n
  | .proof p => witness E Γ (p.denote Γ)
  | .sort u => .sort u
  | .forallE a b => .forallE (a.denote Γ) (b.denote (Γ.snoc (a.denote Γ)))
  | .lam a b => .lam (a.denote Γ) (b.denote (Γ.snoc (a.denote Γ)))
  | .ind η s ls ps as is =>
    let ps' := fun p => (ps p).denote Γ
    let I := (E.get η).block
    .ind η s ls ps' (fun i => (as i).denote (Γ ++ I.inputTele ls ps' i)) (fun i => (is i).denote Γ)
  | .ctor η s c ls ps as fs rs =>
    let ps' := fun p => (ps p).denote Γ
    let I := (E.get η).block
    .ctor η s c ls ps' (fun i => (as i).denote (Γ ++ I.inputTele ls ps' i))
      (fun f => (fs f).denote Γ) (fun r => (rs r).denote Γ)
  | .quot η u α r => .quot η u (α.denote Γ) (r.denote Γ)
  | .quotMk η u α r a => .quotMk η u (α.denote Γ) (r.denote Γ) (a.denote Γ)
  | .ne a => a.denote Γ
  | .var i => .var i
  | .const η ls _ => .const η ls
  | .app f a => .app (f.denote Γ) (a.denote Γ)
  | .proj η h ls ps as f a =>
    let ps' := fun p => (ps p).denote Γ
    let I := (E.get η).block
    h.projTerm ⟨η, ls, ps', fun i => (as i).denote (Γ ++ I.inputTele ls ps' i)⟩ f (a.denote Γ)
  | .projRecursive η h ls ps as j a =>
    let ps' := fun p => (ps p).denote Γ
    let I := (E.get η).block
    h.projRecursive ⟨η, ls, ps', fun i => (as i).denote (Γ ++ I.inputTele ls ps' i)⟩ j (a.denote Γ)
  | .recr η s ls ps as vs preds sections b is a =>
    let ps' := fun p => (ps p).denote Γ
    let I := (E.get η).block
    let Δ i := Γ ++ I.inputTele ls ps' i
    let as' := fun i => (as i).denote (Δ i)
    .recr η s ls ps' as' vs
      (fun i => (preds i).denote ((Δ i).snoc (as' i)))
      (fun i => (sections i).denote ((Δ i).snoc (as' i))) (b.denote Γ I ls ps')
      (fun i => (is i).denote Γ) (a.denote Γ)
  | .quotLift η u v α r β f h a => .quotLift η u v (α.denote Γ) (r.denote Γ)
    (β.denote Γ) (f.denote Γ) (h.denote Γ) (a.denote Γ)

noncomputable def Form.Choice.denote {n : Nat} {α : IndArity} {d : FieldSig α} (Γ : Ctx ζ ℓ 0 n) :
    Form.Choice E ℓ n d → RecField ζ ℓ n d → FieldElim ζ ℓ n d
  | .skip, .const .. => .skip
  | .skip, .pi .. => .skip
  | .skip, .leaf .. => .skip
  | .skip, .input .. => .skip
  | .skip, .nested .. => .skip
  | .pi q, .pi t _ b => .pi (q.denote (Γ.snoc t) b)
  | .leaf, .leaf _ => .leaf
  | .input, .input _ => .input
  | .nested b es, .nested η ls ps args _ =>
    let I := (E.get η).block
    .nested (b.denote Γ I ls ps) fun i => (es i).denote (Γ ++ I.inputTele ls ps i) (args i)

noncomputable def Form.BlockElim.denote {n : Nat} {ι : IndSig} (Γ : Ctx ζ ℓ 0 n)
    (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n) :
    Form.BlockElim E ℓ n ι → Metalean.BlockElim ζ ℓ n ι
  | ⟨u, ms, cs, qs⟩ =>
    ⟨u, fun t => (ms t).denote Γ, fun t c => (cs t c).denote Γ, fun t c j =>
      let ctor := I.ctors t c
      (qs t c j).denote (Γ ++ ctor.ordinaryFieldTele ls ps) ((ctor.recursive j){ls}.subst (ps.liftN _))⟩

end

end Metalean.Normalisation

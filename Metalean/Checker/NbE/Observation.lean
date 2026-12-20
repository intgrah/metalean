/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax
import Metalean.Meta.DeriveDecEq

@[expose] public section

namespace Metalean.Checker.NbE

open Normalisation

variable {ζ : Sigs}

mutual

inductive Observation (ζ : Sigs) (ℓ : Nat) : Nat → Kind → Type where
  | proof {n} (p : Fin 1 → Observation ζ ℓ n .normal) : Observation ζ ℓ n .normal
  | sort {n} (u : Level ℓ) : Observation ζ ℓ n .normal
  | forallE {n} (A : Fin 1 → Observation ζ ℓ n .normal)
    (B : Fin 1 → Observation ζ ℓ (n + 1) .normal) : Observation ζ ℓ n .normal
  | lam {n} (A : Fin 1 → Observation ζ ℓ n .normal)
    (b : Fin 1 → Observation ζ ℓ (n + 1) .normal) : Observation ζ ℓ n .normal
  | ind {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Observation ζ ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Observation ζ ℓ (n + ι.arity i) .normal)
    (is : Fin (ι.nindices s) → Observation ζ ℓ n .normal) : Observation ζ ℓ n .normal
  | ctor {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Observation ζ ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Observation ζ ℓ (n + ι.arity i) .normal)
    (fs : Fin (ι.ctors s c).nfields → Observation ζ ℓ n .normal)
    (rs : Fin (ι.ctors s c).nrecFields → Observation ζ ℓ n .normal) : Observation ζ ℓ n .normal
  | quot {n} (η : Head ζ .init_quot) (u : Level ℓ)
    (α r : Fin 1 → Observation ζ ℓ n .normal) : Observation ζ ℓ n .normal
  | quotMk {n} (η : Head ζ .init_quot) (u : Level ℓ)
    (α r a : Fin 1 → Observation ζ ℓ n .normal) : Observation ζ ℓ n .normal
  | ne {n} (a : Fin 1 → Observation ζ ℓ n .neutral) : Observation ζ ℓ n .normal
  | var {n} (i : Var n) : Observation ζ ℓ n .neutral
  | const {n k kind} (η : Head ζ (.const kind k)) (ls : Fin k → Level ℓ)
    (h : kind ≠ .def) : Observation ζ ℓ n .neutral
  | app {n} (f : Fin 1 → Observation ζ ℓ n .neutral)
    (a : Fin 1 → Observation ζ ℓ n .normal) : Observation ζ ℓ n .neutral
  | proj {n} (idx : Nat) (a : Fin 1 → Observation ζ ℓ n .neutral) : Observation ζ ℓ n .neutral
  | recr {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Observation ζ ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Observation ζ ℓ (n + ι.arity i) .normal)
    (vs : Fin ι.nnestables → Level ℓ)
    (preds sections : (i : Fin ι.nnestables) → Observation ζ ℓ (n + ι.arity i + 1) .normal)
    (b : Observation.Block ζ ℓ n ι)
    (is : Fin (ι.nindices s) → Observation ζ ℓ n .normal)
    (a : Fin 1 → Observation ζ ℓ n .normal) : Observation ζ ℓ n .neutral
  | quotLift {n} (η : Head ζ .init_quot) (u v : Level ℓ)
    (α r β f h : Fin 1 → Observation ζ ℓ n .normal)
    (a : Fin 1 → Observation ζ ℓ n .neutral) : Observation ζ ℓ n .neutral
deriving DecidableEq

inductive Observation.Choice (ζ : Sigs) (ℓ : Nat) : Nat → {α : IndArity} → FieldSig α → Type where
  | skip {n α d} : Observation.Choice ζ ℓ n (α := α) d
  | pi {n α d} (b : Fin 1 → Observation.Choice ζ ℓ (n + 1) (α := α) d) :
    Observation.Choice ζ ℓ n (.pi d)
  | leaf {n α s} : Observation.Choice ζ ℓ n (α := α) (.leaf s)
  | input {n α i} : Observation.Choice ζ ℓ n (α := α) (.input i)
  | nested {n α κ fields t} {args : Fin (IndArity.nnestables κ) → FieldSig α}
    (b : Observation.Block ζ ℓ n ⟨κ, fields⟩)
    (es : (i : Fin κ.nnestables) → Observation.Choice ζ ℓ (n + κ.arity i) (args i)) :
    Observation.Choice ζ ℓ n (.nested κ fields t args)
deriving DecidableEq

inductive Observation.Block (ζ : Sigs) (ℓ : Nat) : Nat → IndSig → Type where
  | mk {n : Nat} {ι : IndSig} (u : Level ℓ)
    (ms : Fin ι.nsorts → Observation ζ ℓ n .normal)
    (cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Observation ζ ℓ n .normal)
    (qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nrecFields) →
      Observation.Choice ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)) :
    Observation.Block ζ ℓ n ι
deriving DecidableEq

end

variable {E : Env ζ} {ℓ n : Nat} {k : Kind}

mutual

@[simp] noncomputable def observe {n : Nat} {k : Kind} : Form E ℓ n k → Observation ζ ℓ n k
  | .proof p => .proof fun _ => observe p
  | .sort u => .sort u
  | .forallE A B => .forallE (fun _ => observe A) fun _ => observe B
  | .lam A b => .lam (fun _ => observe A) fun _ => observe b
  | .ind η s ls ps as is => .ind η s ls (fun i => observe (ps i)) (fun i => observe (as i))
    fun i => observe (is i)
  | .ctor η s c ls ps as fs rs => .ctor η s c ls (fun i => observe (ps i)) (fun i => observe (as i))
    (fun i => observe (fs i)) fun i => observe (rs i)
  | .quot η u α r => .quot η u (fun _ => observe α) fun _ => observe r
  | .quotMk η u α r a => .quotMk η u (fun _ => observe α) (fun _ => observe r) fun _ => observe a
  | .ne z => .ne fun _ => observe z
  | .var i => .var i
  | .const η ls h => .const η ls h
  | .app f a => .app (fun _ => observe f) fun _ => observe a
  | .proj idx a => .proj idx fun _ => observe a
  | .recr η s ls ps as vs preds secs b is a => .recr η s ls
    (fun i => observe (ps i)) (fun i => observe (as i)) vs
    (fun i => observe (preds i)) (fun i => observe (secs i)) (observeBlock b)
    (fun i => observe (is i)) fun _ => observe a
  | .quotLift η u v α r β f h a => .quotLift η u v (fun _ => observe α)
    (fun _ => observe r) (fun _ => observe β) (fun _ => observe f) (fun _ => observe h)
    fun _ => observe a

@[simp] noncomputable def observeChoice {n : Nat} {α : IndArity} {d : FieldSig α} :
    Form.Choice E ℓ n d → Observation.Choice ζ ℓ n d
  | .skip => .skip
  | .leaf => .leaf
  | .input => .input
  | .pi q => .pi fun _ => observeChoice q
  | .nested b es => .nested (observeBlock b) fun i => observeChoice (es i)

@[simp] noncomputable def observeBlock {n : Nat} {ι : IndSig} :
    Form.BlockElim E ℓ n ι → Observation.Block ζ ℓ n ι
  | ⟨u, ms, cs, qs⟩ => ⟨u, fun s => observe (ms s), fun s c => observe (cs s c),
    fun s c j => observeChoice (qs s c j)⟩

end

theorem observe_injective : Function.Injective (observe : Form E ℓ n k → _) := by
  intro x y h
  induction x using Form.rec
    (motive_3 := fun _ _ b => ∀ y, observeBlock b = observeBlock y → b = y)
    (motive_2 := fun _ _ _ q => ∀ y, observeChoice q = observeChoice y → q = y) with
  | skip y h | leaf y h | input y h => cases y <;> simp_all
  | pi _ ih y h =>
    cases y <;> simp [funext_iff] at h
    exact congrArg Form.Choice.pi (ih _ h)
  | nested _ _ ib ie y h =>
    cases y <;> simp [funext_iff] at h ⊢
    exact ⟨ib _ h.1, fun i => ie i _ (h.2 i)⟩
  | mk _ _ _ _ im ic iq y h =>
    cases y
    simp [funext_iff] at h ⊢
    have ⟨hu, hm, hc, hq⟩ := h
    exact ⟨hu, fun s => im s (hm s), fun s c => ic s c (hc s c),
      fun s c j => iq s c j _ (hq s c j)⟩
  | _ =>
    cases y <;> simp only [observe] at h <;> injection h
    subst_vars
    congr 1 <;> simp [funext_iff] at * <;> intros <;> solve_by_elim

end Metalean.Checker.NbE

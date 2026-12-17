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
    (is : Fin (ι.nindices s) → Form E ℓ n .normal) :
    Form E ℓ n .normal
  | ctor {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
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
    (h : (E.get η).block.IsStructure s c)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (f : Fin (ι.ctors s c).nfields)
    (a : Form E ℓ n .neutral) :
    Form E ℓ n .neutral
  | recr {n ι} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (ms : Fin ι.nsorts → Form E ℓ n .normal)
    (cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Form E ℓ n .normal)
    (is : Fin (ι.nindices s) → Form E ℓ n .normal)
    (a : Form E ℓ n .normal) :
    Form E ℓ n .neutral
  | quotLift {n} (η : Head ζ .quot) (u v : Level ℓ)
    (α r β f h : Form E ℓ n .normal) (a : Form E ℓ n .neutral) :
    Form E ℓ n .neutral
deriving DecidableEq

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Kind}

@[simp] def Form.rename {n m : Nat} (ρ : Ren n m) {k : Kind} : Form E ℓ n k → Form E ℓ m k
  | .proof p => .proof (p.rename ρ)
  | .sort u => .sort u
  | .forallE a b => .forallE (a.rename ρ) (b.rename ρ.lift)
  | .lam a b => .lam (a.rename ρ) (b.rename ρ.lift)
  | .ind η s ls ps is => .ind η s ls (fun p => (ps p).rename ρ) (fun i => (is i).rename ρ)
  | .ctor η s c ls ps fs rs => .ctor η s c ls (fun p => (ps p).rename ρ)
    (fun f => (fs f).rename ρ) (fun r => (rs r).rename ρ)
  | .quot η u α r => .quot η u (α.rename ρ) (r.rename ρ)
  | .quotMk η u α r a => .quotMk η u (α.rename ρ) (r.rename ρ) (a.rename ρ)
  | .ne a => .ne (a.rename ρ)
  | .var i => .var (ρ i)
  | .const η ls h => .const η ls h
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .proj η h ls ps f a => .proj η h ls (fun p => (ps p).rename ρ) f (a.rename ρ)
  | .recr η s ls u ps ms cs is a => .recr η s ls u (fun p => (ps p).rename ρ)
    (fun t => (ms t).rename ρ) (fun t c => (cs t c).rename ρ)
    (fun i => (is i).rename ρ) (a.rename ρ)
  | .quotLift η u v α r β f h a => .quotLift η u v (α.rename ρ) (r.rename ρ)
    (β.rename ρ) (f.rename ρ) (h.rename ρ) (a.rename ρ)

@[simp] theorem Form.rename_id (x : Form E ℓ n k) : x.rename Ren.id = x := by
  induction x with
  | var => rfl
  | _ => simp [*]

@[simp] theorem Form.rename_rename {m p : Nat} (ρ₂ : Ren m p) (ρ₁ : Ren n m)
    (x : Form E ℓ n k) : (x.rename ρ₁).rename ρ₂ = x.rename (ρ₂.comp ρ₁) := by
  induction x generalizing m p with
  | var => rfl
  | _ => simp [*]

theorem lift_injective {m : Nat} {ρ : Ren n m} (hρ : Function.Injective ρ) :
    Function.Injective ρ.lift := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [hρ.eq_iff]
  exact fun h => (Fin.castSucc_ne_last _ h.symm).elim

theorem Form.rename_injective {m : Nat} {ρ : Ren n m} (hρ : Function.Injective ρ) :
    Function.Injective (rename ρ : Form E ℓ n k → Form E ℓ m k) := by
  intro x y h
  induction x generalizing m <;> cases y <;> simp only [rename] at h <;> injection h
  all_goals
    subst_vars
    congr 1
  all_goals
    simp only [heq_eq_eq, funext_iff] at *
    solve_by_elim [lift_injective]

noncomputable def witness (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (p : Expr ζ ℓ n) : Expr ζ ℓ n :=
  Classical.epsilon fun e => E[Γ] ⊢ e : p

noncomputable def Form.denote {n : Nat} {k : Kind} (Γ : Ctx ζ ℓ 0 n) :
    Form E ℓ n k → Expr ζ ℓ n
  | .proof p => witness E Γ (p.denote Γ)
  | .sort u => .sort u
  | .forallE a b => .forallE (a.denote Γ) (b.denote (Γ.snoc (a.denote Γ)))
  | .lam a b => .lam (a.denote Γ) (b.denote (Γ.snoc (a.denote Γ)))
  | .ind η s ls ps is => .ind η s ls (fun p => (ps p).denote Γ) (fun i => (is i).denote Γ)
  | .ctor η s c ls ps fs rs => .ctor η s c ls (fun p => (ps p).denote Γ)
    (fun f => (fs f).denote Γ) (fun r => (rs r).denote Γ)
  | .quot η u α r => .quot η u (α.denote Γ) (r.denote Γ)
  | .quotMk η u α r a => .quotMk η u (α.denote Γ) (r.denote Γ) (a.denote Γ)
  | .ne a => a.denote Γ
  | .var i => .var i
  | .const η ls _ => .const η ls
  | .app f a => .app (f.denote Γ) (a.denote Γ)
  | .proj η h ls ps f a => h.projTerm η ls (fun p => (ps p).denote Γ) f (a.denote Γ)
  | .recr η s ls u ps ms cs is a => .recr η s ls u (fun p => (ps p).denote Γ)
    (fun t => (ms t).denote Γ) (fun t c => (cs t c).denote Γ)
    (fun i => (is i).denote Γ) (a.denote Γ)
  | .quotLift η u v α r β f h a => .quotLift η u v (α.denote Γ) (r.denote Γ)
    (β.denote Γ) (f.denote Γ) (h.denote Γ) (a.denote Γ)

end Metalean.Normalisation

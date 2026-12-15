/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Whnf
public import Metalean.Frontend.Table
public import Metalean.Checker.Slow.Permutation
public import Metalean.Syntax.Structure
public import Metalean.Syntax.Expr.Zeta
public import Metalean.Control

@[expose] public section

namespace Metalean.Checker.Slow

open Lean (Name)
open Frontend (Table)

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

def inferType {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Except Failure (Expr ζ ℓ n)
  | .var v => pure (Γ.get v)
  | .sort l => pure (.sort (.succ l))
  | .const η ls => pure (E.get η).constType{ls}.wkClosed
  | .ind η _ ls _ _ => pure (.sort (E.get η).block.level{ls})
  | .ctor η s c ls ps fds _ =>
    pure (.ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i)
  | .recr _ s _ _ _ ms _ is maj => pure (Inductive.motiveResult (ms s) is maj)
  | .quot _ l _ _ => pure (.sort (.max .one l))
  | .quotMk η l α r _ => pure (.quot η l α r)
  | .quotLift _ _ _ _ _ β _ _ _ => pure β
  | .quotInd _ _ _ _ β _ e => pure (.app β e)
  | .app f a => do
    let t ← inferType Γ f
    let some ⟨.forallE _ b, _⟩ := whnfCore E t | throw (.decline .unchecked)
    pure (b.inst a)
  | .lam t b => do pure (.forallE t (← inferType (Γ.snoc t) b))
  | .forallE t b => do
    let tt ← inferType Γ t
    let some ⟨.sort u, _⟩ := whnfCore E tt | throw (.decline .unchecked)
    let tb ← inferType (Γ.snoc t) b
    let some ⟨.sort v, _⟩ := whnfCore E tb | throw (.decline .unchecked)
    pure (.sort (.imax u v))
  | .letE _ v b => inferType Γ (b.inst v)
termination_by e => e.zetaHeight (fun _ => 0)
decreasing_by
  all_goals
    have h : Fin.snoc (fun _ : Var n => 0) 0 = (fun _ : Var (n + 1) => (0 : Nat)) :=
      Fin.snoc_init_self (fun _ => (0 : Nat))
    simp only [Expr.zetaHeight, Expr.zetaHeight_inst, h]
    omega

def project (table : Table) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (name : Name) (idx : Nat)
    (e : Expr ζ ℓ n) : Except Failure (Expr ζ ℓ n) := do
  let t ← inferType E Γ e
  let some ⟨.ind (ι := ι) η s ls ps _, _⟩ := whnfCore E t | throw (.reject .shape)
  let some (.ind pos sort) := table.get? name | throw (.reject (.unknownName name))
  unless η.position = pos ∧ s.val = sort do throw (.reject .shape)
  let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .shape)
  let c : Fin (ι.nctors s) := ⟨0, by omega⟩
  let ⟨hf⟩ ← guardProofOr (idx < (ι.ctors s c).nfields) (.reject .arity)
  let ⟨hs⟩ ← guardProofOr ((E.get η).block.IsStructure s c) (.reject .shape)
  pure (hs.projTerm η ls ps ⟨idx, hf⟩ e)

end Metalean.Checker.Slow

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Frontend.Intrinsic.Whnf
public import Metalean.Checker.Frontend.Table
public import Metalean.Syntax.Expr.Zeta
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean.Checker.Frontend.Intrinsic

open Lean (Name)

variable {ζ : Sigs} {E : Env ζ} (headStep : HeadStep E) {ℓ : Nat}

def inferType {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .var v => pure (Γ.get v)
  | .sort l => pure (.sort (.succ l))
  | .const η ls => pure (E.get η).constType{ls}.wkClosed
  | .ind η _ ls _ _ _ => pure (.sort (E.get η).block.level{ls})
  | .ctor η s c ls ps as fds _ =>
    pure (.ind η s ls ps as fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i)
  | .proj idx maj => do
    let t ← inferType Γ maj
    let some ⟨.ind (ι := ι) η s ls ps as _, _⟩ := whnfCore headStep t | none
    let ⟨hc⟩ ← guardProof (0 < ι.nctors s)
    let c : Fin (ι.nctors s) := ⟨0, hc⟩
    let ⟨h⟩ ← guardProof (Projectible ι s c)
    let f ← (ι.ctors s c).field? idx
    pure (h.projectionType E ⟨η, ls, ps, as⟩ f maj)
  | .recr _ s _ _ _ _ _ _ ⟨_, ms, _, _⟩ is maj => pure (Inductive.motiveResult (ms s) is maj)
  | .quot _ l _ _ => pure (.sort (.max .one l))
  | .quotMk η l α r _ => pure (.quot η l α r)
  | .quotLift _ _ _ _ _ β _ _ _ => pure β
  | .quotInd _ _ _ _ β _ e => pure (.app β e)
  | .app f a => do
    let t ← inferType Γ f
    let some ⟨.forallE _ b, _⟩ := whnfCore headStep t | none
    pure (b.inst a)
  | .lam t b => do pure (.forallE t (← inferType (Γ.snoc t) b))
  | .forallE t b => do
    let tt ← inferType Γ t
    let some ⟨.sort u, _⟩ := whnfCore headStep tt | none
    let tb ← inferType (Γ.snoc t) b
    let some ⟨.sort v, _⟩ := whnfCore headStep tb | none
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
    (e : Expr ζ ℓ n) : Option Nat := do
  let t ← inferType headStep Γ e
  let some ⟨.ind (ι := ι) η s _ _ _ _, _⟩ := whnfCore headStep t | none
  let some (.ind pos sort block) := table.get? name | none
  unless η.position = pos ∧ s.val = sort do none
  let ⟨hc⟩ ← guardProof (0 < ι.nctors s)
  let c : Fin (ι.nctors s) := ⟨0, hc⟩
  let (_, f) ← block.projection (ι := ι) s c idx
  pure f.val

end Metalean.Checker.Frontend.Intrinsic

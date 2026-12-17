/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Frontend.Slow.Whnf
public import Metalean.Frontend.Table
public import Metalean.Syntax.Structure
public import Metalean.Syntax.Expr.Zeta
public import Metalean.Control.Guard

@[expose] public section

namespace Metalean.Frontend.Slow

open Lean (Name)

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

def projectField {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : Projectible ι s c) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    {n : Nat} (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  let I := (E.get η).block
  let ctor := I.ctors s c
  let ps' := fun p => (ps p).wk
  let x := Expr.var (ζ := ζ) (ℓ := ℓ) (Fin.last n)
  let (type, u) :=
    if hf : f.val < (ι.ctors s c).nfields then
      let j : Fin (ι.ctors s c).nfields := ⟨f.val, hf⟩
      let previous := fun i : Fin f.val => projectField h η ls ps' (i.castLE f.isLt.le) x
      (ctor.fieldType ls ps' j previous, (ctor.ordinary j).level{ls})
    else
      let r : Fin (ι.ctors s c).nrecFields := ⟨f.val - (ι.ctors s c).nfields, by omega⟩
      let fields := fun i : Fin (ι.ctors s c).nfields => projectField h η ls ps' (i.castAdd _) x
      (ctor.recursiveFieldExpr η ls ps' fields r, I.level{ls})
  let motive := Expr.lam (.ind η s ls ps h.no_indices.elim) type
  let result := Expr.app motive maj
  let ms := fun t : Fin ι.nsorts =>
    if t = s then motive else
    let identityType := Expr.forallE result result.wk
    Ctx.lam (identityType.wkN (ι.nindices t + 1)) (I.motiveTele η ls ps t)
  let field := Fin.append ((ι.ctors s c).caseOrdinary (n := n)) (ι.ctors s c).caseRecursive f
  let minor := Ctx.lam field (I.caseTele η ls ps ms s c)
  let mins := fun (t : Fin ι.nsorts) (d : Fin (ι.nctors t)) =>
    if t = s then minor else
    let csig := ι.ctors t d
    let identity := Expr.lam result (.var (Fin.last n))
    let body := ((identity.wkN csig.nfields).wkN csig.nrecFields).wkN csig.nrecFields
    Ctx.lam body (I.caseTele η ls ps ms t d)
  .recr η s ls u ps ms mins h.no_indices.elim maj
termination_by f.val

def project (table : Table) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (name : Name) (idx : Nat)
    (e : Expr ζ ℓ n) : Except Failure (Expr ζ ℓ n) := do
  let t ← inferType E Γ e
  let some ⟨.ind (ι := ι) η s ls ps _, _⟩ := whnfCore E t | throw (.reject .shape)
  let some (.ind pos sort) := table.get? name | throw (.reject (.unknownName name))
  unless η.position = pos ∧ s.val = sort do throw (.reject .shape)
  let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .shape)
  let c : Fin (ι.nctors s) := ⟨0, by omega⟩
  if hs : (E.get η).block.IsStructure s c then
    let ⟨hf⟩ ← guardProofOr (idx < (ι.ctors s c).nfields) (.reject .arity)
    return hs.projTerm η ls ps ⟨idx, hf⟩ e
  unless (E.get η).block.LargeElim do throw (.reject .shape)
  let (⟨h⟩, f) ← table.projection (ι := ι) name s c idx
  pure (projectField E h η ls ps f e)

end Metalean.Frontend.Slow

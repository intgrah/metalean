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
public import Metalean.Control

@[expose] public section

namespace Metalean.Checker.Slow

open Lean (Name)
open Frontend (Table)

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

partial def inferType {n : Nat} (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Except Failure (Expr ζ ℓ n)
  | .var v => pure (Γ.get v)
  | .sort l => pure (.sort (.succ l))
  | .const η ls => pure (E.get η).constType{ls}.wkClosed
  | .ind η _ ls _ _ => pure (.sort (E.get η).block.level{ls})
  | .ctor η s c ls ps fds _ =>
    pure (.ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i)
  | .recr _ s _ _ _ ms _ is maj => pure (Inductive.motiveResult (ms s) is maj)
  | .quot _ l _ _ => pure (.sort l)
  | .quotMk η l α r _ => pure (.quot η l α r)
  | .quotLift _ _ _ _ _ β _ _ _ => pure β
  | .quotInd _ _ _ _ β _ e => pure (.app β e)
  | .app f a => do
    let t ← inferType Γ f
    let ⟨.forallE _ b, _⟩ ← whnfCore E t | throw (.decline .unchecked)
    pure (b.inst a)
  | .lam t b => do pure (.forallE t (← inferType (Γ.snoc t) b))
  | .forallE t b => do
    let tt ← inferType Γ t
    let ⟨.sort u, _⟩ ← whnfCore E tt | throw (.decline .unchecked)
    let tb ← inferType (Γ.snoc t) b
    let ⟨.sort v, _⟩ ← whnfCore E tb | throw (.decline .unchecked)
    pure (.sort (.imax u v))
  | .letE _ v b => inferType Γ (b.inst v)

section Projection

variable {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

mutual

partial def projectField (h : Frontend.Projectible ι s c)
    {n : Nat} (Γ : Ctx ζ ℓ 0 n) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) (maj : Expr ζ ℓ n) :
    Except Failure (Expr ζ ℓ n) := do
  let I := (E.get η).block
  let Δ := I.motiveTele η ls ps s
  let (type, u) ← projectFieldType h (Γ ++ Δ) ls
    (fun p => (ps p).wkN (ι.nindices s + 1)) f (.var (Fin.last (n + ι.nindices s)))
  let motive := Ctx.lam type Δ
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
  pure (.recr η s ls u ps ms mins h.no_indices.elim maj)

partial def projectFieldType (h : Frontend.Projectible ι s c)
    {n : Nat} (Γ : Ctx ζ ℓ 0 n) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) (maj : Expr ζ ℓ n) :
    Except Failure (Expr ζ ℓ n × Level ℓ) := do
  let I := (E.get η).block
  let mut type := Ctx.pi .prop ((I.ctors s c).fieldTele η ls ps)
  for hj : j in [:f.val] do
    let ⟨.forallE _ body, _⟩ ← whnfCore E type | throw (.decline .unchecked)
    match rename? (fun v => if h : v.val < n then some ⟨v.val, h⟩ else none) body with
    | some rest => type := rest
    | none =>
      let projected ← projectField h Γ ls ps ⟨j, hj.upper.trans f.isLt⟩ maj
      type := body.inst projected
  let ⟨.forallE field _, _⟩ ← whnfCore E type | throw (.decline .unchecked)
  let fieldType ← inferType E Γ field
  let ⟨.sort l, _⟩ ← whnfCore E fieldType | throw (.decline .unchecked)
  unless I.LargeElim ∨ l = .zero do throw (.reject .propProjection)
  pure (field, l)

end

end Projection

def project (table : Table) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (name : Name) (idx : Nat)
    (e : Expr ζ ℓ n) : Except Failure (Expr ζ ℓ n) := do
  let t ← inferType E Γ e
  let .ok ⟨.ind (ι := ι) η s ls ps _, _⟩ := whnfCore E t | throw (.reject .shape)
  let some (.ind pos sort) := table.get? name | throw (.reject (.unknownName name))
  unless η.position = pos ∧ s.val = sort do throw (.reject .shape)
  let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .shape)
  let c : Fin (ι.nctors s) := ⟨0, by omega⟩
  if hs : (E.get η).block.IsStructure s c then
    let ⟨hf⟩ ← guardProofOr (idx < (ι.ctors s c).nfields) (.reject .arity)
    return hs.projTerm η ls ps ⟨idx, hf⟩ e
  let (⟨h⟩, f) ← table.projection (ι := ι) name s c idx
  projectField E η s c h Γ ls ps f e

end Metalean.Checker.Slow

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Frontend.Slow.Elimination
public import Metalean.Syntax.Inductive.Pre
public import Metalean.Syntax.Lookup
public import Metalean.Syntax.Quot
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean.Frontend.Slow

open Lean (Name)

variable {ζ : Sigs} {ℓ n nsorts : Nat}

def translateLevel (lps : List Name) : Export.Level → Except Failure (Level lps.length)
  | .zero => pure .zero
  | .succ l => .succ <$> translateLevel lps l
  | .max l₁ l₂ => do pure (.max (← translateLevel lps l₁) (← translateLevel lps l₂))
  | .imax l₁ l₂ => do pure (.imax (← translateLevel lps l₁) (← translateLevel lps l₂))
  | .param name =>
    match lps.finIdxOf? name with
    | some p => pure (.param p)
    | none => throw (.reject .unknownLevelParam)

def tupleOf {α : Type*} (k : Nat) (xs : List α) : Except Failure (Fin k → α) :=
  if h : xs.length = k then pure fun i => xs[i.val]'(by omega) else throw (.reject .arity)

def translateLevels (lps : List Name) (k : Nat) (us : List Export.Level) :
    Except Failure (Fin k → Level lps.length) := do
  tupleOf k (← us.mapM (translateLevel lps))

abbrev Projector (ζ : Sigs) :=
  ∀ {ℓ n : Nat}, Ctx ζ ℓ 0 n → Name → Nat → Expr ζ ℓ n → Except Failure (Expr ζ ℓ n)

def saturate (arity : Nat) (args : List (Expr ζ ℓ n))
    (node : ∀ {m}, (Fin arity → Expr ζ ℓ m) → Except Failure (Expr ζ ℓ m))
    (tele : Unit → Except Failure (Ctx ζ ℓ 0 arity)) : Except Failure (Expr ζ ℓ n) :=
  applySaturated (fun e xs => e.appList xs) arity args node fun _ => do
    let Γ ← tele ()
    pure (Γ.lam (← node Expr.var)).wkClosed

def translateQuot (η : Head ζ .quot) (eqHead : Head ζ (.inductive Eq.sig))
    (args : List (Expr ζ ℓ n)) (us : List (Level ℓ)) :
    Export.QuotKind → Except Failure (Expr ζ ℓ n)
  | .type => do
    let [u] := us | throw (.reject .arity)
    saturate 2 args (fun a => pure (.quot η u (a 0) (a 1))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩)]
  | .ctor => do
    let [u] := us | throw (.reject .arity)
    saturate 3 args (fun a => pure (.quotMk η u (a 0) (a 1) (a 2))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩]
  | .lift => do
    let [u, v] := us | throw (.reject .arity)
    saturate 6 args (fun a => pure (.quotLift η u v (a 0) (a 1) (a 2) (a 3) (a 4) (a 5))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩), .sort v,
        .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩),
        Quot.compatType eqHead v (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
          (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩),
        .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)]
  | .ind => do
    let [u] := us | throw (.reject .arity)
    saturate 5 args (fun a => pure (.quotInd η u (a 0) (a 1) (a 2) (a 3) (a 4))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩),
        Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
        Quot.minorType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
          (.var ⟨2, by omega⟩),
        .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)]

variable (E : Env ζ) (table : Table) (defs : Export.Definitions)
  (lps : List Name) (project : Projector ζ)

mutual

partial def translateBinding {n : Nat}
    (us : List Export.Level) (args : List (Expr ζ lps.length n)) :
    Binding → Except Failure (Expr ζ lps.length n)
  | .const pos => do
    let some ⟨.const _ nlevels, η⟩ := ζ.lookup pos | throw .internal
    let ls ← translateLevels lps nlevels us
    pure ((Expr.const η ls).appList args)
  | .quot pos kind => do
    let some ⟨.quot, η⟩ := ζ.lookup pos | throw .internal
    let us ← us.mapM (translateLevel lps)
    translateQuot η (E.get η).eqHead args us kind
  | .ind pos s B => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let some sort := B.sorts[s]? | throw .internal
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) .internal
    let s : Fin ι.nsorts := ⟨s, hs⟩
    let ls ← translateLevels lps ι.nlevels us
    let π ← B.order.perm (ι.nparams + ι.nnestables)
    saturate (ι.nparams + ι.nnestables + ι.nindices s) args
      (fun a =>
        let (ps, is) := (Fin.appendEquiv _ (ι.nindices s)).symm a
        pure ((indArgs η ls π ps).ind s is))
      fun _ => bindingTele B us sort.indices _
  | .ctor pos s c B => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let some ctor := B.sorts[s]?.bind (·.ctors[c]?) | throw .internal
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) .internal
    let s : Fin ι.nsorts := ⟨s, hs⟩
    let ⟨hc⟩ ← guardProofOr (c < ι.nctors s) .internal
    let c : Fin (ι.nctors s) := ⟨c, hc⟩
    let χ := ι.ctors s c
    let ls ← translateLevels lps ι.nlevels us
    let π ← B.order.perm (ι.nparams + ι.nnestables)
    let τ ← ctor.order.perm (χ.nfields + χ.nrecFields)
    saturate (ι.nparams + ι.nnestables + (χ.nfields + χ.nrecFields)) args
      (fun a =>
        let (ps, fs, xs) := ctorArgs (ι.nparams + ι.nnestables) χ τ a
        pure ((indArgs η ls π ps).ctor s c fs xs))
      fun _ => bindingTele B us ctor.fields _
  | .recr blocks index s => do
    let some root := blocks[0]? | throw .internal
    let some ⟨.inductive ι, η⟩ := ζ.lookup root.pos | throw .internal
    let (u, rest) ← recLevels ι.nlevels us
    let ls ← translateLevels lps ι.nlevels rest
    let r ← elimination defs blocks index s u rest
    let Γ ← buildClosed r.binders.reverse
    let mins ← r.minors.mapIdxM fun i minor => do
      let extra := r.minors.size - 1 - i + r.major.length
      translateWith Γ (Scope.id _) [] (minor.adapter.rename (· + extra))
    let body ← eliminate E r blocks index s η ls (← translateLevel lps u) mins
    applySaturated (fun e xs => e.appList xs) r.binders.reverse.length args
      (fun σ => pure (body.subst σ)) fun _ => pure (Γ.lam body).wkClosed

partial def bindingTele (B : Block) (us : List Export.Level) (ts : List Export.Expr) (k : Nat) :
    Except Failure (Ctx ζ lps.length 0 k) := do
  let levels := B.levelParams.zip us
  let rev := (B.params ++ ts).reverse.map (·.instLevels fun p => (levels.lookup p).getD (.param p))
  let ⟨h⟩ ← guardProofOr (rev.length = k) .internal
  let Γ ← buildClosed rev
  pure (h ▸ Γ)

partial def buildClosed : (rev : List Export.Expr) → Except Failure (Ctx ζ lps.length 0 rev.length)
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildClosed rest
    let t' ← translateWith Γ (Scope.id rest.length) [] t
    pure (Γ.snoc t')

partial def translateWith {n : Nat} (Γ : Ctx ζ lps.length 0 n) (ρ : Scope n)
    (args : List (Expr ζ lps.length n)) : Export.Expr → Except Failure (Expr ζ lps.length n)
  | .bvar i =>
    match ρ i with
    | some v => pure ((Expr.var v).appList args)
    | none => throw (.reject .unboundVariable)
  | .sort l => do pure ((Expr.sort (← translateLevel lps l)).appList args)
  | .const name us =>
    match table.get? name with
    | none => throw (.reject (.unknownName name))
    | some binding => translateBinding us args binding
  | .app fn arg => do
    let arg ← translateWith Γ ρ [] arg
    translateWith Γ ρ (arg :: args) fn
  | .lam type body => do
    let type' ← translateWith Γ ρ [] type
    pure ((Expr.lam type' (← translateWith (Γ.snoc type') ρ.push [] body)).appList args)
  | .forallE type body => do
    let type' ← translateWith Γ ρ [] type
    pure ((Expr.forallE type' (← translateWith (Γ.snoc type') ρ.push [] body)).appList args)
  | .letE type value body => do
    let type' ← translateWith Γ ρ [] type
    pure ((Expr.letE type' (← translateWith Γ ρ [] value)
      (← translateWith Γ ρ [] (body.inst value)).wk).appList args)
  | .proj name idx e => do
    pure ((← project Γ name idx (← translateWith Γ ρ [] e)).appList args)
  | .natLit _ => throw (.decline .literal)
  | .stringLit _ => throw (.decline .literal)

end

def translate {n : Nat} (Γ : Ctx ζ lps.length 0 n) (ρ : Scope n) (e : Export.Expr) :
    Except Failure (Expr ζ lps.length n) :=
  translateWith E table defs lps project Γ ρ [] e

def buildFrom {m : Nat} (base : Ctx ζ lps.length 0 m) (ρ : Scope m) :
    (rev : List Export.Expr) → Except Failure (Ctx ζ lps.length m (m + rev.length))
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildFrom base ρ rest
    let t' ← translate E table defs lps project (base ++ Γ) (ρ.pushN rest.length) t
    pure (Γ.snoc t')

def preRecField {α : IndArity} {n : Nat} (Γ : Ctx ζ lps.length 0 n) (ρ : Scope n) :
    (f : FieldShape α) → Except Failure (PreRecField ζ lps.length n f.sig)
  | .const t => .const <$> translate E table defs lps project Γ ρ t
  | .pi t b => do
    let dom ← translate E table defs lps project Γ ρ t
    return .pi dom (← preRecField (Γ.snoc dom) ρ.push b)
  | .leaf s is => do
    let is ← is.mapM (translate E table defs lps project Γ ρ)
    return .leaf (← tupleOf (α.nindices s) is)
  | .input i xs => do
    let xs ← xs.mapM (translate E table defs lps project Γ ρ)
    return .input (← tupleOf (α.arity i) xs)
  | .nested pos κ s us params args indices => do
    let some ⟨.inductive κ', η⟩ := ζ.lookup pos | throw .internal
    let ⟨h⟩ ← guardProofOr (κ' = κ) .internal
    let η : Head ζ (.inductive κ) := h ▸ η
    let ls ← translateLevels lps κ.nlevels us
    let ps ← tupleOf κ.nparams (← params.mapM (translate E table defs lps project Γ ρ))
    let as ← Fin.mapM fun i : Fin κ.nnestables =>
      preRecField (Γ ++ (E.get η).block.inputTele ls ps i) (ρ.pushN (κ.arity i)) (args i)
    let is ← tupleOf (κ.nindices s) (← indices.mapM (translate E table defs lps project Γ ρ))
    return .nested η ls ps as is

def buildBinders {m : Nat} (Γ : Ctx ζ lps.length 0 m) (binders : Array Binder)
    (scope : (j : Nat) → Nat → Scope (m + j)) :
    (count : Nat) → count ≤ binders.size → Except Failure (Ctx ζ lps.length m (m + count))
  | 0 => fun _ => pure .nil
  | count + 1 => fun h => do
    let Δ ← buildBinders Γ binders scope count (by omega)
    let b := binders[count]'(by omega)
    let t ← translate E table defs lps project (Γ ++ Δ) (scope count b.leanPos) b.type
    pure (Δ.snoc t)

def preCtorOf (D : Declaration nsorts) (params : Ctx ζ D.levelParams.length 0 D.sig.nparams)
    (s : Fin nsorts) (c : Fin (D.sig.nctors s)) : Except Failure (PreCtorDecl ζ D.sig s c) := do
  let shape := (D.sorts s).shapes[c.val]'c.isLt
  let scope := fieldScope D.order shape.decl.order D.sig.nparams
  let fields ← buildBinders E table defs D.levelParams project params shape.ords
    (fun k j => scope j (D.sig.nparams + k)) shape.ords.size le_rfl
  let ordinary := fun f : Fin shape.ords.size =>
    fields.entry (p := D.sig.nparams + f.val) (by omega) (by omega)
  let Γ := params ++ fields
  let recursive ← Fin.mapM fun j : Fin (D.sig.ctors s c).nrecFields =>
    let b := shape.recs[j.val]'j.isLt
    preRecField E table defs D.levelParams project Γ (scope b.leanPos _) (D.fields s c j)
  let indices ← shape.decl.indices.mapM (translate E table defs D.levelParams project Γ
    (scope shape.decl.fields.length _))
  let targetIndices ← tupleOf (D.sig.nindices s) indices
  pure { ordinary, recursive, targetIndices }

def analyzeBlock (E : Env ζ) (table : Table) (project : Projector ζ) (types : List Export.InductiveType)
    (ctors : List Export.Constructor) (defs : Export.Definitions := ∅) :
    Except Failure (BlockResult (PreInductive ζ)) := do
  let D ← shapeBlock table types ctors defs
  let ⟨hpos⟩ ← guardProofOr (0 < types.length) (.reject .shape)
  let levels ← Fin.mapM fun s : Fin types.length => translateLevel D.levelParams (D.sorts s).level
  let level := levels ⟨0, hpos⟩
  if ∃ s, levels s ≠ level then throw (.reject .shape)
  let Δ ← buildBinders E table defs D.levelParams project .nil D.ordinary
    (fun k j => paramScope D.order j (0 + k)) D.ordinary.size le_rfl
  let params : Ctx ζ D.levelParams.length 0 D.ordinary.size := Nat.zero_add D.ordinary.size ▸ Δ
  let inputs ← Fin.mapM fun i : Fin D.inputs.size =>
    buildFrom E table defs D.levelParams project params (paramScope D.order D.inputs[i].leanPos _)
      D.inputs[i].bindersRev
  let inputLevels ← Fin.mapM fun i : Fin D.inputs.size => translateLevel D.levelParams D.inputs[i].level
  let indices ← Fin.mapM fun s : Fin types.length =>
    buildFrom E table defs D.levelParams project params (paramScope D.order D.params.length _)
      (D.sorts s).indicesRev
  let ctors ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM fun c : Fin (D.sig.nctors s) => preCtorOf E table defs project D params s c
  pure {
    ι := D.sig
    pre := { params, inputs, inputLevels, indices, level, ctors }
    bindings := ← blockBindings table defs ζ.length D.block }

end Metalean.Frontend.Slow

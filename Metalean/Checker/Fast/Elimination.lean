/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Inductive
public import Metalean.Frontend.Elimination

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Elimination Specialization Traversal Path)

def indArgs (ι : IndSig) (pos : Nat) (ls : Array FLevel)
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables)))
    (a : Fin (ι.nparams + ι.nnestables) → FExpr) : FIndArgs :=
  let (ps, as) := (Fin.appendEquiv ι.nparams ι.nnestables).symm (a ∘ π.symm)
  let inputs := Array.ofFn fun i : Fin ι.nnestables =>
    (ι.arity i, (as i).apps (Array.ofFn fun j : Fin (ι.arity i) => .bvar j.rev.val))
  ⟨pos, ls, Array.ofFn ps, inputs⟩

def FIndArgs.eliminator (a : FIndArgs) (I : FInductive) (n : Nat) (u : FLevel)
    (ms mins : FCtx) (qs : FChoices) : FEliminator :=
  let preds := a.inputs.map fun (k, t) => (k + 1, (t.openBVars n k).closeFVars n (k + 1))
  let secs := a.inputs.map fun (k, _) => (k + 1, FExpr.bvar 0)
  ⟨a, I.inputLevels.map (·{a.levels}), preds, secs, u, ms, mins, qs⟩

variable (r : Elimination) (blocks : Array Specialization) in
mutual

partial def fieldElim : Traversal → Option FChoice
  | .skip => some .skip
  | .pi q => .pi <$> fieldElim q
  | .leaf => some .leaf
  | .input => some .input
  | .nested i args => do
    let qs ← fieldElims (← blocks[i]?)
    return .nested qs.motiveStart qs.minorStart qs.fields (← args.mapM fieldElim)

partial def fieldElims (S : Specialization) : Option FChoices := do
  let qs ← (Array.range S.block.minorCount).mapM fun j => do
    let m ← r.minors[S.minorStart + j]?
    m.choices.mapM fieldElim
  return ⟨S.motiveStart, S.minorStart, qs⟩

end

variable (F : FEnv)

variable (t : Nat) (is : FCtx) (maj : FExpr) in
mutual

partial def applyEliminator (n : Nat) (r : FEliminator) : Path → Option FExpr
  | .here => some (r.apply t is maj)
  | .field s c j p => do
    let some (.inductive ι I) := F[r.args.pos]? | none
    let ctor ← (← I.ctors[s]?)[c]?
    let ⟨hs⟩ ← guardProof (s < ι.nsorts)
    let ⟨hc⟩ ← guardProof (c < ι.nctors ⟨s, hs⟩)
    let qs ← r.choices.fields[(minorIndex ι ⟨s, hs⟩ ⟨c, hc⟩).val]?
    let args := r.args.params ++ FExpr.fvars n ctor.ordinary.size
    applyField (n + ctor.ordinary.size) I r args (← ctor.recursive[j]?) (← qs[j]?) p
  | .pi .. | .arg .. | .nested .. => none

partial def applyField (n : Nat) (I : FInductive) (r : FEliminator) (args : FCtx) :
    FRecField → FChoice → Path → Option FExpr
  | .pi _ _ b, .pi q, .pi p =>
    applyField (n + 1) I r (args.push (.fvar n)) b q p
  | .nested pos _ _ _ as _, .nested _ _ _ es, .arg i p => do
    let some (.inductive κ _) := F[pos]? | none
    let ⟨hi⟩ ← guardProof (i < κ.nnestables)
    let k := κ.arity ⟨i, hi⟩
    applyField (n + k) I r (args ++ FExpr.fvars n k) (← as[i]?) (← es[i]?) p
  | .nested pos _ ls ps as _, .nested m c qs es, .nested p => do
    let some (.inductive κ _) := F[pos]? | none
    let xs ← Fin.mapM fun i : Fin κ.nnestables => do
      let k := κ.arity i
      let x ← (← as[i.val]?).interpret F I r (args ++ FExpr.fvars n k) (n + k) (← es[i.val]?)
      return (k, x)
    let r' := FEliminator.ofLiftings n pos (ls.map (·{r.args.levels}))
      (ps.map fun x => x{r.args.levels}.instFVars args) (Array.ofFn xs)
      r.level r.motives r.minors ⟨m, c, qs⟩
    applyEliminator n r' p
  | _, _, _ => none

end

def eliminate (r : Elimination) (blocks : Array Specialization)
    (index s : Nat) (ls : Array FLevel) (u : FLevel) (mins : FCtx) : Except Failure FExpr := do
  let some root := blocks[0]? | throw .internal
  let some (.inductive ι I) := (F[root.pos]? : Option FEntry) | throw .internal
  let some path := r.path blocks index 0 | throw .internal
  let some qs := fieldElims r blocks root | throw .internal
  let π ← root.block.order.perm (ι.nparams + ι.nnestables)
  let a := indArgs ι root.pos ls π (fun p => .fvar p.val)
  let ms := FExpr.fvars r.params.length r.motives.length
  let n := r.binders.length
  let recursor := a.eliminator I n u ms mins qs
  let is := FExpr.fvars (n - r.major.length) (r.major.length - 1)
  let some e := applyEliminator F s is (.fvar (n - 1)) n recursor path | throw .internal
  unless e.fvarRange ≤ n do throw (.reject .positivity)
  return e

end Metalean.Checker.Fast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Frontend.Elimination
public import Metalean.Frontend.Slow.Permutation
public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Lookup

@[expose] public section

namespace Metalean.Frontend.Slow

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

def indArgs (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables)))
    (a : Subst ζ ℓ (ι.nparams + ι.nnestables) n) : IndArgs ζ ℓ n ι :=
  let (ps, as) := (Fin.appendEquiv ι.nparams ι.nnestables).symm (a ∘ π.symm)
  ⟨η, ls, ps, fun i => (as i).applyBound (ι.arity i)⟩

def getVar (i : Nat) : Except Failure (Expr ζ ℓ n) :=
  if h : i < n then pure (.var ⟨i, h⟩) else throw .internal

def minorPos (ι : IndSig) (S : Specialization)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Nat :=
  S.minorStart + (Fin.encodeSigma ι.nctors ⟨s, c⟩).val

variable (r : Elimination) (blocks : Array Specialization) (u : Level ℓ)
  (mins : Array (Expr ζ ℓ n)) in
mutual

partial def fieldElim {m : Nat} (σ : Subst ζ ℓ n m) {α : IndArity} :
    (d : FieldSig α) → Traversal → Except Failure (FieldElim ζ ℓ m d)
  | _, .skip => pure .skip
  | .pi b, .pi q => .pi <$> fieldElim (σ.comp Subst.wk) b q
  | .leaf _, .leaf => pure .leaf
  | .input _, .input => pure .input
  | .nested κ fields _ ds, .nested index args => do
    let some S := blocks[index]? | throw .internal
    let b ← blockElim σ ⟨κ, fields⟩ S
    let es ← Fin.mapM fun i : Fin κ.nnestables => do
      let some e := args[i.val]? | throw .internal
      fieldElim (σ.comp (Subst.wkN (κ.arity i))) (ds i) e
    return .nested b es
  | _, _ => throw .internal

partial def blockElim {m : Nat} (σ : Subst ζ ℓ n m) (ι : IndSig) (S : Specialization) :
    Except Failure (BlockElim ζ ℓ m ι) := do
  let ms ← Fin.mapM fun s : Fin ι.nsorts => do
    let i := r.params.length + S.motiveStart + s.val
    let ⟨h⟩ ← guardProofOr (i < n) .internal
    pure (σ ⟨i, h⟩)
  let cs ← Fin.mapM fun s => Fin.mapM fun c => do
    let some b := mins[minorPos ι S s c]? | throw .internal
    pure (b.subst σ)
  let qs ← Fin.mapM fun s => Fin.mapM fun c => do
    let some minor := r.minors[minorPos ι S s c]? | throw .internal
    Fin.mapM fun j : Fin (ι.ctors s c).nrecFields => do
      let some q := minor.choices[j.val]? | throw .internal
      fieldElim (σ.comp (Subst.wkN (ι.ctors s c).nfields)) (ι.fields s c j) q
  return ⟨u, ms, cs, qs⟩

end

variable (E : Env ζ) (t : Nat) (args : List (Expr ζ ℓ n)) in
mutual

partial def applyEliminator {m : Nat} {ι : IndSig} (F : Eliminator ζ ℓ m ι) (h : n ≤ m) :
    Path → Except Failure (Expr ζ ℓ n)
  | .here => do
    let ⟨ht⟩ ← guardProofOr (t < ι.nsorts) .internal
    let s : Fin ι.nsorts := ⟨t, ht⟩
    let ⟨ha⟩ ← guardProofOr (args.length = ι.nindices s + 1) .internal
    let a := fun i : Fin (ι.nindices s + 1) => (args[i.val]'(by omega)).rename (Fin.castLE h)
    let e := F.apply s (fun i => a i.castSucc) (a (Fin.last _))
    let some e := rename? (fun i => if h : i.val < n then some ⟨_, h⟩ else none) e
      | throw (.reject .positivity)
    return e
  | .field s c j path => do
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) .internal
    let s : Fin ι.nsorts := ⟨s, hs⟩
    let ⟨hc⟩ ← guardProofOr (c < ι.nctors s) .internal
    let c : Fin (ι.nctors s) := ⟨c, hc⟩
    let ⟨hj⟩ ← guardProofOr (j < (ι.ctors s c).nrecFields) .internal
    let j : Fin (ι.ctors s c).nrecFields := ⟨j, hj⟩
    applyField (F.subst (Subst.wkN (ι.ctors s c).nfields)) (by omega)
      (F.args.recField E s c j) (F.choices s c j) path
  | _ => throw .internal

partial def applyField {m : Nat} {ι : IndSig} (F : Eliminator ζ ℓ m ι) (h : n ≤ m)
    {d : FieldSig ι.toIndArity} :
    RecField ζ ℓ m d → FieldElim ζ ℓ m d → Path → Except Failure (Expr ζ ℓ n)
  | .pi _ _ b, .pi q, .pi p => applyField (F.subst Subst.wk) (by omega) b q p
  | .nested (κ := κ) _ _ _ ds _, .nested _ es, .arg i p => do
    let ⟨hi⟩ ← guardProofOr (i < κ.nnestables) .internal
    let i : Fin κ.nnestables := ⟨i, hi⟩
    applyField (F.subst (Subst.wkN (κ.arity i))) (by omega) (ds i) (es i) p
  | .nested η ls ps ds _, .nested b es, .nested p =>
    let as := fun i => (ds i).interpret E (F.subst (Subst.wkN _)) (es i)
    applyEliminator (.ofLiftings η ls ps as b) h p
  | _, _, _ => throw .internal

end

def eliminate (E : Env ζ) (r : Elimination) (blocks : Array Specialization)
    (index s : Nat) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (u : Level ℓ) (mins : Array (Expr ζ ℓ n)) : Except Failure (Expr ζ ℓ n) := do
  let some root := blocks[0]? | throw .internal
  let some path := r.path blocks index 0 | throw .internal
  let π ← root.block.order.perm (ι.nparams + ι.nnestables)
  let params ← Fin.mapM fun p : Fin (ι.nparams + ι.nnestables) => getVar p.val
  let a := indArgs η ls π params
  let ⟨u, ms, cs, qs⟩ ← blockElim r blocks u mins Subst.id ι root
  let F : Eliminator ζ ℓ n ι := ⟨a, (E.get η).block.inputLevels{ls},
    fun i => (a.inputs i).wk, fun _ => .var (Fin.last _), u, ms, cs, qs⟩
  let args ← (List.range r.major.length).mapM fun i =>
    getVar (r.params.length + r.motives.length + r.minors.size + i)
  applyEliminator E s args F le_rfl path

end Metalean.Frontend.Slow

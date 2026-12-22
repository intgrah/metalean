/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Frontend.Elimination
public import Metalean.Checker.Frontend.Intrinsic.Permutation
import Metalean.Checker.Shared.Source
public import Metalean.Syntax.Inductive.Iota

@[expose] public section

namespace Metalean.Checker.Frontend.Intrinsic

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

def indArgs (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables)))
    (a : Subst ζ ℓ (ι.nparams + ι.nnestables) n) : IndArgs ζ ℓ n ι :=
  let (ps, as) := splitPermuted π a
  ⟨η, ls, (Vector.ofFn ps).get, (Fin.tabulate fun i => (as i).applyBound (ι.arity i)).val⟩

def getVar (i : Nat) : Option (Expr ζ ℓ n) :=
  if h : i < n then pure (.var ⟨i, h⟩) else none

def minorPos (ι : IndSig) (S : Specialization)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Nat :=
  S.minorStart + (Fin.encodeSigma ι.nctors ⟨s, c⟩).val

variable (r : Elimination) (blocks : Array Specialization) (u : Level ℓ)
  (mins : Array (Expr ζ ℓ n)) in
mutual

partial def fieldElim {m : Nat} (σ : Subst ζ ℓ n m) {α : IndArity} :
    (d : FieldSig α) → Traversal → Option (FieldElim ζ ℓ m d)
  | _, .skip => pure .skip
  | .pi b, .pi q => .pi <$> fieldElim (σ.comp Subst.wk) b q
  | .leaf _, .leaf => pure .leaf
  | .input _, .input => pure .input
  | .nested κ fields _ ds, .nested index args => do
    let S ← blocks[index]?
    let b ← blockElim σ ⟨κ, fields⟩ S
    let es ← Fin.mapM fun i : Fin κ.nnestables => do
      let e ← args[i.val]?
      fieldElim (σ.comp (Subst.wkN (κ.arity i))) (ds i) e
    return .nested b es
  | _, _ => none

partial def blockElim {m : Nat} (σ : Subst ζ ℓ n m) (ι : IndSig) (S : Specialization) :
    Option (BlockElim ζ ℓ m ι) := do
  let ms ← Fin.mapM fun s : Fin ι.nsorts => do
    let i := r.params.length + S.motiveStart + s.val
    let ⟨h⟩ ← guardProof (i < n)
    pure (σ ⟨i, h⟩)
  let cs ← Fin.mapM fun s => Fin.mapM fun c => do
    let b ← mins[minorPos ι S s c]?
    pure (b.subst σ)
  let qs ← Fin.mapM fun s => Fin.mapM fun c => do
    let minor ← r.minors[minorPos ι S s c]?
    Fin.mapM fun j : Fin (ι.ctors s c).nposFields => do
      let q ← minor.choices[j.val]?
      fieldElim (σ.comp (Subst.wkN (ι.ctors s c).nfields)) (ι.fields s c j) q
  return ⟨u, ms, cs, qs⟩

end

variable (E : Env ζ) (t : Nat) (args : List (Expr ζ ℓ n)) in
mutual

partial def applyEliminator {m : Nat} {ι : IndSig} (F : Eliminator ζ ℓ m ι) (h : n ≤ m) :
    Path → Option (Expr ζ ℓ n)
  | .here => do
    let ⟨ht⟩ ← guardProof (t < ι.nsorts)
    let s : Fin ι.nsorts := ⟨t, ht⟩
    let ⟨ha⟩ ← guardProof (args.length = ι.nindices s + 1)
    let a := fun i : Fin (ι.nindices s + 1) => (args[i.val]'(by omega)).rename (Fin.castLE h)
    let e := F.apply s (fun i => a i.castSucc) (a (Fin.last _))
    rename? (fun i => if h : i.val < n then some ⟨_, h⟩ else none) e
  | .field s c j path => do
    let ⟨hs⟩ ← guardProof (s < ι.nsorts)
    let s : Fin ι.nsorts := ⟨s, hs⟩
    let ⟨hc⟩ ← guardProof (c < ι.nctors s)
    let c : Fin (ι.nctors s) := ⟨c, hc⟩
    let ⟨hj⟩ ← guardProof (j < (ι.ctors s c).nposFields)
    let j : Fin (ι.ctors s c).nposFields := ⟨j, hj⟩
    applyField (F.subst (Subst.wkN (ι.ctors s c).nfields)) (by omega)
      (F.args.posField E s c j) (F.choices s c j) path
  | _ => none

partial def applyField {m : Nat} {ι : IndSig} (F : Eliminator ζ ℓ m ι) (h : n ≤ m)
    {d : FieldSig ι.toIndArity} :
    PosField ζ ℓ m d → FieldElim ζ ℓ m d → Path → Option (Expr ζ ℓ n)
  | .pi _ _ b, .pi q, .pi p => applyField (F.subst Subst.wk) (by omega) b q p
  | .nested (κ := κ) _ _ _ ds _, .nested _ es, .arg i p => do
    let ⟨hi⟩ ← guardProof (i < κ.nnestables)
    let i : Fin κ.nnestables := ⟨i, hi⟩
    applyField (F.subst (Subst.wkN (κ.arity i))) (by omega) (ds i) (es i) p
  | .nested η ls ps ds _, .nested b es, .nested p =>
    let as := fun i => (ds i).interpret E (F.subst (Subst.wkN _)) (es i)
    applyEliminator (.ofLiftings η ls ps as b) h p
  | _, _, _ => none

end

def eliminate (E : Env ζ) (r : Elimination) (blocks : Array Specialization)
    (index s : Nat) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (u : Level ℓ) (mins : Array (Expr ζ ℓ n)) : Option (Expr ζ ℓ n) := do
  let root ← blocks[0]?
  let path ← r.path blocks index 0
  let π ← root.block.order.perm (ι.nparams + ι.nnestables)
  let params ← Fin.mapM fun p : Fin (ι.nparams + ι.nnestables) => getVar p.val
  let a := indArgs η ls π params
  let ⟨u, ms, cs, qs⟩ ← blockElim r blocks u mins Subst.id ι root
  let F : Eliminator ζ ℓ n ι := ⟨a, (E.get η).block.inputLevels{ls},
    fun i => (a.inputs i).wk, fun _ => .var (Fin.last _), u, ms, cs, qs⟩
  let args ← (List.range r.major.length).mapM fun i =>
    getVar (r.params.length + r.motives.length + r.minors.size + i)
  applyEliminator E s args F le_rfl path

end Metalean.Checker.Frontend.Intrinsic

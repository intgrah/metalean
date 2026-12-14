module

public import Metalean.Checker.Slow.Permutation
public import Metalean.Frontend.Inductive
public import Metalean.Syntax.Inductive.Pre
public import Metalean.Syntax.Lookup
public import Metalean.Syntax.Quot
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean.Checker.Slow

open Lean (Name)
open Frontend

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

variable (leanElim : Bool) (E : Env ζ) (table : Table) (lps : List Name) (project : Projector ζ)

def wrapCase {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (π : FieldPerm (ι.ctors t c)) (minor : Expr ζ ℓ n) : Expr ζ ℓ n :=
  let csig := ι.ctors t c
  if ∀ i, π i = i then minor else
  let fieldVars := fun j =>
    (Expr.var ⟨n + (π j).val, by dsimp [csig]; omega⟩ :
      Expr ζ ℓ (n + csig.nfields + csig.nrecFields + csig.nrecFields))
  let ihVars := fun r : Fin csig.nrecFields =>
    (Expr.var ⟨n + csig.nfields + csig.nrecFields + r.val, by omega⟩ :
      Expr ζ ℓ (n + csig.nfields + csig.nrecFields + csig.nrecFields))
  let body := (((minor.wkN csig.nfields).wkN csig.nrecFields).wkN
    csig.nrecFields).apps (Fin.append fieldVars ihVars)
  Ctx.lam body (I.caseTele η ls ps ms t c)

def leanCaseType {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (π : FieldPerm (ι.ctors t c)) : Except Failure (Expr ζ ℓ n) := do
  let csig := ι.ctors t c
  let π' := finSumFinEquiv.symm.trans
    ((π.sumCongr (Equiv.refl (Fin csig.nrecFields))).trans finSumFinEquiv)
  let caseTele : Ctx ζ ℓ n (n + csig.nfields + csig.nrecFields + csig.nrecFields) :=
    I.caseTele η ls ps ms t c
  let some tele := permute? (k := csig.nfields + csig.nrecFields + csig.nrecFields)
      (by omega) π' caseTele
    | throw .internal
  let ρ : Fin (n + csig.nfields + csig.nrecFields + csig.nrecFields) →
      Fin (n + (csig.nfields + csig.nrecFields + csig.nrecFields)) := fun v =>
    if h : v.val < n then ⟨v.val, by omega⟩
    else Fin.natAdd n (π'.symm ⟨v.val - n, by dsimp [csig] at *; omega⟩)
  pure (Ctx.pi ((I.caseType η ls ps ms t c).rename ρ) tele)

def leanRecrTele {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (metaOrders : CaseOrders ι) :
    Except Failure (Ctx ζ ℓ 0 (ι.recrEnd s)) := do
  let cases ← Fin.mapM fun tag : Fin (Fin.sum ι.nctors) => do
    let ⟨t, c⟩ := Fin.decodeSigma ι.nctors tag
    leanCaseType I η ls
      (fun p => Expr.var (p.castAdd ι.nsorts))
      (fun t => Expr.var (Fin.natAdd ι.nparams t)) t c (metaOrders t c)
  let ps : Fin ι.nparams → Expr ζ ℓ (ι.nparams + ι.nsorts + Fin.sum ι.nctors) :=
    fun param => .var (param.castLE (by omega))
  pure (I.params{ls} ++ I.motiveBinders η ls l ++ Ctx.ofTypes cases ++ I.motiveTele η ls ps s)

def saturate (arity : Nat) (args : List (Expr ζ ℓ n))
    (node : ∀ {m}, (Fin arity → Expr ζ ℓ m) → Except Failure (Expr ζ ℓ m))
    (tele : Unit → Except Failure (Ctx ζ ℓ 0 arity)) : Except Failure (Expr ζ ℓ n) :=
  applySaturated (fun e xs => e.appList xs) arity args node fun _ => do
    let Γ ← tele ()
    pure ((Γ.lam (← node Expr.var)).wkClosed.appList args)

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

def translateBinding (leanElim : Bool) (E : Env ζ) (lps : List Name) {n : Nat}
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
  | .ind pos s => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let I := (E.get η).block
    if hs : s < ι.nsorts then
      let s : Fin ι.nsorts := ⟨s, hs⟩
      let ls ← translateLevels lps ι.nlevels us
      saturate (ι.nparams + ι.nindices s) args
        (fun a =>
          let (ps, is) := (Fin.appendEquiv ι.nparams (ι.nindices s)).symm a
          pure (.ind η s ls ps is))
        fun _ => pure (I.argTele s){ls}
    else throw .internal
  | .ctor pos s c metaOrder => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let I := (E.get η).block
    if hs : s < ι.nsorts then
      let s : Fin ι.nsorts := ⟨s, hs⟩
      if hc : c < ι.nctors s then
        let c : Fin (ι.nctors s) := ⟨c, hc⟩
        let csig := ι.ctors s c
        let ls ← translateLevels lps ι.nlevels us
        let π ← metaOrder.perm (csig.nfields + csig.nrecFields)
        saturate (ι.nparams + (csig.nfields + csig.nrecFields)) args
          (fun a => do
            let (ps, fds, recFds) := ctorArgs ι.nparams csig π a
            pure (.ctor η s c ls ps fds recFds))
          fun _ => do
            let fields := (I.ctors s c).fieldTele η ls Expr.var
            let some tele := permute? (Nat.add_assoc _ _ _) π fields | throw .internal
            pure (I.params{ls} ++ tele)
      else throw .internal
    else throw .internal
  | .recr pos s orders => do
    let some ⟨.inductive ι, η⟩ := ζ.lookup pos | throw .internal
    let I := (E.get η).block
    if hs : s < ι.nsorts then
      let s : Fin ι.nsorts := ⟨s, hs⟩
      let (u, rest) ← recLevels leanElim
        (fun _ => decide (Level.one ≤ I.level ∨ ι.nsorts = 1 ∧ I.Subsingleton)) ι.nlevels us
      let l ← translateLevel lps u
      let ls ← translateLevels lps ι.nlevels rest
      let metaOrders ← caseOrders ι orders
      saturate (ι.recrEnd s) args
        (fun a =>
          let ⟨ps, ms, minor, is, maj⟩ := recrArgs ι s a
          let mins := fun t c => wrapCase I η ls ps ms t c (metaOrders t c) (minor t c)
          pure (.recr η s ls l ps ms mins is maj))
        fun _ => leanRecrTele I η s ls l metaOrders
    else throw .internal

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
    | some binding => translateBinding leanElim E lps us args binding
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

def translate {n : Nat} (Γ : Ctx ζ lps.length 0 n) (ρ : Scope n) (e : Export.Expr) :
    Except Failure (Expr ζ lps.length n) :=
  translateWith leanElim E table lps project Γ ρ [] e

def buildClosed : (rev : List Export.Expr) → Except Failure (Ctx ζ lps.length 0 rev.length)
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildClosed rest
    let t' ← translate leanElim E table lps project Γ (Scope.id rest.length) t
    pure (Γ.snoc t')

def buildFrom {m : Nat} (base : Ctx ζ lps.length 0 m) (ρ : Scope m) :
    (rev : List Export.Expr) → Except Failure (Ctx ζ lps.length m (m + rev.length))
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildFrom base ρ rest
    let t' ← translate leanElim E table lps project (base ++ Γ) (ρ.pushN rest.length) t
    pure (Γ.snoc t')

def preRecField (nparams : Nat) (sd : Fin nsorts → SortData nsorts) (order : FieldOrder)
    (nfields : Nat) (Γ : Ctx ζ lps.length 0 (nparams + nfields)) (rf : Frontend.RecField nsorts) :
    Except Failure (Metalean.RecField ζ (indSigOf lps.length nparams nsorts sd) nfields
      rf.bindersRev.length rf.target) := do
  let ρ := fieldScope order nparams rf.leanPos (nparams + nfields)
  let telescope ← buildFrom leanElim E table lps project Γ ρ rf.bindersRev
  let is ← rf.indices.mapM (translate leanElim E table lps project (Γ ++ telescope) (ρ.pushN rf.bindersRev.length))
  pure ⟨telescope, ← tupleOf (sd rf.target).indicesRev.length is⟩

def ordinaryFields (nparams : Nat) (params : Ctx ζ lps.length 0 nparams)
    (shape : CtorShape nsorts) :
    (count : Nat) → count ≤ shape.ords.length →
      Except Failure (Ctx ζ lps.length nparams (nparams + count))
  | 0 => fun _ => pure .nil
  | count + 1 => fun h => do
    let Δ ← ordinaryFields nparams params shape count (by omega)
    let field := shape.ords[count]'(by omega)
    let t ← translate leanElim E table lps project (params ++ Δ)
      (fieldScope shape.order nparams field.leanPos (nparams + count)) field.type
    pure (Δ.snoc t)

def preCtorOf (nparams : Nat) (params : Ctx ζ lps.length 0 nparams)
    (sd : Fin nsorts → SortData nsorts) (s : Fin nsorts)
    (shape : CtorShape nsorts) :
    Except Failure (PreCtorDecl ζ (indSigOf lps.length nparams nsorts sd) s shape.toSig) := do
  let fields ← ordinaryFields leanElim E table lps project nparams params shape shape.ords.length le_rfl
  let ordinary := fun f : Fin shape.ords.length =>
    fields.entry (p := nparams + f.val) (by omega) (by omega)
  let recursive : (r : Fin shape.recs.length) →
      Metalean.RecField ζ (indSigOf lps.length nparams nsorts sd) shape.ords.length
        (shape.recs[r.val]'r.isLt).bindersRev.length
        (shape.recs[r.val]'r.isLt).target ←
    Fin.mapM fun r =>
      preRecField leanElim E table lps project nparams sd shape.order shape.ords.length (params ++ fields)
        (shape.recs[r.val]'r.isLt)
  let tis ← shape.resultIndices.mapM (translate leanElim E table lps project (params ++ fields)
    (fieldScope shape.order nparams shape.order.size (nparams + shape.ords.length)))
  let targetIndices ← tupleOf (sd s).indicesRev.length tis
  pure { ordinary, recursive, targetIndices }

def analyzeBlock (leanElim : Bool) (E : Env ζ) (table : Table) (project : Projector ζ) (types : List Export.InductiveType)
    (ctors : List Export.Constructor) (recNames : List Name) (defs : Export.Definitions := ∅) :
    Except Failure (BlockResult (PreInductive ζ)) := do
  let ⟨hpos, paramBindersRev, sd⟩ ← shapeBlock types ctors recNames defs
  let lps := types[0].levelParams
  let levels ← Fin.mapM fun s : Fin types.length => translateLevel lps (sd s).level
  let level := levels ⟨0, hpos⟩
  if ∃ s, levels s ≠ level then throw (.reject .shape)
  let params ← buildClosed leanElim E table lps project paramBindersRev
  let indices ← Fin.mapM fun s : Fin types.length =>
    buildFrom leanElim E table lps project params (Scope.id paramBindersRev.length) (sd s).indicesRev
  let preCtors ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM fun c : Fin (sd s).shapes.length =>
      preCtorOf leanElim E table lps project paramBindersRev.length params sd s ((sd s).shapes[c.val]'c.isLt)
  pure {
    ι := indSigOf lps.length paramBindersRev.length types.length sd
    pre := { params, indices, level, ctors := preCtors }
    bindings := blockBindings ζ.length types sd }

end Metalean.Checker.Slow

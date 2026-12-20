/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.NbE.Demand
public import Metalean.Checker.NbE.Observation
public import Metalean.Checker.Shared.Redex

@[expose] public section

namespace Metalean.Checker.NbE

open Normalisation
open Demand (now later collect Returns)
open Shared.Redex (select select_yes select_no projStep betaStep quotIotaStep stuckRecr)
open scoped Shared.Redex

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

inductive Request (E : Env ζ) (ℓ : Nat) : Type → Type 1 where
  | head {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Request E ℓ (Expr ζ ℓ n)
  | type {n : Nat} (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    Request E ℓ (Observation ζ ℓ n .normal × Level ℓ)
  | term {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) :
    Request E ℓ (Observation ζ ℓ n .normal)
  | neutral {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) :
    Request E ℓ (Observation ζ ℓ n .neutral × Expr ζ ℓ n)
  | choice {n : Nat} (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (F : Eliminator ζ ℓ n ι)
    {d : FieldSig ι.toIndArity} (fd : RecField ζ ℓ n d) (q : FieldElim ζ ℓ n d) :
    Request E ℓ (Observation.Choice ζ ℓ n d)

namespace Request

variable {α β : Type}

def first (q : Request E ℓ (α × β)) : Demand (Request E ℓ) (Fin 1 → α) := do
  let r ← later q
  pure fun _ => (r 0).1

section

variable (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n)
  (F : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)

def params :=
  collect fun p => term (E := E) Γ (ps p) ((E.get η).block.paramType ls ps p)

def inputs (as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)) :=
  let I := (E.get η).block
  collect fun i => term (E := E) (Γ ++ I.inputTele ls ps i) (as i) (.sort (I.inputLevels i){ls})

def indices :=
  collect fun i => term (E := E) Γ (is i) ((E.get η).block.indexType ls s ps is i)

def proofMajor (a : Expr ζ ℓ n) : Demand (Request E ℓ) (Option (Expr ζ ℓ n)) :=
  let D := (E.get F.args.head).block
  select (IsStructure ι s)
    (fun c _ => pure (some (F.iotaRhs E s c
      (fun f => .proj f.val a) (fun j => .proj ((ι.ctors s c).nfields + j.val) a))))
    (select (SingletonCase E F.args.head) (fun c h => do
      let js := (D.ctors s c).targetIndex F.args.levels F.args.params h.fields.elim
      let xs ← indices Γ F.args.head s F.args.levels F.args.params is
      let ys ← indices Γ F.args.head s F.args.levels F.args.params js
      pure (if xs = ys then some (F.iotaRhs E s c h.fields.elim h.recursive.elim)
        else none)) (pure none))

def dataMajor : Expr ζ ℓ n → Demand (Request E ℓ) (Option (Expr ζ ℓ n))
  | .ctor (ι := κ) _ t c _ _ _ fs rs =>
    if h : κ = ι then by
      subst κ
      exact if ht : t = s then by
        subst t
        exact pure (some (F.iotaRhs E s c fs rs))
      else .invalid
    else .invalid
  | a => pure (stuckRecr E s F a)

variable (E) in
def step : Expr ζ ℓ n → Demand (Request E ℓ) (Option (Expr ζ ℓ n))
  | .const (kind := .def) η ls => pure (some (Expr.subst Fin.elim0 (E.get η).defValue{ls}))
  | .letE _ v b => pure (some (b.inst v))
  | .app f a => do
    if let some g ← step f then pure (some (.app g a))
    else pure (betaStep a f)
  | .quotLift η u v d r b f h a => do
    if let some a' ← step a then pure (some (.quotLift η u v d r b f h a'))
    else pure (quotIotaStep f a)
  | .proj i a => do
    if let some a' ← step a then pure (some (.proj i a'))
    else pure (projStep i a)
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is a =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    if (E.get η).block.level{ls} = .zero then proofMajor Γ s F is a
    else do
      if let some a' ← step a then pure (some (F.apply s is a'))
      else dataMajor s F a
  | _ => pure none

def block : Demand (Request E ℓ) (Observation.Block ζ ℓ n ι) := do
  let ms ← collect fun t => term Γ (F.motive t) (F.motiveType t E)
  let cs ← Fin.mapM fun t => collect fun c => term Γ (F.minor t c) (F.caseFnType E t c)
  let qs ← Fin.mapM fun t => Fin.mapM fun c => collect fun j =>
    let Δ := ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels F.args.params
    choice (Γ ++ Δ) (F.subst (Subst.wkN _)) (F.args.recField E t c j) (F.choices t c j)
  return ⟨F.level, ms, cs, qs⟩

def field {d : FieldSig ι.toIndArity} :
    RecField ζ ℓ n d → FieldElim ζ ℓ n d → Demand (Request E ℓ) (Observation.Choice ζ ℓ n d)
  | _, .skip => pure .skip
  | .leaf .., .leaf => pure .leaf
  | .input .., .input => pure .input
  | .pi t _ b, .pi q => do
    return .pi (← later (.choice (Γ.snoc t) (F.subst Subst.wk) b q))
  | .nested η ls ps args _, .nested b es => do
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) b
    let b ← block Γ G
    let es' ← collect fun i => choice (Γ ++ (E.get η).block.inputTele ls ps i)
      (F.subst (Subst.wkN _)) (args i) (es i)
    return .nested b es'

def elimination (a : Expr ζ ℓ n) : Demand (Request E ℓ) (Observation ζ ℓ n .neutral × Expr ζ ℓ n) := do
  let b := F.args
  let D := (E.get b.head).block
  let ps' ← params Γ b.head b.levels b.params
  let as' ← inputs Γ b.head b.levels b.params b.inputs
  let Δ := fun i => (Γ ++ D.inputTele b.levels b.params i).snoc (b.inputs i)
  let preds ← collect fun i => term (Δ i) (F.predicates i) (.sort (F.predLevels i))
  let secs ← collect fun i => term (Δ i) (F.sections i) (F.predicates i)
  let elim ← block Γ F
  let is' ← indices Γ b.head s b.levels b.params is
  let a' ← later (.term Γ a (b.ind s is))
  return (.recr b.head s b.levels ps' as' F.predLevels preds secs elim is' a',
    Inductive.motiveResult (F.motive s) is a)

def spine : Expr ζ ℓ n → Demand (Request E ℓ) (Observation ζ ℓ n .neutral × Expr ζ ℓ n)
  | .var i => pure (.var i, Γ.get i)
  | .const (kind := kind) η ls =>
    if h : kind ≠ .def then pure (.const η ls h, Expr.subst Fin.elim0 (E.get η).constType{ls})
    else .invalid
  | .app f a => do
    let (f', T) ← now (.neutral Γ f)
    let .forallE A B ← now (.head Γ T) | .invalid
    return (.app (fun _ => f') (← later (.term Γ a A)), B.inst a)
  | .quotLift η u v d r b f h a => do
    let d' ← first (.type Γ d)
    let r' ← later (.term Γ r (Quot.relType d))
    let b' ← first (.type Γ b)
    let f' ← later (.term Γ f (.forallE d b.wk))
    let h' ← later (.term Γ h (Quot.compatType (E.get η).eqHead v d r b f))
    return (.quotLift η u v d' r' b' f' h' (← first (.neutral Γ a)), b)
  | .proj idx a => do
    let (a', A) ← now (.neutral Γ a)
    let .ind (ι := ι) η s ls ps as _ ← now (.head Γ A) | .invalid
    select (Projectible ι s) (fun c h => do
      let some f := (ι.ctors s c).field? idx | .invalid
      return (.proj idx (fun _ => a'), h.projectionType E ⟨η, ls, ps, as⟩ f a)) .invalid
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is a =>
    elimination Γ s ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩ is a
  | _ => .invalid

def sortOf : Expr ζ ℓ n → Demand (Request E ℓ) (Observation ζ ℓ n .normal × Level ℓ)
  | .sort u => pure (.sort u, .succ u)
  | .forallE A B => do
    let (d, u) ← now (.type Γ A)
    let (c, v) ← now (.type (Γ.snoc A) B)
    return (.forallE (fun _ => d) (fun _ => c), .imax u v)
  | .ind η s ls ps as is => do
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let is' ← indices Γ η s ls ps is
    return (.ind η s ls ps' as' is', (E.get η).block.level{ls})
  | .quot η u d r => do
    let d' ← first (.type Γ d)
    return (.quot η u d' (← later (.term Γ r (Quot.relType d))), .max .one u)
  | a => do
    let (z, T) ← now (.neutral Γ a)
    let .sort u ← now (.head Γ T) | .invalid
    return (.ne (fun _ => z), u)

def data : Expr ζ ℓ n → Demand (Request E ℓ) (Observation ζ ℓ n .normal)
  | .ctor η s c ls ps as fs rs => do
    let C := (E.get η).block.ctors s c
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let fs' ← collect fun f => term Γ (fs f) (C.ordinaryFieldExpr ls ps fs f)
    let rs' ← collect fun r => term Γ (rs r) (C.recursiveFieldExpr ⟨η, ls, ps, as⟩ fs r)
    return .ctor η s c ls ps' as' fs' rs'
  | .quotMk η u d r a => do
    let d' ← first (.type Γ d)
    let r' ← later (.term Γ r (Quot.relType d))
    return .quotMk η u d' r' (← later (.term Γ a d))
  | a => do return .ne (← first (.neutral Γ a))

def atType (a : Expr ζ ℓ n) : Expr ζ ℓ n → Demand (Request E ℓ) (Observation ζ ℓ n .normal)
  | .sort _ => do return (← sortOf Γ a).1
  | .forallE A B => do
    let d ← first (.type Γ A)
    return .lam d (← later (.term (Γ.snoc A) (.app a.wk (.var (Fin.last n))) B))
  | .ind (ι := ι) η s ls ps as _ => select (IsStructure ι s) (fun c h => do
    let b := IndArgs.mk η ls ps as
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let fs' ← collect fun f => term Γ (.proj f.val a) (h.projType E b f a)
    let rs' ← collect fun j =>
      term Γ (.proj ((ι.ctors s c).nfields + j.val) a) (h.projRecursiveType E b j a)
    return .ctor η s c ls ps' as' fs' rs') (data Γ a)
  | _ => data Γ a

end

def body : Request E ℓ α → Demand (Request E ℓ) α
  | .head Γ a => do
    if let some b ← step E Γ a then now (.head Γ b)
    else pure a
  | .type Γ A => do sortOf Γ (← now (.head Γ A))
  | .term Γ a A => do
    let T ← now (.head Γ A)
    let (d, u) ← sortOf Γ T
    if u = .zero then return .proof fun _ => d
    else atType Γ (← now (.head Γ a)) T
  | .neutral Γ a => spine Γ a
  | .choice Γ F fd q => field Γ F fd q

end Request

end Metalean.Checker.NbE

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.CheckLevel
public import Metalean.Checker.Fast.FEnv
public import Metalean.Control.Fin
public import Metalean.Control.Guard
public import Metalean.Failure
public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Structure
public import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}

abbrev minorIndex (ι : IndSig) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) : Fin (Fin.sum ι.nctors) :=
  Fin.encodeSigma ι.nctors ⟨t, c⟩

def FExpr.motiveResult (motive : FExpr) (is : Array FExpr) (maj : FExpr) : FExpr :=
  .app (motive.apps is) maj

theorem FExpr.Denotes.motiveResult {n k : Nat} {fmotive fmaj : FExpr} {is : Array FExpr}
    {motive maj : Expr ζ ℓ n} {is' : Fin k → Expr ζ ℓ n} :
    FExpr.Denotes E 0 fmotive motive →
    ArgsDenote E is is' →
    FExpr.Denotes E 0 fmaj maj →
    FExpr.Denotes E 0 (FExpr.motiveResult fmotive is fmaj) (Inductive.motiveResult motive is' maj) :=
  fun hm his hmaj => .app (hm.apps his.size his.denotes) hmaj

structure FIndArgs where
  pos : Nat
  levels : Array FLevel
  params : FCtx
  inputs : Array (Nat × FExpr)

def FIndArgs.ind (a : FIndArgs) (s : Nat) (is : FCtx) : FExpr :=
  .ind a.pos s a.levels a.params a.inputs is

structure FEliminator where
  args : FIndArgs
  predLevels : Array FLevel
  predicates : Array (Nat × FExpr)
  sections : Array (Nat × FExpr)
  level : FLevel
  motives : FCtx
  minors : FCtx
  choices : FChoices

def FEliminator.apply (r : FEliminator) (s : Nat) (is : FCtx) (x : FExpr) : FExpr :=
  .recr r.args.pos s r.args.levels r.args.params r.args.inputs r.predLevels r.predicates
    r.sections r.level r.motives r.minors r.choices is x

structure FLifting where
  type : FExpr
  level : FLevel
  predicate : FExpr
  value : FExpr

def FLifting.const (n : Nat) (t : FExpr) (l : FLevel) : FLifting :=
  ⟨t, l, t, .fvar n⟩

def FLifting.pi (n : Nat) (t : FExpr) (l : FLevel) (a : FLifting) : FLifting :=
  let xs := FExpr.fvars 0 n ++ #[.fvar (n + 1), .app (.fvar n) (.fvar (n + 1))]
  { type := .forallE t (a.type.abstractAt n 0)
    level := .imax l a.level
    predicate := .forallE t ((a.predicate.instFVars xs).abstractAt (n + 1) 0)
    value := .lam t ((a.value.instFVars xs).abstractAt (n + 1) 0) }

def FLifting.ofEliminator (n : Nat) (r : FEliminator) (s : Nat) (is : FCtx) : Option FLifting := do
  let m ← r.motives[r.choices.motiveStart + s]?
  return ⟨r.args.ind s is, r.level, .motiveResult m is (.fvar n), r.apply s is (.fvar n)⟩

def FEliminator.ofLiftings (n pos : Nat) (ls : Array FLevel) (ps : FCtx)
    (as : Array (Nat × FLifting)) (l : FLevel) (ms mins : FCtx) (qs : FChoices) : FEliminator where
  args := ⟨pos, ls, ps, as.map fun (k, a) => (k, a.type.closeFVars n k)⟩
  predLevels := as.map (·.2.level)
  predicates := as.map fun (k, a) => (k + 1, a.predicate.closeFVars n (k + 1))
  sections := as.map fun (k, a) => (k + 1, a.value.closeFVars n (k + 1))
  level := l
  motives := ms
  minors := mins
  choices := qs

namespace FRecField

variable (F : FEnv)

def level (I : FInductive) (us : Array FLevel) : FRecField → Option FLevel
  | .const _ l => some l{us}
  | .pi _ l b => return .imax l{us} (← b.level I us)
  | .leaf .. => some I.level{us}
  | .input i _ => return (← I.inputLevels[i]?){us}
  | .nested p _ ls _ _ _ => do
    let some (.inductive _ J) := F[p]? | none
    return J.level{ls.map (·{us})}

def instType (a : FIndArgs) (args : FCtx) (n : Nat) : FRecField → Option FExpr
  | .const t _ => some (t{a.levels}.instFVars args)
  | .pi t _ b => do
    let body ← b.instType a (args.push (.fvar n)) (n + 1)
    return .forallE (t{a.levels}.instFVars args) (body.abstractAt n 0)
  | .leaf s is => some (a.ind s (is.map fun i => i{a.levels}.instFVars args))
  | .input i xs => do
    let (_, b) ← a.inputs[i]?
    return b.instMany (xs.toList.map fun x => x{a.levels}.instFVars args)
  | .nested p s ls ps as is => do
    let some (.inductive κ _) := F[p]? | none
    if h : as.size = κ.nnestables then
      let inputs ← Fin.mapM fun i : Fin κ.nnestables => do
        let k := κ.arity i
        let t ← as[i.cast h.symm].instType a (args ++ FExpr.fvars n k) (n + k)
        return (k, t.closeFVars n k)
      return .ind p s (ls.map (·{a.levels})) (ps.map fun x => x{a.levels}.instFVars args)
        (Array.ofFn inputs) (is.map fun x => x{a.levels}.instFVars args)
    else none

def interpret (I : FInductive) (r : FEliminator) (args : FCtx) (n : Nat) :
    FRecField → FChoice → Option FLifting
  | fd, .skip => do
    return .const n (← fd.instType F r.args args n) (← fd.level F I r.args.levels)
  | .pi t u b, .pi q => do
    let x ← b.interpret I r (args.push (.fvar n)) (n + 1) q
    return .pi n (t{r.args.levels}.instFVars args) u{r.args.levels} x
  | .leaf s is, .leaf =>
    FLifting.ofEliminator n r s (is.map fun i => i{r.args.levels}.instFVars args)
  | .input i xs, .input => do
    let ys := xs.toList.map fun x => x{r.args.levels}.instFVars args
    let (_, t) ← r.args.inputs[i]?
    let (_, pred) ← r.predicates[i]?
    let (_, sec) ← r.sections[i]?
    return ⟨t.instMany ys, ← r.predLevels[i]?, pred.instMany (ys ++ [.fvar n]),
      sec.instMany (ys ++ [.fvar n])⟩
  | .nested p s ls ps as is, .nested m c qs es => do
    let some (.inductive κ _) := F[p]? | none
    let ⟨h⟩ ← guardProof (es.size = κ.nnestables)
    let ⟨ha⟩ ← guardProof (as.size = κ.nnestables)
    let liftings ← Fin.mapM fun i : Fin κ.nnestables => do
      let k := κ.arity i
      let x ← as[i.cast ha.symm].interpret I r (args ++ FExpr.fvars n k) (n + k) es[i.cast h.symm]
      return (k, x)
    let r' := FEliminator.ofLiftings n p (ls.map (·{r.args.levels}))
      (ps.map fun x => x{r.args.levels}.instFVars args) (Array.ofFn liftings)
      r.level r.motives r.minors ⟨m, c, qs⟩
    FLifting.ofEliminator n r' s (is.map fun i => i{r.args.levels}.instFVars args)
  | _, _ => none

end FRecField

namespace FCtor

variable (fctor : FCtor) (us : Array FLevel) (ps fds : Array FExpr) (n : Nat)

def ordinaryFieldExpr (f : Fin fctor.ordinary.size) : FExpr :=
  fctor.ordinary[f].type{us}.instFVars (ps ++ fds.extract 0 f)

def recursiveFieldExpr (F : FEnv) (a : FIndArgs) (r : Fin fctor.recursive.size) : Option FExpr :=
  fctor.recursive[r].instType F a (a.params ++ fds) n

def instTargetIndices : Array FExpr :=
  fctor.targetIndices.map fun t => t{us}.instFVars (ps ++ fds)

def ordinaryTys : Array FExpr :=
  Array.ofFn fun f : Fin fctor.ordinary.size =>
    fctor.ordinary[f].type{us}.instFVars (ps ++ FExpr.fvars n f)

end FCtor

def FLifting.tele (n k : Nat) (fields : Fin k → Option FLifting) (ts : FCtx) : Option FCtx :=
  Fin.foldlM k (fun tele j => do
    let x ← fields j
    let pred := x.predicate.instFVars ((FExpr.fvars 0 n).push (.fvar (n + 2 * j.val)))
    return (tele.push x.type).push pred) ts

def FLifting.apps (n k : Nat) (fields : Fin k → Option FLifting) (fs xs : FCtx) (minor : FExpr) :
    Option FExpr :=
  Fin.foldlM k (fun rhs j => do
    let x ← xs[j.val]?
    let a ← fields j
    let ih := a.value.instFVars ((FExpr.fvars 0 n ++ fs).push x)
    return .app (.app rhs x) ih) (minor.apps fs)

namespace FBlock

variable (F : FEnv) {ι : IndSig} (I : FBlock ι) (r : FEliminator) (n : Nat)
  (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

def field (j : Fin (ι.ctors s c).nrecFields) : Option FLifting := do
  let qs ← r.choices.fields[(minorIndex ι s c).val]?
  let q ← qs[j.val]?
  let fd := (I.ctor s c).recursive[j.cast (I.arity s c).recursive.symm]
  let k := (ι.ctors s c).nfields
  fd.interpret F I r (r.args.params ++ FExpr.fvars n k) (n + k) q

def caseFnType : Option FExpr := do
  let a := r.args
  let ctor := I.ctor s c
  let m ← r.motives[r.choices.motiveStart + s.val]?
  let k := (ι.ctors s c).nfields
  let fs := FExpr.fvars n k
  let xs := Array.ofFn fun j : Fin (ι.ctors s c).nrecFields => FExpr.fvar (n + k + 2 * j.val)
  let tele ← FLifting.tele (n + k) _ (I.field F r n s c) (ctor.ordinaryTys a.levels a.params n)
  let is := ctor.instTargetIndices a.levels a.params fs
  let maj := FExpr.ctor a.pos s.val c.val a.levels a.params a.inputs fs xs
  return FExpr.piTele n tele (.motiveResult m is maj)

def iotaRhs (fs xs : FCtx) : Option FExpr := do
  let minor ← r.minors[r.choices.minorStart + (minorIndex ι s c).val]?
  FLifting.apps n _ (I.field F r n s c) fs xs minor

end FBlock

namespace FInductive

variable (fI : FInductive) (us : Array FLevel) (ps : Array FExpr) (n : Nat)

def paramType (p : Fin fI.params.size) : FExpr :=
  fI.params[p]{us}.instFVars (ps.extract 0 p)

def indexType (s : Fin fI.indices.size) (is : Array FExpr) (i : Fin fI.indices[s].size) : FExpr :=
  fI.indices[s][i]{us}.instFVars (ps ++ is.extract 0 i)

def motiveType (r : FEliminator) (s : Fin fI.indices.size) : FExpr :=
  let a := r.args
  let Δ := FCtx.instTele fI.indices[s] a.levels a.params n
  FExpr.piTele n (Δ.push (a.ind s.val (FExpr.fvars n Δ.size))) (.sort r.level)

end FInductive

def FLevel.leAt (n : Nat) (a b : FLevel) : Bool :=
  match (a.toRaw n, b.toRaw n) with
  | (some u, some v) => decide ((⟦u⟧ : Level n) ≤ ⟦v⟧)
  | _ => false

def FBlock.largeElim (F : FEnv) {ι : IndSig} (fI : FBlock ι) : Bool :=
  fI.level.isNotZero || decide (ι.nsorts = 1 ∧
    (∀ s, ι.nctors s ≤ 1) ∧
    (∀ s c j, (ι.fields s c j).Nonrecursive) ∧
    (∀ s c, ι.nindices s = 0 ∨ fI.level.alwaysZero = true ∧ (ι.ctors s c).nfields = 0 ∧
      (ι.ctors s c).nrecFields = 0) ∧
    (∀ s c, ∀ f ∈ (fI.ctor s c).ordinary, FLevel.leAt ι.nlevels f.level fI.level = true) ∧
    ∀ s c, ∀ f ∈ (fI.ctor s c).recursive,
      ((f.level F fI (FLevel.params ι.nlevels)).any (FLevel.leAt ι.nlevels · fI.level)) = true)

def FBlock.isStructure (F : FEnv) {ι : IndSig} (fI : FBlock ι) (s c : Nat) : Bool :=
  fI.largeElim F && decide (ι.nsorts = 1 ∧ s = 0 ∧ c = 0 ∧
    ∀ t, ι.nctors t = 1 ∧ ι.nindices t = 0 ∧ ∀ d j, (ι.fields t d j).Nonrecursive)

section Projection

def FExpr.projFields (pos s k : Nat) (e : FExpr) : Array FExpr :=
  Array.ofFn fun j : Fin k => .proj pos s j.val e

def FCtor.projType (F : FEnv) (fctor : FCtor) (a : FIndArgs) (n s idx : Nat) (e : FExpr) :
    Option FExpr := do
  let fs := FExpr.projFields a.pos s fctor.ordinary.size e
  if h : idx < fctor.ordinary.size then
    return fctor.ordinaryFieldExpr a.levels a.params fs ⟨idx, h⟩
  let j := idx - fctor.ordinary.size
  let ⟨hj⟩ ← guardProof (j < fctor.recursive.size)
  fctor.recursiveFieldExpr fs n F a ⟨j, hj⟩

def FCtor.rebuildTerm (fctor : FCtor) (a : FIndArgs) (s : Nat) (e : FExpr) : FExpr :=
  .ctor a.pos s 0 a.levels a.params a.inputs (FExpr.projFields a.pos s fctor.ordinary.size e)
    (Array.ofFn fun j : Fin fctor.recursive.size => .proj a.pos s (fctor.ordinary.size + j.val) e)

end Projection

section Lemmas

variable {ι : IndSig} {fI : FInductive} {I : Inductive ζ ι} {us : Array FLevel}
  {ls' : Fin ι.nlevels → RawLevel ℓ} {n : Nat} {ps : Array FExpr} {ps' : Fin ι.nparams → Expr ζ ℓ n}

theorem FInductive.Denotes.paramsSize :
    FInductive.Denotes E fI I →
    fI.params.size = ι.nparams := by
  intro hI
  have := hI.params.size
  omega

theorem FInductive.Denotes.indicesRow (s : Fin ι.nsorts) :
    (hI : FInductive.Denotes E fI I) →
    fI.indices[s.cast hI.indicesSize.symm].size = ι.nindices s :=
  fun hI => Nat.add_left_cancel (hI.indices s).size

theorem FInductive.Denotes.levelInst (hus : us.size = ι.nlevels) :
    FInductive.Denotes E fI I →
    (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls' i)) →
    ∃ l : RawLevel ℓ, FLevel.Denotes fI.level{us} l ∧
      ⟦l⟧ = I.level{fun p : Param ι.nlevels => (⟦ls' p⟧ : Level ℓ)} := by
  intro hI hus'
  have ⟨fl₀, hl₀, hl₀'⟩ := hI.level
  exact ⟨_, hl₀.inst hus hus', by rw [Level.mk_inst, hl₀']⟩

variable (hI : FInductive.Denotes E fI I) (hus : us.size = ι.nlevels)
  (hus' : ∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls' i))
  (hps : ArgsDenote E ps ps')

include hus' hps in
theorem FInductive.Denotes.paramType (p : Fin ι.nparams) :
    FExpr.Denotes E 0 (fI.paramType us ps (p.cast hI.paramsSize.symm))
      (I.paramType (⟦ls' ·⟧) ps' p) :=
  have h := hI.params.entry (p := p.val) (Nat.zero_le _) (by have := hI.params.size; omega)
  (h.instL hus hus').instFVars (hps.extract p.val (by omega))

include hus' hps in
theorem FInductive.Denotes.indexType (s : Fin ι.nsorts) {is : Array FExpr}
    {is' : Fin (ι.nindices s) → Expr ζ ℓ n} (his : ArgsDenote E is is')
    (i : Fin (ι.nindices s)) :
    FExpr.Denotes E 0
      (fI.indexType us ps (s.cast hI.indicesSize.symm) is (i.cast (hI.indicesRow s).symm))
      (I.indexType (⟦ls' ·⟧) s ps' is' i) := by
  have h := (hI.indices s).entry (p := ι.nparams + i.val) (Nat.le_add_right _ _)
    (by have := (hI.indices s).size; omega)
  simp only [Nat.add_sub_cancel_left] at h
  unfold Inductive.indexType
  rw [Ctx.proj_eq_entry]
  exact (h.instL hus hus').instFVars (hps.append (his.extract i.val (by omega)))

section Ctor

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor} {ctor : Ctor ζ ι s c}
  (hc : FCtor.Denotes E fctor ctor) {fds : Array FExpr}
  {fds' : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (hfds : ArgsDenote E fds fds')

include hus' hps hfds in
theorem FCtor.Denotes.ordinaryFieldExpr (f : Fin (ι.ctors s c).nfields) :
    FExpr.Denotes E 0 (fctor.ordinaryFieldExpr us ps fds (f.cast hc.ordinarySize.symm))
      (ctor.ordinaryFieldExpr (⟦ls' ·⟧) ps' fds' f) :=
  ((hc.ordinary f).type.instL hus hus').instFVars (hps.append (hfds.extract f.val (by omega)))

include hc hus' hps hfds in
theorem FCtor.Denotes.instTargetIndices :
    ArgsDenote E (fctor.instTargetIndices us ps fds) (ctor.targetIndex (⟦ls' ·⟧) ps' fds') where
  size := by simp [FCtor.instTargetIndices, hc.targetIndices.size]
  denotes i := by
    simp only [FCtor.instTargetIndices, Array.getElem_map]
    exact ((hc.targetIndices.denotes i).instL hus hus').instFVars (hps.append hfds)

end Ctor

section CtorTele

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor}
  (hc : FCtor.Denotes E fctor (I.ctors s c))

include hc hus' hps in
theorem FCtor.Denotes.ordinaryTys :
    FCtx.Denotes E (fctor.ordinaryTys us ps n)
      ((I.ctors s c).ordinaryFieldTele (⟦ls' ·⟧) ps') :=
  FCtx.Denotes.ofFn hc.ordinarySize _ _ fun i => by
    have := hc.ordinarySize
    rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux_entry _ _ _ _ _ ⟨i.val, by omega⟩]
    exact ((hc.ordinary ⟨i.val, by omega⟩).type.instL hus hus').instFVars (hps.liftN i.val)

end CtorTele

section OrdinaryTele

def FCtor.ordinaryTemplates (fctor : FCtor) (f : Nat) : FCtx :=
  (fctor.ordinary.extract 0 f).map (·.type)

theorem FCtor.Denotes.ordinaryTele {ζ : Sigs} {E : Env ζ} {ι : IndSig} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {fctor : FCtor} {ctor : Ctor ζ ι s c}
    (hc : FCtor.Denotes E fctor ctor)
    (f : Nat) (hf : f ≤ (ι.ctors s c).nfields) :
    FCtx.Denotes E (fctor.ordinaryTemplates f) (ctor.ordinaryTeleAux f hf) := by
  induction f with
  | zero => simpa [FCtor.ordinaryTemplates] using! FCtx.Denotes.nil
  | succ f ih =>
    have hlt := Nat.lt_of_lt_of_eq hf hc.ordinarySize.symm
    rw [FCtor.ordinaryTemplates, Array.extract_succ_right (Nat.zero_lt_succ f) hlt, Array.map_push]
    exact .snoc (ih (Nat.le_of_lt hf)) (hc.ordinary ⟨f, hf⟩).type

end OrdinaryTele

section Elim

variable {F : FEnv} {fB : FBlock ι}

theorem FRecField.Denotes.level {d : FieldSig ι.toIndArity} {m : Nat} {ffd : FRecField}
    {fd : RecField ζ ι.nlevels m d} (hF : FEnv.Denotes F E)
    (hI : FInductive.Denotes E fI I) (hfd : FRecField.Denotes E ffd fd) :
    ∃ fl l, ffd.level F fI (FLevel.params ι.nlevels) = some fl ∧
      FLevel.Denotes fl l ∧ ⟦l⟧ = fd.level E I Level.param := by
  have hparam {fl : FLevel} {l : RawLevel ι.nlevels} (hl : FLevel.Denotes fl l) :
      FLevel.Denotes fl{FLevel.params ι.nlevels} l := by
    simpa using hl.inst (FLevel.size_params ι.nlevels) FLevel.denotes_params
  induction hfd with
  | const _ hl => exact ⟨_, _, rfl, hparam hl, rfl⟩
  | @pi _ _ _ _ _ _ l₀ _ _ hl _ ih =>
    have ⟨fl, l, he, hb, hb'⟩ := ih
    exact ⟨_, _, by simp [FRecField.level, he], .imax (hparam hl) hb,
      congrArg (Level.imax ⟦l₀⟧) hb'⟩
  | leaf =>
    have ⟨l, hl, he⟩ := hI.level
    exact ⟨_, _, rfl, hparam hl, by simpa [RecField.level] using he⟩
  | @input _ i _ _ _ =>
    have hi : i.val < fI.inputLevels.size := hI.inputLevelsSize.symm ▸ i.isLt
    have ⟨l, hl, he⟩ := hI.inputLevels i
    exact ⟨_, _, by simp [FRecField.level, hi], hparam hl,
      by simpa [RecField.level] using he⟩
  | @nested _ pos κ fields _ _ η fls ls _ _ _ _ _ _ hη hl _ _ _ _ =>
    have hp : pos < F.size := by
      rw [hF.size, ← Sigs.position_of_lookup hη]
      exact η.position_lt
    have hget := getElem?_pos F pos hp
    have ⟨_, hlookup, _⟩ := hF.get hget
    have hs : (F[pos]'hp).sig = .inductive ⟨κ, fields⟩ :=
      congrArg Sigma.fst (Option.some.inj (hlookup.symm.trans hη))
    generalize he : F[pos]'hp = fe at hs
    cases fe with
    | «inductive» ι' fJ =>
      have hι : ι' = ⟨κ, fields⟩ := Sig.inductive.inj hs
      subst ι'
      have hf := hget.trans (congrArg some he)
      have ⟨_, hη', hJ⟩ := hF.inductive hf
      obtain rfl := Sigs.lookup_head_eq hη' hη
      have ⟨l, hl, he⟩ := hJ.levelInst (us := (Array.ofFn fls).map (·{FLevel.params ι.nlevels}))
        (ls' := ls) (by simp) (fun i => by simpa using hparam (hl i))
      exact ⟨_, l, by simp [FRecField.level, hf], hl, by simpa [RecField.level] using he⟩
    | «axiom» | «opaque» | «def» | quot => cases hs

theorem FInductive.Denotes.largeElim (hF : FEnv.Denotes F E) (h : fB.largeElim F = true) :
    FInductive.Denotes E fB I →
    I.LargeElim E := by
  intro hI
  have ⟨l, hl, he⟩ := hI.level
  rw [FBlock.largeElim] at h
  cases Bool.or_eq_true_iff.mp h with
  | inl h => exact .inr (he ▸ hl.one_le_of_isNotZero h)
  | inr h =>
    have ⟨hs, hc, hr, hi, hf, hrec⟩ := of_decide_eq_true h
    exact .inl ⟨hs, fun s c₁ c₂ => Fin.ext (by have := hc s; omega), hr,
      fun s c => (hi s c).imp_right fun ⟨hz, hshape⟩ => ⟨he.symm.trans (hl.interp_eq_zero hz), hshape⟩,
      fun s c f => by
        have hctor : FCtor.Denotes E (fB.ctor s c) (I.ctors s c) := hI.ctors s c
        have ⟨u, hu, hu'⟩ := (hctor.ordinary f).level
        have hlt : f.val < (fB.ctor s c).ordinary.size := hctor.ordinarySize.symm ▸ f.isLt
        have h := hf s c _ (Array.getElem_mem hlt)
        simpa [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hu, FLevel.toRaw_eq_some_iff.mpr hl,
          hu', he] using h,
      fun s c j => by
        have hctor : FCtor.Denotes E (fB.ctor s c) (I.ctors s c) := hI.ctors s c
        have ⟨fl, u, hfl, hu, hu'⟩ := (hctor.recursive j).level hF hI
        have hlt : j.val < (fB.ctor s c).recursive.size := hctor.recursiveSize.symm ▸ j.isLt
        have h := hrec s c _ (Array.getElem_mem hlt)
        simpa [hfl, FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hu, FLevel.toRaw_eq_some_iff.mpr hl,
          hu', he] using h⟩

def RecAllowedSpec (F : FEnv) (ℓ : Nat) {ι : IndSig} (fI : FBlock ι) (l : FLevel) : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {I : Inductive ζ ι} {l' : RawLevel ℓ},
  FEnv.Denotes F E →
  FInductive.Denotes E fI I →
  FLevel.Denotes l l' →
  I.RecAllowed E ⟦l'⟧

def FBlock.checkRecAllowed (F : FEnv) (ℓ : Nat) {ι : IndSig} (fI : FBlock ι) (l : FLevel) :
    Except Failure (PLift (RecAllowedSpec F ℓ fI l)) := do
  if hz : l.alwaysZero then
    return ⟨fun _ _ hl => .inr (hl.interp_eq_zero hz)⟩
  let ⟨h⟩ ← guardProofOr (fI.largeElim F = true) (.reject .recursorLevel)
  pure ⟨fun hF hI _ => .inl (hI.largeElim hF h)⟩

theorem FInductive.Denotes.isStructure (hF : FEnv.Denotes F E)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (h : fB.isStructure F s.val c.val = true) :
    FInductive.Denotes E fB I →
    I.IsStructure E s c := by
  intro hI
  have ⟨hl, hs, _, _, ht⟩ := Bool.and_eq_true_iff.mp h |>.imp_right of_decide_eq_true
  exact ⟨fun t => Fin.ext (by omega), fun d => Fin.ext (by have := (ht s).1; omega),
    ⟨fun i => (i.cast (ht s).2.1).elim0⟩, (ht s).2.2 c, hI.largeElim hF hl⟩

end Elim

end Lemmas

end Metalean.Checker.Fast

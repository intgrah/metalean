/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.FEnv
public import Metalean.Control.Fin
public import Metalean.Control.Guard

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}

def FExpr.motiveResult (motive : FExpr) (is : Array FExpr) (maj : FExpr) : FExpr :=
  .app (motive.apps is) maj

@[denotation_rule] theorem FExpr.Denotes.motiveResult {n k : Nat} {fmotive fmaj :
    FExpr} {is : Array FExpr}
    {motive maj : Expr ζ ℓ n} {is' : Fin k → Expr ζ ℓ n} :
    FExpr.Denotes E 0 fmotive motive →
    ArgsDenote E is is' →
    FExpr.Denotes E 0 fmaj maj →
    FExpr.Denotes E 0 (FExpr.motiveResult fmotive is fmaj)
      (Inductive.motiveResult motive is' maj) :=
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
  choices : FBlockElim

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
    (as : Array (Nat × FLifting)) (l : FLevel) (ms mins : FCtx) (qs : FBlockElim) :
      FEliminator where
  args := ⟨pos, ls, ps, as.map fun (k, a) => (k, a.type.closeFVars n k)⟩
  predLevels := as.map (·.2.level)
  predicates := as.map fun (k, a) => (k + 1, a.predicate.closeFVars n (k + 1))
  sections := as.map fun (k, a) => (k + 1, a.value.closeFVars n (k + 1))
  level := l
  motives := ms
  minors := mins
  choices := qs

namespace FPosField

variable (F : FEnv)

def level {ι : IndSig} (I : FInductive ι) (us : Array FLevel) : FPosField → Option FLevel
  | .const _ l => some l{us}
  | .pi _ l b => return .imax l{us} (← b.level I us)
  | .leaf .. => some I.level{us}
  | .input i _ => return (← I.inputLevels[i]?){us}
  | .nested p _ ls _ _ _ => do
    let some (.inductive _ J) := F[p]? | none
    return J.level{ls.map (·{us})}

def instType (a : FIndArgs) (args : FCtx) (n : Nat) : FPosField → Option FExpr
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

def interpret {ι : IndSig} (I : FInductive ι) (r : FEliminator) (args : FCtx) (n : Nat) :
    FPosField → FFieldElim → Option FLifting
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

end FPosField

namespace FCtor

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (fctor : FCtor ι s c) (us : Array FLevel) (ps fds : Array FExpr) (n : Nat)

def ordinaryFieldExpr (f : Fin fctor.ordinary.size) : FExpr :=
  fctor.ordinary[f].type{us}.instFVars (ps ++ fds.extract 0 f)

def positiveFieldExpr (F : FEnv) (a : FIndArgs) (r : Fin fctor.positive.size) : Option FExpr :=
  fctor.positive[r].instType F a (a.params ++ fds) n

def instTargetIndices : Array FExpr :=
  fctor.targetIndices.toArray.map fun t => t{us}.instFVars (ps ++ fds)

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

namespace FInductive

variable (F : FEnv) {ι : IndSig} (I : FInductive ι) (r : FEliminator) (n : Nat)
  (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

def field (j : Fin (ι.ctors s c).nposFields) : Option FLifting := do
  let qs ← r.choices.fields[(minorIndex ι s c).val]?
  let q ← qs[j.val]?
  let fd := (I.ctor s c).positive[j]
  let k := (ι.ctors s c).nfields
  fd.interpret F I r (r.args.params ++ FExpr.fvars n k) (n + k) q

def caseFnType : Option FExpr := do
  let a := r.args
  let ctor := I.ctor s c
  let m ← r.motives[r.choices.motiveStart + s.val]?
  let k := (ι.ctors s c).nfields
  let fs := FExpr.fvars n k
  let xs := Array.ofFn fun j : Fin (ι.ctors s c).nposFields => FExpr.fvar (n + k + 2 * j.val)
  let tele ← FLifting.tele (n + k) _ (I.field F r n s c) (ctor.ordinaryTys a.levels a.params n)
  let is := ctor.instTargetIndices a.levels a.params fs
  let maj := FExpr.ctor a.pos s.val c.val a.levels a.params a.inputs fs xs
  return FExpr.piTele n tele (.motiveResult m is maj)

def iotaRhs (fs xs : FCtx) : Option FExpr := do
  let minor ← r.minors[r.choices.minorStart + (minorIndex ι s c).val]?
  FLifting.apps n _ (I.field F r n s c) fs xs minor

variable (fI : FInductive ι) (us : Array FLevel) (ps : Array FExpr)

def paramType (p : Fin fI.params.size) : FExpr :=
  fI.params[p]{us}.instFVars (ps.extract 0 p)

def indexType (s : Fin ι.nsorts) (is : Array FExpr) (i : Fin (ι.nindices s)) : FExpr :=
  (fI.indices s)[i]{us}.instFVars (ps ++ is.extract 0 i)

def motiveType (n : Nat) (r : FEliminator) (s : Fin ι.nsorts) : FExpr :=
  let a := r.args
  let Δ := FCtx.instTele (fI.indices s).toArray a.levels a.params n
  FExpr.piTele n (Δ.push (a.ind s.val (FExpr.fvars n Δ.size))) (.sort r.level)

end FInductive

def FLevel.leAt (n : Nat) (a b : FLevel) : Bool :=
  match (a.toRaw n, b.toRaw n) with
  | (some u, some v) => decide ((⟦u⟧ : Level n) ≤ ⟦v⟧)
  | _ => false

def FInductive.largeElim (F : FEnv) {ι : IndSig} (fI : FInductive ι) : Bool :=
  ι.hasLargeElim && (fI.level.isNotZero || decide (ι.nsorts = 1 ∧
    (∀ s, ι.nctors s ≤ 1) ∧
    (∀ s c j, (ι.fields s c j).Nonrecursive) ∧
    (∀ s c, ι.hasEta.get s ∧ ι.nindices s = 0 ∨ fI.level.alwaysZero =
      true ∧ (ι.ctors s c).nfields = 0 ∧
      (ι.ctors s c).nposFields = 0) ∧
    (∀ s c (f : Fin (ι.ctors s c).nfields),
      FLevel.leAt ι.nlevels (fI.ctor s c).ordinary[f].level fI.level = true) ∧
    ∀ s c (j : Fin (ι.ctors s c).nposFields),
      ((fI.ctor s c).positive[j].level F fI (FLevel.params ι.nlevels)).any
        (FLevel.leAt ι.nlevels · fI.level) = true))

section Projection

def FExpr.projFields (pos s k : Nat) (e : FExpr) : Array FExpr :=
  Array.ofFn fun j : Fin k => .proj pos s j.val e

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

def FCtor.projType (F : FEnv) (fctor : FCtor ι s c) (a : FIndArgs) (n idx : Nat) (e : FExpr) :
    Option FExpr := do
  let fs := FExpr.projFields a.pos s fctor.ordinary.size e
  if h : idx < fctor.ordinary.size then
    return fctor.ordinaryFieldExpr a.levels a.params fs ⟨idx, h⟩
  let j := idx - fctor.ordinary.size
  let ⟨hj⟩ ← guardProof (j < fctor.positive.size)
  fctor.positiveFieldExpr fs n F a ⟨j, hj⟩

def FCtor.rebuildTerm (fctor : FCtor ι s c) (a : FIndArgs) (e : FExpr) : FExpr :=
  .ctor a.pos s 0 a.levels a.params a.inputs (FExpr.projFields a.pos s fctor.ordinary.size e)
    (Array.ofFn fun j : Fin fctor.positive.size => .proj a.pos s (fctor.ordinary.size + j.val) e)

end Projection

section Lemmas

variable {ι : IndSig} {fI : FInductive ι} {I : Inductive ζ ι} {us : Array FLevel}
  {ls' : Fin ι.nlevels → RawLevel ℓ} {n : Nat} {ps : Array FExpr} {ps' : Fin ι.nparams → Expr ζ ℓ n}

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

include hI hus' hps in
theorem FInductive.Denotes.paramType (p : Fin ι.nparams) :
    FExpr.Denotes E 0 (fI.paramType us ps p)
      (I.paramType (⟦ls' ·⟧) ps' p) :=
  have h := hI.params.entry (p := p.val) (Nat.zero_le _) (by simp)
  (h.instL hus hus').instFVars (hps.extract p.val)

include hI hus' hps in
theorem FInductive.Denotes.indexType (s : Fin ι.nsorts) {is : Array FExpr}
    {is' : Fin (ι.nindices s) → Expr ζ ℓ n} (his : ArgsDenote E is is')
    (i : Fin (ι.nindices s)) :
    FExpr.Denotes E 0
      (fI.indexType us ps s is i)
      (I.indexType (⟦ls' ·⟧) s ps' is' i) := by
  have h := (hI.indices s).proj i
  exact (h.instL hus hus').instFVars (hps.append (his.extract i.val))

section Ctor

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor ι s c} {ctor : Ctor ζ ι s c}
  (hc : FCtor.Denotes E fctor ctor) {fds : Array FExpr}
  {fds' : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} (hfds : ArgsDenote E fds fds')

include hc hus' hps hfds in
theorem FCtor.Denotes.ordinaryFieldExpr (f : Fin (ι.ctors s c).nfields) :
    FExpr.Denotes E 0 (fctor.ordinaryFieldExpr us ps fds f)
      (ctor.ordinaryFieldExpr (⟦ls' ·⟧) ps' fds' f) :=
  ((hc.ordinary f).type.instL hus hus').instFVars (hps.append (hfds.extract f.val))

include hc hus' hps hfds in
theorem FCtor.Denotes.instTargetIndices :
    ArgsDenote E (fctor.instTargetIndices us ps fds) (ctor.targetIndex (⟦ls' ·⟧) ps' fds') where
  size := by simp [FCtor.instTargetIndices]
  denotes i := by
    simp only [FCtor.instTargetIndices, Array.getElem_map]
    exact ((hc.targetIndices.denotes i).instL hus hus').instFVars (hps.append hfds)

end Ctor

section CtorTele

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor ι s c}
  (hc : FCtor.Denotes E fctor (I.ctors s c))

include hc hus' hps in
theorem FCtor.Denotes.ordinaryTys :
    FCtx.Denotes E (fctor.ordinaryTys us ps n)
      ((I.ctors s c).ordinaryFieldTele (⟦ls' ·⟧) ps') :=
  FCtx.Denotes.ofFn rfl _ _ fun i => by
    rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux_proj]
    exact ((hc.ordinary i).type.instL hus hus').instFVars (hps.liftN i.val)

end CtorTele

section OrdinaryTele

def FCtor.ordinaryTemplates {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (fctor : FCtor ι s c)
    (f : Nat) : FCtx :=
  (fctor.ordinary.toArray.extract 0 f).map (·.type)

theorem FCtor.Denotes.ordinaryTele {ζ : Sigs} {E : Env ζ} {ι : IndSig} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {fctor : FCtor ι s c} {ctor : Ctor ζ ι s c}
    (hc : FCtor.Denotes E fctor ctor)
    (f : Nat) (hf : f ≤ (ι.ctors s c).nfields) :
    FCtx.Denotes E (fctor.ordinaryTemplates f) (ctor.ordinaryTeleAux f hf) := by
  induction f with
  | zero => simpa [FCtor.ordinaryTemplates] using! FCtx.Denotes.nil
  | succ f ih =>
    have hlt : f + 1 ≤ fctor.ordinary.toArray.size := by simpa using hf
    rw [FCtor.ordinaryTemplates, Array.extract_succ_right (Nat.zero_lt_succ f) hlt, Array.map_push]
    exact .snoc (ih (Nat.le_of_lt hf)) (hc.ordinary ⟨f, hf⟩).type

end OrdinaryTele

section Elim

variable {F : FEnv} {fB : FInductive ι}

include hus' in
theorem FPosField.Denotes.levelInst {d : FieldSig ι.toIndArity} {m : Nat} {ffd : FPosField}
    {fd : PosField ζ ι.nlevels m d} (hF : FEnv.Denotes F E) :
    FInductive.Denotes E fI I →
    FPosField.Denotes E ffd fd →
    ∃ fl l, ffd.level F fI us = some fl ∧ FLevel.Denotes fl l ∧
      ⟦l⟧ = (fd.level E I Level.param){fun i => (⟦ls' i⟧ : Level ℓ)} := by
  intro hI hfd
  induction hfd with
  | const _ hl => exact ⟨_, _, rfl, hl.inst hus hus', Level.mk_inst ..⟩
  | pi _ hl _ ih =>
    have ⟨_, _, he, hb, hb'⟩ := ih
    exact ⟨_, _, by simp [FPosField.level, he], .imax (hl.inst hus hus') hb,
      by rw [PosField.level, Level.inst_imax, ← hb', ← Level.mk_inst]; rfl⟩
  | leaf =>
    have ⟨_, hl, he⟩ := hI.levelInst hus hus'
    exact ⟨_, _, rfl, hl, by simpa [PosField.level] using he⟩
  | @input _ i _ _ _ =>
    have ⟨_, hl, he⟩ := hI.inputLevels i
    exact ⟨_, _, by simp [FPosField.level], hl.inst hus hus',
      by rw [PosField.level, Level.inst_id, Level.mk_inst, he]⟩
  | @nested _ _ _ _ _ _ _ fls ls _ _ _ _ _ _ hη hl _ _ _ _ =>
    have ⟨_, hf, hJ⟩ := hF.block hη
    have ⟨_, hv, he⟩ := hJ.levelInst (us := (Array.ofFn fls).map (·{us})) (by simp)
      (ls' := fun i => (ls i){ls'}) (fun i => by simpa using (hl i).inst hus hus')
    exact ⟨_, _, by simp [FPosField.level, hf], hv,
      by simpa [PosField.level, Level.mk_inst] using he⟩

theorem FPosField.Denotes.level {d : FieldSig ι.toIndArity} {m : Nat} {ffd : FPosField}
    {fd : PosField ζ ι.nlevels m d} (hF : FEnv.Denotes F E)
    (hI : FInductive.Denotes E fI I) (hfd : FPosField.Denotes E ffd fd) :
    ∃ fl l, ffd.level F fI (FLevel.params ι.nlevels) = some fl ∧
      FLevel.Denotes fl l ∧ ⟦l⟧ = fd.level E I Level.param := by
  have ⟨_, _, h, hl, he⟩ := hfd.levelInst (FLevel.size_params _) FLevel.denotes_params hF hI
  exact ⟨_, _, h, hl, he.trans (Level.inst_id _)⟩

theorem FInductive.Denotes.largeElim (hF : FEnv.Denotes F E) (h : fB.largeElim F = true) :
    FInductive.Denotes E fB I →
    I.LargeElim E := by
  intro hI
  have ⟨l, hl, he⟩ := hI.level
  rw [FInductive.largeElim] at h
  have ⟨hen, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hen, ?_⟩
  cases Bool.or_eq_true_iff.mp h with
  | inl h => exact .inr (he ▸ hl.one_le_of_isNotZero h)
  | inr h =>
    have ⟨hs, hc, hr, hi, hf, hposFds⟩ := of_decide_eq_true h
    exact .inl ⟨hs, fun s c₁ c₂ => Fin.ext (by have := hc s; omega), hr,
      fun s c => (hi s c).imp_right fun ⟨hz, hshape⟩ =>
        ⟨he.symm.trans (hl.interp_eq_zero hz), hshape⟩,
      fun s c f => by
        have ⟨u, hu, hu'⟩ := ((hI.ctors s c).ordinary f).level
        have h := hf s c f
        rw [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hu, FLevel.toRaw_eq_some_iff.mpr hl] at h
        simpa [hu', he] using h,
      fun s c j => by
        have ⟨fl, u, hfl, hu, hu'⟩ := ((hI.ctors s c).positive j).level hF hI
        have h := hposFds s c j
        rw [hfl] at h
        simpa [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hu, FLevel.toRaw_eq_some_iff.mpr hl,
          hu', he] using h⟩

def RecAllowedSpec (F : FEnv) (ℓ : Nat) {ι : IndSig} (fI : FInductive ι) (l : FLevel) : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {I : Inductive ζ ι} {l' : RawLevel ℓ},
  FEnv.Denotes F E →
  FInductive.Denotes E fI I →
  FLevel.Denotes l l' →
  I.RecAllowed E ⟦l'⟧

def FInductive.checkRecAllowed (F : FEnv) (ℓ : Nat) {ι : IndSig} (fI : FInductive ι) (l : FLevel) :
    Option (PLift (RecAllowedSpec F ℓ fI l)) := do
  if hz : l.alwaysZero then
    return ⟨fun _ _ hl => .inr (hl.interp_eq_zero hz)⟩
  let ⟨h⟩ ← guardProof (fI.largeElim F = true)
  pure ⟨fun hF hI _ => .inl (hI.largeElim hF h)⟩

end Elim

end Lemmas

end Metalean.Checker.UnsafeFast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.CheckLevel
public import Metalean.Checker.Fast.FEnv
public import Metalean.Frontend.Failure
public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Structure
public import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Failure)

variable {E : Σ ζ, Env ζ} {ℓ n : Nat}

abbrev minorIndex (ι : IndSig) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) : Fin (Fin.sum ι.nctors) :=
  Fin.encodeSigma ι.nctors ⟨t, c⟩

def FExpr.motiveResult (motive : FExpr) (is : Array FExpr) (maj : FExpr) : FExpr :=
  .app (motive.apps is) maj

theorem FExpr.Denotes.motiveResult {n k : Nat} {fmotive fmaj : FExpr} {is : Array FExpr}
    {motive maj : Expr E.1 ℓ n} {is' : Fin k → Expr E.1 ℓ n} :
    FExpr.Denotes E 0 fmotive motive →
    ArgsDenote E is is' →
    FExpr.Denotes E 0 fmaj maj →
    FExpr.Denotes E 0 (FExpr.motiveResult fmotive is fmaj) (Inductive.motiveResult motive is' maj) :=
  fun hm his hmaj => .app (hm.apps his.size his.denotes) hmaj

namespace FRecField

variable (ffd : FRecField) (pos target : Nat) (us : Array FLevel) (ps args : Array FExpr) (n : Nat)

def instIndices : Array FExpr :=
  ffd.indices.map fun t => t{us}.instFVars (args ++ FExpr.fvars n ffd.tele.size)

def instType : FExpr :=
  FExpr.piTele n (FCtx.instTele ffd.tele us args n) (.ind pos target us ps (ffd.instIndices us args n))

def ihType (motive r : FExpr) : FExpr :=
  FExpr.piTele n (FCtx.instTele ffd.tele us args n)
    (FExpr.motiveResult motive (ffd.instIndices us args n) (r.apps (FExpr.fvars n ffd.tele.size)))

def iotaIH (l : FLevel) (ms mins : Array FExpr) (r : FExpr) : FExpr :=
  FExpr.lamTele n (FCtx.instTele ffd.tele us args n)
    (.recr pos target us l ps ms mins (ffd.instIndices us args n)
      (r.apps (FExpr.fvars n ffd.tele.size)))

end FRecField

namespace FCtor

variable (fctor : FCtor) (pos s c : Nat) (us : Array FLevel) (ps fds : Array FExpr) (n : Nat)

def ordinaryFieldExpr (f : Fin fctor.ordinary.size) : FExpr :=
  fctor.ordinary[f].type{us}.instFVars (ps ++ fds.extract 0 f)

def recursiveFieldExpr (target : Nat) (r : Fin fctor.recursive.size) : FExpr :=
  fctor.recursive[r].instType pos target us ps (ps ++ fds) n

def instTargetIndices : Array FExpr :=
  fctor.targetIndices.map fun t => t{us}.instFVars (ps ++ fds)

def ordinaryTys : Array FExpr :=
  Array.ofFn fun f : Fin fctor.ordinary.size =>
    fctor.ordinary[f].type{us}.instFVars (ps ++ FExpr.fvars n f)

def recursiveTys (target : Fin fctor.recursive.size → Nat) : Array FExpr :=
  Array.ofFn fun r => fctor.recursive[r].instType pos (target r) us ps
    (ps ++ FExpr.fvars n fctor.ordinary.size) (n + fctor.ordinary.size)

def ihTys (motive : Fin fctor.recursive.size → FExpr) : Array FExpr :=
  Array.ofFn fun r => fctor.recursive[r].ihType us (ps ++ FExpr.fvars n fctor.ordinary.size)
    (n + fctor.ordinary.size + fctor.recursive.size) (motive r)
    (.fvar (n + fctor.ordinary.size + r.val))

def caseType (motive : FExpr) : FExpr :=
  FExpr.motiveResult motive (fctor.instTargetIndices us ps (FExpr.fvars n fctor.ordinary.size))
    (.ctor pos s c us ps (FExpr.fvars n fctor.ordinary.size)
      (FExpr.fvars (n + fctor.ordinary.size) fctor.recursive.size))

def caseTele (target : Fin fctor.recursive.size → Nat)
    (motive : Fin fctor.recursive.size → FExpr) : FCtx :=
  fctor.ordinaryTys us ps n ++ fctor.recursiveTys pos us ps n target ++ fctor.ihTys us ps n motive

def caseFnType (target : Fin fctor.recursive.size → Nat) (motive : Fin fctor.recursive.size → FExpr)
    (sortMotive : FExpr) : FExpr :=
  FExpr.piTele n (fctor.caseTele pos us ps n target motive) (fctor.caseType pos s c us ps n sortMotive)

def iotaRhs (target : Fin fctor.recursive.size → Nat) (l : FLevel) (ms mins : Array FExpr)
    (minor : FExpr) (recFds : Array FExpr) (hrecFds : recFds.size = fctor.recursive.size) : FExpr :=
  ((minor.apps fds).apps recFds).apps
    (Array.ofFn fun r : Fin fctor.recursive.size =>
      fctor.recursive[r].iotaIH pos (target r) us ps (ps ++ fds) n l ms mins
        (recFds[r.val]'(hrecFds.symm ▸ r.isLt)))

end FCtor

namespace FInductive

variable (fI : FInductive) (pos : Nat) (us : Array FLevel) (ps : Array FExpr) (n : Nat)

def paramType (p : Fin fI.params.size) : FExpr :=
  fI.params[p]{us}.instFVars (ps.extract 0 p)

def indexType (s : Fin fI.indices.size) (is : Array FExpr) (i : Fin fI.indices[s].size) : FExpr :=
  fI.indices[s][i]{us}.instFVars (ps ++ is.extract 0 i)

def motiveTele (s : Fin fI.indices.size) : Array FExpr :=
  (FCtx.instTele fI.indices[s] us ps n).push (.ind pos s us ps (FExpr.fvars n fI.indices[s].size))

def motiveType (s : Fin fI.indices.size) (l : FLevel) : FExpr :=
  FExpr.piTele n (fI.motiveTele pos us ps n s) (.sort l)

end FInductive

theorem FExpr.Denotes.isVar {n k x : Nat} {e : Expr E.1 ℓ n} :
    FExpr.Denotes E k (.fvar x) e →
    e.isVar = some x
  | .fvar _ => rfl

def FCtor.eligible (fctor : FCtor) (nparams : Nat) (level : FLevel) : Bool :=
  (List.finRange fctor.ordinary.size).all (fun f =>
    fctor.ordinary[f].level.alwaysZero || fctor.targetIndices.any (· == .fvar (nparams + f.val))) &&
  (fctor.recursive.size == 0 || level == .zero)

def FBlock.target {ι : IndSig} (I : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (r : Fin (I.ctor s c).recursive.size) : Fin ι.nsorts :=
  (ι.ctors s c).recursiveTarget (r.cast (I.arity s c).recursive)

def FInductive.subsingleton (fI : FInductive) : Bool :=
  fI.ctors.all fun row =>
    row.size ≤ 1 && row.all fun fctor => fctor.eligible fI.params.size fI.level

def FInductive.largeElim (fI : FInductive) : Bool :=
  fI.subsingleton || fI.level.isNotZero

def FInductive.isStructure (fI : FInductive) (s c : Nat) : Bool :=
  fI.ctors.size == 1 &&
  (match fI.ctors[s]? with
    | some row =>
      row.size == 1 &&
      (match row[c]? with
        | some fctor => fctor.recursive.size == 0
        | none => false)
    | none => false) &&
  fI.largeElim &&
  (match fI.indices[s]? with
    | some is => is.size == 0
    | none => false)

section Projection

def FExpr.projFields (pos s k : Nat) (e : FExpr) : Array FExpr :=
  Array.ofFn fun j : Fin k => .proj pos s j.val e

def FCtor.projType (fctor : FCtor) (pos s : Nat) (us : Array FLevel) (ps : Array FExpr)
    (f : Fin fctor.ordinary.size) (e : FExpr) : FExpr :=
  fctor.ordinaryFieldExpr us ps (FExpr.projFields pos s fctor.ordinary.size e) f

def FCtor.rebuildTerm (fctor : FCtor) (pos s : Nat) (us : Array FLevel) (ps : Array FExpr)
    (e : FExpr) : FExpr :=
  .ctor pos s 0 us ps (FExpr.projFields pos s fctor.ordinary.size e) #[]

end Projection

section Lemmas

variable {ι : IndSig} {fI : FInductive} {I : Inductive E.1 ι} {us : Array FLevel}
  {ls' : Fin ι.nlevels → RawLevel ℓ} {n : Nat} {ps : Array FExpr} {ps' : Fin ι.nparams → Expr E.1 ℓ n}

namespace FInductive.Denotes

theorem paramsSize :
    FInductive.Denotes E fI I →
    fI.params.size = ι.nparams := by
  intro hI
  have := hI.params.size
  omega

theorem indicesRow (s : Fin ι.nsorts) :
    (hI : FInductive.Denotes E fI I) →
    fI.indices[s.cast hI.indicesSize.symm].size = ι.nindices s :=
  fun hI => Nat.add_left_cancel (hI.indices s).size

theorem levelInst (hus : us.size = ι.nlevels) :
    FInductive.Denotes E fI I →
    (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls' i)) →
    ∃ l : RawLevel ℓ, FLevel.Denotes fI.level{us} l ∧
      ⟦l⟧ = I.level{fun p : Param ι.nlevels => (⟦ls' p⟧ : Level ℓ)} := by
  intro hI hus'
  have ⟨fl₀, hl₀, hl₀'⟩ := hI.level
  exact ⟨_, hl₀.inst hus hus', by rw [Level.mk_inst, hl₀']⟩

end FInductive.Denotes

theorem FRecField.Denotes.teleSize {nfields arity : Nat} {target : Fin ι.nsorts} {ffd : FRecField}
    {fd : RecField E.1 ι nfields arity target} :
    FRecField.Denotes E ffd fd →
    ffd.tele.size = arity := by
  intro hfd
  have := hfd.tele.size
  omega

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
    {is' : Fin (ι.nindices s) → Expr E.1 ℓ n} (his : ArgsDenote E is is')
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

include hus' hps in
theorem FInductive.Denotes.motiveTele {pos : Nat} {η : Head E.1 (.inductive ι)}
    (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) (s : Fin ι.nsorts) :
    FCtx.Denotes E (fI.motiveTele pos us ps n (s.cast hI.indicesSize.symm))
      (I.motiveTele η (⟦ls' ·⟧) ps' s) := by
  refine .snoc ((hI.indices s).instTele hus hus' hps) ?_
  rw [hI.indicesRow s]
  exact .ind hus hps.size (by simp) hη rfl hus' (fun p => (hps.denotes p).wkN _)
    fun i => by simpa using .fvar (by omega)

include hus' hps in
theorem FInductive.Denotes.motiveType {pos : Nat} {η : Head E.1 (.inductive ι)}
    (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) (s : Fin ι.nsorts) {fl : FLevel}
    {l : RawLevel ℓ} (hl : FLevel.Denotes fl l) :
    FExpr.Denotes E 0 (fI.motiveType pos us ps n (s.cast hI.indicesSize.symm) fl)
      (I.motiveType η (⟦ls' ·⟧) ps' ⟦l⟧ s) :=
  (hI.motiveTele hus hus' hps hη s).piTele (.sort hl)

section Ctor

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor} {ctor : Ctor E.1 ι s (ι.ctors s c)}
  (hc : FCtor.Denotes E fctor ctor) {fds : Array FExpr}
  {fds' : Fin (ι.ctors s c).nfields → Expr E.1 ℓ n} (hfds : ArgsDenote E fds fds')

include hus' hps hfds in
theorem FCtor.Denotes.ordinaryFieldExpr (f : Fin (ι.ctors s c).nfields) :
    FExpr.Denotes E 0 (fctor.ordinaryFieldExpr us ps fds (f.cast hc.ordinarySize.symm))
      (ctor.ordinaryFieldExpr (⟦ls' ·⟧) ps' fds' f) :=
  ((hc.ordinary f).type.instL hus hus').instFVars (hps.append (hfds.extract f.val (by omega)))

include hc hus' hps hfds in
theorem FCtor.Denotes.instTargetIndices :
    ArgsDenote E (fctor.instTargetIndices us ps fds) (ctor.targetIndex (⟦ls' ·⟧) ps' fds') where
  size := by simp [FCtor.instTargetIndices, hc.targetSize]
  denotes i := by
    simp only [FCtor.instTargetIndices, Array.getElem_map]
    exact ((hc.targetIndices i).instL hus hus').instFVars (hps.append hfds)

include hc hus' hps hfds in
theorem FCtor.Denotes.result {pos : Nat} {η : Head E.1 (.inductive ι)}
    (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) :
    FExpr.Denotes E 0 (.ind pos s us ps (fctor.instTargetIndices us ps fds))
      (.ind η s (⟦ls' ·⟧) ps' (ctor.targetIndex (⟦ls' ·⟧) ps' fds')) :=
  have hi := hc.instTargetIndices hus hus' hps hfds
  .ind hus hps.size hi.size hη rfl hus' hps.denotes hi.denotes

end Ctor

section RecField

variable {nfields arity : Nat} {target : Fin ι.nsorts} {ffd : FRecField}
  {fd : RecField E.1 ι nfields arity target} (hfd : FRecField.Denotes E ffd fd)
  {args : Array FExpr} {σ : Subst E.1 ℓ (ι.nparams + nfields) n} (hargs : ArgsDenote E args σ)

include hfd hus' hargs in
theorem FRecField.Denotes.instIndices :
    ArgsDenote E (ffd.instIndices us args n) (fd.instantiatedIndices (⟦ls' ·⟧) σ) where
  size := by simp [FRecField.instIndices, hfd.size]
  denotes i := by
    simp only [FRecField.instIndices, Array.getElem_map, hfd.teleSize]
    exact ((hfd.indices i).instL hus hus').instFVars (hargs.liftN arity)

include hfd in
theorem FRecField.Denotes.applyBound {fr : FExpr} {r : Expr E.1 ℓ n}
    (hr : FExpr.Denotes E 0 fr r) :
    FExpr.Denotes E 0 (fr.apps (FExpr.fvars n ffd.tele.size)) (r.applyBound arity) := by
  rw [hfd.teleSize, Expr.applyBound_eq_apps]
  exact (hr.wkN arity).apps (by simp) fun i => by simpa using .fvar (by omega)

include hfd hus' hps hargs in
theorem FRecField.Denotes.instType {pos : Nat} {η : Head E.1 (.inductive ι)}
    (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) :
    FExpr.Denotes E 0 (ffd.instType pos target.val us ps args n)
      (fd.instantiatedType η (⟦ls' ·⟧) ps' σ) :=
  have hi := hfd.instIndices hus hus' hargs
  (hfd.tele.instTele hus hus' hargs).piTele
    (.ind hus hps.size hi.size hη rfl hus' (hps.wkN arity).denotes hi.denotes)

include hfd hus' hargs in
theorem FRecField.Denotes.ihType {fmotive fr : FExpr} {ms' : Fin ι.nsorts → Expr E.1 ℓ n}
    {r : Expr E.1 ℓ n} (hmotive : FExpr.Denotes E 0 fmotive (ms' target))
    (hr : FExpr.Denotes E 0 fr r) :
    FExpr.Denotes E 0 (ffd.ihType us args n fmotive fr)
      (fd.ihType (⟦ls' ·⟧) ms' σ r) :=
  (hfd.tele.instTele hus hus' hargs).piTele
    ((hmotive.wkN arity).motiveResult (hfd.instIndices hus hus' hargs) (hfd.applyBound hr))

include hfd hus' hps hargs in
theorem FRecField.Denotes.iotaIH {pos : Nat} {η : Head E.1 (.inductive ι)}
    (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) {fl : FLevel} {l : RawLevel ℓ}
    (hl : FLevel.Denotes fl l) {ms mins : Array FExpr} {ms' : Fin ι.nsorts → Expr E.1 ℓ n}
    (hms : ArgsDenote E ms ms')
    {mins' : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr E.1 ℓ n}
    (hmins : mins.size = Fin.sum ι.nctors)
    (hmins' : ∀ t c, FExpr.Denotes E 0
      (mins[(minorIndex ι t c).val]'(hmins.symm ▸ (minorIndex ι t c).isLt)) (mins' t c))
    {fr : FExpr} {r : Expr E.1 ℓ n} (hr : FExpr.Denotes E 0 fr r) :
    FExpr.Denotes E 0 (ffd.iotaIH pos target.val us ps args n fl ms mins fr)
      (fd.iotaIH η (⟦ls' ·⟧) ⟦l⟧ ps' ms' mins' σ r) :=
  have hi := hfd.instIndices hus hus' hargs
  (hfd.tele.instTele hus hus' hargs).lamTele
    (.recr hus hps.size hms.size hmins hi.size hη rfl hus' hl
      (hps.wkN arity).denotes (hms.wkN arity).denotes
      (fun t c => (hmins' t c).wkN arity) hi.denotes (hfd.applyBound hr))

end RecField

section CtorField

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor} {ctor : Ctor E.1 ι s (ι.ctors s c)}
  (hc : FCtor.Denotes E fctor ctor) {fds : Array FExpr}
  {fds' : Fin (ι.ctors s c).nfields → Expr E.1 ℓ n} (hfds : ArgsDenote E fds fds')

include hc hus' hps hfds in
theorem FCtor.Denotes.recursiveFieldExpr {pos : Nat} {η : Head E.1 (.inductive ι)}
    (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) (r : Fin (ι.ctors s c).nrecFields) :
    FExpr.Denotes E 0
      (fctor.recursiveFieldExpr pos us ps fds n ((ι.ctors s c).recursiveTarget r).val
        (r.cast hc.recursiveSize.symm))
      (ctor.recursiveFieldExpr η (⟦ls' ·⟧) ps' fds' r) :=
  (hc.recursive r).instType hus hus' hps (hps.append hfds) hη

end CtorField

section CtorTele

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor}
  (hc : FCtor.Denotes E fctor (I.ctors s c)) {pos : Nat} {η : Head E.1 (.inductive ι)}
  (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩) {target : Fin fctor.recursive.size → Nat}
  (htarget : ∀ fr, target fr = ((ι.ctors s c).recursiveTarget (fr.cast hc.recursiveSize)).val)
  {ms : Array FExpr} {ms' : Fin ι.nsorts → Expr E.1 ℓ n} (hms : ArgsDenote E ms ms')

include hc hus' hps in
theorem FCtor.Denotes.ordinaryTys :
    FCtx.Denotes E (fctor.ordinaryTys us ps n)
      ((I.ctors s c).ordinaryFieldTele η (⟦ls' ·⟧) ps') :=
  FCtx.Denotes.ofFn hc.ordinarySize _ _ fun i => by
    have := hc.ordinarySize
    rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux_entry _ _ _ _ _ _ ⟨i.val, by omega⟩]
    exact ((hc.ordinary ⟨i.val, by omega⟩).type.instL hus hus').instFVars (hps.liftN i.val)

include hc hus' hps hη htarget in
theorem FCtor.Denotes.recursiveTys :
    FCtx.Denotes E (fctor.recursiveTys pos us ps n target)
      ((I.ctors s c).recursiveFieldTeleAux η (⟦ls' ·⟧)
        (fun i => (ps' i).wkN (ι.ctors s c).nfields) (Expr.boundVars n (ι.ctors s c).nfields 0)
        (ι.ctors s c).nrecFields le_rfl) := by
  unfold FCtor.recursiveTys Ctor.recursiveFieldTeleAux
  simp only [hc.ordinarySize]
  refine FCtx.Denotes.ofTypes hc.recursiveSize fun fr => ?_
  rw [htarget fr]
  exact (hc.recursive (fr.cast hc.recursiveSize)).instType hus hus' (hps.wkN _)
    ((hps.wkN _).append (ArgsDenote.fvars n _)) hη

include hc hus' hps in
theorem FCtor.Denotes.ihTys {fmotive : Fin fctor.recursive.size → FExpr}
    (hmotive : ∀ r, FExpr.Denotes E 0 (fmotive r)
      (ms' ((ι.ctors s c).recursiveTarget (r.cast hc.recursiveSize)))) :
    FCtx.Denotes E
      (fctor.ihTys us ps n fmotive) ((I.ctors s c).ihTele (⟦ls' ·⟧) ps' ms') := by
  unfold FCtor.ihTys Ctor.ihTele
  simp only [hc.ordinarySize, hc.recursiveSize]
  refine FCtx.Denotes.ofTypes hc.recursiveSize fun r => ?_
  unfold Ctor.ihType Ctor.ihTypeWith
  exact (hc.recursive (r.cast hc.recursiveSize)).ihType hus hus'
    (((hps.wkN _).wkN _).append ((ArgsDenote.fvars n _).wkN _))
    (((hmotive r).wkN _).wkN _) (.fvar (by have := hc.recursiveSize; omega))

include hc hus' hps hη in
theorem FCtor.Denotes.caseType {fsortMotive : FExpr}
    (hsortMotive : FExpr.Denotes E 0 fsortMotive (ms' s)) :
    FExpr.Denotes E 0
      (fctor.caseType pos s c us ps n fsortMotive) (I.caseType η (⟦ls' ·⟧) ps' ms' s c) := by
  unfold FCtor.caseType Inductive.caseType
  simp only [hc.ordinarySize, hc.recursiveSize]
  let csig := ι.ctors s c
  have hp := ((hps.wkN csig.nfields).wkN csig.nrecFields).wkN csig.nrecFields
  have hf := ((ArgsDenote.fvars (E := E) (ℓ := ℓ) n csig.nfields).wkN csig.nrecFields).wkN csig.nrecFields
  refine (((hsortMotive.wkN _).wkN _).wkN _).motiveResult
    (hc.instTargetIndices hus hus' hp hf) ?_
  exact .ctor hus hps.size (by simp) (by simp) hη rfl rfl hus' hp.denotes hf.denotes
    ((ArgsDenote.fvars (n + csig.nfields) csig.nrecFields).wkN _).denotes

include hc hus' hps hη htarget in
theorem FCtor.Denotes.caseFnType {fmotive : Fin fctor.recursive.size → FExpr}
    (hmotive : ∀ r, FExpr.Denotes E 0 (fmotive r)
      (ms' ((ι.ctors s c).recursiveTarget (r.cast hc.recursiveSize))))
    {fsortMotive : FExpr} (hsortMotive : FExpr.Denotes E 0 fsortMotive (ms' s)) :
    FExpr.Denotes E 0 (fctor.caseFnType pos s c us ps n target fmotive fsortMotive)
      (I.caseFnType η (⟦ls' ·⟧) ps' ms' s c) :=
  (((hc.ordinaryTys hus hus' hps).append (hc.recursiveTys hus hus' hps hη htarget)).append
    (hc.ihTys hus hus' hps hmotive)).piTele (hc.caseType hus hus' hps hη hsortMotive)

include hc hus' hps hη htarget hms in
theorem FCtor.Denotes.iotaRhs {fl : FLevel} {l : RawLevel ℓ} (hl : FLevel.Denotes fl l)
    {mins : Array FExpr} {mins' : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr E.1 ℓ n}
    (hmins : mins.size = Fin.sum ι.nctors)
    (hmins' : ∀ t c, FExpr.Denotes E 0
      (mins[(minorIndex ι t c).val]'(hmins.symm ▸ (minorIndex ι t c).isLt)) (mins' t c))
    {fminor : FExpr} (hminor : FExpr.Denotes E 0 fminor (mins' s c))
    {fds : Array FExpr} {fds' : Fin (ι.ctors s c).nfields → Expr E.1 ℓ n}
    (hfds : ArgsDenote E fds fds') {recFds : Array FExpr}
    {recFds' : Fin (ι.ctors s c).nrecFields → Expr E.1 ℓ n}
    (hrecFds : ArgsDenote E recFds recFds') :
    FExpr.Denotes E 0
      (fctor.iotaRhs pos us ps fds n target fl ms mins fminor recFds
        (hrecFds.size.trans hc.recursiveSize.symm))
      (I.iotaRhs η (⟦ls' ·⟧) ⟦l⟧ ps' ms' mins' s c fds' recFds') := by
  refine ((hminor.apps hfds.size hfds.denotes).apps hrecFds.size hrecFds.denotes).apps
    (by simp [hc.recursiveSize]) fun fr => ?_
  simp only [Array.getElem_ofFn]
  rw [htarget]
  exact (hc.recursive _).iotaIH hus hus' hps (hps.append hfds) hη hl hms hmins hmins'
    (hrecFds.denotes _)

end CtorTele

section OrdinaryTele

def FCtor.ordinaryTemplates (fctor : FCtor) (f : Nat) : FCtx :=
  (fctor.ordinary.extract 0 f).map (·.type)

theorem FCtor.Denotes.ordinaryTele {ζ : Sigs} {E : Env ζ} {ι : IndSig} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {fctor : FCtor} {ctor : Ctor ζ ι s (ι.ctors s c)}
    (hc : FCtor.Denotes ⟨ζ, E⟩ fctor ctor)
    (f : Nat) (hf : f ≤ (ι.ctors s c).nfields) :
    FCtx.Denotes ⟨ζ, E⟩ (fctor.ordinaryTemplates f) (ctor.ordinaryTeleAux f hf) := by
  induction f with
  | zero =>
    have : fctor.ordinaryTemplates 0 = #[] := by simp [FCtor.ordinaryTemplates]
    rw [this]
    exact .nil
  | succ f ih =>
    have hsize := hc.ordinarySize
    have hprev := ih (by omega)
    have hpush : fctor.ordinaryTemplates (f + 1) =
        (fctor.ordinaryTemplates f).push (fctor.ordinary[f]'(by omega)).type := by
      simp [FCtor.ordinaryTemplates, -Array.push_extract_getElem,
        Array.extract_succ_right (as := fctor.ordinary) (i := 0) (j := f)
          (Nat.zero_lt_succ f) (by omega)]
    rw [hpush]
    exact .snoc hprev (hc.ordinary ⟨f, by omega⟩).type

end OrdinaryTele

section Elim

theorem FCtor.Denotes.eligible {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor}
    {flevel : FLevel} {level : RawLevel ι.nlevels}
    (hlevel' : (⟦level⟧ : Level ι.nlevels) = I.level)
    (h : fctor.eligible fI.params.size flevel = true) (hparams : fI.params.size = ι.nparams) :
    FCtor.Denotes E fctor (I.ctors s c) →
    FLevel.Denotes flevel level →
    (I.ctors s c).Eligible I.level := by
  intro hc hlevel
  simp only [FCtor.eligible, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, Array.any_eq_true] at h
  refine ⟨fun ff => ?_, fun ff => ?_⟩
  · rcases h.1 (ff.cast hc.ordinarySize.symm) with hz | ⟨i, hi, hfv⟩
    · left
      have ⟨l, hl', hl''⟩ := (hc.ordinary ff).level
      rw [← hl'', hl'.interp_eq_zero hz]
    · right
      refine ⟨⟨i, hc.targetSize ▸ hi⟩, ?_⟩
      rw [hparams] at hfv
      exact (hfv ▸ hc.targetIndices ⟨i, hc.targetSize ▸ hi⟩).isVar
  · rcases h.2 with hz | hz
    · exact absurd (ff.cast hc.recursiveSize.symm).isLt (by omega)
    · rw [hz] at hlevel
      rw [← hlevel', hlevel.eq_zero]
      rfl

theorem FInductive.Denotes.subsingleton (h : fI.subsingleton = true) :
    FInductive.Denotes E fI I →
    I.Subsingleton := by
  intro hI
  have ⟨level, hlevel, hlevel'⟩ := hI.level
  simp only [FInductive.subsingleton, Array.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun s c c' => Fin.ext ?_, fun s c => ?_⟩
  · have := hI.ctorsRow s
    have := (h s.val (s.cast hI.ctorsSize.symm).isLt).1
    have := c.isLt
    have := c'.isLt
    omega
  · exact (hI.ctors s c).eligible hlevel'
      ((h s.val (s.cast hI.ctorsSize.symm).isLt).2 c.val (c.cast (hI.ctorsRow s).symm).isLt)
      hI.paramsSize hlevel

theorem FInductive.Denotes.largeElim (h : fI.largeElim = true) :
    FInductive.Denotes E fI I →
    I.LargeElim := by
  intro hI
  simp only [FInductive.largeElim, Bool.or_eq_true] at h
  rcases h with h | hnz
  · exact .inl (hI.subsingleton h)
  · have ⟨level, hlevel, hlevel'⟩ := hI.level
    refine .inr fun ν => ?_
    rw [← hlevel']
    exact hlevel.one_le_of_isNotZero hnz ν

def RecAllowedSpec (ℓ : Nat) (fI : FInductive) (us : Array FLevel) (l : FLevel) : Prop :=
  ∀ {E : Σ ζ, Env ζ} {ι : IndSig} {I : Inductive E.1 ι} {us' : Fin ι.nlevels → RawLevel ℓ}
    {l' : RawLevel ℓ} (hus : us.size = ι.nlevels),
  FInductive.Denotes E fI I →
  (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (us' i)) →
  FLevel.Denotes l l' →
  I.RecAllowed (⟦us' ·⟧) ⟦l'⟧

def FInductive.checkRecAllowed (ℓ : Nat) (fI : FInductive) (us : Array FLevel) (l : FLevel) :
    Except Failure (PLift (RecAllowedSpec ℓ fI us l)) := do
  if hsubsingleton : fI.subsingleton = true then
    return ⟨fun _ hI _ _ => .inl (hI.subsingleton hsubsingleton)⟩
  if hzero : l = .zero then
    return ⟨fun _ _ _ hl => by
      subst hzero
      rw [hl.eq_zero]
      exact Inductive.RecAllowed.zero _⟩
  if hlarge : fI.level.isNotZero = true then
    return ⟨fun _ hI _ _ => by
      have ⟨level, hlevel, hlevel'⟩ := hI.level
      refine Inductive.LargeElim.recAllowed (.inr fun ν => ?_) _ _
      rw [← hlevel']
      exact hlevel.one_le_of_isNotZero hlarge ν⟩
  let ⟨l', hl'⟩ ← checkLevel ℓ l
  let ⟨u', hu'⟩ ← checkLevel ℓ fI.level{us}
  let ⟨hle⟩ ← guardProofOr ((⟦l'⟧ : Level ℓ) ≤ Level.imax ⟦l'⟧ ⟦u'⟧) (.reject .recursorLevel)
  pure ⟨fun hus hI hus' hl => by
    have ⟨level, hlevel, hlevel'⟩ := hI.level
    refine .inr ?_
    rw [← hl'.unique hl, ← hlevel', ← Level.mk_inst, (hlevel.inst hus hus').unique hu']
    exact hle⟩

theorem FInductive.Denotes.isStructure (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (h : fI.isStructure s.val c.val = true) :
    FInductive.Denotes E fI I →
    I.IsStructure s c := by
  intro hI
  simp only [FInductive.isStructure, Bool.and_eq_true, beq_iff_eq,
    Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq s.isLt hI.ctorsSize.symm),
    Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq c.isLt (hI.ctorsRow s).symm),
    Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq s.isLt hI.indicesSize.symm)] at h
  have ⟨⟨⟨hsorts, ⟨hrow, hrec⟩⟩, hlarge⟩, hind⟩ := h
  have hnsorts := hI.ctorsSize
  have hnctors := hI.ctorsRow s
  have hnind := (hI.indices s).size
  refine ⟨fun s' => Fin.ext (by omega), fun c' => Fin.ext (by omega), ⟨fun i => ?_⟩, ⟨fun fr => ?_⟩,
    hI.largeElim hlarge⟩
  · have := i.isLt
    omega
  · have := (fr.cast (hI.ctors s c).recursiveSize.symm).isLt
    omega

end Elim

section ProjectionLemmas

variable {pos : Nat} {η : Head E.1 (.inductive ι)} (hη : E.1.lookup pos = some ⟨.inductive ι, η⟩)
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (hstruct : (E.2.get η).block.IsStructure s c)
  {fe : FExpr} {e : Expr E.1 ℓ n} (he : FExpr.Denotes E 0 fe e)

include hη he in
theorem FExpr.Denotes.projFields {k : Nat} (hk : k = (ι.ctors s c).nfields) :
    ArgsDenote E (FExpr.projFields pos s.val k fe)
      (fun f => hstruct.projTerm η (⟦ls' ·⟧) ps' f e) where
  size := by simp [FExpr.projFields, hk]
  denotes f := by
    simpa [FExpr.projFields] using .proj hstruct hη rfl rfl he

include hus' hps hη he in
theorem FCtor.Denotes.projType {fctor : FCtor}
    (hc : FCtor.Denotes E fctor ((E.2.get η).block.ctors s c)) (f : Fin (ι.ctors s c).nfields) :
    FExpr.Denotes E 0 (fctor.projType pos s.val us ps (f.cast hc.ordinarySize.symm) fe)
      (hstruct.projType η (⟦ls' ·⟧) ps' f e) := by
  rw [Inductive.IsStructure.projType_eq]
  exact hc.ordinaryFieldExpr hus hus' hps
    (FExpr.Denotes.projFields hη hstruct he hc.ordinarySize) f

include hus' hps hη he in
theorem FCtor.Denotes.rebuildTerm {fctor : FCtor}
    (hc : FCtor.Denotes E fctor ((E.2.get η).block.ctors s c)) :
    FExpr.Denotes E 0 (fctor.rebuildTerm pos s.val us ps fe)
      (hstruct.rebuildTerm η (⟦ls' ·⟧) ps' e) := by
  have hc0 : c.val = 0 := by
    have := Fin.eq_one_of_unique c hstruct.ctor_unique
    omega
  have hfds := FExpr.Denotes.projFields (ls' := ls') (ps' := ps') hη hstruct he hc.ordinarySize
  exact .ctor hus hps.size hfds.size
    (by simp; exact (Fin.eq_zero_of_isEmpty hstruct.no_recursive).symm)
    hη rfl hc0 hus' hps.denotes hfds.denotes (fun fr => hstruct.no_recursive.elim fr)

end ProjectionLemmas

end Lemmas

end Metalean.Checker.Fast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.FCtx
public import Metalean.Data.PArray
public import Metalean.Syntax.Eq
public import Metalean.Syntax.Env
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

structure FField where
  type : FExpr
  level : FLevel
deriving DecidableEq

structure FRecField where
  tele : FCtx
  indices : Array FExpr
deriving DecidableEq

structure FCtor where
  ordinary : Array FField
  recursive : Array FRecField
  targetIndices : Array FExpr
deriving DecidableEq

structure FInductive where
  params : FCtx
  indices : Array FCtx
  level : FLevel
  ctors : Array (Array FCtor)
deriving DecidableEq

structure FCtor.Shape (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ctor : FCtor) : Prop where
  ordinary : ctor.ordinary.size = (ι.ctors s c).nfields
  recursive : ctor.recursive.size = (ι.ctors s c).nrecFields
  target : ctor.targetIndices.size = ι.nindices s
  indices : ∀ r : Fin (ι.ctors s c).nrecFields,
    ctor.recursive[r.cast recursive.symm].indices.size = ι.nindices ((ι.ctors s c).recursiveTarget r)

structure FBlock (ι : IndSig) extends FInductive where
  paramsSize : params.size = ι.nparams
  indicesSize : indices.size = ι.nsorts
  indexSize : ∀ s : Fin ι.nsorts, indices[s.cast indicesSize.symm].size = ι.nindices s
  ctorsSize : ctors.size = ι.nsorts
  rowSize : ∀ s : Fin ι.nsorts, ctors[s.cast ctorsSize.symm].size = ι.nctors s
  arity : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    FCtor.Shape ι s c ctors[s.cast ctorsSize.symm][c.cast (rowSize s).symm]

instance {ι : IndSig} : CoeOut (FBlock ι) FInductive := ⟨FBlock.toFInductive⟩

def FBlock.ctor {ι : IndSig} (I : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : FCtor :=
  I.ctors[s.cast I.ctorsSize.symm][c.cast (I.rowSize s).symm]

inductive FEntry where
  | axiom (nlevels : Nat) (ft : FExpr)
  | opaque (nlevels : Nat) (ft : FExpr)
  | def (nlevels : Nat) (ft fv : FExpr)
  | inductive (ι : IndSig) (I : FBlock ι)
  | quot (eqPos : Nat)

def FEntry.sig : FEntry → Sig
  | .axiom nlevels _ => .const .axiom nlevels
  | .opaque nlevels _ => .const .opaque nlevels
  | .def nlevels _ _ => .const .def nlevels
  | .inductive ι _ => .inductive ι
  | .quot _ => .quot

def FEntry.constType? : FEntry → Option (Nat × FExpr)
  | .axiom nlevels ft | .opaque nlevels ft | .def nlevels ft _ => some (nlevels, ft)
  | .inductive _ _ | .quot _ => none

abbrev FEnv := PArray FEntry

variable {ℓ : Nat}

structure FField.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} {nfields : Nat} (ffd : FField)
    (fd : Field ζ ι nfields) : Prop where
  type : FExpr.Denotes E 0 ffd.type fd.type
  level : ∃ l, FLevel.Denotes ffd.level l ∧ ⟦l⟧ = fd.level

structure FRecField.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} {nfields arity : Nat}
    {target : Fin ι.nsorts}
    (ffd : FRecField) (fd : RecField ζ ι nfields arity target) : Prop where
  tele : FCtx.Denotes E ffd.tele fd.tele
  size : ffd.indices.size = ι.nindices target
  indices : ∀ i,
    FExpr.Denotes E 0 (ffd.indices[i.val]'(size.symm ▸ i.isLt)) (fd.indices i)

structure FCtor.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts}
    (fctor : FCtor) (ctor : Ctor ζ ι s csig) : Prop where
  ordinarySize : fctor.ordinary.size = csig.nfields
  ordinary : ∀ f,
    FField.Denotes E (fctor.ordinary[f.val]'(ordinarySize.symm ▸ f.isLt)) (ctor.ordinary f)
  recursiveSize : fctor.recursive.size = csig.nrecFields
  recursive : ∀ f,
    FRecField.Denotes E (fctor.recursive[f.val]'(recursiveSize.symm ▸ f.isLt))
      (ctor.recursive f)
  targetSize : fctor.targetIndices.size = ι.nindices s
  targetIndices : ∀ i,
    FExpr.Denotes E 0
      (fctor.targetIndices[i.val]'(targetSize.symm ▸ i.isLt)) (ctor.targetIndices i)

structure FInductive.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (fI : FInductive)
    (I : Inductive ζ ι) :
    Prop where
  params : FCtx.Denotes E fI.params I.params
  indicesSize : fI.indices.size = ι.nsorts
  indices : ∀ s,
    FCtx.Denotes E (fI.indices[s.val]'(indicesSize.symm ▸ s.isLt)) (I.indices s)
  level : ∃ l, FLevel.Denotes fI.level l ∧ ⟦l⟧ = I.level
  ctorsSize : fI.ctors.size = ι.nsorts
  ctorsRow : ∀ s, (fI.ctors[s.val]'(ctorsSize.symm ▸ s.isLt)).size = ι.nctors s
  ctors : ∀ s c,
    FCtor.Denotes E
      ((fI.ctors[s.val]'(ctorsSize.symm ▸ s.isLt))[c.val]'((ctorsRow s).symm ▸ c.isLt))
      (I.ctors s c)

judgement FEntry.Denotes {ζ : Sigs} (E : Env ζ) :
    (fentry : FEntry) → (entry : Entry ζ fentry.sig) → Prop where

  FExpr.Denotes E 0 ft t
  ──────────────────── «axiom» {nlevels ft t}
  Denotes E (.axiom nlevels ft) (.axiom t)

  FExpr.Denotes E 0 ft t
  ──────────────────── «opaque» {nlevels ft t}
  Denotes E (.opaque nlevels ft) (.opaque t)

  FExpr.Denotes E 0 ft t
  FExpr.Denotes E 0 fv v
  ──────────────────── «def» {nlevels ft fv t v}
  Denotes E (.def nlevels ft fv) (.def t v)

  FInductive.Denotes E fI I
  ──────────────────── «inductive» {ι : IndSig} {fI : FBlock ι} {I : Inductive ζ ι}
  Denotes E (.inductive ι fI) (.inductive I)

  ζ.lookup eqPos = some ⟨.inductive Eq.sig, η⟩
  ──────────────────── quot {eqPos} {η : Head ζ (.inductive Eq.sig)}
  Denotes E (.quot eqPos) (.quot η)

section

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : Env.Prefix E₁ E₂)
  {ι : IndSig} {nfields : Nat}

theorem FField.Denotes.map {ffd : FField} {fd : Field ζ₁ ι nfields} :
    FField.Denotes E₁ ffd fd →
    FField.Denotes E₂ ffd (fd.map pre.sigs) := fun h =>
  { type := h.type.map pre
    level := h.level }

theorem FRecField.Denotes.map {arity : Nat} {target : Fin ι.nsorts}
    {ffd : FRecField} {fd : RecField ζ₁ ι nfields arity target} :
    FRecField.Denotes E₁ ffd fd →
    FRecField.Denotes E₂ ffd (fd.map pre.sigs) := fun h =>
  { tele := h.tele.map pre
    size := h.size
    indices i := (h.indices i).map pre }

theorem FCtor.Denotes.map {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts}
    {fctor : FCtor} {ctor : Ctor ζ₁ ι s csig} :
    FCtor.Denotes E₁ fctor ctor →
    FCtor.Denotes E₂ fctor (ctor.map pre.sigs) := fun h =>
  { ordinarySize := h.ordinarySize
    ordinary f := (h.ordinary f).map pre
    recursiveSize := h.recursiveSize
    recursive f := (h.recursive f).map pre
    targetSize := h.targetSize
    targetIndices i := (h.targetIndices i).map pre }

theorem FInductive.Denotes.map {fI : FInductive} {I : Inductive ζ₁ ι} :
    FInductive.Denotes E₁ fI I →
    FInductive.Denotes E₂ fI (I.map pre.sigs) := fun h =>
  { params := h.params.map pre
    indicesSize := h.indicesSize
    indices s := (h.indices s).map pre
    level := h.level
    ctorsSize := h.ctorsSize
    ctorsRow := h.ctorsRow
    ctors s c := (h.ctors s c).map pre }

theorem FEntry.Denotes.map {fentry : FEntry} {entry : Entry ζ₁ fentry.sig} :
    FEntry.Denotes E₁ fentry entry →
    FEntry.Denotes E₂ fentry (entry.map pre.sigs) := by
  intro h
  induction h with
  | «axiom» ht => exact .axiom (ht.map pre)
  | «opaque» ht => exact .opaque (ht.map pre)
  | «def» ht hv => exact .def (ht.map pre) (hv.map pre)
  | «inductive» hi => exact .inductive (hi.map pre)
  | quot hη => exact .quot (Sigs.lookup_map pre.sigs hη)

end

judgement FEnv.Denotes : (F : FEnv) → {ζ : Sigs} → (E : Env ζ) → Prop where

  ──────────────────── nil
  Denotes ∅ .nil

  Denotes F E
  FEntry.Denotes E fentry entry
  ──────────────────── snoc {F ζ} {E : Env ζ} {fentry entry}
  Denotes (F.push fentry) (E.snoc entry)

variable {ζ : Sigs}

theorem FEnv.Denotes.size {F : FEnv} {E : Env ζ} :
    FEnv.Denotes F E →
    F.size = ζ.length := by
  intro h
  induction h with
  | nil => simp!
  | snoc _ _ ih => simp! [ih]

theorem FEnv.Denotes.get {F : FEnv} {E : Env ζ} {pos : Nat} {fentry : FEntry}
    (hfe : F[pos]? = some fentry) :
    FEnv.Denotes F E →
    ∃ η : Head ζ fentry.sig, ζ.lookup pos = some ⟨fentry.sig, η⟩ ∧
      FEntry.Denotes E fentry (E.get η) := by
  intro h
  induction h with
  | nil => simp at hfe
  | @snoc F ζ E fentry₀ entry hE he ih =>
    rw [PArray.getElem?_push] at hfe
    by_cases hpos : pos = F.size
    · simp only [hpos, ↓reduceIte, Option.some.injEq] at hfe
      subst hfe
      refine ⟨.here, by simp! [hpos, hE.size], ?_⟩
      exact he.map (.step .refl)
    · simp only [hpos] at hfe
      have ⟨η, hη, hden⟩ := ih hfe
      refine ⟨η.there,
        by simp! [hη, show pos ≠ ζ.length by rw [← hE.size]; exact hpos], ?_⟩
      exact hden.map (.step .refl)

theorem FEnv.Denotes.lookup {E : Env ζ} {F : FEnv} (hE : FEnv.Denotes F E) {pos : Nat}
    {fe : FEntry} (hfe : F[pos]? = some fe) {sig : Sig} (hsig : fe.sig = sig) :
    ∃ η : Head ζ sig, ζ.lookup pos = some ⟨sig, η⟩ := by
  have ⟨η, hη, _⟩ := hE.get hfe
  subst hsig
  exact ⟨η, hη⟩

theorem FEnv.Denotes.inductive {F : FEnv} {E : Env ζ} {pos : Nat} {ι : IndSig} {I : FBlock ι}
    (hfe : F[pos]? = some (.inductive ι I)) :
    FEnv.Denotes F E →
    ∃ η : Head ζ (.inductive ι), ζ.lookup pos = some ⟨.inductive ι, η⟩ ∧
      FInductive.Denotes E I (E.get η).block := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.get η = entry at hden
  have .«inductive» hI := hden
  have hentry' : E.get (sig := .inductive ι) η = .inductive _ := hentry
  exact ⟨η, hη, by rw [hentry']; exact hI⟩

theorem FEnv.Denotes.constType {F : FEnv} {E : Env ζ} {pos : Nat} {fe : FEntry}
    (hfe : F[pos]? = some fe) {nlevels : Nat} {ft : FExpr}
    (ht : fe.constType? = some (nlevels, ft)) :
    FEnv.Denotes F E →
    ∃ (kind : ConstKind) (η : Head ζ (.const kind nlevels)),
      ζ.lookup pos = some ⟨.const kind nlevels, η⟩ ∧
        FExpr.Denotes E 0 ft (E.get η).constType := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.get η = entry at hden
  cases hden with
  | «axiom» ht' =>
    cases ht
    exact ⟨_, η, hη, hentry ▸ ht'⟩
  | «opaque» ht' =>
    cases ht
    exact ⟨_, η, hη, hentry ▸ ht'⟩
  | «def» ht' _ =>
    cases ht
    exact ⟨_, η, hη, hentry ▸ ht'⟩
  | «inductive» => cases ht
  | quot => cases ht

theorem FEnv.Denotes.quot {F : FEnv} {E : Env ζ} {pos eqPos : Nat}
    (hfe : F[pos]? = some (.quot eqPos)) :
    FEnv.Denotes F E →
    ∃ η : Head ζ .quot, ζ.lookup pos = some ⟨.quot, η⟩ ∧
      ζ.lookup eqPos = some ⟨.inductive Eq.sig, (E.get η).eqHead⟩ := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.get η = entry at hden
  have .quot hηeq := hden
  have hentry' : E.get (sig := .quot) η = .quot _ := hentry
  exact ⟨η, hη, by rw [hentry']; exact hηeq⟩

section

variable {E : Env ζ}

theorem FEntry.Denotes.inductive_inv {ι : IndSig} {I : FBlock ι}
    {entry : Entry ζ (.inductive ι)} :
    FEntry.Denotes E (.inductive ι I) entry →
    ∃ I', FInductive.Denotes E I I' ∧ entry = .inductive I'
  | .inductive hI => ⟨_, hI, rfl⟩

end

section

variable {E : Env ζ} {ι : IndSig}

structure FRecField.NoProj (ffd : FRecField) : Prop where
  tele : ∀ t ∈ ffd.tele, t.NoProj
  indices : ∀ i ∈ ffd.indices, i.NoProj

structure FCtor.NoProj (fctor : FCtor) : Prop where
  ordinary : ∀ f ∈ fctor.ordinary, f.type.NoProj
  recursive : ∀ r ∈ fctor.recursive, r.NoProj
  targetIndices : ∀ i ∈ fctor.targetIndices, i.NoProj

structure FInductive.NoProj (fI : FInductive) : Prop where
  params : ∀ t ∈ fI.params, t.NoProj
  indices : ∀ ts ∈ fI.indices, ∀ t ∈ ts, t.NoProj
  ctors : ∀ cs ∈ fI.ctors, ∀ c ∈ cs, c.NoProj

theorem FField.Denotes.unique {nfields : Nat} {ffd : FField} {fd₁ fd₂ : Field ζ ι nfields} :
    FField.Denotes E ffd fd₁ →
    FField.Denotes E ffd fd₂ →
    ffd.type.NoProj →
    fd₁ = fd₂ := by
  intro ⟨h₁, ⟨l₁, hl₁, he₁⟩⟩ ⟨h₂, ⟨l₂, hl₂, he₂⟩⟩ hnp
  have hlevel : fd₁.level = fd₂.level := by
    rw [← he₁, ← he₂, hl₁.unique hl₂]
  exact congr(Field.mk $(h₁.unique h₂ hnp) $hlevel)

theorem FRecField.Denotes.unique {nfields arity : Nat} {target : Fin ι.nsorts} {ffd : FRecField}
    {fd₁ fd₂ : RecField ζ ι nfields arity target} :
    FRecField.Denotes E ffd fd₁ →
    FRecField.Denotes E ffd fd₂ →
    ffd.NoProj →
    fd₁ = fd₂ := fun h₁ h₂ hnp =>
  congr(RecField.mk $(h₁.tele.unique h₂.tele hnp.tele)
    $(funext fun i => (h₁.indices i).unique (h₂.indices i)
      (hnp.indices _ (Array.getElem_mem _))))

theorem FCtor.Denotes.unique {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts} {fctor : FCtor}
    {ctor₁ ctor₂ : Ctor ζ ι s csig} :
    FCtor.Denotes E fctor ctor₁ →
    FCtor.Denotes E fctor ctor₂ →
    fctor.NoProj →
    ctor₁ = ctor₂ := fun h₁ h₂ hnp =>
  congr(Ctor.mk
    $(funext fun f => (h₁.ordinary f).unique (h₂.ordinary f)
      (hnp.ordinary _ (Array.getElem_mem _)))
    $(funext fun r => (h₁.recursive r).unique (h₂.recursive r)
      (hnp.recursive _ (Array.getElem_mem _)))
    $(funext fun i => (h₁.targetIndices i).unique (h₂.targetIndices i)
      (hnp.targetIndices _ (Array.getElem_mem _))))

theorem FInductive.Denotes.unique {fI : FInductive} {I₁ I₂ : Inductive ζ ι} :
    FInductive.Denotes E fI I₁ →
    FInductive.Denotes E fI I₂ →
    fI.NoProj →
    I₁ = I₂ := by
  intro h₁ h₂ hnp
  have ⟨l₁, hl₁, he₁⟩ := h₁.level
  have ⟨l₂, hl₂, he₂⟩ := h₂.level
  have hlevel : I₁.level = I₂.level := by
    rw [← he₁, ← he₂, hl₁.unique hl₂]
  exact congr(Inductive.mk $(h₁.params.unique h₂.params hnp.params)
    $(funext fun s => (h₁.indices s).unique (h₂.indices s)
      (hnp.indices _ (Array.getElem_mem _)))
    $hlevel
    $(funext fun s => funext fun c => (h₁.ctors s c).unique (h₂.ctors s c)
      (hnp.ctors _ (Array.getElem_mem _) _ (Array.getElem_mem _))))

end

end Metalean.Checker.Fast

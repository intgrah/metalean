/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.FCtx
public import Metalean.Data.PArray
public import Metalean.Syntax.Eq

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.UnsafeFast

structure FField where
  type : FExpr
  level : FLevel
deriving DecidableEq

inductive FPosField where
  | const (type : FExpr) (level : FLevel)
  | pi (dom : FExpr) (level : FLevel) (body : FPosField)
  | leaf (target : Nat) (is : Array FExpr)
  | input (i : Nat) (xs : Array FExpr)
  | nested (pos s : Nat) (ls : Array FLevel) (ps : Array FExpr) (args : Array FPosField)
    (is : Array FExpr)
deriving Inhabited

def FPosField.decEq (a b : FPosField) : Decidable (a = b) := by
  cases a with
  | const | leaf | input => cases b <;> simp only [const.injEq, input.injEq,
      leaf.injEq, reduceCtorEq] <;> infer_instance
  | pi _ _ d =>
    letI := d.decEq
    cases b <;> simp only [pi.injEq, reduceCtorEq] <;> infer_instance
  | nested _ _ _ _ args _ =>
    letI := args.decEqOfMem fun d _ => d.decEq
    cases b <;> simp only [nested.injEq, reduceCtorEq] <;> infer_instance
termination_by sizeOf a

instance : DecidableEq FPosField := FPosField.decEq

structure FCtor (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) where
  ordinary : Vector FField (ι.ctors s c).nfields
  positive : Vector FPosField (ι.ctors s c).nposFields
  targetIndices : Vector FExpr (ι.nindices s)
deriving DecidableEq

structure FInductive (ι : IndSig) where
  params : Vector FExpr ι.nparams
  inputs (i : Fin ι.nnestables) : Vector FExpr (ι.arity i)
  inputLevels : Vector FLevel ι.nnestables
  indices (s : Fin ι.nsorts) : Vector FExpr (ι.nindices s)
  level : FLevel
  ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : FCtor ι s c
deriving DecidableEq

inductive FEntry where
  | axiom (nlevels : Nat) (ft : FExpr)
  | opaque (nlevels : Nat) (ft : FExpr)
  | def (nlevels : Nat) (ft fv : FExpr)
  | inductive (ι : IndSig) (I : FInductive ι)
  | init_quot (eqPos : Nat)
deriving DecidableEq

def FEntry.sig : FEntry → Sig
  | .axiom nlevels _ => .const .axiom nlevels
  | .opaque nlevels _ => .const .opaque nlevels
  | .def nlevels _ _ => .const .def nlevels
  | .inductive ι _ => .inductive ι
  | .init_quot _ => .init_quot

def FEntry.constType? : FEntry → Option (Nat × FExpr)
  | .axiom nlevels ft | .opaque nlevels ft | .def nlevels ft _ => some (nlevels, ft)
  | .inductive _ _ | .init_quot _ => none

abbrev FEnv := PArray FEntry

variable {ℓ : Nat}

structure FField.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} {nfields : Nat} (ffd : FField)
    (fd : Field ζ ι nfields) : Prop where
  type : FExpr.Denotes E 0 ffd.type fd.type
  level : ∃ l, FLevel.Denotes ffd.level l ∧ ⟦l⟧ = fd.level

judgement FPosField.Denotes {ζ : Sigs} (E : Env ζ) {ℓ : Nat} {α : IndArity} :
    {n : Nat} → {d : FieldSig α} → FPosField → PosField ζ ℓ n d → Prop where

  FExpr.Denotes E 0 ft t
  FLevel.Denotes fl l
  ──────────────────── const {n} {ft fl} {t : Expr ζ ℓ n} {l : RawLevel ℓ}
  Denotes E (.const ft fl) (.const t ⟦l⟧)

  FExpr.Denotes E 0 ft t
  FLevel.Denotes fl l
  Denotes E fb b
  ──────────────────── pi {n} {d : FieldSig α} {ft fl fb} {t : Expr ζ ℓ n} {l : RawLevel ℓ}
    {b : PosField ζ ℓ (n + 1) d}
  Denotes E (.pi ft fl fb) (.pi t ⟦l⟧ b)

  ArgsDenote E fis is
  ──────────────────── leaf {n t fis} {is : Subst ζ ℓ (α.nindices t) n}
  Denotes E (.leaf t.val fis) (.leaf is)

  ArgsDenote E fxs xs
  ──────────────────── input {n i fxs} {xs : Subst ζ ℓ (α.arity i) n}
  Denotes E (.input i.val fxs) (.input xs)

  ζ.lookup pos = some ⟨.inductive ⟨κ, fields⟩, η⟩
  ∀ i, FLevel.Denotes (fls i) (ls i)
  ArgsDenote E fps ps
  ∀ i, Denotes E (fas i) (args i)
  ArgsDenote E fis is
  ──────────────────── nested {n pos} {κ : IndArity} {fields} {t : Fin κ.nsorts}
    {ds : Fin κ.nnestables → FieldSig α} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {fls : Fin κ.nlevels → FLevel} {ls : Fin κ.nlevels → RawLevel ℓ}
    {fps} {ps : Subst ζ ℓ κ.nparams n}
    {fas : Fin κ.nnestables → FPosField}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {fis} {is : Subst ζ ℓ (κ.nindices t) n}
  Denotes E (.nested pos t.val (Array.ofFn fls) fps (Array.ofFn fas) fis)
    (.nested η (⟦ls ·⟧) ps args is)

structure FCtor.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (fctor : FCtor ι s c) (ctor : Ctor ζ ι s c) : Prop where
  ordinary : ∀ f, FField.Denotes E fctor.ordinary[f] (ctor.ordinary f)
  positive : ∀ j, FPosField.Denotes E fctor.positive[j] (ctor.positive j)
  targetIndices : ArgsDenote E fctor.targetIndices.toArray ctor.targetIndices

structure FInductive.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (fI : FInductive ι)
    (I : Inductive ζ ι) :
    Prop where
  params : FCtx.Denotes E fI.params.toArray I.params
  inputs : ∀ i, FCtx.Denotes E (fI.inputs i).toArray (I.inputs i)
  inputLevels : ∀ i, ∃ l, FLevel.Denotes fI.inputLevels[i] l ∧ ⟦l⟧ = I.inputLevels i
  indices : ∀ s, FCtx.Denotes E (fI.indices s).toArray (I.indices s)
  level : ∃ l, FLevel.Denotes fI.level l ∧ ⟦l⟧ = I.level
  ctors : ∀ s c, FCtor.Denotes E (fI.ctor s c) (I.ctors s c)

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
  ──────────────────── «inductive» {ι : IndSig} {fI : FInductive ι} {I : Inductive ζ ι}
  Denotes E (.inductive ι fI) (.inductive I)

  ζ.lookup eqPos = some ⟨.inductive Eq.sig, η⟩
  ──────────────────── quot {eqPos} {η : Head ζ (.inductive Eq.sig)}
  Denotes E (.init_quot eqPos) (.init_quot η)

section

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : Env.Prefix E₁ E₂)
  {ι : IndSig} {nfields : Nat}

theorem FField.Denotes.map {ffd : FField} {fd : Field ζ₁ ι nfields} :
    FField.Denotes E₁ ffd fd →
    FField.Denotes E₂ ffd (fd.map pre.sigs) := fun h =>
  { type := h.type.map pre
    level := h.level }

theorem FPosField.Denotes.map {α : IndArity} {d : FieldSig α} {n : Nat}
    {ffd : FPosField} {fd : PosField ζ₁ ℓ n d} :
    FPosField.Denotes E₁ ffd fd →
    FPosField.Denotes E₂ ffd (fd.map pre.sigs) := by
  intro h
  induction h <;> constructor <;>
    denote [Sigs.lookup_map pre.sigs, FExpr.Denotes.map pre, ArgsDenote.map pre]

theorem FCtor.Denotes.map {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fctor : FCtor ι s c} {ctor : Ctor ζ₁ ι s c} :
    FCtor.Denotes E₁ fctor ctor →
    FCtor.Denotes E₂ fctor (ctor.map pre.sigs) := fun h =>
  { ordinary f := (h.ordinary f).map pre
    positive f := (h.positive f).map pre
    targetIndices := h.targetIndices.map pre }

theorem FInductive.Denotes.map {fI : FInductive ι} {I : Inductive ζ₁ ι} :
    FInductive.Denotes E₁ fI I →
    FInductive.Denotes E₂ fI (I.map pre.sigs) := fun h =>
  { params := h.params.map pre
    inputs i := (h.inputs i).map pre
    inputLevels := h.inputLevels
    indices s := (h.indices s).map pre
    level := h.level
    ctors s c := (h.ctors s c).map pre }

theorem FEntry.Denotes.map {fentry : FEntry} {entry : Entry ζ₁ fentry.sig} :
    FEntry.Denotes E₁ fentry entry →
    FEntry.Denotes E₂ fentry (entry.map pre.sigs) := by
  intro h
  induction h <;> constructor <;>
    denote [Sigs.lookup_map pre.sigs, FExpr.Denotes.map pre, FInductive.Denotes.map pre]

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
  | snoc _ _ ih => simp [Sigs.length, ih]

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
      rw [Env.get_here]
      exact he.map (.step .refl)
    · simp only [hpos] at hfe
      have ⟨η, hη, hden⟩ := ih hfe
      refine ⟨η.there,
        by simp! [hη, show pos ≠ ζ.length by rw [← hE.size]; exact hpos], ?_⟩
      rw [Env.get_there]
      exact hden.map (.step .refl)

theorem FEnv.Denotes.lookup {E : Env ζ} {F : FEnv} (hE : FEnv.Denotes F E) {pos : Nat}
    {fe : FEntry} (hfe : F[pos]? = some fe) {sig : Sig} (hsig : fe.sig = sig) :
    ∃ η : Head ζ sig, ζ.lookup pos = some ⟨sig, η⟩ := by
  have ⟨η, hη, _⟩ := hE.get hfe
  subst hsig
  exact ⟨η, hη⟩

theorem FEnv.Denotes.inductive {F : FEnv} {E : Env ζ} {pos : Nat} {ι : IndSig} {I : FInductive ι}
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

theorem FEnv.Denotes.block {F : FEnv} {E : Env ζ} {pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hF : FEnv.Denotes F E)
    (hη : ζ.lookup pos = some ⟨.inductive ι, η⟩) :
    ∃ I : FInductive ι, F[pos]? = some (.inductive ι I) ∧ FInductive.Denotes E I (E.get η).block :=
      by
  have hp : pos < F.size := by
    rw [hF.size, ← Sigs.position_of_lookup hη]
    exact η.position_lt
  have hf := getElem?_pos F pos hp
  generalize F[pos]'hp = fe at hf
  have ⟨_, hlookup, _⟩ := hF.get hf
  cases fe with
  | «inductive» =>
    have ⟨_, hη', hI⟩ := hF.inductive hf
    cases hη.symm.trans hη'
    exact ⟨_, hf, hI⟩
  | «axiom» | «opaque» | «def» | «init_quot» => cases hlookup.symm.trans hη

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
    (hfe : F[pos]? = some (.init_quot eqPos)) :
    FEnv.Denotes F E →
    ∃ η : Head ζ .init_quot, ζ.lookup pos = some ⟨.init_quot, η⟩ ∧
      ζ.lookup eqPos = some ⟨.inductive Eq.sig, (E.get η).eqHead⟩ := by
  intro hE
  have ⟨η, hη, hden⟩ := hE.get hfe
  generalize hentry : E.get η = entry at hden
  have .quot hηeq := hden
  have hentry' : E.get (sig := .init_quot) η = .init_quot _ := hentry
  exact ⟨η, hη, by rw [hentry']; exact hηeq⟩

section

variable {E : Env ζ}

theorem FEntry.Denotes.inductive_inv {ι : IndSig} {I : FInductive ι}
    {entry : Entry ζ (.inductive ι)} :
    FEntry.Denotes E (.inductive ι I) entry →
    ∃ I', FInductive.Denotes E I I' ∧ entry = .inductive I'
  | .inductive hI => ⟨_, hI, rfl⟩

end

section

variable {E : Env ζ} {ι : IndSig}

theorem FField.Denotes.unique {nfields : Nat} {ffd : FField} {fd₁ fd₂ : Field ζ ι nfields} :
    FField.Denotes E ffd fd₁ →
    FField.Denotes E ffd fd₂ →
    fd₁ = fd₂ := by
  intro h₁ h₂
  have ⟨ht₁, ⟨l₁, hl₁, he₁⟩⟩ := h₁
  have ⟨ht₂, ⟨l₂, hl₂, he₂⟩⟩ := h₂
  have hlevel : fd₁.level = fd₂.level := by
    rw [← he₁, ← he₂, hl₁.unique hl₂]
  exact congr(Field.mk $(ht₁.unique ht₂) $hlevel)

theorem FPosField.Denotes.unique {α : IndArity} {d : FieldSig α} {n : Nat} {ffd : FPosField}
    {fd₁ fd₂ : PosField ζ ℓ n d} :
    FPosField.Denotes E ffd fd₁ →
    FPosField.Denotes E ffd fd₂ →
    fd₁ = fd₂ := by
  intro h₁ h₂
  induction h₁ with
  | const ht₁ hl₁ =>
    cases h₂ with
    | const ht₂ hl₂ =>
      exact congr(PosField.const $(ht₁.unique ht₂) ⟦$(hl₁.unique hl₂)⟧)
  | pi ht₁ hl₁ _ ih =>
    cases h₂ with
    | pi ht₂ hl₂ hb₂ =>
      exact congr(PosField.pi $(ht₁.unique ht₂) ⟦$(hl₁.unique hl₂)⟧ $(ih hb₂))
  | leaf h₁ =>
    cases h₂ with
    | leaf h₂ =>
      exact congr(PosField.leaf $(h₁.unique h₂))
  | input h₁ =>
    cases h₂ with
    | input h₂ =>
      exact congr(PosField.input $(h₁.unique h₂))
  | @nested _ pos _ _ t _ η fls ls fps ps fas args fis is hη₁ hl₁ hp₁ _ hi₁ ih =>
    generalize he : FPosField.nested pos t.val (Array.ofFn fls) fps (Array.ofFn fas) fis = f₂ at h₂
    cases h₂ with
    | nested hη₂ hl₂ hp₂ ha₂ hi₂ =>
      obtain ⟨rfl, _, hls, rfl, has, rfl⟩ := FPosField.nested.inj he
      obtain rfl := Array.ofFn_inj hls
      obtain rfl := Array.ofFn_inj has
      cases hη₁.symm.trans hη₂
      exact congr(PosField.nested η
        $(funext fun i => congr(⟦$((hl₁ i).unique (hl₂ i))⟧))
        $(hp₁.unique hp₂)
        $(funext fun i => ih i (ha₂ i))
        $(hi₁.unique hi₂))

theorem FCtor.Denotes.unique {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fctor : FCtor ι s c}
    {ctor₁ ctor₂ : Ctor ζ ι s c} :
    FCtor.Denotes E fctor ctor₁ →
    FCtor.Denotes E fctor ctor₂ →
    ctor₁ = ctor₂ := fun h₁ h₂ =>
  congr(Ctor.mk
    $(funext fun f => (h₁.ordinary f).unique (h₂.ordinary f))
    $(funext fun r => (h₁.positive r).unique (h₂.positive r))
    $(h₁.targetIndices.unique h₂.targetIndices))

theorem FInductive.Denotes.unique {fI : FInductive ι} {I₁ I₂ : Inductive ζ ι} :
    FInductive.Denotes E fI I₁ →
    FInductive.Denotes E fI I₂ →
    I₁ = I₂ := by
  intro h₁ h₂
  have ⟨l₁, hl₁, he₁⟩ := h₁.level
  have ⟨l₂, hl₂, he₂⟩ := h₂.level
  have hlevel : I₁.level = I₂.level := by
    rw [← he₁, ← he₂, hl₁.unique hl₂]
  have hlevels : I₁.inputLevels = I₂.inputLevels := by
    funext i
    have ⟨u₁, hu₁, he₁⟩ := h₁.inputLevels i
    have ⟨u₂, hu₂, he₂⟩ := h₂.inputLevels i
    rw [← he₁, ← he₂, hu₁.unique hu₂]
  exact congr(Inductive.mk $(h₁.params.unique h₂.params)
    $(funext fun i => (h₁.inputs i).unique (h₂.inputs i))
    $hlevels
    $(funext fun s => (h₁.indices s).unique (h₂.indices s))
    $hlevel
    $(funext₂ fun s c => (h₁.ctors s c).unique (h₂.ctors s c)))

end

end Metalean.Checker.UnsafeFast

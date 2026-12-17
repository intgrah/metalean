/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Control.Guard
public import Metalean.Checker.Fast.CheckLevel
public import Metalean.Checker.Fast.Inductive
public import Metalean.Failure
import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Fast

variable (F : FEnv)

def WFSpec (ℓ n k : Nat) (fe : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ e : Expr ζ ℓ n, FExpr.Denotes E k fe e

def ArrWF (ℓ n k : Nat) (es : FCtx) : Prop :=
  ∀ i : Fin es.size, WFSpec F ℓ n k es[i]

def TeleWF (ℓ a : Nat) (ts : FCtx) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃b : Nat⦄,
  FEnv.Denotes F E →
  a + ts.size = b →
  ∃ Δ : Ctx ζ ℓ a b, FCtx.Denotes E ts Δ

def EntryWF (fe : FEntry) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ entry : Entry ζ fe.sig, FEntry.Denotes E fe entry

def InductiveWF (ι : IndSig) (fI : FInductive) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ I : Inductive ζ ι, FInductive.Denotes E fI I

def CtorWF (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fctor : FCtor) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ ctor : Ctor ζ ι s (ι.ctors s c), FCtor.Denotes E fctor ctor

def RecFieldWF (ι : IndSig) (nfields arity : Nat) (target : Fin ι.nsorts) (ffd : FRecField) :
    Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ fd : RecField ζ ι nfields arity target, FRecField.Denotes E ffd fd

def FieldWF (ι : IndSig) (nfields : Nat) (ffd : FField) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ fd : Field ζ ι nfields, FField.Denotes E ffd fd

variable {F}

theorem ArrWF.choose {ℓ n k m : Nat} {es : FCtx} (hes : es.size = m) {ζ : Sigs} {E : Env ζ} :
    ArrWF F ℓ n k es →
    FEnv.Denotes F E →
    ∃ es' : Fin m → Expr ζ ℓ n,
      ∀ i, FExpr.Denotes E k (es[i.val]'(hes.symm ▸ i.isLt)) (es' i) :=
  fun h hE => Classical.axiomOfChoice fun i => h ⟨i.val, hes.symm ▸ i.isLt⟩ hE

theorem ArrWF.chooseMinors {ℓ n k : Nat} {ι : IndSig} {es : FCtx}
    (hes : es.size = Fin.sum ι.nctors) {ζ : Sigs} {E : Env ζ} :
    ArrWF F ℓ n k es →
    FEnv.Denotes F E →
    ∃ es' : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n, ∀ t c,
      FExpr.Denotes E k
        (es[(Fin.encodeSigma ι.nctors ⟨t, c⟩).val]'
          (hes.symm ▸ (Fin.encodeSigma ι.nctors ⟨t, c⟩).isLt))
        (es' t c) :=
  fun h hE => Classical.axiomOfChoice fun t => Classical.axiomOfChoice fun c =>
    h ⟨(Fin.encodeSigma ι.nctors ⟨t, c⟩).val, by omega⟩ hE

theorem TeleWF.of {ℓ a : Nat} {ts : FCtx} :
    (∀ j : Fin ts.size, WFSpec F ℓ (a + j) 0 ts[j]) →
    TeleWF F ℓ a ts := by
  intro h ζ E b hE hb
  subst hb
  suffices this : ∀ j (hj : j ≤ ts.size),
      ∃ Δ : Ctx ζ ℓ a (a + j), FCtx.Denotes E (ts.extract 0 j) Δ by
    have ⟨Δ, hΔ⟩ := this ts.size le_rfl
    exact ⟨Δ, by simpa using hΔ⟩
  intro j hj
  induction j with
  | zero => exact ⟨.nil, by simpa using FCtx.Denotes.nil⟩
  | succ j ih =>
    have ⟨Δ, hΔ⟩ := ih (by omega)
    have ⟨e, he'⟩ := h ⟨j, by omega⟩ hE
    refine ⟨Δ.snoc e, ?_⟩
    have hpush := Array.push_extract_getElem (as := ts) (i := 0) (show j < ts.size by omega)
    rw [Nat.zero_min] at hpush
    rw [← hpush]
    exact .snoc hΔ he'

theorem WFSpec.bvar {ℓ n k j : Nat} (hj : j < k) (hn : j < n) : WFSpec F ℓ n k (.bvar j) :=
  fun {_ _} _ => ⟨_, .bvar (i := n - j - 1) (by omega) hj⟩

theorem WFSpec.fvar {ℓ n k i : Nat} (hi : i + k < n) : WFSpec F ℓ n k (.fvar i) :=
  fun {_ _} _ => ⟨_, .fvar hi⟩

namespace WFSpec

variable {ℓ n k pos : Nat} {l l₁ l₂ : FLevel} {t v b f a α r β h : FExpr}

theorem sort (hl : LevelWF ℓ l) : WFSpec F ℓ n k (.sort l) :=
  fun {_ _} _ => ⟨_, .sort hl.choose_spec⟩

theorem app (hf : WFSpec F ℓ n k f) (ha : WFSpec F ℓ n k a) : WFSpec F ℓ n k (.app f a) :=
  fun {_ _} hE => ⟨_, .app (hf hE).choose_spec (ha hE).choose_spec⟩

theorem lam (ht : WFSpec F ℓ n k t) (hb : WFSpec F ℓ (n + 1) (k + 1) b) :
    WFSpec F ℓ n k (.lam t b) :=
  fun {_ _} hE => ⟨_, .lam (ht hE).choose_spec (hb hE).choose_spec⟩

theorem forallE (ht : WFSpec F ℓ n k t) (hb : WFSpec F ℓ (n + 1) (k + 1) b) :
    WFSpec F ℓ n k (.forallE t b) :=
  fun {_ _} hE => ⟨_, .forallE (ht hE).choose_spec (hb hE).choose_spec⟩

theorem letE (ht : WFSpec F ℓ n k t) (hv : WFSpec F ℓ n k v) (hb : WFSpec F ℓ (n + 1) (k + 1) b) :
    WFSpec F ℓ n k (.letE t v b) :=
  fun {_ _} hE => ⟨_, .letE (ht hE).choose_spec (hv hE).choose_spec (hb hE).choose_spec⟩

section

variable {eqPos : Nat} (hpos : F[pos]? = some (.quot eqPos))

include hpos

theorem quot (hl : LevelWF ℓ l) (hα : WFSpec F ℓ n k α) (hr : WFSpec F ℓ n k r) :
    WFSpec F ℓ n k (.quot pos l α r) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.get hpos
    ⟨_, .quot (η := η) hη hl.choose_spec (hα hE).choose_spec (hr hE).choose_spec⟩

theorem quotMk (hl : LevelWF ℓ l) (hα : WFSpec F ℓ n k α) (hr : WFSpec F ℓ n k r)
    (ha : WFSpec F ℓ n k a) : WFSpec F ℓ n k (.quotMk pos l α r a) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.get hpos
    ⟨_, .quotMk (η := η) hη hl.choose_spec (hα hE).choose_spec (hr hE).choose_spec (ha hE).choose_spec⟩

theorem quotLift (hl₁ : LevelWF ℓ l₁) (hl₂ : LevelWF ℓ l₂)
    (hα : WFSpec F ℓ n k α) (hr : WFSpec F ℓ n k r) (hβ : WFSpec F ℓ n k β)
    (hf : WFSpec F ℓ n k f) (hh : WFSpec F ℓ n k h) (ha : WFSpec F ℓ n k a) :
    WFSpec F ℓ n k (.quotLift pos l₁ l₂ α r β f h a) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.get hpos
    ⟨_, .quotLift (η := η) hη hl₁.choose_spec hl₂.choose_spec (hα hE).choose_spec
      (hr hE).choose_spec (hβ hE).choose_spec (hf hE).choose_spec (hh hE).choose_spec (ha hE).choose_spec⟩

theorem quotInd (hl : LevelWF ℓ l) (hα : WFSpec F ℓ n k α) (hr : WFSpec F ℓ n k r)
    (hβ : WFSpec F ℓ n k β) (hf : WFSpec F ℓ n k f) (ha : WFSpec F ℓ n k a) :
    WFSpec F ℓ n k (.quotInd pos l α r β f a) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.get hpos
    ⟨_, .quotInd (η := η) hη hl.choose_spec (hα hE).choose_spec (hr hE).choose_spec
      (hβ hE).choose_spec (hf hE).choose_spec (ha hE).choose_spec⟩

end

variable {ι : IndSig} {I : FBlock ι} {s c : Nat} {ls : Array FLevel} {ps is fds recFds ms mins : FCtx}
  (hpos : F[pos]? = some (.inductive ι I)) (hs : s < ι.nsorts)

include hpos hs

theorem ind (hls : ls.size = ι.nlevels) (hps : ps.size = ι.nparams)
    (his : is.size = ι.nindices ⟨s, hs⟩) (hus : ∀ i : Fin ls.size, LevelWF ℓ ls[i])
    (hp : ArrWF F ℓ n k ps) (hi : ArrWF F ℓ n k is) :
    WFSpec F ℓ n k (.ind pos s ls ps is) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.inductive hpos
    ⟨_, .ind (η := η) (s' := ⟨s, hs⟩) hls hps his hη rfl (LevelWF.choose hls hus).choose_spec
      (hp.choose hps hE).choose_spec (hi.choose his hE).choose_spec⟩

theorem ctor (hc : c < ι.nctors ⟨s, hs⟩) (hls : ls.size = ι.nlevels) (hps : ps.size = ι.nparams)
    (hfds : fds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
    (hrec : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
    (hus : ∀ i : Fin ls.size, LevelWF ℓ ls[i]) (hp : ArrWF F ℓ n k ps)
    (hf : ArrWF F ℓ n k fds) (hr : ArrWF F ℓ n k recFds) :
    WFSpec F ℓ n k (.ctor pos s c ls ps fds recFds) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.inductive hpos
    ⟨_, .ctor (η := η) (s' := ⟨s, hs⟩) (c' := ⟨c, hc⟩) hls hps hfds hrec hη rfl rfl
      (LevelWF.choose hls hus).choose_spec (hp.choose hps hE).choose_spec
      (hf.choose hfds hE).choose_spec (hr.choose hrec hE).choose_spec⟩

theorem recr {maj : FExpr} (hls : ls.size = ι.nlevels) (hps : ps.size = ι.nparams)
    (hms : ms.size = ι.nsorts) (hmins : mins.size = Fin.sum ι.nctors)
    (his : is.size = ι.nindices ⟨s, hs⟩) (hus : ∀ i : Fin ls.size, LevelWF ℓ ls[i])
    (hl : LevelWF ℓ l) (hp : ArrWF F ℓ n k ps) (hm : ArrWF F ℓ n k ms)
    (hc : ArrWF F ℓ n k mins) (hi : ArrWF F ℓ n k is) (hmaj : WFSpec F ℓ n k maj) :
    WFSpec F ℓ n k (.recr pos s ls l ps ms mins is maj) :=
  fun {_ _} hE =>
    have ⟨η, hη, _⟩ := hE.inductive hpos
    ⟨_, .recr (η := η) (s' := ⟨s, hs⟩) hls hps hms hmins his hη rfl
      (LevelWF.choose hls hus).choose_spec hl.choose_spec (hp.choose hps hE).choose_spec
      (hm.choose hms hE).choose_spec (hc.chooseMinors hmins hE).choose_spec
      (hi.choose his hE).choose_spec (hmaj hE).choose_spec⟩

end WFSpec

theorem WFSpec.const {ℓ n k pos : Nat} {fe : FEntry} {kind : ConstKind} {nlevels : Nat}
    {ls : Array FLevel} (hfe : F[pos]? = some fe) (hsig : fe.sig = .const kind nlevels)
    (hls : ls.size = nlevels) :
    (∀ i : Fin ls.size, LevelWF ℓ ls[i]) →
    WFSpec F ℓ n k (.const pos ls) := by
  intro hls' _ _ hE
  have ⟨_, hη⟩ := hE.lookup hfe hsig
  have ⟨_, hls'⟩ := LevelWF.choose hls hls'
  exact ⟨_, .const hls hη hls'⟩

theorem WFSpec.proj {ℓ n k pos s idx : Nat} {ι : IndSig} {fI : FBlock ι} {e : FExpr}
    (hfe : F[pos]? = some (.inductive ι fI)) (hs : s < ι.nsorts)
    (hc : 0 < ι.nctors ⟨s, hs⟩) (hstruct : fI.isStructure s 0 = true)
    (hidx : idx < (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nfields) :
    WFSpec F ℓ n k e →
    WFSpec F ℓ n k (.proj pos s idx e) := fun he {_ _} hE => by
  have ⟨η, hη, hI⟩ := hE.inductive hfe
  exact ⟨_, .proj (η := η) (s' := ⟨s, hs⟩) (c' := ⟨0, hc⟩) (f' := ⟨idx, hidx⟩)
    (ls' := fun _ => .zero) (ps' := fun _ => .sort ⟦.zero⟧)
    (hI.isStructure ⟨s, hs⟩ ⟨0, hc⟩ hstruct) hη rfl rfl (he hE).choose_spec⟩

theorem EntryWF.axiom {nlevels : Nat} {ft : FExpr} :
    WFSpec F nlevels 0 0 ft →
    EntryWF F (.axiom nlevels ft) :=
  fun ht {_ _} hE => ⟨.axiom _, .axiom (ht hE).choose_spec⟩

theorem EntryWF.opaque {nlevels : Nat} {ft : FExpr} :
    WFSpec F nlevels 0 0 ft →
    EntryWF F (.opaque nlevels ft) :=
  fun ht {_ _} hE => ⟨.opaque _, .opaque (ht hE).choose_spec⟩

theorem EntryWF.def {nlevels : Nat} {ft v : FExpr} :
    WFSpec F nlevels 0 0 ft →
    WFSpec F nlevels 0 0 v →
    EntryWF F (.def nlevels ft v) :=
  fun ht hv {_ _} hE => ⟨.def _ _, .def (ht hE).choose_spec (hv hE).choose_spec⟩

theorem EntryWF.inductive {ι : IndSig} {fI : FBlock ι} :
    InductiveWF F ι fI →
    EntryWF F (.inductive ι fI) :=
  fun hI {_ _} hE => ⟨.inductive _, .inductive (hI hE).choose_spec⟩

theorem WFSpec.wkNOpen {ℓ n : Nat} {ft : FExpr} (k : Nat) :
    WFSpec F ℓ n 0 ft →
    WFSpec F ℓ (n + k) k ft := by
  intro h _ _ hE
  have ⟨_, h⟩ := h hE
  exact ⟨_, h.wkNOpen k⟩

theorem WFSpec.ofClosed {ℓ n k : Nat} {ft : FExpr}
    (hr : ft.fvarRange ≤ n) (hc : ft.data.looseBVarRange.toNat = 0) :
    WFSpec F ℓ (n + k) k ft →
    WFSpec F ℓ n 0 ft := by
  intro h _ _ hE
  have ⟨_, h⟩ := h hE
  exact (h.unbind (by omega) hc).strengthenN hr hc

theorem WFSpec.appList {ℓ n k : Nat} {f : FExpr}
    (args : List FExpr)
    (hf : WFSpec F ℓ n k f)
    (hargs : ∀ a ∈ args, WFSpec F ℓ n k a) :
    WFSpec F ℓ n k (f.appList args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih (hf.app (hargs a (List.mem_cons_self ..)))
      fun b hb => hargs b (List.mem_cons_of_mem a hb)

variable (F)

abbrev WFCache (ℓ : Nat) :=
  Std.DHashMap (Nat × Nat × FExpr)
    (fun ⟨n, k, fe⟩ => PLift (WFSpec F ℓ n k fe))

abbrev WFM (ℓ : Nat) := StateT (WFCache F ℓ) (Except Failure)

mutual

partial def FExpr.wfM (ℓ n k : Nat) (fe : FExpr) : WFM F ℓ (PLift (WFSpec F ℓ n k fe)) := do
  if fe matches .bvar _ | .fvar _ | .sort _ | .const .. | .natLit .. | .strLit .. then
    return ← FExpr.wfCore ℓ n k fe
  match (← get).get? (n, k, fe) with
  | some h => return h
  | none => pure ()
  let h ← FExpr.wfCore ℓ n k fe
  modify (·.insert (n, k, fe) h)
  pure h

partial def FExpr.wfArrM (ℓ n k : Nat) (es : FCtx) : WFM F ℓ (PLift (ArrWF F ℓ n k es)) :=
  Fin.sequenceM fun i : Fin es.size => FExpr.wfM ℓ n k es[i]

partial def FExpr.wfCore (ℓ n k : Nat) : (fe : FExpr) → WFM F ℓ (PLift (WFSpec F ℓ n k fe))
  | .bvar j => do
    let ⟨hj⟩ ← guardProofOr (j < k) (.reject .unboundVariable)
    let ⟨hn⟩ ← guardProofOr (j < n) (.reject .unboundVariable)
    pure ⟨WFSpec.bvar hj hn⟩
  | .fvar i => do
    let ⟨hi⟩ ← guardProofOr (i + k < n) (.reject .unboundVariable)
    pure ⟨WFSpec.fvar hi⟩
  | .sort l => do pure ⟨WFSpec.sort ⟨_, (← checkLevel ℓ l).property⟩⟩
  | .const pos ls =>
    match hfe : F[pos]? with
    | some (.axiom nlevels _) | some (.opaque nlevels _) | some (.def nlevels _ _) => do
      let ⟨hls⟩ ← guardProofOr (ls.size = nlevels) (.reject .arity)
      let ⟨hls'⟩ ← checkLevels ℓ ls
      pure ⟨WFSpec.const hfe rfl hls hls'⟩
    | _ => throw .internal
  | .ind pos s ls ps is =>
    match hpos : F[pos]? with
    | some (.inductive ι _) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hls⟩ ← guardProofOr (ls.size = ι.nlevels) (.reject .arity)
      let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      pure ⟨WFSpec.ind hpos hs hls hps his (← checkLevels ℓ ls).down
        (← wfArrM ℓ n k ps).down (← wfArrM ℓ n k is).down⟩
    | _ => throw .internal
  | .ctor pos s c ls ps fds recFds =>
    match hpos : F[pos]? with
    | some (.inductive ι _) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .arity)
      let csig := ι.ctors ⟨s, hs⟩ ⟨c, hc⟩
      let ⟨hls⟩ ← guardProofOr (ls.size = ι.nlevels) (.reject .arity)
      let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
      let ⟨hf⟩ ← guardProofOr (fds.size = csig.nfields) (.reject .arity)
      let ⟨hr⟩ ← guardProofOr (recFds.size = csig.nrecFields) (.reject .arity)
      pure ⟨WFSpec.ctor hpos hs hc hls hps hf hr (← checkLevels ℓ ls).down
        (← wfArrM ℓ n k ps).down (← wfArrM ℓ n k fds).down (← wfArrM ℓ n k recFds).down⟩
    | _ => throw .internal
  | .recr pos s ls l ps ms mins is maj =>
    match hpos : F[pos]? with
    | some (.inductive ι _) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hls⟩ ← guardProofOr (ls.size = ι.nlevels) (.reject .arity)
      let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
      let ⟨hms⟩ ← guardProofOr (ms.size = ι.nsorts) (.reject .arity)
      let ⟨hmins⟩ ← guardProofOr (mins.size = Fin.sum ι.nctors) (.reject .arity)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      pure ⟨WFSpec.recr hpos hs hls hps hms hmins his (← checkLevels ℓ ls).down
        ⟨_, (← checkLevel ℓ l).property⟩ (← wfArrM ℓ n k ps).down (← wfArrM ℓ n k ms).down
        (← wfArrM ℓ n k mins).down (← wfArrM ℓ n k is).down (← wfM ℓ n k maj).down⟩
    | _ => throw .internal
  | .quot pos l α r =>
    match hpos : F[pos]? with
    | some (.quot _) => do
      pure ⟨WFSpec.quot hpos ⟨_, (← checkLevel ℓ l).property⟩ (← wfM ℓ n k α).down (← wfM ℓ n k r).down⟩
    | _ => throw .internal
  | .quotMk pos l α r a =>
    match hpos : F[pos]? with
    | some (.quot _) => do
      pure ⟨WFSpec.quotMk hpos ⟨_, (← checkLevel ℓ l).property⟩ (← wfM ℓ n k α).down
        (← wfM ℓ n k r).down (← wfM ℓ n k a).down⟩
    | _ => throw .internal
  | .quotLift pos l₁ l₂ α r β f h a =>
    match hpos : F[pos]? with
    | some (.quot _) => do
      pure ⟨WFSpec.quotLift hpos ⟨_, (← checkLevel ℓ l₁).property⟩ ⟨_, (← checkLevel ℓ l₂).property⟩
        (← wfM ℓ n k α).down (← wfM ℓ n k r).down (← wfM ℓ n k β).down
        (← wfM ℓ n k f).down (← wfM ℓ n k h).down (← wfM ℓ n k a).down⟩
    | _ => throw .internal
  | .quotInd pos l α r β f a =>
    match hpos : F[pos]? with
    | some (.quot _) => do
      pure ⟨WFSpec.quotInd hpos ⟨_, (← checkLevel ℓ l).property⟩ (← wfM ℓ n k α).down
        (← wfM ℓ n k r).down (← wfM ℓ n k β).down (← wfM ℓ n k f).down (← wfM ℓ n k a).down⟩
    | _ => throw .internal
  | .proj pos s idx e =>
    match hfe : F[pos]? with
    | some (.inductive ι fI) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hc⟩ ← guardProofOr (0 < ι.nctors ⟨s, hs⟩) (.reject .shape)
      let ⟨hstruct⟩ ← guardProofOr (fI.isStructure s 0 = true) (.reject .shape)
      let ⟨hidx⟩ ← guardProofOr (idx < (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nfields) (.reject .arity)
      let ⟨he⟩ ← wfM ℓ n k e
      pure ⟨WFSpec.proj hfe hs hc hstruct hidx he⟩
    | _ => throw .internal
  | .app f a => do pure ⟨WFSpec.app (← wfM ℓ n k f).down (← wfM ℓ n k a).down⟩
  | .lam t b => do pure ⟨WFSpec.lam (← wfM ℓ n k t).down (← wfM ℓ (n + 1) (k + 1) b).down⟩
  | .forallE t b => do pure ⟨WFSpec.forallE (← wfM ℓ n k t).down (← wfM ℓ (n + 1) (k + 1) b).down⟩
  | .letE t v b => do
    pure ⟨WFSpec.letE (← wfM ℓ n k t).down (← wfM ℓ n k v).down (← wfM ℓ (n + 1) (k + 1) b).down⟩
  | .natLit p _ =>
    match hNat : F[p]? with
    | some (.inductive ι _) => do
      let ⟨rfl⟩ ← guardProofOr (ι = Nat.sig) (.decline .literal)
      pure ⟨fun {_ _} hE =>
        have ⟨η, hη, _⟩ := hE.get hNat
        ⟨_, .natLit (ηNat := η) hη⟩⟩
    | _ => throw (.decline .literal)
  | .strLit P _ =>
    match hNat : F[P.nat]?, hList : F[P.list]?, hChar : F[P.char]?, hOfNat : F[P.ofNat]?,
        hOfList : F[P.ofList]? with
    | some (.inductive ιNat _), some (.inductive ιList _), some (.inductive ιChar _),
        some (.def 0 _ _), some (.def 0 _ _) => do
      let ⟨rfl⟩ ← guardProofOr (ιNat = Nat.sig) (.decline .literal)
      let ⟨rfl⟩ ← guardProofOr (ιList = List.sig) (.decline .literal)
      let ⟨rfl⟩ ← guardProofOr (ιChar = Char.sig) (.decline .literal)
      pure ⟨fun {_ _} hE =>
        have ⟨ηNat, hηNat, _⟩ := hE.get hNat
        have ⟨ηList, hηList, _⟩ := hE.get hList
        have ⟨ηChar, hηChar, _⟩ := hE.get hChar
        have ⟨ηOfNat, hηOfNat, _⟩ := hE.get hOfNat
        have ⟨ηOfList, hηOfList, _⟩ := hE.get hOfList
        ⟨_, .strLit (ηNat := ηNat) (ηList := ηList) (ηChar := ηChar) (ηOfNat := ηOfNat)
          (ηOfList := ηOfList) hηNat hηList hηChar hηOfNat hηOfList⟩⟩
    | _, _, _, _, _ => throw (.decline .literal)

end

def FExpr.wf (ℓ n k : Nat) (fe : FExpr) : Except Failure (PLift (WFSpec F ℓ n k fe)) :=
  (FExpr.wfM F ℓ n k fe).run' ∅

end Metalean.Checker.Fast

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
  ∃ ctor : Ctor ζ ι s c, FCtor.Denotes E fctor ctor

def RecFieldWF (ℓ n : Nat) {α : IndArity} (d : FieldSig α) (ffd : FRecField) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  ∃ fd : RecField ζ ℓ n d, FRecField.Denotes E ffd fd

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

structure ScopesWF (F : FEnv) (ℓ n k : Nat) {m : Nat} (arity : Fin m → Nat)
    (es : Array (Nat × FExpr)) : Prop where
  size : es.size = m
  count : ∀ i, es[i.cast size.symm].1 = arity i
  denotes : ∀ i, WFSpec F ℓ (n + arity i) (k + arity i) es[i.cast size.symm].2

theorem ScopesWF.choose {ℓ n k m : Nat} {arity : Fin m → Nat} {es : Array (Nat × FExpr)}
    {ζ : Sigs} {E : Env ζ} (h : ScopesWF F ℓ n k arity es) (hE : FEnv.Denotes F E) :
    ∃ xs : (i : Fin m) → Expr ζ ℓ (n + arity i),
      ∀ i, FExpr.Denotes E (k + arity i) es[i.cast h.size.symm].2 (xs i) :=
  Classical.axiomOfChoice fun i => h.denotes i hE

def FChoices.WF (m k : Nat) (ι : IndSig) (q : FChoices) : Prop :=
  ∀ {ζ : Sigs} {ℓ n : Nat} (u : Level ℓ) (ms cs : Array (Expr ζ ℓ n)),
  ms.size = m → cs.size = k →
  ∃ ms' cs' qs', FChoices.Denotes u ms cs q (ι := ι) ms' cs' qs'

def FChoice.WF (m k : Nat) {α : IndArity} (d : FieldSig α) (q : FChoice) : Prop :=
  ∀ {ζ : Sigs} {ℓ n : Nat} (u : Level ℓ) (ms cs : Array (Expr ζ ℓ n)),
  ms.size = m → cs.size = k →
  ∃ q' : FieldElim ζ ℓ n d, FChoice.Denotes u ms cs q q'

theorem FChoices.Denotes.wf {ζ : Sigs} {ℓ n : Nat} {u : Level ℓ}
    {ms cs : Array (Expr ζ ℓ n)} {q : FChoices} {ι : IndSig}
    {ms' : Fin ι.nsorts → Expr ζ ℓ n}
    {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nrecFields) →
      FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)} :
    FChoices.Denotes u ms cs q ms' cs' qs →
    q.WF ms.size cs.size ι := by
  intro h
  induction h using FChoices.Denotes.rec
    (motive_2 := fun {_} ms cs q {_ d} _ _ => q.WF ms.size cs.size d) with
  | @intro _ _ _ q ι _ _ _ _ hm hc hr _ ih =>
    intro ζ ℓ n u₁ ms₁ cs₁ hms hcs
    have hm' (s : Fin ι.nsorts) : q.motiveStart + s.val < ms₁.size := by
      rw [hms]
      exact (Array.getElem?_eq_some_iff.mp (hm s)).choose
    have hc' (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
        q.minorStart + (minorIndex ι s c).val < cs₁.size := by
      rw [hcs]
      exact (Array.getElem?_eq_some_iff.mp (hc s c)).choose
    choose rs hrs using fun s c j => ih s c j u₁
      (ms₁.map (·.wkN (ι.ctors s c).nfields)) (cs₁.map (·.wkN (ι.ctors s c).nfields))
      (by simpa using hms) (by simpa using hcs)
    exact ⟨(fun s => ms₁[q.motiveStart + s.val]'(hm' s)),
      (fun s c => cs₁[q.minorStart + (minorIndex ι s c).val]'(hc' s c)), rs,
      .intro (fun s => Array.getElem?_eq_getElem (hm' s))
        (fun s c => Array.getElem?_eq_getElem (hc' s c)) hr hrs⟩
  | skip => exact fun _ _ _ _ _ => ⟨_, .skip⟩
  | pi _ ih =>
    exact fun u₁ ms₁ cs₁ hms hcs =>
      have ⟨_, hq⟩ := ih u₁ (ms₁.map Expr.wk) (cs₁.map Expr.wk) (by simpa using hms) (by simpa using hcs)
      ⟨_, .pi hq⟩
  | leaf => exact fun _ _ _ _ _ => ⟨_, .leaf⟩
  | input => exact fun _ _ _ _ _ => ⟨_, .input⟩
  | @nested _ _ _ _ κ _ _ _ _ _ _ _ _ _ _ _ _ _ ihq ihe =>
    intro ζ ℓ n u₁ ms₁ cs₁ hms hcs
    have ⟨_, _, _, hq⟩ := ihq u₁ ms₁ cs₁ hms hcs
    choose es hes using fun i => ihe i u₁
      (ms₁.map (·.wkN (κ.arity i))) (cs₁.map (·.wkN (κ.arity i))) (by simpa using hms) (by simpa using hcs)
    exact ⟨_, .nested hq hes⟩

mutual

partial def FChoices.wf (m k : Nat) (ι : IndSig) (q : FChoices) :
    Except Failure (PLift (q.WF m k ι)) := do
  let ⟨hm⟩ ← guardProofOr (q.motiveStart + ι.nsorts ≤ m) (.reject .arity)
  let ⟨hc⟩ ← guardProofOr (q.minorStart + Fin.sum ι.nctors ≤ k) (.reject .arity)
  let ⟨hqs⟩ ← guardProofOr (q.fields.size = Fin.sum ι.nctors) (.reject .arity)
  let hf ← Fin.sequenceM fun s : Fin ι.nsorts =>
    Fin.sequenceM fun c : Fin (ι.nctors s) => do
      let row := q.fields[(minorIndex ι s c).cast hqs.symm]
      let ⟨hr⟩ ← guardProofOr (row.size = (ι.ctors s c).nrecFields) (.reject .arity)
      let hq ← Fin.sequenceM fun j : Fin (ι.ctors s c).nrecFields =>
        FChoice.wf m k (ι.fields s c j) row[j.cast hr.symm]
      return ⟨show ∃ qs : Fin (ι.ctors s c).nrecFields → FChoice, row = Array.ofFn qs ∧
        ∀ j, FChoice.WF m k (ι.fields s c j) (qs j) from
        ⟨fun j => row[j.cast hr.symm], Array.ext (by simp [hr]) (by intro i h₁ h₂; simp), hq.down⟩⟩
  pure ⟨by
    intro ζ ℓ n u ms cs hms hcs
    let ms' (s : Fin ι.nsorts) := ms[q.motiveStart + s.val]'(by have := s.isLt; omega)
    let cs' (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
      cs[q.minorStart + (minorIndex ι s c).val]'(by have := (minorIndex ι s c).isLt; omega)
    have hrows (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) := (hf.down s c).choose_spec
    have hfields (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
      Classical.axiomOfChoice fun j => (hrows s c).2 j u
        (ms.map (·.wkN (ι.ctors s c).nfields)) (cs.map (·.wkN (ι.ctors s c).nfields))
        (by simp [hms]) (by simp [hcs])
    refine ⟨ms', cs', fun s c => (hfields s c).choose, .intro
      (fun s => Array.getElem?_eq_getElem _) (fun s c => Array.getElem?_eq_getElem _) ?_
      (fun s c => (hfields s c).choose_spec)⟩
    intro s c
    exact (Array.getElem?_eq_getElem ((minorIndex ι s c).cast hqs.symm).isLt).trans
      (congrArg some (hrows s c).1)⟩

partial def FChoice.wf (m k : Nat) {α : IndArity} :
    (d : FieldSig α) → (q : FChoice) → Except Failure (PLift (q.WF m k d))
  | _, .skip => pure ⟨fun _ _ _ _ _ => ⟨_, .skip⟩⟩
  | .pi b, .pi q => do
    let ⟨h⟩ ← q.wf m k b
    pure ⟨fun u ms cs hm hc =>
      have ⟨_, hq⟩ := h u (ms.map Expr.wk) (cs.map Expr.wk) (by simp [hm]) (by simp [hc])
      ⟨_, .pi hq⟩⟩
  | .leaf s, .leaf => pure ⟨fun _ _ _ _ _ => ⟨_, .leaf⟩⟩
  | .input i, .input => pure ⟨fun _ _ _ _ _ => ⟨_, .input⟩⟩
  | .nested κ fields t args, .nested a b qs es => do
    let ⟨h⟩ ← FChoices.wf m k ⟨κ, fields⟩ ⟨a, b, qs⟩
    let ⟨hs⟩ ← guardProofOr (es.size = κ.nnestables) (.reject .arity)
    let he ← Fin.sequenceM fun i : Fin κ.nnestables => es[i.cast hs.symm].wf m k (args i)
    pure ⟨by
      intro ζ ℓ n u ms cs hm hc
      have ⟨ms', cs', qs', hq⟩ := h u ms cs hm hc
      have ⟨es', hes'⟩ := Classical.axiomOfChoice fun i => he.down i u
        (ms.map (·.wkN (κ.arity i))) (cs.map (·.wkN (κ.arity i))) (by simp [hm]) (by simp [hc])
      have hes : es = Array.ofFn (fun i : Fin κ.nnestables => es[i.cast hs.symm]) :=
        Array.ext (by simp [hs]) (by intro i h₁ h₂; simp)
      exact ⟨.nested ⟨u, ms', cs', qs'⟩ es', hes.symm ▸ .nested hq hes'⟩⟩
  | _, _ => throw (.reject .shape)

end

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
    rw [Array.extract_succ_right (Nat.zero_lt_succ j) hj]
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

theorem abstractAt (hb : WFSpec F ℓ (n + 1) 0 b) :
    WFSpec F ℓ (n + 1) 1 (b.abstractAt n 0) :=
  fun {_ _} hE => ⟨_, (hb hE).choose_spec.abstractAt rfl⟩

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
  {as preds secs : Array (Nat × FExpr)} {vs : Array FLevel} {qs : FChoices}
  (hpos : F[pos]? = some (.inductive ι I)) (hs : s < ι.nsorts)

include hpos hs

theorem ind (hls : ls.size = ι.nlevels) (hps : ps.size = ι.nparams)
    (his : is.size = ι.nindices ⟨s, hs⟩) (hus : ∀ i : Fin ls.size, LevelWF ℓ ls[i])
    (hp : ArrWF F ℓ n k ps) (ha : ScopesWF F ℓ n k ι.arity as) (hi : ArrWF F ℓ n k is) :
    WFSpec F ℓ n k (.ind pos s ls ps as is) :=
  fun {_ _} hE =>
    have ⟨_, hη, _⟩ := hE.inductive hpos
    ⟨_, .ind hls hps ha.size his hη rfl (LevelWF.choose hls hus).choose_spec
      (hp.choose hps hE).choose_spec ha.count (ha.choose hE).choose_spec (hi.choose his hE).choose_spec⟩

theorem ctor (hc : c < ι.nctors ⟨s, hs⟩) (hls : ls.size = ι.nlevels) (hps : ps.size = ι.nparams)
    (hfds : fds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
    (hrec : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields)
    (hus : ∀ i : Fin ls.size, LevelWF ℓ ls[i]) (hp : ArrWF F ℓ n k ps)
    (ha : ScopesWF F ℓ n k ι.arity as) (hf : ArrWF F ℓ n k fds) (hr : ArrWF F ℓ n k recFds) :
    WFSpec F ℓ n k (.ctor pos s c ls ps as fds recFds) :=
  fun {_ _} hE =>
    have ⟨_, hη, _⟩ := hE.inductive hpos
    ⟨_, .ctor hls hps ha.size hfds hrec hη rfl rfl
      (LevelWF.choose hls hus).choose_spec (hp.choose hps hE).choose_spec ha.count
      (ha.choose hE).choose_spec (hf.choose hfds hE).choose_spec (hr.choose hrec hE).choose_spec⟩

theorem recr {maj : FExpr} (hls : ls.size = ι.nlevels) (hps : ps.size = ι.nparams)
    (hvs : vs.size = ι.nnestables) (his : is.size = ι.nindices ⟨s, hs⟩)
    (hus : ∀ i : Fin ls.size, LevelWF ℓ ls[i]) (hl : LevelWF ℓ l)
    (hp : ArrWF F ℓ n k ps) (ha : ScopesWF F ℓ n k ι.arity as)
    (hv : ∀ i : Fin vs.size, LevelWF ℓ vs[i])
    (hP : ScopesWF F ℓ n k (fun i => ι.arity i + 1) preds)
    (hh : ScopesWF F ℓ n k (fun i => ι.arity i + 1) secs)
    (hm : ArrWF F ℓ n k ms) (hc : ArrWF F ℓ n k mins) (hq : qs.WF ms.size mins.size ι)
    (hi : ArrWF F ℓ n k is) (hmaj : WFSpec F ℓ n k maj) :
    WFSpec F ℓ n k (.recr pos s ls ps as vs preds secs l ms mins qs is maj) :=
  fun {_ _} hE =>
    have ⟨_, hη, _⟩ := hE.inductive hpos
    have ⟨ms', hm'⟩ := hm.choose rfl hE
    have ⟨mins', hc'⟩ := hc.choose rfl hE
    have ⟨_, _, _, hq'⟩ := hq ⟦Exists.choose hl⟧ (Array.ofFn ms') (Array.ofFn mins')
      Array.size_ofFn Array.size_ofFn
    ⟨_, .recr hls hps ha.size hvs hP.size hh.size his hη rfl
      (LevelWF.choose hls hus).choose_spec hl.choose_spec (hp.choose hps hE).choose_spec
      ha.count (ha.choose hE).choose_spec (LevelWF.choose hvs hv).choose_spec hP.count
      (hP.choose hE).choose_spec hh.count (hh.choose hE).choose_spec hm' hc' hq'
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
    (hc : 0 < ι.nctors ⟨s, hs⟩) (hstruct : fI.isStructure F s 0 = true)
    (hidx : idx < (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nfields + (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nrecFields) :
    WFSpec F ℓ n k e →
    WFSpec F ℓ n k (.proj pos s idx e) := fun he {ζ _} hE => by
  have ⟨η, hη, hI⟩ := hE.inductive hfe
  let a : IndArgs ζ ℓ n ι :=
    ⟨η, fun _ => .zero, fun _ => .sort .zero, fun _ => .sort .zero⟩
  have h := hI.isStructure hE ⟨s, hs⟩ ⟨0, hc⟩ hstruct
  by_cases hf : idx < (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nfields
  · exact ⟨_, .proj (a := a) (f' := ⟨idx, hf⟩) h hη rfl rfl (he hE).choose_spec⟩
  · exact ⟨_, .projRecursive (a := a)
      (j := ⟨idx - (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nfields, by omega⟩)
      h hη rfl (Nat.add_sub_of_le (by omega)) (he hE).choose_spec⟩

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

partial def FExpr.wfScopesM (ℓ n k : Nat) {m : Nat} (arity : Fin m → Nat)
    (es : Array (Nat × FExpr)) : WFM F ℓ (PLift (ScopesWF F ℓ n k arity es)) := do
  let ⟨h⟩ ← guardProofOr (es.size = m) (.reject .arity)
  let hc ← guardProofOr (∀ i : Fin m, es[i.cast h.symm].1 = arity i) (.reject .arity)
  let he ← Fin.sequenceM fun i : Fin m => wfM ℓ (n + arity i) (k + arity i) es[i.cast h.symm].2
  pure ⟨⟨h, hc.down, he.down⟩⟩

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
  | .ind pos s ls ps as is =>
    match hpos : F[pos]? with
    | some (.inductive ι _) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hls⟩ ← guardProofOr (ls.size = ι.nlevels) (.reject .arity)
      let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      pure ⟨WFSpec.ind hpos hs hls hps his (← checkLevels ℓ ls).down
        (← wfArrM ℓ n k ps).down (← wfScopesM ℓ n k ι.arity as).down (← wfArrM ℓ n k is).down⟩
    | _ => throw .internal
  | .ctor pos s c ls ps as fds recFds =>
    match hpos : F[pos]? with
    | some (.inductive ι _) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .arity)
      let χ := ι.ctors ⟨s, hs⟩ ⟨c, hc⟩
      let ⟨hls⟩ ← guardProofOr (ls.size = ι.nlevels) (.reject .arity)
      let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
      let ⟨hf⟩ ← guardProofOr (fds.size = χ.nfields) (.reject .arity)
      let ⟨hr⟩ ← guardProofOr (recFds.size = χ.nrecFields) (.reject .arity)
      pure ⟨WFSpec.ctor hpos hs hc hls hps hf hr (← checkLevels ℓ ls).down
        (← wfArrM ℓ n k ps).down (← wfScopesM ℓ n k ι.arity as).down
        (← wfArrM ℓ n k fds).down (← wfArrM ℓ n k recFds).down⟩
    | _ => throw .internal
  | .recr pos s ls ps as vs preds secs l ms mins qs is maj =>
    match hpos : F[pos]? with
    | some (.inductive ι _) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .arity)
      let ⟨hls⟩ ← guardProofOr (ls.size = ι.nlevels) (.reject .arity)
      let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
      let ⟨hvs⟩ ← guardProofOr (vs.size = ι.nnestables) (.reject .arity)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      let arity := fun i => ι.arity i + 1
      pure ⟨WFSpec.recr hpos hs hls hps hvs his (← checkLevels ℓ ls).down
        ⟨_, (← checkLevel ℓ l).property⟩ (← wfArrM ℓ n k ps).down (← wfScopesM ℓ n k ι.arity as).down
        (← checkLevels ℓ vs).down (← wfScopesM ℓ n k arity preds).down
        (← wfScopesM ℓ n k arity secs).down (← wfArrM ℓ n k ms).down (← wfArrM ℓ n k mins).down
        (← qs.wf ms.size mins.size ι).down (← wfArrM ℓ n k is).down (← wfM ℓ n k maj).down⟩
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
      let ⟨hstruct⟩ ← guardProofOr (fI.isStructure F s 0 = true) (.reject .shape)
      let χ := ι.ctors ⟨s, hs⟩ ⟨0, hc⟩
      let ⟨hidx⟩ ← guardProofOr (idx < χ.nfields + χ.nrecFields) (.reject .arity)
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

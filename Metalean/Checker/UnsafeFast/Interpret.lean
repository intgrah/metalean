/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Inductive

@[expose] public section

namespace Metalean.Checker.UnsafeFast

namespace Denotation

@[denotation_rule] theorem bind {α β : Type} {x : Option α} {f : α → Option β}
    {P : α → Prop} {Q : β → Prop} :
    (∃ a, x = some a ∧ P a) →
    (∀ a, P a → ∃ b, f a = some b ∧ Q b) →
    ∃ b, (x >>= f) = some b ∧ Q b := by
  intro ⟨a, h, ha⟩ hf
  rw [h]
  exact hf a ha

@[denotation_rule] theorem pure {α : Type} {a : α} {P : α → Prop} :
    P a →
    ∃ b, some a = some b ∧ P b :=
  fun h => ⟨a, rfl, h⟩

theorem mapM {k : Nat} {α β γ : Type} {f : Fin k → Option α}
    {g : Fin k → α → β} {t : (Fin k → β) → Option γ} {P : Fin k → α → Prop} {Q : γ → Prop} :
    (∀ i, ∃ a, f i = some a ∧ P i a) →
    (∀ xs : Fin k → α, (∀ i, P i (xs i)) → ∃ c, t (fun i => g i (xs i)) = some c ∧ Q c) →
    ∃ c, ((Fin.mapM fun i => do return g i (← f i)) >>= t) = some c ∧ Q c := by
  intro h ht
  have ⟨xs, hx⟩ := Fin.exists_forall h
  simpa [fun i => (hx i).1] using ht xs (fun i => (hx i).2)

end Denotation

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {ℓ m n : Nat} {ι : IndSig}

theorem FExpr.Denotes.wkN_liftN {k : Nat} {ft : FExpr} {t : Expr ζ ℓ (n + k)} (j : Nat) :
    FExpr.Denotes E k ft t →
    FExpr.Denotes E k ft (t.subst ((Subst.wkN j).liftN k)) := by
  intro h
  have hw : Subst.Shifts 0 0 (Subst.wkN j : Subst ζ ℓ n (n + j)) :=
    ⟨fun i _ => ⟨i.castAdd j, rfl, rfl⟩, fun i hi => absurd i.isLt (by omega)⟩
  exact h.substShifts (by simpa using hw.liftN k)
    ⟨by have := h.fvarRange_le; omega, fun h => absurd h (lt_irrefl _)⟩

structure FIndArgs.Denotes (E : Env ζ) (fa : FIndArgs) (a : IndArgs ζ ℓ n ι) :
    Prop where
  head : ζ.lookup fa.pos = some ⟨.inductive ι, a.head⟩
  levelsSize : fa.levels.size = ι.nlevels
  levels : ∃ ls : Fin ι.nlevels → RawLevel ℓ,
    (∀ i, FLevel.Denotes fa.levels[i.cast levelsSize.symm] (ls i)) ∧ (⟦ls ·⟧) = a.levels
  params : ArgsDenote E fa.params a.params
  inputsSize : fa.inputs.size = ι.nnestables
  arity : ∀ i, fa.inputs[i.cast inputsSize.symm].1 = ι.arity i
  inputs : ∀ i, FExpr.Denotes E (ι.arity i) fa.inputs[i.cast inputsSize.symm].2 (a.inputs i)

variable {fa : FIndArgs} {a : IndArgs ζ ℓ n ι}

@[denotation_rule] theorem FIndArgs.Denotes.instLevel {fl : FLevel} {l : RawLevel ι.nlevels} :
    FIndArgs.Denotes E fa a →
    FLevel.Denotes fl l →
    ∃ u, FLevel.Denotes fl{fa.levels} u ∧ ⟦u⟧ = (⟦l⟧ : Level ι.nlevels){a.levels} := by
  intro ha hl
  have ⟨_, hv, he⟩ := ha.levels
  exact ⟨_, hl.inst ha.levelsSize hv, by rw [Level.mk_inst, he]⟩

theorem FIndArgs.Denotes.instLevels {k : Nat} {fls : Fin k → FLevel} {ls : Fin k →
    RawLevel ι.nlevels} :
    FIndArgs.Denotes E fa a →
    (∀ i, FLevel.Denotes (fls i) (ls i)) →
    ∃ us : Fin k → RawLevel ℓ,
      (∀ i, FLevel.Denotes (((Array.ofFn fls).map (·{fa.levels}))[i.val]'(by simp)) (us i)) ∧
      (⟦us ·⟧) = (fun i => (⟦ls i⟧ : Level ι.nlevels)){a.levels} := by
  intro ha hl
  have ⟨us, hu⟩ := Fin.exists_forall fun i => ha.instLevel (hl i)
  exact ⟨us, fun i => by simpa using (hu i).1, funext fun i => (hu i).2⟩

theorem FIndArgs.Denotes.wkN (j : Nat) :
    FIndArgs.Denotes E fa a →
    FIndArgs.Denotes E fa (a.subst (Subst.wkN j)) :=
  fun h => ⟨h.head, h.levelsSize, h.levels, h.params.wkN j,
    h.inputsSize, h.arity, fun i => (h.inputs i).wkN_liftN j⟩

@[denotation_rule] theorem FIndArgs.Denotes.ind (s : Fin ι.nsorts) {fis : FCtx}
    {is : Subst ζ ℓ (ι.nindices s) n} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E fis is →
    FExpr.Denotes E 0 (fa.ind s.val fis) (a.ind s is) := by
  intro h hi
  have ⟨ls, hl, he⟩ := h.levels
  unfold IndArgs.ind
  rw [← he]
  exact .ind h.levelsSize h.params.size h.inputsSize hi.size h.head rfl hl h.params.denotes h.arity
    (fun i => by simpa using h.inputs i) hi.denotes

@[denotation_rule] theorem FIndArgs.Denotes.inst {args : FCtx} {σ : Subst ζ ℓ m n}
    {x : Expr ζ ι.nlevels m} {fx : FExpr} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E args σ →
    FExpr.Denotes E 0 fx x →
    FExpr.Denotes E 0 (fx{fa.levels}.instFVars args) (x{a.levels}.subst σ) := by
  intro ha hσ hx
  have ⟨_, hl, he⟩ := ha.levels
  rw [← he]
  exact (hx.instL ha.levelsSize hl).instFVars hσ

@[denotation_rule] theorem FIndArgs.Denotes.instArgs {k : Nat} {args : FCtx} {σ : Subst ζ ℓ m n}
    {xs : Subst ζ ι.nlevels k m} {fxs : FCtx} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E args σ →
    ArgsDenote E fxs xs →
    ArgsDenote E (fxs.map fun x => x{fa.levels}.instFVars args) (Subst.comp xs{a.levels} σ) :=
  fun ha hσ hx => ⟨by simp [hx.size], fun i => by simpa using! ha.inst hσ (hx.denotes i)⟩

theorem FPosField.Denotes.instType {d : FieldSig ι.toIndArity} {ffd : FPosField}
    {fd : PosField ζ ι.nlevels m d} {args : FCtx} {σ : Subst ζ ℓ m n}
    (hF : FEnv.Denotes F E) (ha : FIndArgs.Denotes E fa a) (hσ : ArgsDenote E args σ) :
    FPosField.Denotes E ffd fd →
    ∃ t, ffd.instType F fa args n = some t ∧ FExpr.Denotes E 0 t (fd.instantiatedType a σ) := by
  intro hfd
  induction hfd generalizing n args with
  | const | leaf =>
    simp only [instType, Option.some.injEq, exists_eq_left']
    denote
  | pi _ _ _ ih =>
    rw [FPosField.instType]
    denote [ih (ha.wkN 1) hσ.lift]
  | @input _ i _ _ _ =>
    simp only [instType, ha.inputsSize, Fin.is_lt, getElem?_pos, ← Array.toList_map,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
    denote [ha.inputs i]
  | @nested _ p κ fields t ds η fls ls fps ps fas as fis is hη hl hp _ hi ih =>
    have ⟨J, hJ, _⟩ := hF.block hη
    have ⟨_, hls, he⟩ := ha.instLevels hl
    simp only [instType, hJ, Array.size_ofFn, ↓reduceDIte, Fin.getElem_fin,
      Fin.val_cast, Array.getElem_ofFn, Fin.eta, Option.pure_def, Option.bind_eq_bind]
    apply Denotation.mapM fun i => ih i (ha.wkN (κ.arity i)) (hσ.liftN _)
    intro ts hd
    apply Denotation.pure
    simp only [PosField.instantiatedType, PosField.inst_eq, PosField.instL, PosField.subst,
      PosField.type, ← he]
    have hp' := ha.instArgs hσ hp
    have hi' := ha.instArgs hσ hi
    exact .ind (by simp) hp'.size Array.size_ofFn hi'.size hη rfl hls hp'.denotes
      (fun i => by simp) (fun i => by simpa using! (hd i).closeFVars rfl) hi'.denotes

theorem FCtor.Denotes.positiveFieldExpr {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fc : FCtor ι s c} {ctor : Ctor ζ ι s c} {fs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    (hF : FEnv.Denotes F E) (ha : FIndArgs.Denotes E fa a) (hf : ArgsDenote E fs fds)
    (hc : FCtor.Denotes E fc ctor) (j : Fin (ι.ctors s c).nposFields) :
    ∃ t, fc.positiveFieldExpr fs n F fa j = some t ∧
      FExpr.Denotes E 0 t (ctor.positiveFieldExpr a fds j) :=
  (hc.positive j).instType hF ha (ha.params.append hf)

structure FLifting.Denotes (E : Env ζ) (fx : FLifting) (x : Lifting ζ ℓ n) : Prop where
  type : FExpr.Denotes E 0 fx.type x.type
  level : ∃ l, FLevel.Denotes fx.level l ∧ ⟦l⟧ = x.level
  predicate : FExpr.Denotes E 0 fx.predicate x.predicate
  value : FExpr.Denotes E 0 fx.value x.value

structure FEliminator.Denotes (E : Env ζ) (fr : FEliminator) (r : Eliminator ζ ℓ n ι)
    (ms : Fin fr.motives.size → Expr ζ ℓ n) (cs : Fin fr.minors.size → Expr ζ ℓ n) : Prop where
  args : FIndArgs.Denotes E fr.args r.args
  level : ∃ l, FLevel.Denotes fr.level l ∧ ⟦l⟧ = r.level
  predLevelsSize : fr.predLevels.size = ι.nnestables
  predLevels : ∃ vs : Fin ι.nnestables → RawLevel ℓ,
    (∀ i, FLevel.Denotes fr.predLevels[i.cast predLevelsSize.symm] (vs i)) ∧ (⟦vs ·⟧) = r.predLevels
  predicatesSize : fr.predicates.size = ι.nnestables
  predicateArity : ∀ i : Fin ι.nnestables,
    fr.predicates[i.cast predicatesSize.symm].1 = ι.arity i + 1
  predicates : ∀ i, FExpr.Denotes E (ι.arity i + 1) fr.predicates[i.cast predicatesSize.symm].2
    (r.predicates i)
  sectionsSize : fr.sections.size = ι.nnestables
  sectionArity : ∀ i : Fin ι.nnestables,
    fr.sections[i.cast sectionsSize.symm].1 = ι.arity i + 1
  sections : ∀ i, FExpr.Denotes E (ι.arity i + 1) fr.sections[i.cast sectionsSize.symm].2
    (r.sections i)
  motives : ∀ i, FExpr.Denotes E 0 fr.motives[i] (ms i)
  minors : ∀ i, FExpr.Denotes E 0 fr.minors[i] (cs i)
  choices : FBlockElim.Denotes r.level ms cs fr.choices
    r.motive r.minor r.choices

variable {fr : FEliminator} {r : Eliminator ζ ℓ n ι}
  {ms : Fin fr.motives.size → Expr ζ ℓ n} {cs : Fin fr.minors.size → Expr ζ ℓ n}

theorem FEliminator.Denotes.wkN (j : Nat) :
    FEliminator.Denotes E fr r ms cs →
    FEliminator.Denotes E fr (r.subst (Subst.wkN j)) (fun i => (ms i).wkN j)
      (fun i => (cs i).wkN j) := by
  intro h
  exact ⟨h.args.wkN j, h.level, h.predLevelsSize, h.predLevels,
    h.predicatesSize, h.predicateArity, fun i => (h.predicates i).wkN_liftN j,
    h.sectionsSize, h.sectionArity, fun i => (h.sections i).wkN_liftN j,
    fun i => (h.motives i).wkN j, fun i => (h.minors i).wkN j, by
      have hc := h.choices.subst (Subst.wkN j)
      simp only [Expr.wkN_eq_subst]
      exact hc⟩

@[denotation_rule] theorem FEliminator.Denotes.apply (s : Fin ι.nsorts) {fis :
    FCtx} {is : Subst ζ ℓ (ι.nindices s) n}
    {fx : FExpr} {x : Expr ζ ℓ n} :
    FEliminator.Denotes E fr r ms cs →
    ArgsDenote E fis is →
    FExpr.Denotes E 0 fx x →
    FExpr.Denotes E 0 (fr.apply s.val fis fx) (r.apply s is x) := by
  intro h hi hx
  have ⟨ls, hl, he⟩ := h.args.levels
  have ⟨u, hu, heu⟩ := h.level
  have ⟨vs, hv, hev⟩ := h.predLevels
  simpa [FEliminator.apply, Eliminator.apply, Eliminator.blockElim, he, heu, hev] using
    FExpr.Denotes.recr h.args.levelsSize h.args.params.size h.args.inputsSize h.predLevelsSize
      h.predicatesSize h.sectionsSize hi.size h.args.head rfl hl hu h.args.params.denotes
        h.args.arity
      (fun i => by simpa using h.args.inputs i) hv h.predicateArity
      (fun i => by simpa using h.predicates i) h.sectionArity (fun i => by simpa using h.sections i)
      h.motives h.minors (heu.symm ▸ h.choices) hi.denotes hx

theorem FEliminator.Denotes.motive (s : Fin ι.nsorts) :
    FEliminator.Denotes E fr r ms cs →
    ∃ t, fr.motives[fr.choices.motiveStart + s.val]? = some t ∧
      FExpr.Denotes E 0 t (r.motive s) := by
  intro h
  have ⟨hb, hm, _, _⟩ := h.choices
  exact ⟨_, getElem?_pos fr.motives _ (hb.motives s), hm s ▸ h.motives (hb.motive s)⟩

theorem FEliminator.Denotes.minor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    FEliminator.Denotes E fr r ms cs →
    ∃ t, fr.minors[fr.choices.minorStart + (minorIndex ι s c).val]? = some t ∧
      FExpr.Denotes E 0 t (r.minor s c) := by
  intro h
  have ⟨hb, _, hc, _⟩ := h.choices
  exact ⟨_, getElem?_pos fr.minors _ (hb.minors s c), hc s c ▸ h.minors (hb.minor s c)⟩

@[denotation_rule] theorem FLifting.Denotes.pi {ft : FExpr} {t : Expr ζ ℓ n} {u :
    Level ℓ} {fl : FLevel}
    {fx : FLifting} {x : Lifting ζ ℓ (n + 1)} :
    FExpr.Denotes E 0 ft t →
    (∃ l, FLevel.Denotes fl l ∧ ⟦l⟧ = u) →
    FLifting.Denotes E fx x →
    FLifting.Denotes E (.pi n ft fl fx) (.pi t u x) := by
  intro ht ⟨v, hu, hv⟩ hx
  let y : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  have hy : FExpr.Denotes E 0 (.fvar n) y := .fvar (Nat.lt_succ_self n)
  have hz : FExpr.Denotes E 0 (.app (.fvar n) (.fvar (n + 1))) (y.applyBound 1) :=
    .app hy.wk (.fvar (by simp))
  have hargs := (ArgsDenote.params (Nat.le_succ n)).lift.push hz
  have ⟨l, hl, he⟩ := hx.level
  refine ⟨?_, ⟨_, .imax hu hl, congr(Level.imax $hv $he)⟩, ?_, ?_⟩ <;>
    denote [ht.wk, hx.type, hx.predicate, hx.value]

@[denotation_rule] theorem FEliminator.Denotes.ofEliminator (s : Fin ι.nsorts) {fis : FCtx}
    {is : Subst ζ ℓ (ι.nindices s) n} :
    FEliminator.Denotes E fr r ms cs →
    ArgsDenote E fis is →
    ∃ x, FLifting.ofEliminator n fr s.val fis = some x ∧
      FLifting.Denotes E x (.ofEliminator r s is) := by
  intro h hi
  have ⟨fm, hfm, hm⟩ := h.motive s
  have hx : FExpr.Denotes E 0 (.fvar n) (.var (Fin.last n) : Expr ζ ℓ (n + 1)) := .fvar (by simp)
  simp only [FLifting.ofEliminator, hfm, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, h.level, ?_, ?_⟩ <;> denote [h.args, hm.wk, hi.wk, h.wkN 1]

theorem FEliminator.Denotes.ofLiftings {κ : IndSig} {η : Head ζ (.inductive κ)}
    {pos : Nat} {ls : Fin κ.nlevels → Level ℓ} {fls : Array FLevel}
    {fps : FCtx} {ps : Subst ζ ℓ κ.nparams n} {fxs : Fin κ.nnestables → FLifting}
    {xs : (i : Fin κ.nnestables) → Lifting ζ ℓ (n + κ.arity i)}
    {fm : FBlockElim} {mot : Fin κ.nsorts → Expr ζ ℓ n}
    {min : (s : Fin κ.nsorts) → Fin (κ.nctors s) → Expr ζ ℓ n}
    {qs : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → (j : Fin (κ.ctors s c).nposFields) →
      FieldElim ζ ℓ (n + (κ.ctors s c).nfields) (κ.fields s c j)}
    (hη : ζ.lookup pos = some ⟨.inductive κ, η⟩) (hls : fls.size = κ.nlevels) :
    FEliminator.Denotes E fr r ms cs →
    (∃ us : Fin κ.nlevels → RawLevel ℓ, (∀ i, FLevel.Denotes fls[i.cast hls.symm] (us i)) ∧
      (⟦us ·⟧) = ls) →
    ArgsDenote E fps ps →
    (∀ i, FLifting.Denotes E (fxs i) (xs i)) →
    FBlockElim.Denotes r.level ms cs fm mot min qs →
    FEliminator.Denotes E
      (.ofLiftings n pos fls fps (Array.ofFn fun i => (κ.arity i, fxs i))
        fr.level fr.motives fr.minors fm)
      (.ofLiftings η ls ps xs ⟨r.level, mot, min, qs⟩) ms cs := by
  intro h hl hp hx hq
  have ⟨us, hu⟩ := Fin.exists_forall fun i => (hx i).level
  refine ⟨⟨hη, hls, hl, hp, ?_, ?_, ?_⟩, h.level, ?_, ⟨us, ?_, funext fun i => (hu i).2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, h.motives, h.minors, hq⟩ <;>
    simp only [FEliminator.ofLiftings, Array.map_ofFn, Function.comp_def, Array.size_ofFn, Fin.cast,
      Fin.getElem_fin, Array.getElem_ofFn, Fin.eta, Eliminator.ofLiftings,
      implies_true] <;>
    denote [FExpr.Denotes.closeFVars, fun i => (hu i).1, fun i => (hx i).type,
      fun i => (hx i).predicate, fun i => (hx i).value]

@[denotation_rule] theorem FExpr.Denotes.instMany_lift {k : Nat} {ft : FExpr} {t :
    Expr ζ ℓ (n + k + 1)}
    {args : FCtx} {σ : Subst ζ ℓ k n} :
    FExpr.Denotes E (k + 1) ft t →
    ArgsDenote E args σ →
    FExpr.Denotes E 0 (ft.instMany (args.toList ++ [.fvar n]))
      (t.subst (Subst.lift (Fin.append Subst.id σ))) := by
  intro ht hσ
  have h := (ht.wkN_liftN 1).instMany hσ.lift
  rw [Expr.subst_subst, Subst.liftN_comp_append, Subst.comp_id] at h
  rw [Subst.lift_append, Subst.id_comp]
  simpa using! h

theorem FPosField.Denotes.skip {d : FieldSig ι.toIndArity} {ffd : FPosField}
    {fd : PosField ζ ι.nlevels m d} {args : FCtx} {σ : Subst ζ ℓ m n} {I : FInductive ι}
    (hF : FEnv.Denotes F E) (hr : FEliminator.Denotes E fr r ms cs)
    (hI : FInductive.Denotes E I (E.get r.args.head).block) (hσ : ArgsDenote E args σ) :
    FPosField.Denotes E ffd fd →
    ∃ x, ffd.interpret F I fr args n .skip = some x ∧
      FLifting.Denotes E x ((fd{r.args.levels}.subst σ).interpret E r .skip) := by
  intro hd
  have ⟨ft, ht, ht'⟩ := hd.instType hF hr.args hσ
  have ⟨_, hus, hls⟩ := hr.args.levels
  have ⟨fl, l, hl, hl', he⟩ := hd.levelInst hr.args.levelsSize hus hF hI
  rw [hls, PosField.level_instL, Level.inst_param_tuple] at he
  rw [PosField.interpret_skip]
  simp only [interpret, ht, hl, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨ht', ⟨l, hl', by simpa [PosField.skip, Lifting.const] using he⟩, ht'.wk, .fvar (by simp)⟩

theorem FPosField.Denotes.interpret {d : FieldSig ι.toIndArity} {ffd : FPosField}
    {fd : PosField ζ ι.nlevels m d} {args : FCtx} {σ : Subst ζ ℓ m n} {I : FInductive ι}
    {fq : FFieldElim} {q : FieldElim ζ ℓ n d}
    (hF : FEnv.Denotes F E) (hr : FEliminator.Denotes E fr r ms cs)
    (hI : FInductive.Denotes E I (E.get r.args.head).block) (hσ : ArgsDenote E args σ) :
    FPosField.Denotes E ffd fd →
    FFieldElim.Denotes r.level ms cs fq q →
    ∃ x, ffd.interpret F I fr args n fq = some x ∧
      FLifting.Denotes E x ((fd{r.args.levels}.subst σ).interpret E r q) := by
  intro hd hq
  have hfd := hd
  induction hd generalizing n args fq with
    (cases hq; case skip => exact hfd.skip hF hr hI hσ)
  | pi ht hl hb ih =>
    case pi hq =>
      rw [FPosField.interpret]
      denote [hr.args, ih (hr.wkN 1) hI hσ.lift hq hb]
  | leaf =>
    rw [FPosField.interpret]
    denote [hr.args]
  | @input _ i _ _ hx =>
    have ⟨_, hvs, he⟩ := hr.predLevels
    simp only [interpret, hr.args.inputsSize, Fin.is_lt, getElem?_pos, hr.predicatesSize,
      hr.sectionsSize, hr.predLevelsSize, ← Array.toList_map, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ⟨_, hvs i, congrFun he i⟩, ?_, ?_⟩ <;>
      denote [hr.args, hr.args.inputs i, hr.predicates i, hr.sections i]
  | @nested _ p κ fields t ds η fls ls fps ps fas as fis is hη hl hp ha hi ih =>
    case nested es hs _ _ _ hqs _ hes =>
      have ⟨J, hJ, _⟩ := hF.block hη
      simp only [interpret, hJ, guardProof, hs, ↓reduceDIte, Option.pure_def, Array.size_ofFn,
        Fin.getElem_fin, Fin.val_cast, Array.getElem_ofFn, Fin.eta, Option.bind_eq_bind,
        Option.bind_some]
      apply Denotation.mapM fun i => ih i (hr.wkN (κ.arity i)) hI (hσ.liftN _) (hes i) (ha i)
      intro xs hd
      have hr' := hr.ofLiftings hη (by simp) (hr.args.instLevels hl) (hr.args.instArgs hσ hp) hd hqs
      exact hr'.ofEliminator t (hr.args.instArgs hσ hi)

theorem FLifting.Denotes.tele {k b : Nat} {fields : Fin k → Option FLifting}
    {xs : Fin k → Lifting ζ ℓ n} {ts : FCtx} {Δ : Ctx ζ ℓ b n} :
    FCtx.Denotes E ts Δ →
    (∀ i, ∃ fx, fields i = some fx ∧ FLifting.Denotes E fx (xs i)) →
    ∃ tele, FLifting.tele n k fields ts = some tele ∧
      FCtx.Denotes E tele (Δ ++ Lifting.tele xs) := by
  intro hΔ hx
  induction k with
  | zero => exact ⟨ts, by simp [FLifting.tele], hΔ⟩
  | succ k ih =>
    have ⟨tele, htele, hd⟩ := ih (fun i => hx i.castSucc)
    have ⟨fx, hf, hfx⟩ := hx (Fin.last k)
    have hσ : ArgsDenote (ℓ := ℓ) E (FExpr.fvars 0 n) (Subst.wkN (2 * k)) := ArgsDenote.params
    have ht := hfx.type.wkN (2 * k)
    rw [Expr.wkN_eq_subst] at ht
    simp only [FLifting.tele, Option.pure_def, Option.bind_eq_bind] at htele
    exact ⟨_, by simp [FLifting.tele, Fin.foldlM_succ_last, htele, hf],
      .snoc (.snoc hd ht) (hfx.predicate.instFVars hσ.lift)⟩

theorem FLifting.Denotes.apps {k : Nat} {fields : Fin k → Option FLifting}
    {as : Fin k → Lifting ζ ℓ (n + m)} {fs xs : FCtx} {fds : Subst ζ ℓ m n} {ys : Subst ζ ℓ k n}
    {fm : FExpr} {minor : Expr ζ ℓ n} :
    FExpr.Denotes E 0 fm minor →
    ArgsDenote E fs fds →
    (∀ i, ∃ x, xs[i.val]? = some x ∧ FExpr.Denotes E 0 x (ys i)) →
    (∀ i, ∃ fx, fields i = some fx ∧ FLifting.Denotes E fx (as i)) →
    ∃ rhs, FLifting.apps n k fields fs xs fm = some rhs ∧
      FExpr.Denotes E 0 rhs ((minor.apps fds).apps (Fin.interleave ys fun i =>
        ((as i).subst (Fin.append Subst.id fds)).value.inst (ys i))) := by
  intro hm hf hy ha
  have hσ : ArgsDenote E (FExpr.fvars 0 n ++ fs) (Fin.append Subst.id fds) :=
    ArgsDenote.append ArgsDenote.params hf
  induction k with
  | zero => exact ⟨fm.apps fs, by simp [FLifting.apps], by simpa using hm.apps hf.size hf.denotes⟩
  | succ k ih =>
    have ⟨rhs, hr, hd⟩ := ih (fun i => hy i.castSucc) (fun i => ha i.castSucc)
    have ⟨x, hx, hxd⟩ := hy (Fin.last k)
    have ⟨a, ha, had⟩ := ha (Fin.last k)
    have hih := had.value.instFVars (hσ.push hxd)
    rw [← Expr.inst_subst_lift] at hih
    simp only [Fin.val_last] at hx
    simp only [FLifting.apps, Array.push_append, Option.pure_def, Option.bind_eq_bind] at hr
    exact ⟨(rhs.app x).app (a.value.instFVars ((FExpr.fvars 0 n ++ fs).push x)), by
      simp [FLifting.apps, Fin.foldlM_succ_last, hr, hx, ha], by
      rw [Fin.interleave_succ, Expr.apps_last, Expr.apps_last]
      simpa using! FExpr.Denotes.app (.app hd hxd) hih⟩

variable {I : FInductive ι}

theorem FEliminator.Denotes.field (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields)
    (hF : FEnv.Denotes F E) (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    ∃ x, I.field F fr n s c j = some x ∧ FLifting.Denotes E x (r.field E s c j) := by
  intro hr
  have ⟨hb, _, _, hqs⟩ := hr.choices
  have hq := hqs s c j
  have ⟨x, hx, hd⟩ := ((hI.ctors s c).positive j).interpret hF (hr.wkN _) hI
    (hr.args.params.liftN _) hq
  exact ⟨x, by
    have hj : j.val < (fr.choices.fields[(minorIndex ι s c).val]'(hb.rows s c)).size :=
      (hb.fields s c).symm ▸ j.isLt
    rw [FInductive.field, getElem?_pos fr.choices.fields _ (hb.rows s c)]
    simpa [getElem?_pos (fr.choices.fields[(minorIndex ι s c).val]'(hb.rows s c)) j.val hj,
      FBlockElim.Bounds.field, Fin.cast] using! hx, hd⟩

theorem FEliminator.Denotes.iotaRhs (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs xs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    {ys : Subst ζ ℓ (ι.ctors s c).nposFields n}
    (hF : FEnv.Denotes F E) (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    ArgsDenote E fs fds →
    ArgsDenote E xs ys →
    ∃ rhs, I.iotaRhs F fr n s c fs xs = some rhs ∧
      FExpr.Denotes E 0 rhs (r.iotaRhs E s c fds ys) := by
  intro hr hf hx
  rw [FInductive.iotaRhs]
  apply Denotation.bind (hr.minor s c)
  exact fun _ hd => FLifting.Denotes.apps hd hf
    (fun i => ⟨_, getElem?_pos xs i.val (hx.size.symm ▸ i.isLt), hx.denotes i⟩)
    (fun j => hr.field s c j hF hI)

@[denotation_rule] theorem FIndArgs.Denotes.ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs xs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    {ys : Subst ζ ℓ (ι.ctors s c).nposFields n} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E fs fds →
    ArgsDenote E xs ys →
    FExpr.Denotes E 0 (.ctor fa.pos s.val c.val fa.levels fa.params fa.inputs fs xs)
      (a.ctor s c fds ys) := by
  intro h hf hx
  have ⟨ls, hl, he⟩ := h.levels
  unfold IndArgs.ctor
  rw [← he]
  exact .ctor h.levelsSize h.params.size h.inputsSize hf.size hx.size h.head rfl rfl hl
    h.params.denotes h.arity (fun i => by simpa using h.inputs i) hf.denotes hx.denotes

theorem FEliminator.Denotes.motiveType (s : Fin ι.nsorts)
    (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    FExpr.Denotes E 0 (I.motiveType n fr s) (r.motiveType s E) := by
  intro hr
  have ⟨ls, hl, he⟩ := hr.args.levels
  have ⟨u, hu, heu⟩ := hr.level
  have hΔ := (hI.indices s).instTele hr.args.levelsSize hl hr.args.params
  rw [he] at hΔ
  have hi := (hr.args.wkN (ι.nindices s)).ind s (ArgsDenote.fvars n _)
  have ht := (hΔ.snoc hi).piTele (.sort hu)
  rw [heu] at ht
  simpa [FInductive.motiveType, FCtx.instTele] using! ht

theorem FEliminator.Denotes.iotaType (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs xs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    {ys : Subst ζ ℓ (ι.ctors s c).nposFields n} {fm : FExpr}
    (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    FExpr.Denotes E 0 fm (r.motive s) →
    ArgsDenote E fs fds →
    ArgsDenote E xs ys →
    FExpr.Denotes E 0
      (.motiveResult fm ((I.ctor s c).instTargetIndices fr.args.levels fr.args.params fs)
      (.ctor fr.args.pos s.val c.val fr.args.levels fr.args.params fr.args.inputs fs xs))
      (r.iotaType E s c fds ys) := by
  intro hr hm hf hx
  have ⟨ls, hl, he⟩ := hr.args.levels
  have hi := (hI.ctors s c).instTargetIndices hr.args.levelsSize hl hr.args.params hf
  rw [he] at hi
  denote [hr.args]

theorem FEliminator.Denotes.caseFnType (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hF : FEnv.Denotes F E) (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    ∃ t, I.caseFnType F fr n s c = some t ∧ FExpr.Denotes E 0 t (r.caseFnType E s c) := by
  intro hr
  let χ := ι.ctors s c
  let xs := Array.ofFn fun j : Fin χ.nposFields => FExpr.fvar (n + χ.nfields + 2 * j.val)
  have ⟨fm, hfm, hm⟩ := hr.motive s
  have ⟨ls, hl, he⟩ := hr.args.levels
  have hΔ := (hI.ctors s c).ordinaryTys hr.args.levelsSize hl hr.args.params
  rw [he] at hΔ
  have ⟨tele, htele, ht⟩ := FLifting.Denotes.tele hΔ (fun j => hr.field s c j hF hI)
  have hf : ArgsDenote (ℓ := ℓ) E (FExpr.fvars n χ.nfields) (χ.caseOrdinary) :=
    ⟨by simp, fun i => by simpa using .fvar (by omega)⟩
  have hx : ArgsDenote (ℓ := ℓ) E xs (χ.casePositive) :=
    ⟨by simp [xs], fun j => by
      simp only [Array.getElem_ofFn, CtorSig.casePositive, Fin.natAdd_mk, xs]
      exact .fvar (by omega)⟩
  have hr' := (hr.wkN χ.nfields).wkN (2 * χ.nposFields)
  have hm' := (hm.wkN χ.nfields).wkN (2 * χ.nposFields)
  simp only [Expr.wkN_eq_subst] at hm'
  have h := FEliminator.Denotes.iotaType
    (r := (r.subst (Subst.wkN χ.nfields)).subst (Subst.wkN (2 * χ.nposFields)))
    s c hI hr' hm' hf hx
  rw [Eliminator.subst_subst] at h
  exact ⟨_, by simp [FInductive.caseFnType, hfm, htele, χ, xs], ht.piTele h⟩

variable {pos s : Nat} {fls : Array FLevel} {fps : FCtx} {fas : Array (Nat × FExpr)}
  {η : Head ζ (.inductive ι)} {e : Expr ζ ℓ n}

theorem FExpr.Denotes.ind_inv {fis : FCtx}
    (hη : ζ.lookup pos = some ⟨.inductive ι, η⟩) :
    FExpr.Denotes E 0 (.ind pos s fls fps fas fis) e →
    ∃ t : Fin ι.nsorts, ∃ ls ps as is,
      t.val = s ∧ e = .ind η t ls ps as is ∧
      FIndArgs.Denotes E ⟨pos, fls, fps, fas⟩ ⟨η, ls, ps, as⟩ ∧ ArgsDenote E fis is := by
  intro h
  have .ind hls hps has his hη' hs hl hp ha hd hi := h
  cases hη.symm.trans hη'
  exact ⟨_, _, _, _, _, hs, rfl, ⟨hη, hls, ⟨_, hl, rfl⟩, ⟨hps, hp⟩, has, ha,
    fun i => by simpa using hd i⟩, his, hi⟩

theorem FExpr.Denotes.ctor_inv {c : Nat} {ffs fxs : FCtx}
    (hη : ζ.lookup pos = some ⟨.inductive ι, η⟩) :
    FExpr.Denotes E 0 (.ctor pos s c fls fps fas ffs fxs) e →
    ∃ (t : Fin ι.nsorts) (d : Fin (ι.nctors t)), ∃ ls ps as fs xs,
      t.val = s ∧ d.val = c ∧ e = .ctor η t d ls ps as fs xs ∧
      FIndArgs.Denotes E ⟨pos, fls, fps, fas⟩ ⟨η, ls, ps, as⟩ ∧
      ArgsDenote E ffs fs ∧ ArgsDenote E fxs xs := by
  intro h
  have .ctor hls hps has hfs hxs hη' hs hc hl hp ha hd hf hx := h
  cases hη.symm.trans hη'
  exact ⟨_, _, _, _, _, _, _, hs, hc, rfl, ⟨hη, hls, ⟨_, hl, rfl⟩, ⟨hps, hp⟩, has, ha,
    fun i => by simpa using hd i⟩, ⟨hfs, hf⟩, hxs, hx⟩

theorem FExpr.Denotes.recr_inv {fis : FCtx} {fmaj : FExpr} :
    FExpr.Denotes E 0 (fr.apply s fis fmaj) e →
    ∃ (ι : IndSig) (r : Eliminator ζ ℓ n ι) (ms : Fin fr.motives.size → Expr ζ ℓ n)
      (cs : Fin fr.minors.size → Expr ζ ℓ n) (t : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices t) n)
      (maj : Expr ζ ℓ n),
      t.val = s ∧ e = r.apply t is maj ∧ FEliminator.Denotes E fr r ms cs ∧
      ArgsDenote E fis is ∧ FExpr.Denotes E 0 fmaj maj := by
  intro h
  cases h with
  | recr hls hps has hvs hpreds hsecs his hη hs hl hu hp ha hinput hv hP hpred
      hh hsec hm hc hq hi hmaj =>
    exact ⟨_, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩, _, _, _, _, _, hs, rfl,
      ⟨⟨hη, hls, ⟨_, hl, rfl⟩, ⟨hps, hp⟩, has, ha, fun i => by simpa using hinput i⟩,
        ⟨_, hu, rfl⟩, hvs, ⟨_, hv, rfl⟩, hpreds, hP, (fun i => by simpa using hpred i),
        hsecs, hh, (fun i => by simpa using hsec i), hm, hc, hq⟩, ⟨his, hi⟩, hmaj⟩

end Metalean.Checker.UnsafeFast

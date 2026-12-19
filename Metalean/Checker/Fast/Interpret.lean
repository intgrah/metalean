/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Inductive

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {ℓ m n : Nat} {ι : IndSig}

theorem FEnv.Denotes.block {pos : Nat} {η : Head ζ (.inductive ι)} (hF : FEnv.Denotes F E)
    (hη : ζ.lookup pos = some ⟨.inductive ι, η⟩) :
    ∃ I : FBlock ι, F[pos]? = some (.inductive ι I) ∧ FInductive.Denotes E I (E.get η).block := by
  have hp : pos < F.size := by
    rw [hF.size, ← Sigs.position_of_lookup hη]
    exact η.position_lt
  have hget := getElem?_pos F pos hp
  have ⟨_, hlookup, _⟩ := hF.get hget
  have hs : (F[pos]'hp).sig = .inductive ι :=
    congrArg Sigma.fst (Option.some.inj (hlookup.symm.trans hη))
  generalize he : F[pos]'hp = fe at hs
  cases fe with
  | «inductive» κ I =>
    obtain rfl := Sig.inductive.inj hs
    have hf := hget.trans (congrArg some he)
    have ⟨_, hη', hI⟩ := hF.inductive hf
    obtain rfl := Sigs.lookup_head_eq hη' hη
    exact ⟨I, hf, hI⟩
  | «axiom» | «opaque» | «def» | «init_quot» => cases hs

theorem FExpr.Denotes.wkN_liftN {k : Nat} {ft : FExpr} {t : Expr ζ ℓ (n + k)} (j : Nat) :
    FExpr.Denotes E k ft t →
    FExpr.Denotes E k ft (t.subst ((Subst.wkN j).liftN k)) := by
  intro h
  apply h.substShifts
  · constructor
    · intro v hv
      let i : Fin n := ⟨v.val, by omega⟩
      have he : v = i.castAdd k := Fin.ext rfl
      rw [he, Subst.liftN_castAdd]
      exact ⟨(i.castAdd j).castAdd k, by simp [Subst.wkN, Expr.wkN_eq_rename, Ren.wkN], rfl⟩
    · intro v hv _
      let i : Fin k := ⟨v.val - n, by omega⟩
      have he : v = Fin.natAdd n i := Fin.ext (by simp [i]; omega)
      rw [he, Subst.liftN_var]
      exact ⟨_, rfl, by simp; omega⟩
  · exact ⟨by have := h.fvarRange_le; omega, fun h => absurd h (lt_irrefl _)⟩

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

theorem FIndArgs.Denotes.instLevels {k : Nat} {fls : Fin k → FLevel} {ls : Fin k → RawLevel ι.nlevels} :
    FIndArgs.Denotes E fa a →
    (∀ i, FLevel.Denotes (fls i) (ls i)) →
    ∃ us : Fin k → RawLevel ℓ,
      (∀ i, FLevel.Denotes (((Array.ofFn fls).map (·{fa.levels}))[i.val]'(by simp)) (us i)) ∧
      (⟦us ·⟧) = (fun i => (⟦ls i⟧ : Level ι.nlevels)){a.levels} := by
  intro ha hl
  have ⟨vs, hv, he⟩ := ha.levels
  exact ⟨fun i => (ls i){vs}, fun i => by simpa using (hl i).inst ha.levelsSize hv, by
    funext i
    rw [Level.mk_inst, he]
    rfl⟩

theorem FIndArgs.Denotes.wkN (j : Nat) :
    FIndArgs.Denotes E fa a →
    FIndArgs.Denotes E fa (a.subst (Subst.wkN j)) :=
  fun h => ⟨h.head, h.levelsSize, h.levels, h.params.wkN j,
    h.inputsSize, h.arity, fun i => (h.inputs i).wkN_liftN j⟩

theorem FIndArgs.Denotes.ind (s : Fin ι.nsorts) {fis : FCtx} {is : Subst ζ ℓ (ι.nindices s) n} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E fis is →
    FExpr.Denotes E 0 (fa.ind s.val fis) (a.ind s is) := by
  intro h hi
  have ⟨ls, hl, he⟩ := h.levels
  unfold IndArgs.ind
  rw [← he]
  exact .ind h.levelsSize h.params.size h.inputsSize hi.size h.head rfl hl h.params.denotes h.arity
    (fun i => by simpa using h.inputs i) hi.denotes

theorem FIndArgs.Denotes.inst {args : FCtx} {σ : Subst ζ ℓ m n}
    {x : Expr ζ ι.nlevels m} {fx : FExpr} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E args σ →
    FExpr.Denotes E 0 fx x →
    FExpr.Denotes E 0 (fx{fa.levels}.instFVars args) (x{a.levels}.subst σ) := by
  intro ha hσ hx
  have ⟨_, hl, he⟩ := ha.levels
  rw [← he]
  exact (hx.instL ha.levelsSize hl).instFVars hσ

theorem FIndArgs.Denotes.instArgs {k : Nat} {args : FCtx} {σ : Subst ζ ℓ m n}
    {xs : Subst ζ ι.nlevels k m} {fxs : FCtx} :
    FIndArgs.Denotes E fa a →
    ArgsDenote E args σ →
    ArgsDenote E fxs xs →
    ArgsDenote E (fxs.map fun x => x{fa.levels}.instFVars args) (Subst.comp xs{a.levels} σ) :=
  fun ha hσ hx => ⟨by simp [hx.size], fun i => by simpa using! ha.inst hσ (hx.denotes i)⟩

theorem FRecField.Denotes.instType {d : FieldSig ι.toIndArity} {ffd : FRecField}
    {fd : RecField ζ ι.nlevels m d} {args : FCtx} {σ : Subst ζ ℓ m n}
    (hF : FEnv.Denotes F E) (ha : FIndArgs.Denotes E fa a) (hσ : ArgsDenote E args σ) :
    FRecField.Denotes E ffd fd →
    ∃ t, ffd.instType F fa args n = some t ∧ FExpr.Denotes E 0 t (fd.instantiatedType a σ) := by
  intro hfd
  induction hfd generalizing n args with
  | @const _ t _ _ _ ht _ =>
    exact ⟨t{fa.levels}.instFVars args, by rw [FRecField.instType], ha.inst hσ ht⟩
  | @pi _ _ t _ _ _ _ _ ht _ _ ih =>
    have ⟨b, hb, hd⟩ := ih (ha.wkN 1) hσ.lift
    exact ⟨.forallE (t{fa.levels}.instFVars args) (b.abstractAt n 0),
      by simp [FRecField.instType, hb], .forallE (ha.inst hσ ht) (hd.abstractAt rfl)⟩
  | @leaf _ s fis _ hi =>
    exact ⟨fa.ind s.val (fis.map fun x => x{fa.levels}.instFVars args),
      by rw [FRecField.instType], ha.ind s (ha.instArgs hσ hi)⟩
  | @input _ i _ _ hx =>
    have hi : i.val < fa.inputs.size := ha.inputsSize.symm ▸ i.isLt
    have hd := (ha.inputs i).instMany (ha.instArgs hσ hx)
    refine ⟨_, ?_, hd⟩
    simp [FRecField.instType, hi]
  | @nested _ p κ fields t ds η fls ls fps ps fas as fis is hη hl hp _ hi ih =>
    have ⟨J, hJ, _⟩ := hF.block hη
    have ⟨_, hls, he⟩ := ha.instLevels hl
    choose ts ht hd using fun i => ih i (ha.wkN (κ.arity i)) (hσ.liftN (κ.arity i))
    let inputs := fun i => (κ.arity i, (ts i).closeFVars n (κ.arity i))
    let levels := (Array.ofFn fls).map (·{fa.levels})
    let params := fps.map fun x => x{fa.levels}.instFVars args
    let indices := fis.map fun x => x{fa.levels}.instFVars args
    have hmap : (Fin.mapM fun i : Fin κ.nnestables => do
        let b ← (fas i).instType F fa (args ++ FExpr.fvars n (κ.arity i)) (n + κ.arity i)
        return (κ.arity i, b.closeFVars n (κ.arity i))) = some inputs :=
      Fin.mapM_eq_pure fun i => by simp [ht, inputs]
    let b : IndArgs ζ ℓ n ⟨κ, fields⟩ :=
      ⟨η, (fun i => (⟦ls i⟧ : Level ι.nlevels)){a.levels}, Subst.comp ps{a.levels} σ,
        fun i => (as i).instantiatedType (a.subst (Subst.wkN _)) (σ.liftN _)⟩
    have hb : FIndArgs.Denotes E ⟨p, levels, params, Array.ofFn inputs⟩ b :=
      ⟨hη, by simp [levels], ⟨_, hls, he⟩,
        ha.instArgs hσ hp, Array.size_ofFn, fun i => by simp [inputs],
        fun i => by simpa [inputs] using! (hd i).closeFVars rfl⟩
    exact ⟨.ind p t.val levels params (Array.ofFn inputs) indices,
      by
        simp at hmap
        simp [FRecField.instType, hJ, hmap, levels, params, indices],
      FIndArgs.Denotes.ind (ι := ⟨κ, fields⟩)
        t hb (ha.instArgs hσ hi)⟩

theorem FCtor.Denotes.recursiveFieldExpr {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fc : FCtor} {ctor : Ctor ζ ι s c} {fs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    (hF : FEnv.Denotes F E) (ha : FIndArgs.Denotes E fa a) (hf : ArgsDenote E fs fds)
    (hc : FCtor.Denotes E fc ctor) (j : Fin (ι.ctors s c).nrecFields) :
    ∃ t, fc.recursiveFieldExpr fs n F fa (j.cast hc.recursiveSize.symm) = some t ∧
      FExpr.Denotes E 0 t (ctor.recursiveFieldExpr a fds j) :=
  (hc.recursive j).instType hF ha (ha.params.append hf)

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
  choices : FChoices.Denotes r.level ms cs fr.choices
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

theorem FEliminator.Denotes.apply (s : Fin ι.nsorts) {fis : FCtx} {is : Subst ζ ℓ (ι.nindices s) n}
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
      h.predicatesSize h.sectionsSize hi.size h.args.head rfl hl hu h.args.params.denotes h.args.arity
      (fun i => by simpa using h.args.inputs i) hv h.predicateArity
      (fun i => by simpa using h.predicates i) h.sectionArity (fun i => by simpa using h.sections i)
      h.motives h.minors (heu.symm ▸ h.choices) hi.denotes hx

theorem FEliminator.Denotes.motive (s : Fin ι.nsorts) :
    FEliminator.Denotes E fr r ms cs →
    ∃ t, fr.motives[fr.choices.motiveStart + s.val]? = some t ∧ FExpr.Denotes E 0 t (r.motive s) := by
  intro h
  have .intro hb hm _ _ := h.choices
  exact ⟨_, getElem?_pos fr.motives _ (hb.motives s), hm s ▸ h.motives (hb.motive s)⟩

theorem FEliminator.Denotes.minor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    FEliminator.Denotes E fr r ms cs →
    ∃ t, fr.minors[fr.choices.minorStart + (minorIndex ι s c).val]? = some t ∧
      FExpr.Denotes E 0 t (r.minor s c) := by
  intro h
  have .intro hb _ hc _ := h.choices
  exact ⟨_, getElem?_pos fr.minors _ (hb.minors s c), hc s c ▸ h.minors (hb.minor s c)⟩

theorem FLifting.Denotes.pi {ft : FExpr} {t : Expr ζ ℓ n} {u : RawLevel ℓ} {fl : FLevel}
    {fx : FLifting} {x : Lifting ζ ℓ (n + 1)} :
    FExpr.Denotes E 0 ft t →
    FLevel.Denotes fl u →
    FLifting.Denotes E fx x →
    FLifting.Denotes E (.pi n ft fl fx) (.pi t ⟦u⟧ x) := by
  intro ht hu hx
  let y : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  have hy : FExpr.Denotes E 0 (.fvar n) y := .fvar (Nat.lt_succ_self n)
  have hz : FExpr.Denotes E 0 (.app (.fvar n) (.fvar (n + 1))) (y.applyBound 1) :=
    .app hy.wk (.fvar (by simp))
  have hargs := (ArgsDenote.params (Nat.le_succ n)).lift.push hz
  have ⟨l, hl, he⟩ := hx.level
  exact ⟨.forallE ht (hx.type.abstractAt rfl), ⟨_, .imax hu hl, congr(Level.imax ⟦u⟧ $he)⟩,
    .forallE ht.wk ((hx.predicate.instFVars hargs).abstractAt rfl),
    .lam ht.wk ((hx.value.instFVars hargs).abstractAt rfl)⟩

theorem FEliminator.Denotes.ofEliminator (s : Fin ι.nsorts) {fis : FCtx}
    {is : Subst ζ ℓ (ι.nindices s) n} :
    FEliminator.Denotes E fr r ms cs →
    ArgsDenote E fis is →
    ∃ x, FLifting.ofEliminator n fr s.val fis = some x ∧
      FLifting.Denotes E x (.ofEliminator r s is) := by
  intro h hi
  have ⟨fm, hfm, hm⟩ := h.motive s
  have hx : FExpr.Denotes E 0 (.fvar n) (.var (Fin.last n) : Expr ζ ℓ (n + 1)) := .fvar (by simp)
  exact ⟨⟨fr.args.ind s.val fis, fr.level, .motiveResult fm fis (.fvar n), fr.apply s.val fis (.fvar n)⟩,
    by simp [FLifting.ofEliminator, hfm],
    ⟨h.args.ind s hi, h.level, FExpr.Denotes.motiveResult hm.wk hi.wk hx,
      (h.wkN 1).apply s hi.wk hx⟩⟩

theorem FRecField.Denotes.levelInst {d : FieldSig ι.toIndArity} {ffd : FRecField}
    {fd : RecField ζ ι.nlevels m d} {I : FInductive}
    (hF : FEnv.Denotes F E) (ha : FIndArgs.Denotes E fa a)
    (hI : FInductive.Denotes E I (E.get a.head).block) :
    FRecField.Denotes E ffd fd →
    ∃ fl l, ffd.level F I fa.levels = some fl ∧ FLevel.Denotes fl l ∧
      ⟦l⟧ = fd{a.levels}.level E (E.get a.head).block a.levels := by
  intro hfd
  have ⟨us, hu, he⟩ := ha.levels
  have hlevel {fl : FLevel} {l : RawLevel ι.nlevels} (hl : FLevel.Denotes fl l) :
      ∃ u : RawLevel ℓ, FLevel.Denotes fl{fa.levels} u ∧
        ⟦u⟧ = (⟦l⟧ : Level ι.nlevels){a.levels} :=
    ⟨_, hl.inst ha.levelsSize hu, by rw [Level.mk_inst, he]⟩
  induction hfd with
  | const _ hl =>
    have ⟨u, hu, he⟩ := hlevel hl
    exact ⟨_, u, rfl, hu, he⟩
  | pi _ hl _ ih =>
    have ⟨u, hu, he⟩ := hlevel hl
    have ⟨_, _, hb, hv, hv'⟩ := ih
    exact ⟨_, _, by simp [FRecField.level, hb], .imax hu hv, congr(Level.imax $he $hv')⟩
  | leaf =>
    have ⟨_, hl, hl'⟩ := hI.levelInst ha.levelsSize hu
    exact ⟨_, _, rfl, hl, by rw [he] at hl'; exact hl'⟩
  | @input _ i _ _ _ =>
    have hi : i.val < I.inputLevels.size := hI.inputLevelsSize.symm ▸ i.isLt
    have ⟨_, h, h'⟩ := hI.inputLevels i
    have ⟨_, hl, hl'⟩ := hlevel h
    exact ⟨_, _, by simp [FRecField.level, hi], hl, by rw [h'] at hl'; exact hl'⟩
  | @nested _ _ κ fields _ _ η fls ls _ _ _ _ _ _ hη hl _ _ _ _ =>
    have ⟨_, hJ, hd⟩ := hF.block hη
    have ⟨_, hus, hls⟩ := ha.instLevels hl
    have ⟨_, hv, hv'⟩ := hd.levelInst (by simp) hus
    exact ⟨_, _, by simp [FRecField.level, hJ], hv, by rw [hls] at hv'; exact hv'⟩

theorem FEliminator.Denotes.ofLiftings {κ : IndSig} {η : Head ζ (.inductive κ)}
    {pos : Nat} {ls : Fin κ.nlevels → RawLevel ℓ} {fls : Array FLevel}
    {fps : FCtx} {ps : Subst ζ ℓ κ.nparams n} {fxs : Fin κ.nnestables → FLifting}
    {xs : (i : Fin κ.nnestables) → Lifting ζ ℓ (n + κ.arity i)}
    {fm : FChoices} {mot : Fin κ.nsorts → Expr ζ ℓ n}
    {min : (s : Fin κ.nsorts) → Fin (κ.nctors s) → Expr ζ ℓ n}
    {qs : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → (j : Fin (κ.ctors s c).nrecFields) →
      FieldElim ζ ℓ (n + (κ.ctors s c).nfields) (κ.fields s c j)}
    (hη : ζ.lookup pos = some ⟨.inductive κ, η⟩) (hls : fls.size = κ.nlevels) :
    FEliminator.Denotes E fr r ms cs →
    (∀ i, FLevel.Denotes fls[i.cast hls.symm] (ls i)) →
    ArgsDenote E fps ps →
    (∀ i, FLifting.Denotes E (fxs i) (xs i)) →
    FChoices.Denotes r.level ms cs fm mot min qs →
    FEliminator.Denotes E
      (.ofLiftings n pos fls fps (Array.ofFn fun i => (κ.arity i, fxs i))
        fr.level fr.motives fr.minors fm)
      (.ofLiftings η (⟦ls ·⟧) ps xs ⟨r.level, mot, min, qs⟩) ms cs := by
  intro h hl hp hx hq
  choose us hu he using fun i => (hx i).level
  exact {
    args := {
      head := hη
      levelsSize := hls
      levels := ⟨ls, hl, rfl⟩
      params := hp
      inputsSize := by simp [FEliminator.ofLiftings]
      arity i := by simp [FEliminator.ofLiftings, Fin.cast]
      inputs i := by
        simpa [FEliminator.ofLiftings, Eliminator.ofLiftings, Fin.cast, Function.comp_def] using
          (hx i).type.closeFVars rfl }
    level := h.level
    predLevelsSize := by simp [FEliminator.ofLiftings]
    predLevels := ⟨us, fun i => by simpa [FEliminator.ofLiftings, Fin.cast] using hu i, funext he⟩
    predicatesSize := by simp [FEliminator.ofLiftings]
    predicateArity i := by simp [FEliminator.ofLiftings, Fin.cast]
    predicates i := by
      simpa [FEliminator.ofLiftings, Eliminator.ofLiftings, Fin.cast, Function.comp_def] using
        (hx i).predicate.closeFVars (k := κ.arity i + 1) rfl
    sectionsSize := by simp [FEliminator.ofLiftings]
    sectionArity i := by simp [FEliminator.ofLiftings, Fin.cast]
    sections i := by
      simpa [FEliminator.ofLiftings, Eliminator.ofLiftings, Fin.cast, Function.comp_def] using
        (hx i).value.closeFVars (k := κ.arity i + 1) rfl
    motives := h.motives
    minors := h.minors
    choices := hq }

theorem FExpr.Denotes.instMany_lift {k : Nat} {ft : FExpr} {t : Expr ζ ℓ (n + k + 1)}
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

theorem FRecField.Denotes.skip {d : FieldSig ι.toIndArity} {ffd : FRecField}
    {fd : RecField ζ ι.nlevels m d} {args : FCtx} {σ : Subst ζ ℓ m n} {I : FInductive}
    (hF : FEnv.Denotes F E) (hr : FEliminator.Denotes E fr r ms cs)
    (hI : FInductive.Denotes E I (E.get r.args.head).block) (hσ : ArgsDenote E args σ) :
    FRecField.Denotes E ffd fd →
    ∃ x, ffd.interpret F I fr args n .skip = some x ∧
      FLifting.Denotes E x ((fd{r.args.levels}.subst σ).interpret E r .skip) := by
  intro hd
  have ⟨ft, ht, ht'⟩ := hd.instType hF hr.args hσ
  have ⟨fl, l, hl, hl', he⟩ := hd.levelInst hF hr.args hI
  rw [RecField.interpret_skip]
  exact ⟨.const n ft fl, by simp [FRecField.interpret, ht, hl],
    ht', ⟨l, hl', by simpa [RecField.skip, Lifting.const] using he⟩, ht'.wk, .fvar (by simp)⟩

theorem FRecField.Denotes.interpret {d : FieldSig ι.toIndArity} {ffd : FRecField}
    {fd : RecField ζ ι.nlevels m d} {args : FCtx} {σ : Subst ζ ℓ m n} {I : FInductive}
    {fq : FChoice} {q : FieldElim ζ ℓ n d}
    (hF : FEnv.Denotes F E) (hr : FEliminator.Denotes E fr r ms cs)
    (hI : FInductive.Denotes E I (E.get r.args.head).block) (hσ : ArgsDenote E args σ) :
    FRecField.Denotes E ffd fd →
    FChoice.Denotes r.level ms cs fq q →
    ∃ x, ffd.interpret F I fr args n fq = some x ∧
      FLifting.Denotes E x ((fd{r.args.levels}.subst σ).interpret E r q) := by
  intro hd hq
  have hfd := hd
  induction hd generalizing n args fq with
    (cases hq; case skip => exact hfd.skip hF hr hI hσ)
  | @pi _ _ ft fl _ _ _ _ ht hl hb ih =>
    case pi hq =>
      have ⟨x, hx, hx'⟩ := ih (hr.wkN 1) hI hσ.lift hq hb
      have ⟨us, hus, he⟩ := hr.args.levels
      have hu := hl.inst hr.args.levelsSize hus
      exact ⟨.pi n (ft{fr.args.levels}.instFVars args) fl{fr.args.levels} x,
        by simp [FRecField.interpret, hx], by
          have h := FLifting.Denotes.pi (hr.args.inst hσ ht) hu hx'
          rw [Level.mk_inst, he] at h
          exact h⟩
  | @leaf _ s _ _ hi =>
    rw [FRecField.interpret]
    exact hr.ofEliminator s (hr.args.instArgs hσ hi)
  | @input _ i _ _ hx =>
    have hi : i.val < fr.args.inputs.size := hr.args.inputsSize.symm ▸ i.isLt
    have hp : i.val < fr.predicates.size := hr.predicatesSize.symm ▸ i.isLt
    have hs : i.val < fr.sections.size := hr.sectionsSize.symm ▸ i.isLt
    have hv : i.val < fr.predLevels.size := hr.predLevelsSize.symm ▸ i.isLt
    have ha := hr.args.instArgs hσ hx
    have ⟨vs, hvs, he⟩ := hr.predLevels
    exact ⟨⟨_, _, _, _⟩, by
        simp [FRecField.interpret, hi, hp, hs, hv, FExpr.instMany, FExpr.instManyIter],
      (hr.args.inputs i).instMany ha, ⟨_, hvs i, congrFun he i⟩,
      (hr.predicates i).instMany_lift ha, (hr.sections i).instMany_lift ha⟩
  | @nested _ p κ fields t ds η fls ls fps ps fas as fis is hη hl hp ha hi ih =>
    case nested es hs _ _ _ hqs _ hes =>
      have ⟨J, hJ, _⟩ := hF.block hη
      have ⟨_, hls, he⟩ := hr.args.instLevels hl
      choose xs hx hd using fun i => ih i (hr.wkN (κ.arity i)) hI (hσ.liftN _) (hes i) (ha i)
      let liftings := fun i => (κ.arity i, xs i)
      let levels := (Array.ofFn fls).map (·{fr.args.levels})
      have hmap : (Fin.mapM fun i : Fin κ.nnestables => do
          let x ← (fas i).interpret F I fr (args ++ FExpr.fvars n (κ.arity i))
            (n + κ.arity i) es[i.cast hs.symm]
          return (κ.arity i, x)) = some liftings :=
        Fin.mapM_eq_pure fun i => by
          have h := hx i
          simp [Fin.cast] at h
          simp [h, liftings, Fin.cast]
      have hr' := hr.ofLiftings (fls := levels) hη (by simp [levels])
        hls (hr.args.instArgs hσ hp) hd hqs
      rw [he] at hr'
      have ⟨x, heq, hx'⟩ := hr'.ofEliminator t (hr.args.instArgs hσ hi)
      exact ⟨x, by
        simp at hmap
        simpa [FRecField.interpret, hJ, guardProof, hs, Fin.cast, hmap, liftings, levels] using heq,
        hx'⟩

theorem FLifting.Denotes.tele {k b : Nat} {fields : Fin k → Option FLifting}
    {xs : Fin k → Lifting ζ ℓ n} {ts : FCtx} {Δ : Ctx ζ ℓ b n} :
    FCtx.Denotes E ts Δ →
    (∀ i, ∃ fx, fields i = some fx ∧ FLifting.Denotes E fx (xs i)) →
    ∃ tele, FLifting.tele n k fields ts = some tele ∧ FCtx.Denotes E tele (Δ ++ Lifting.tele xs) := by
  intro hΔ hx
  induction k with
  | zero => exact ⟨ts, by simp [FLifting.tele], hΔ⟩
  | succ k ih =>
    have ⟨tele, htele, hd⟩ := ih (fun i => hx i.castSucc)
    have ⟨fx, hf, hfx⟩ := hx (Fin.last k)
    have hσ : ArgsDenote (ℓ := ℓ) E (FExpr.fvars 0 n) (Subst.wkN (2 * k)) :=
      ArgsDenote.params (Nat.le_add_right _ _)
    have ht := hfx.type.wkN (2 * k)
    rw [Expr.wkN_eq_subst] at ht
    simp [FLifting.tele] at htele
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
    (ArgsDenote.params (le_rfl : n ≤ n)).append hf
  induction k with
  | zero => exact ⟨fm.apps fs, by simp [FLifting.apps], by simpa using hm.apps hf.size hf.denotes⟩
  | succ k ih =>
    have ⟨rhs, hr, hd⟩ := ih (fun i => hy i.castSucc) (fun i => ha i.castSucc)
    have ⟨x, hx, hxd⟩ := hy (Fin.last k)
    have ⟨a, ha, had⟩ := ha (Fin.last k)
    have hih := had.value.instFVars (hσ.push hxd)
    rw [← Expr.inst_subst_lift] at hih
    simp at hx
    simp [FLifting.apps] at hr
    exact ⟨(rhs.app x).app (a.value.instFVars ((FExpr.fvars 0 n ++ fs).push x)), by
      simp [FLifting.apps, Fin.foldlM_succ_last, hr, hx, ha], by
      rw [Fin.interleave_succ, Expr.apps_last, Expr.apps_last]
      simpa using! FExpr.Denotes.app (.app hd hxd) hih⟩

variable {I : FBlock ι}

theorem FEliminator.Denotes.field (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nrecFields)
    (hF : FEnv.Denotes F E) (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    ∃ x, I.field F fr n s c j = some x ∧ FLifting.Denotes E x (r.field E s c j) := by
  intro hr
  have .intro hb _ _ hqs := hr.choices
  have hq := hqs s c j
  have ⟨x, hx, hd⟩ := ((hI.ctors s c).recursive j).interpret hF (hr.wkN _) hI
    (hr.args.params.liftN _) hq
  exact ⟨x, by
    have hj : j.val < (fr.choices.fields[(minorIndex ι s c).val]'(hb.rows s c)).size :=
      (hb.fields s c).symm ▸ j.isLt
    rw [FBlock.field, getElem?_pos fr.choices.fields _ (hb.rows s c)]
    simpa [getElem?_pos (fr.choices.fields[(minorIndex ι s c).val]'(hb.rows s c)) j.val hj,
      FChoices.Bounds.field, FBlock.ctor, Fin.cast] using! hx, hd⟩

theorem FEliminator.Denotes.iotaRhs (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs xs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    {ys : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (hF : FEnv.Denotes F E) (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    ArgsDenote E fs fds →
    ArgsDenote E xs ys →
    ∃ rhs, I.iotaRhs F fr n s c fs xs = some rhs ∧
      FExpr.Denotes E 0 rhs (r.iotaRhs E s c fds ys) := by
  intro hr hf hx
  have ⟨fm, hm, hd⟩ := hr.minor s c
  have ⟨rhs, h, he⟩ := FLifting.Denotes.apps hd hf
    (fun i => ⟨_, getElem?_pos xs i.val (hx.size.symm ▸ i.isLt), hx.denotes i⟩)
    (fun j => hr.field s c j hF hI)
  exact ⟨rhs, by rw [FBlock.iotaRhs, hm]; exact h, he⟩

theorem FIndArgs.Denotes.ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs xs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    {ys : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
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
    FExpr.Denotes E 0 (I.motiveType n fr (s.cast I.indicesSize.symm)) (r.motiveType s E) := by
  intro hr
  have ⟨ls, hl, he⟩ := hr.args.levels
  have ⟨u, hu, heu⟩ := hr.level
  have hΔ := (hI.indices s).instTele hr.args.levelsSize hl hr.args.params
  rw [he] at hΔ
  have hi := (hr.args.wkN (ι.nindices s)).ind s (ArgsDenote.fvars n _)
  have ht := (hΔ.snoc hi).piTele (.sort hu)
  rw [heu] at ht
  have hs : (I.indices[s.val]'(I.indicesSize.symm ▸ s.isLt)).size = ι.nindices s :=
    I.indexSize s
  simpa [FInductive.motiveType, FCtx.instTele, Fin.cast, hs] using! ht

theorem FEliminator.Denotes.iotaType (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs xs : FCtx} {fds : Subst ζ ℓ (ι.ctors s c).nfields n}
    {ys : Subst ζ ℓ (ι.ctors s c).nrecFields n} {fm : FExpr}
    (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    FExpr.Denotes E 0 fm (r.motive s) →
    ArgsDenote E fs fds →
    ArgsDenote E xs ys →
    FExpr.Denotes E 0 (.motiveResult fm ((I.ctor s c).instTargetIndices fr.args.levels fr.args.params fs)
      (.ctor fr.args.pos s.val c.val fr.args.levels fr.args.params fr.args.inputs fs xs))
      (r.iotaType E s c fds ys) := by
  intro hr hm hf hx
  have ⟨ls, hl, he⟩ := hr.args.levels
  have hi := (hI.ctors s c).instTargetIndices hr.args.levelsSize hl hr.args.params hf
  rw [he] at hi
  exact .motiveResult hm hi (hr.args.ctor s c hf hx)

theorem FEliminator.Denotes.caseFnType (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hF : FEnv.Denotes F E) (hI : FInductive.Denotes E I (E.get r.args.head).block) :
    FEliminator.Denotes E fr r ms cs →
    ∃ t, I.caseFnType F fr n s c = some t ∧ FExpr.Denotes E 0 t (r.caseFnType E s c) := by
  intro hr
  let χ := ι.ctors s c
  let xs := Array.ofFn fun j : Fin χ.nrecFields => FExpr.fvar (n + χ.nfields + 2 * j.val)
  have ⟨fm, hfm, hm⟩ := hr.motive s
  have ⟨ls, hl, he⟩ := hr.args.levels
  have hΔ := (hI.ctors s c).ordinaryTys hr.args.levelsSize hl hr.args.params
  rw [he] at hΔ
  have ⟨tele, htele, ht⟩ := FLifting.Denotes.tele hΔ (fun j => hr.field s c j hF hI)
  have hf : ArgsDenote (ℓ := ℓ) E (FExpr.fvars n χ.nfields) (χ.caseOrdinary) :=
    ⟨by simp, fun i => by simpa using .fvar (by omega)⟩
  have hx : ArgsDenote (ℓ := ℓ) E xs (χ.caseRecursive) :=
    ⟨by simp [xs], fun j => by
      simp [xs, CtorSig.caseRecursive]
      exact .fvar (by omega)⟩
  have hr' := (hr.wkN χ.nfields).wkN (2 * χ.nrecFields)
  have hm' := (hm.wkN χ.nfields).wkN (2 * χ.nrecFields)
  simp only [Expr.wkN_eq_subst] at hm'
  have h := FEliminator.Denotes.iotaType
    (r := (r.subst (Subst.wkN χ.nfields)).subst (Subst.wkN (2 * χ.nrecFields)))
    s c hI hr' hm' hf hx
  rw [Eliminator.subst_subst] at h
  exact ⟨_, by simp [FBlock.caseFnType, FBlock.ctor, Fin.cast, hfm, htele, χ, xs], ht.piTele h⟩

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
  | recr hls hps has hvs hpreds hsecs his hη hs hl hu hp ha hinput hv hP hpred hh hsec hm hc hq hi hmaj =>
    exact ⟨_, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩, _, _, _, _, _, hs, rfl,
      ⟨⟨hη, hls, ⟨_, hl, rfl⟩, ⟨hps, hp⟩, has, ha, fun i => by simpa using hinput i⟩,
        ⟨_, hu, rfl⟩, hvs, ⟨_, hv, rfl⟩, hpreds, hP, (fun i => by simpa using hpred i),
        hsecs, hh, (fun i => by simpa using hsec i), hm, hc, hq⟩, ⟨his, hi⟩, hmaj⟩

end Metalean.Checker.Fast

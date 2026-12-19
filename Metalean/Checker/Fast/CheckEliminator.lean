/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Spec
public import Metalean.Checker.Fast.WF

import Metalean.Meta.Judgement
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean.Checker.Fast

mutual

judgement FEliminator.Checked (F : FEnv) (ℓ : Nat) :
    FCtx → {ι : IndSig} → FBlock ι → FEliminator → Prop where

  RecAllowedSpec F ℓ I r.level
  ∀ s : Fin ι.nsorts, ∃ m, r.motives[r.choices.motiveStart + s.val]? = some m ∧
    CheckSpec F ℓ G m (I.motiveType G.size r (s.cast I.indicesSize.symm))
  ∀ s c (j : Fin (ι.ctors s c).nrecFields),
    FChoice.Checked F ℓ (G ++ (I.ctor s c).ordinaryTys r.args.levels r.args.params G.size)
      I r (r.args.params ++ FExpr.fvars G.size (ι.ctors s c).nfields)
      (I.ctor s c).recursive[j.cast (I.arity s c).recursive.symm]
      r.choices.fields[(minorIndex ι s c).cast hs.symm][j.cast (hf s c).symm]
  ∀ s c, ∃ b t, r.minors[r.choices.minorStart + (minorIndex ι s c).val]? = some b ∧
    I.caseFnType F r G.size s c = some t ∧ CheckSpec F ℓ G b t
  ──────────────────── intro {G : FCtx} {ι} {I : FBlock ι} {r : FEliminator}
    (hs : r.choices.fields.size = Fin.sum ι.nctors)
    (hf : ∀ s c, r.choices.fields[(minorIndex ι s c).cast hs.symm].size = (ι.ctors s c).nrecFields)
  FEliminator.Checked F ℓ G I r

judgement FChoice.Checked (F : FEnv) (ℓ : Nat) :
    FCtx → FInductive → FEliminator → FCtx → FRecField → FChoice → Prop where

  ──────────────────── skip {G I r args fd}
  FChoice.Checked F ℓ G I r args fd .skip

  ──────────────────── leaf {G I r args s is}
  FChoice.Checked F ℓ G I r args (.leaf s is) .leaf

  ──────────────────── input {G I r args i xs}
  FChoice.Checked F ℓ G I r args (.input i xs) .input

  FChoice.Checked F ℓ (G.push (t{r.args.levels}.instFVars args)) I r
    (args.push (.fvar G.size)) b q
  ──────────────────── pi {G : FCtx} {I} {r : FEliminator} {args : FCtx} {t : FExpr} {u b q}
  FChoice.Checked F ℓ G I r args (.pi t u b) (.pi q)

  F[p]? = some (.inductive κ J)
  ∀ i : Fin κ.nnestables, FChoice.Checked F ℓ
    (G ++ FCtx.instTele J.inputs[i.cast J.inputsSize.symm] (ls.map (·{r.args.levels}))
      (ps.map fun x => x{r.args.levels}.instFVars args) G.size)
    I r (args ++ FExpr.fvars G.size (κ.arity i)) as[i.cast ha.symm] es[i.cast he.symm]
  ∀ i : Fin κ.nnestables, as[i.cast ha.symm].interpret F I r
    (args ++ FExpr.fvars G.size (κ.arity i)) (G.size + κ.arity i) es[i.cast he.symm] = some (xs i)
  FEliminator.Checked F ℓ G J (FEliminator.ofLiftings G.size p (ls.map (·{r.args.levels}))
    (ps.map fun x => x{r.args.levels}.instFVars args) (Array.ofFn fun i => (κ.arity i, xs i))
    r.level r.motives r.minors ⟨m, c, qs⟩)
  ──────────────────── nested {G : FCtx} {I} {r : FEliminator} {args : FCtx}
    {p s} {ls : Array FLevel} {ps : FCtx} {as : Array FRecField} {is m c qs}
    {es : Array FChoice} {κ} {J : FBlock κ} {xs : Fin κ.nnestables → FLifting}
    (ha : as.size = κ.nnestables) (he : es.size = κ.nnestables)
  FChoice.Checked F ℓ G I r args (.nested p s ls ps as is) (.nested m c qs es)

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {G : FCtx} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

private theorem checkEntry {xs : Array FExpr} {es : Fin xs.size → Expr ζ ℓ n}
    {i : Nat} {ft : FExpr} {e t : Expr ζ ℓ n} (hS : Sem F G E Γ)
    (hi : (Array.ofFn es)[i]? = some e) :
    (∀ j, FExpr.Denotes E 0 xs[j] (es j)) →
    (∀ j, ∃ u, E[Γ] ⊢ es j : u) →
    (∃ x, xs[i]? = some x ∧ CheckSpec F ℓ G x ft) →
    FExpr.Denotes E 0 ft t →
    E[Γ] ⊢ t typ →
    E[Γ] ⊢ e : t := by
  intro hd ht ⟨x, hx, hc⟩ hft hty
  rw [Array.getElem?_ofFn] at hi
  split at hi
  next h =>
    rw [← Option.some.inj hi]
    rw [getElem?_pos xs i h] at hx
    obtain rfl := Option.some.inj hx
    have ⟨_, hu⟩ := ht ⟨i, h⟩
    have ⟨_, hd', ht'⟩ := hc.at hS (hd ⟨i, h⟩) hft hty
    exact (FExpr.Denotes.defeq hS.wf hS.ctxWF hd' (hd ⟨i, h⟩) ht' hu).right
  next => contradiction

theorem FEliminator.Checked.sound {ι : IndSig} {I : FBlock ι} {fr : FEliminator}
    {r : Eliminator ζ ℓ n ι} {ms : Fin fr.motives.size → Expr ζ ℓ n}
    {cs : Fin fr.minors.size → Expr ζ ℓ n} :
    FEliminator.Checked F ℓ G I fr →
    Sem F G E Γ →
    FInductive.Denotes E I (E.get r.args.head).block →
    FEliminator.Denotes E fr r ms cs →
    (∀ i, ∃ t, E[Γ] ⊢ ms i : t) →
    (∀ i, ∃ t, E[Γ] ⊢ cs i : t) →
    PredicatesWF E Γ r →
    (E.get r.args.head).block.RecAllowed E r.level ∧
    (∀ s, E[Γ] ⊢ r.motive s : r.motiveType s E) ∧
    (∀ s c, E[Γ] ⊢ r.minor s c : r.caseFnType E s c) ∧
    ∀ s c j, ChoiceEq E
      (Γ ++ ((E.get r.args.head).block.ctors s c).ordinaryFieldTele r.args.levels r.args.params)
      (r.subst (Subst.wkN _)) (r.subst (Subst.wkN _))
      (r.args.recField E s c j) (r.args.recField E s c j) (r.choices s c j) (r.choices s c j) := by
  have wkN {n k m : Nat} {Γ : Ctx ζ ℓ 0 n} (Θ : Ctx ζ ℓ n (n + k))
      {xs : Fin m → Expr ζ ℓ n} :
      (∀ i, ∃ t, E[Γ] ⊢ xs i : t) → ∀ i, ∃ t, E[Γ ++ Θ] ⊢ (xs i).wkN k : t := by
    intro h i
    have ⟨_, ht⟩ := h i
    exact ⟨_, Defeq.wkN ht⟩
  intro h hS hI hr hms hcs hP
  induction h using FEliminator.Checked.rec
      (motive_2 := fun G I fr args ffd fq _ =>
        ∀ {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {r : Eliminator ζ ℓ n ι}
          {ms : Fin fr.motives.size → Expr ζ ℓ n} {cs : Fin fr.minors.size → Expr ζ ℓ n}
          {d : FieldSig ι.toIndArity} {fd : RecField ζ ι.nlevels m d} {q : FieldElim ζ ℓ n d}
          {Δ : Ctx ζ ι.nlevels 0 m} {ps : Subst ζ ι.nlevels ι.nparams m} {σ : Subst ζ ℓ m n},
        Sem F G E Γ →
        FInductive.Denotes E I (E.get r.args.head).block →
        FEliminator.Denotes E fr r ms cs →
        (∀ i, ∃ t, E[Γ] ⊢ ms i : t) →
        (∀ i, ∃ t, E[Γ] ⊢ cs i : t) →
        PredicatesWF E Γ r →
        (∀ s, E[Γ] ⊢ r.motive s : r.motiveType s E) →
        ArgsDenote E args σ →
        E[Δ] ⊢ ok →
        E[Γ] ⊢ σ ⊣ Δ{r.args.levels} →
        Subst.comp ps{r.args.levels} σ = r.args.params →
        Metalean.RecFieldWF E (E.get r.args.head).block Δ ps fd →
        FRecField.Denotes E ffd fd →
        FChoice.Denotes r.level (Array.ofFn ms) (Array.ofFn cs) fq q →
        ChoiceEq E Γ r r (fd{r.args.levels}.subst σ) (fd{r.args.levels}.subst σ) q q)
      generalizing n with
  | @intro G ι I fr hs hf hrec hm hq hc ih =>
    have hB := (hS.wf.entryWF r.args.head).block
    have ⟨us, hu, heu⟩ := hr.level
    have ⟨ls, hl, hel⟩ := hr.args.levels
    have .intro hmot hmin hrow hfield := hr.choices
    have hm' (s : Fin ι.nsorts) : E[Γ] ⊢ r.motive s : r.motiveType s E := by
      have hd := hr.motiveType s hI
      rw [hS.size] at hm
      exact checkEntry hS (hmot s) hr.motives hms (hm s) hd
        (hB.motiveType hS.ctxWF hP.params fun i => (hP.inputs i).type)
    have hq' (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields) :
        ChoiceEq E
          (Γ ++ ((E.get r.args.head).block.ctors s c).ordinaryFieldTele r.args.levels r.args.params)
          (r.subst (Subst.wkN _)) (r.subst (Subst.wkN _))
          (r.args.recField E s c j) (r.args.recField E s c j) (r.choices s c j) (r.choices s c j) := by
      let k := (ι.ctors s c).nfields
      let Θ := ((E.get r.args.head).block.ctors s c).ordinaryFieldTele r.args.levels r.args.params
      have hC := hB.ctors s c
      have ht := (hI.ctors s c).ordinaryTys hr.args.levelsSize hl hr.args.params
      rw [hel] at ht
      have hS' := hS.append (ts := (I.ctor s c).ordinaryTys fr.args.levels fr.args.params G.size)
        (by simpa [hS.size, FBlock.ctor] using ht) (hC.ordinaryFieldTele hP.params)
      have hargs : ArgsDenote E (fr.args.params ++ FExpr.fvars G.size k) (r.args.params.liftN k) := by
        simpa [hS.size] using hr.args.params.liftN k
      have ⟨_, he⟩ := getElem?_eq_some_iff.mp (hrow s c)
      exact ih s c j hS' hI (hr.wkN k) (wkN Θ hms) (wkN Θ hcs) hP.wkN (Defeq.motives_wkN hm')
        hargs (hC.ordinaryCtx hB) (hC.boundOrdinarySubstWF hP.params) (by simp [Eliminator.subst, IndArgs.subst])
        (hC.recursive j) ((hI.ctors s c).recursive j)
        (by simpa [Fin.cast, minorIndex, he, Function.comp_def] using! hfield s c j)
    exact ⟨heu ▸ hrec hS.env hI hu, hm', (fun s c => by
      have ⟨t, he, ht⟩ := hr.caseFnType s c hS.env hI
      have ⟨b, t', hb, he', hb'⟩ := hc s c
      rw [hS.size, he, Option.some.injEq] at he'
      obtain rfl := he'
      exact checkEntry hS (hmin s c) hr.minors hcs ⟨b, hb, hb'⟩ ht
        (Eliminator.caseFnType_congr hS.wf hS.ctxWF s c
          rfl rfl hP.params hP.inputs rfl hm' (hq' s c)).left), hq'⟩
  | skip _ _ _ _ _ _ _ _ _ _ _ _ _ hq =>
    cases hq
    exact .skip
  | leaf _ _ _ _ _ _ _ _ _ _ _ _ hd hq =>
    cases hd
    cases hq
    exact .leaf
  | input _ _ _ _ _ _ _ _ _ _ _ _ hd hq =>
    cases hd
    cases hq
    exact .input
  | @pi G I fr args ft fu fb fq _ ih n m Γ ι r ms cs d fd q Δ ps σ
      hS hI hr hms hcs hP hm hargs hΔ hσ he hw hd hq =>
    cases hd with
    | @pi _ d _ _ _ t u b ht _ hb =>
      cases hw with
      | pi ht₀ hb' =>
        cases hq with
        | pi hq =>
          let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{r.args.levels}.subst σ)
          have hti := ht₀.instLevel r.args.levels
          have ht' := hti.substitution hσ
          have hS' := hS.snoc (hr.args.inst hargs ht) ht'
          exact .pi (ih hS' hI (hr.wkN 1) (wkN Θ hms) (wkN Θ hcs)
            (hP.wkN (Θ := Θ)) (Defeq.motives_wkN (Θ := Θ) hm) (by simpa [hS.size] using hargs.lift)
            (hΔ.snoc ⟨_, ht₀⟩) (SubstEq.lift ⟨_, hti⟩ hσ) (Inductive.params_lift he)
            hb' hb (by simpa [Function.comp_def] using! hq))
  | @nested G I fr args pos s fls fps fas fis a b fqs fes κ₀ J fxs hfas hfes hJ hcheck hxs hrec ihs ihr
      n m Γ ι r ms cs d fd q Δ ps σ hS hI hr hms hcs hP hm hargs hΔ hσ he hw hd hq =>
    cases hd with
    | @nested _ _ κ fields t ds η fls ls fps ps₁ fas args₁ fis is hpos hl hp₁ ha₁ hi₁ =>
      cases hw with
      | nested hps₁ hw₁ hlevels _ =>
        cases hq with
        | @nested _ _ _ _ _ _ _ _ _ _ _ es ms₁ cs₁ qs₁ es₁ hq₁ he₁ =>
          have ⟨J', hJ', hI'⟩ := hS.env.block hpos
          have hsig := congrArg FEntry.sig (Option.some.inj (hJ.symm.trans hJ'))
          have hκ := Sig.inductive.inj hsig
          subst κ₀
          have hJJ := (FEntry.inductive.inj (Option.some.inj (hJ.symm.trans hJ'))).2
          have hJJ' : J = J' := eq_of_heq hJJ
          subst J
          have hB := (hS.wf.entryWF η).block
          have ⟨_, hls', hls⟩ := hr.args.instLevels hl
          let ls₁ := (fun i => (⟦ls i⟧ : Level ι.nlevels)){r.args.levels}
          let p₁ := Subst.comp ps₁{r.args.levels} σ
          let Θ (i : Fin κ.nnestables) := (E.get η).block.inputTele ls₁ p₁ i
          let liftField (i : Fin κ.nnestables) :=
            (args₁ i){r.args.levels}.subst (σ.liftN (κ.arity i))
          let liftElim (i : Fin κ.nnestables) := r.subst (Subst.wkN (κ.arity i))
          let xs (i : Fin κ.nnestables) := (liftField i).interpret E (liftElim i) (es₁ i)
          let r₁ := Eliminator.ofLiftings η ls₁ p₁ xs ⟨r.level, ms₁, cs₁, qs₁⟩
          have hp' (p : Fin κ.nparams) : E[Γ] ⊢ p₁ p : (E.get η).block.paramType ls₁ p₁ p := by
            simpa [ls₁, p₁] using! ((hps₁ p).instLevel r.args.levels).substitution hσ
          have hΔ' (i : Fin κ.nnestables) : E[Δ ++ (E.get η).block.inputTele (⟦ls ·⟧) ps₁ i] ⊢ ok :=
            (hB.inputTele i hps₁).appendCtxWF hΔ
          have hσ' i := hB.liftInput i hps₁ hσ
          have hΘ (i : Fin κ.nnestables) := hB.inputTele i hp'
          have hfparams := hr.args.instArgs hargs hp₁
          have hS' (i : Fin κ.nnestables) :
              Sem F
                (G ++ FCtx.instTele J'.inputs[i.cast J'.inputsSize.symm]
                  ((Array.ofFn fls).map (·{fr.args.levels}))
                  (fps.map fun x => x{fr.args.levels}.instFVars args) G.size)
                E (Γ ++ Θ i) := by
            have hd := (hI'.inputs i).instTele (by simp) hls' hfparams
            rw [hls] at hd
            exact hS.append (by simpa [hS.size, Θ, Inductive.inputTele, Fin.cast] using! hd) (hΘ i)
          have hq' (i : Fin κ.nnestables) :
              ChoiceEq E (Γ ++ Θ i) (liftElim i) (liftElim i) (liftField i) (liftField i) (es₁ i) (es₁ i) :=
            ihs i (hS' i) hI (hr.wkN _) (wkN (Θ i) hms) (wkN (Θ i) hcs)
              hP.wkN (Defeq.motives_wkN hm)
              (by simpa [hS.size] using hargs.liftN (κ.arity i))
              (hΔ' i) (hσ' i) (Inductive.params_lift he) (hw₁ i)
              (by simpa [Fin.cast] using! ha₁ i) (by simpa [Fin.cast, Function.comp_def] using! he₁ i)
          have hr' (i : Fin κ.nnestables) :
              PredicateEq E (Γ ++ Θ i) ((E.get η).block.inputLevels i){ls₁} (xs i) (xs i) := by
            have ⟨h, _⟩ := (hw₁ i).interpret (hq' i) hS.wf rfl (hΔ' i) (hS' i).ctxWF
              (Inductive.params_lift he) (Inductive.params_lift he) rfl rfl
              hP.wkN.params hP.wkN.inputs rfl (Defeq.motives_wkN hm) (hσ' i)
            rw [hlevels i, Level.inst_inst] at h
            exact h
          have hden (i : Fin κ.nnestables) : FLifting.Denotes E (fxs i) (xs i) := by
            have he := he₁ i
            simp only [Array.map_ofFn, Function.comp_def] at he
            have ⟨x, hx, hx'⟩ := (ha₁ i).interpret hS.env (hr.wkN (κ.arity i)) hI (hargs.liftN _) he
            have he := hxs i
            simp [Fin.cast, hS.size, hx] at he
            obtain rfl := he
            exact hx'
          have hden' := hr.ofLiftings hpos (by simp) hls' hfparams hden hq₁
          rw [hls] at hden'
          have ⟨hr₁, hm₁, hc₁, hq₂⟩ := ihr (r := r₁) hS hI'
            (by rw [hS.size]; exact hden') hms hcs ⟨hp', hr'⟩
          exact .nested hq' hr₁ hm₁ hc₁ hq₂

end Metalean.Checker.Fast

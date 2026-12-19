/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Infer

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} (F : FEnv) (ℓ : Nat) (hints : PArray Export.Hints)
  (accel : Accel F)

def TeleWFSpec (G : FCtx) (P : Level ℓ → Prop) (ts : FCtx) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃b : Nat⦄ ⦃Δ₀ : Ctx ζ ℓ n b⦄,
  Sem F G E Γ →
  FCtx.Denotes E ts Δ₀ →
  Metalean.TeleWF E P Γ Δ₀

def TeleEntriesSpec (G : FCtx) (Q : FLevel → Bool) (ts : FCtx) : Prop :=
  ∀ j : Fin ts.size,
  ∃ l, InferSpec F ℓ (G ++ ts.extract 0 j) ts[j] (.sort l) ∧ Q l = true

variable {F ℓ hints accel}

theorem TeleWFSpec.of {G : FCtx} {P : Level ℓ → Prop} {Q : FLevel → Bool}
    {ts : FCtx}
    (hQ : ∀ {l : FLevel} {l' : RawLevel ℓ}, FLevel.Denotes l l' → Q l = true → P ⟦l'⟧) :
    TeleEntriesSpec F ℓ G Q ts →
    TeleWFSpec F ℓ G P ts := by
  intro h ζ E _ _ _ _ hS hΔ₀
  induction hΔ₀ with
  | nil => exact .nil
  | @snoc ts₀ b Δ₀ ft t hΔ₀ ht ih =>
    have hpre : ∀ j, j ≤ ts₀.size → (ts₀.push ft).extract 0 j = ts₀.extract 0 j := by
      intro j hj
      rw [Array.extract_push_of_le hj]
    have h₀ : TeleEntriesSpec F ℓ G Q ts₀ := by
      intro j
      have ⟨l, hl, hQl⟩ := h ⟨j.val, by simp; omega⟩
      rw [hpre j.val j.isLt.le] at hl
      exact ⟨l, by simpa [Array.getElem_push_lt j.isLt] using hl, hQl⟩
    have hwf := ih h₀
    have ⟨l, hl, hQl⟩ := h ⟨ts₀.size, by simp⟩
    rw [hpre ts₀.size le_rfl, Array.extract_size, Fin.getElem_fin, Array.getElem_push_eq] at hl
    have ⟨_, .sort hl', hty⟩ := hl (hS.append hΔ₀ hwf) ht
    exact .snoc hwf ⟨_, hQ hl' hQl, hty⟩

variable (F ℓ hints accel)

def checkTeleEntries (G : FCtx) (Q : FLevel → Bool) (ts : FCtx) :
    CheckM F ℓ (PLift (TeleEntriesSpec F ℓ G Q ts)) :=
  Fin.sequenceM fun j : Fin ts.size => do
    let r ← inferSortedLevel F ℓ hints accel (G ++ ts.extract 0 j) ts[j]
    let hQ ← guardProof (Q r.val = true)
    pure ⟨r.val, r.property, hQ.down⟩

def checkTele (G : FCtx) (P : Level ℓ → Prop) (Q : FLevel → Bool)
    (hQ : ∀ {l : FLevel} {l' : RawLevel ℓ}, FLevel.Denotes l l' → Q l = true → P ⟦l'⟧)
    (ts : FCtx) : CheckM F ℓ (PLift (TeleWFSpec F ℓ G P ts)) := do
  let ⟨h⟩ ← checkTeleEntries F ℓ hints accel G Q ts
  pure ⟨TeleWFSpec.of hQ h⟩

theorem Inductive.paramVars_typed {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} {k : Nat}
    {Δ : Ctx ζ ι.nlevels ι.nparams (ι.nparams + k)} (hΓ : E[I.params] ⊢ ok)
    (p : Fin ι.nparams) :
    E[I.params ++ Δ] ⊢ (.var ⟨p.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + k)) :
      I.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) p := by
  have h : E[I.params] ⊢ Expr.var p : I.paramType Level.param Expr.var p := by
    rw [← Inductive.paramType_eq_get_subst]
    simpa [show (Expr.var : Subst ζ ι.nlevels ι.nparams ι.nparams) = Subst.id from rfl] using hΓ.var p
  simpa [Fin.castAdd, Fin.castLE] using h.wkN (Δ := Δ)

def OrdFieldsSpec (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fctor : FCtor) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I : Inductive ζ ι⦄ ⦃ctor₀ : Ctor ζ ι s c⦄,
  Sem F fI.params E I.params →
  FInductive.Denotes E fI I →
  FCtor.Denotes E fctor ctor₀ →
  ∀ f : Fin (ι.ctors s c).nfields,
  Metalean.FieldWF E I (I.params ++ ctor₀.ordinaryTeleAux f.val f.isLt.le) (ctor₀.ordinary f)

def checkOrdFields (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fctor : FCtor) (hord : fctor.ordinary.size = (ι.ctors s c).nfields) :
    CheckM F ι.nlevels (PLift (OrdFieldsSpec F ι fI s c fctor)) := do
  let checks ← Fin.sequenceM fun f : Fin (ι.ctors s c).nfields => do
    let fd := fctor.ordinary[f.cast hord.symm]
    let ht ← checkAgainst F ι.nlevels hints accel (fI.params ++ fctor.ordinaryTemplates f.val)
      fd.type (.sort fd.level)
    let hOK ← guardProof (fI.level.alwaysZero = true ∧ ι.isImpredicative ∨
      FLevel.leAt ι.nlevels fd.level fI.level = true)
    pure (PLift.up (And.intro ht.down hOK.down))
  pure ⟨by
    intro ζ E I ctor hS hI hc f
    induction f using WellFoundedLT.induction with
    | ind f ih =>
      have hwf := Ctor.wfOrdinaryTeleAux f.val f.isLt.le fun g => ih (g.castLE f.isLt.le) g.isLt
      have ⟨l, hl, he⟩ := (hc.ordinary f).level
      have ⟨ht, hok⟩ := checks.down f
      have hty := ht (hS.append (hc.ordinaryTele f.val f.isLt.le) hwf)
        (hc.ordinary f).type (.sort hl) ⟨_, .sortDF⟩
      refine ⟨he ▸ hty, ?_⟩
      have ⟨u, hu, hu'⟩ := hI.level
      rcases hok with ⟨hz, hi⟩ | hle
      · exact .inl ⟨hu'.symm.trans (hu.interp_eq_zero hz), hi⟩
      · right
        simpa [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hl, FLevel.toRaw_eq_some_iff.mpr hu,
          he, hu'] using hle⟩

def FCtor.ordinaryContext (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fctor : FCtor) : FCtx :=
  fI.params ++ fctor.ordinaryTemplates (ι.ctors s c).nfields

structure HeaderWF {ζ : Sigs} (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι) : Prop where
  params : E[I.params] ⊢ ok
  inputs : ∀ i, Metalean.TeleWF E (fun _ => True) I.params (I.inputs i)
  indices : ∀ t, Metalean.TeleWF E (fun _ => True) I.params (I.indices t)

def RecFieldSpec (ι : IndSig) (fI : FInductive) (G : FCtx) (ffd : FRecField) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I : Inductive ζ ι⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ι.nlevels 0 n⦄
    ⦃ps : Subst ζ ι.nlevels ι.nparams n⦄ ⦃d : FieldSig ι.toIndArity⦄
    ⦃fd₀ : RecField ζ ι.nlevels n d⦄,
  Sem F G E Γ →
  FInductive.Denotes E fI I →
  HeaderWF E I →
  ArgsDenote E (FExpr.fvars 0 ι.nparams) ps →
  (∀ p, E[Γ] ⊢ ps p : I.paramType Level.param ps p) →
  FRecField.Denotes E ffd fd₀ →
  Metalean.RecFieldWF E I Γ ps fd₀

partial def checkRecField (ι : IndSig) (fI : FBlock ι) (G : FCtx) :
    (fd : FRecField) → CheckM F ι.nlevels (PLift (RecFieldSpec F ι fI G fd))
  | .const t u => do
    let ⟨ht⟩ ← checkAgainst F ι.nlevels hints accel G t (.sort u)
    pure ⟨fun {_ _ _ _ _ _ _ _} hS _ _ _ _ (.const hd hl) =>
      .const (ht hS hd (.sort hl) ⟨_, .sortDF⟩)⟩
  | .pi t u b => do
    let ⟨ht⟩ ← checkAgainst F ι.nlevels hints accel G t (.sort u)
    let ⟨hb⟩ ← checkRecField ι fI (G.push t) b
    pure ⟨by
      intro ζ E I n Γ ps d fd hS hI hH hpd hpt hfd
      have .pi (t := a) htd hu hbd := hfd
      have hty := ht hS htd (.sort hu) ⟨_, .sortDF⟩
      exact .pi hty (hb (hS.snoc htd hty) hI hH (hpd.wkN 1)
        (Defeq.params_wkN (Θ := .snoc .nil a) hpt) hbd)⟩
  | .leaf s is => do
    let ⟨hs⟩ ← guardProof (s < ι.nsorts)
    let ⟨hi⟩ ← guardProof (is.size = ι.nindices ⟨s, hs⟩)
    let ⟨hidx⟩ ← checkIdx F ι.nlevels hints accel G ι fI ⟨s, hs⟩
      (FLevel.params ι.nlevels) (FExpr.fvars 0 ι.nparams) is hi
    pure ⟨by
      intro ζ E I n Γ ps d fd hS hI hH hpd hpt hfd
      cases hfd with
      | leaf his =>
        exact .leaf (hidx (by simp) hS hI (hH.indices _) FLevel.denotes_params hpd hpt his)⟩
  | .input i xs => do
    let ⟨hi⟩ ← guardProof (i < ι.nnestables)
    let k : Fin ι.nnestables := ⟨i, hi⟩
    let ⟨hx⟩ ← guardProof (xs.size = ι.arity k)
    let hxs ← Fin.sequenceM fun j : Fin (ι.arity k) =>
      checkAgainst F ι.nlevels hints accel G xs[j.cast hx.symm]
        (fI.inputs[k.cast fI.inputsSize.symm][j.cast (fI.inputSize k).symm].instFVars
          (FExpr.fvars 0 ι.nparams ++ xs.extract 0 j))
    have hxs := hxs.down
    pure ⟨by
      intro ζ E I n Γ ps d fd hS hI hH hpd hpt hfd
      cases hfd with
      | @input _ k' _ xs' hxd =>
        have hσ : E[Γ] ⊢ ps ⊣ I.params := by
          simpa using (Inductive.paramSubstEq hpt).left
        have ht := CheckSpec.fixArgs hS (I.inputType Level.param ps k' xs') hxd
          (fun j => by
            have h := (hI.inputs k').entry (Nat.le_add_right _ _)
              (Nat.add_lt_add_left j.isLt _)
            simp only [Nat.add_sub_cancel_left] at h
            rw [Inductive.inputType, Ctx.proj_eq_entry, Expr.instL_param]
            exact h.instFVars (hpd.append (hxd.extract j.val j.isLt.le)))
          (fun j hys => by
            have h := (hH.inputs k').entry_isType j hσ
              (by simpa [Inductive.inputType, Ctx.proj_eq_entry] using hys)
            simpa [Inductive.inputType, Ctx.proj_eq_entry] using h)
          hxs
        exact .input ht⟩
  | .nested pos s ls ps as is => do
    let ⟨.inductive κ J, hJ⟩ ← Option.attach F[pos]? | failure
    let ⟨hs⟩ ← guardProof (s < κ.nsorts)
    let ⟨ha⟩ ← guardProof (as.size = κ.nnestables)
    let ⟨hi⟩ ← guardProof (is.size = κ.nindices ⟨s, hs⟩)
    let ⟨hp⟩ ← checkParams F ι.nlevels hints accel G κ J ls ps
    let hargs ← Fin.sequenceM fun i : Fin κ.nnestables => do
      let fd := as[i.cast ha.symm]
      let Δ := FCtx.instTele J.inputs[i.cast J.inputsSize.symm] ls ps G.size
      let h ← checkRecField ι fI (G ++ Δ) fd
      let ⟨l, hl⟩ ← Option.attach (fd.level F fI (FLevel.params ι.nlevels))
      let he ← isDefEqLevel ι.nlevels l J.inputLevels[i.cast J.inputLevelsSize.symm]{ls}
      pure ⟨show RecFieldSpec F ι fI (G ++ Δ) fd ∧
        ∃ l, fd.level F fI (FLevel.params ι.nlevels) = some l ∧
          LevelEqSpec ι.nlevels l J.inputLevels[i.cast J.inputLevelsSize.symm]{ls} from
        ⟨h.down, l, hl, he.down⟩⟩
    let ⟨hidx⟩ ← checkIdx F ι.nlevels hints accel G κ J ⟨s, hs⟩ ls ps is hi
    pure ⟨by
      intro ζ E I n Γ σ d fd hS hI hH hpd hpt hfd
      have hn := hS.size
      subst n
      cases hfd with
      | @nested _ _ κ' fields t ds η fls ls' fps ps' fas as' fis is' hη hl hd hda hdi =>
        have ⟨η₀, hη₀, hJd⟩ := hS.env.inductive hJ
        cases hη.symm.trans hη₀
        have hB := (hS.wf.entryWF η).block
        have hls : (Array.ofFn fls).size = κ'.nlevels := Array.size_ofFn
        have hld (p : Fin κ'.nlevels) :
            FLevel.Denotes ((Array.ofFn fls)[p.val]'(hls.symm ▸ p.isLt)) (ls' p) := by
          simpa using hl p
        have hyt := hp hls hS hJd hB hld hd
        have hzt := hidx hls hS hJd (hB.indices t) hld hd hyt hdi
        let us : Fin κ'.nlevels → Level ι.nlevels := (⟦ls' ·⟧)
        have hfields (i : Fin κ'.nnestables) :
            Metalean.RecFieldWF E I (Γ ++ (E.get η).block.inputTele us ps' i)
              (σ.comp (Subst.wkN (κ'.arity i))) (as' i) ∧
            (as' i).level E I Level.param = ((E.get η).block.inputLevels i){us} := by
          have ⟨hf, l, he, hlv⟩ := hargs.down i
          have hΔ := (hJd.inputs i).instTele hls hld hd
          have hS' := hS.append hΔ (hB.inputTele i hyt)
          have hd' : FRecField.Denotes E (Array.ofFn fas)[i.cast ha.symm] (as' i) := by
            simpa using hda i
          have hwf := hf hS' hI hH (hpd.wkN _) (Defeq.params_wkN hpt) hd'
          have ⟨_, u, hfl, hlu, hu⟩ := (hda i).level hS.env hI
          have ⟨v, hlv', hv⟩ := hJd.inputLevels i
          have hlo := (by simpa using he : (fas i).level F fI (FLevel.params ι.nlevels) = some l)
          obtain rfl := Option.some.inj (hlo.symm.trans hfl)
          exact ⟨hwf, hu.symm.trans ((hlv hlu (hlv'.inst hls hld)).trans (by rw [Level.mk_inst, hv]))⟩
        exact .nested hyt (fun i => (hfields i).1) (fun i => (hfields i).2) hzt⟩

def CtorDeclSpec (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fctor : FCtor) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I : Inductive ζ ι⦄ ⦃ctor₀ : Ctor ζ ι s c⦄,
  Sem F fI.params E I.params →
  FInductive.Denotes E fI I →
  HeaderWF E I →
  FCtor.Denotes E fctor ctor₀ →
  Metalean.CtorWF E I ctor₀

def checkCtorDecl (ι : IndSig) (fI : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    CheckM F ι.nlevels (PLift (CtorDeclSpec F ι fI s c (fI.ctor s c))) := do
  let fctor := fI.ctor s c
  have shape := fI.arity s c
  let ⟨hord⟩ ← checkOrdFields F hints accel ι fI s c fctor shape.ordinary
  let hrec ← Fin.sequenceM fun j : Fin (ι.ctors s c).nrecFields => do
    let fd := fctor.recursive[j.cast shape.recursive.symm]
    let h ← checkRecField F hints accel ι fI (fctor.ordinaryContext ι fI s c) fd
    let ⟨l, hl⟩ ← Option.attach (fd.level F fI (FLevel.params ι.nlevels))
    let hOK ← guardProof (fI.level.alwaysZero = true ∧ ι.isImpredicative ∨
      FLevel.leAt ι.nlevels l fI.level = true)
    pure ⟨show RecFieldSpec F ι fI (fctor.ordinaryContext ι fI s c) fd ∧
      ∃ l, fd.level F fI (FLevel.params ι.nlevels) = some l ∧
        (fI.level.alwaysZero = true ∧ ι.isImpredicative ∨ FLevel.leAt ι.nlevels l fI.level = true) from
      ⟨h.down, l, hl, hOK.down⟩⟩
  have hrec := hrec.down
  let ⟨htgt⟩ ← checkIdx F ι.nlevels hints accel (fctor.ordinaryContext ι fI s c) ι fI s
    (FLevel.params ι.nlevels) (FExpr.fvars 0 ι.nparams) fctor.targetIndices shape.target
  pure ⟨fun {_ E I ctor} hS hI hH hc => by
    have hfields := hord hS hI hc
    have hwf : Metalean.TeleWF _ _ _ ctor.ordinaryTele :=
      Ctor.wfOrdinaryTeleAux (ι.ctors s c).nfields le_rfl fun f => hfields (f.castLE le_rfl)
    have hS' := hS.append (hc.ordinaryTele (ι.ctors s c).nfields le_rfl) hwf
    have hrfWF := fun r => (hrec r).1 hS'
      hI hH (ArgsDenote.params (by omega)) (Inductive.paramVars_typed hH.params) (hc.recursive r)
    have hisT := htgt (ls' := fun i => RawLevel.param i) (by simp) hS' hI (hH.indices s)
      (fun i => FLevel.denotes_params i) (ArgsDenote.params (by omega))
      (fun p => Inductive.paramVars_typed hH.params p) hc.targetIndices
    have hlevels r : I.LevelOK ((ctor.recursive r).level E I Level.param) := by
      have ⟨l, hl, hok⟩ := (hrec r).2
      have ⟨_, _, hfl, hld, he⟩ := (hc.recursive r).level hS.env hI
      obtain rfl := Option.some.inj (hl.symm.trans hfl)
      have ⟨_, hu, hu'⟩ := hI.level
      rcases hok with ⟨hz, hi⟩ | hle
      · exact .inl ⟨hu'.symm.trans (hu.interp_eq_zero hz), hi⟩
      · right
        simpa [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hld, FLevel.toRaw_eq_some_iff.mpr hu,
          he, hu'] using hle
    exact ⟨hfields, hrfWF, hlevels, hisT⟩⟩

def InductiveWFSpec (ι : IndSig) (fI : FInductive) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I₀ : Inductive ζ ι⦄,
  FEnv.Denotes F E →
  EnvWF E →
  FInductive.Denotes E fI I₀ →
  Metalean.InductiveWF E I₀

def checkInductive (ι : IndSig) (fI : FBlock ι) :
    CheckM F ι.nlevels (PLift (InductiveWFSpec F ι fI)) := do
  let ⟨u, hu⟩ ← checkLevel ι.nlevels fI.level
  let ⟨hflags⟩ ← guardProof (ι.FlagsWF ⟦u⟧)
  let ⟨hparams⟩ ← checkTele F ι.nlevels hints accel #[] (fun _ => True) (fun _ => true)
    (fun _ _ => trivial) fI.params
  let hinputs ← Fin.sequenceM fun i : Fin ι.nnestables =>
    checkTele F ι.nlevels hints accel fI.params (fun _ => True) (fun _ => true)
      (fun _ _ => trivial) fI.inputs[i.cast fI.inputsSize.symm]
  let hindices ← Fin.sequenceM fun t : Fin ι.nsorts =>
    checkTele F ι.nlevels hints accel fI.params (fun _ => True) (fun _ => true)
      (fun _ _ => trivial) fI.indices[t.cast fI.indicesSize.symm]
  let ⟨hctors⟩ ← Fin.sequenceM fun t => Fin.sequenceM (checkCtorDecl F hints accel ι fI t)
  pure ⟨fun {ζ E I₀} hF hE hI₀ => by
    have hSnil := Sem.nil (ℓ := ι.nlevels) hF hE
    have hwfp := hparams hSnil hI₀.params
    have hSp : Sem F fI.params E I₀.params := by
      simpa using hSnil.append hI₀.params hwfp
    have hH : HeaderWF E I₀ := ⟨hSp.ctxWF,
      fun i => hinputs.down i hSp (hI₀.inputs i),
      fun t => hindices.down t hSp (hI₀.indices t)⟩
    have ⟨_, hl, he⟩ := hI₀.level
    have h : ι.FlagsWF I₀.level := by rwa [← he, hl.unique hu]
    exact ⟨h, hwfp, hH.inputs, hH.indices, fun t c => hctors t c hSp hI₀ hH (hI₀.ctors t c)⟩⟩

end Metalean.Checker.Fast

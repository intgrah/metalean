/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Infer
public import Metalean.Checker.Fast.WF
public import Metalean.Level.Quot.Order
public import Metalean.Typing.Inductive
import Metalean.Typing.Env
import Metalean.Typing.Telescope
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} (F : FEnv) (ℓ : Nat) (hints : PArray Export.Hints)
  (accel : Accel F)

def TeleWFSpec (G : FCtx) (P : Level ℓ → Prop) (ts : FCtx) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃b : Nat⦄ ⦃Δ₀ : Ctx ζ ℓ n b⦄,
  Sem F G E Γ →
  FCtx.Denotes E ts Δ₀ →
  ∃ Δ : Ctx ζ ℓ n b, FCtx.Denotes E ts Δ ∧ Metalean.TeleWF E P Γ Δ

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
  | nil => exact ⟨.nil, .nil, .nil⟩
  | @snoc ts₀ b Δ₀ ft t hΔ₀ ht ih =>
    have hpre : ∀ j, j ≤ ts₀.size → (ts₀.push ft).extract 0 j = ts₀.extract 0 j := by
      intro j hj
      rw [Array.extract_push_of_le hj]
    have h₀ : TeleEntriesSpec F ℓ G Q ts₀ := by
      intro j
      have ⟨l, hl, hQl⟩ := h ⟨j.val, by simp; omega⟩
      rw [hpre j.val j.isLt.le] at hl
      exact ⟨l, by simpa [Array.getElem_push_lt j.isLt] using hl, hQl⟩
    have ⟨Δ, hΔ, hwf⟩ := ih h₀
    have ⟨l, hl, hQl⟩ := h ⟨ts₀.size, by simp⟩
    rw [hpre ts₀.size le_rfl, Array.extract_size] at hl
    have ⟨t', _, ht', .sort hl', hty⟩ := hl (hS.append hΔ hwf) (by simpa using ht)
    exact ⟨Δ.snoc t', hΔ.snoc (by simpa using ht'), .snoc hwf ⟨_, hQ hl' hQl, hty⟩⟩

variable (F ℓ hints accel)

def checkTeleEntries (G : FCtx) (Q : FLevel → Bool) (ts : FCtx) :
    CheckM F ℓ (PLift (TeleEntriesSpec F ℓ G Q ts)) :=
  Fin.sequenceM fun j : Fin ts.size => do
    let r ← inferSortedLevel F ℓ hints accel (G ++ ts.extract 0 j) ts[j]
    let hQ ← guardProofOr (Q r.val = true) (Failure.reject .fieldLevel)
    pure ⟨r.val, r.property, hQ.down⟩

def checkTele (G : FCtx) (P : Level ℓ → Prop) (Q : FLevel → Bool)
    (hQ : ∀ {l : FLevel} {l' : RawLevel ℓ}, FLevel.Denotes l l' → Q l = true → P ⟦l'⟧)
    (ts : FCtx) : CheckM F ℓ (PLift (TeleWFSpec F ℓ G P ts)) := do
  let ⟨h⟩ ← checkTeleEntries F ℓ hints accel G Q ts
  pure ⟨TeleWFSpec.of hQ h⟩

theorem Ctor.ordinaryTeleAux_congr {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ctor₁ ctor₂ : Ctor ζ ι s c} (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields)
    (h : ∀ f : Fin (ι.ctors s c).nfields, f.val < count → ctor₁.ordinary f = ctor₂.ordinary f) :
    ctor₁.ordinaryTeleAux count hcount = ctor₂.ordinaryTeleAux count hcount := by
  apply congrArg Ctx.ofEntries
  funext f
  exact congrArg Field.type (h (f.castLE hcount) f.isLt)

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
    (fctor : FCtor) (count : Nat) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I : Inductive ζ ι⦄ ⦃ctor₀ : Ctor ζ ι s c⦄,
  Sem F fI.params E I.params →
  FInductive.Denotes E fI I →
  FCtor.Denotes E fctor ctor₀ →
  ∃ ctor : Ctor ζ ι s c, FCtor.Denotes E fctor ctor ∧
    ∀ f : Fin (ι.ctors s c).nfields, f.val < count →
    Metalean.FieldWF E I (I.params ++ ctor.ordinaryTeleAux f.val f.isLt.le) (ctor.ordinary f)

def checkOrdFields (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fctor : FCtor) (hord : fctor.ordinary.size = (ι.ctors s c).nfields) :
    CheckM F ι.nlevels (PLift (OrdFieldsSpec F ι fI s c fctor (ι.ctors s c).nfields)) := do
  let checks ← Fin.sequenceM fun f : Fin (ι.ctors s c).nfields => do
    let fd := fctor.ordinary[f.cast hord.symm]
    let ht ← checkAgainst F ι.nlevels hints accel (fI.params ++ fctor.ordinaryTemplates f.val)
      fd.type (.sort fd.level)
    let hOK ← guardProofOr (fI.level.alwaysZero = true ∨
      FLevel.leAt ι.nlevels fd.level fI.level = true) (Failure.reject .fieldLevel)
    pure (PLift.up (And.intro ht.down hOK.down))
  pure ⟨by
    suffices h : ∀ count, count ≤ (ι.ctors s c).nfields → OrdFieldsSpec F ι fI s c fctor count from
      h _ le_rfl
    intro count
    induction count with
    | zero => exact fun _ {_ _ _ _} _ _ hc => ⟨_, hc, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ count ih =>
      intro hcount ζ E I ctor₀ hS hI hc₀
      let i : Fin (ι.ctors s c).nfields := ⟨count, hcount⟩
      have ⟨ctor, hc, hf⟩ := ih i.isLt.le hS hI hc₀
      have hwf := Ctor.wfOrdinaryTeleAux count i.isLt.le fun g => hf (g.castLE i.isLt.le) g.isLt
      have ⟨l, hl, _⟩ := (hc.ordinary i).level
      have ⟨ht, hOK⟩ := checks.down i
      have ⟨e, he, hty⟩ := ht.at (hS.append (hc.ordinaryTele count i.isLt.le) hwf)
        (hc.ordinary i).type (.sort hl) ⟨_, .sortDF⟩
      let ctor' := { ctor with ordinary := Function.update ctor.ordinary i ⟨e, ⟦l⟧⟩ }
      have htele (k : Nat) (hk : k ≤ count) :
          ctor'.ordinaryTeleAux k (by omega) = ctor.ordinaryTeleAux k (by omega) :=
        Ctor.ordinaryTeleAux_congr k _ fun f hfk =>
          Function.update_of_ne (show f ≠ i from Fin.ne_of_val_ne (by simp [i]; omega)) _ _
      refine ⟨ctor', ⟨hord, ?_, hc.recursiveSize, hc.recursive, hc.targetIndices⟩, ?_⟩
      · intro f
        by_cases h : f = i
        · subst f
          simp only [ctor', Function.update_self]
          exact ⟨he, l, hl, rfl⟩
        · simpa [ctor', h] using hc.ordinary f
      · intro f hfl
        by_cases h : f = i
        · subst f
          rw [htele i.val le_rfl]
          simp only [ctor', Function.update_self]
          refine ⟨hty, ?_⟩
          have ⟨u, hu, he⟩ := hI.level
          rcases hOK with hz | hle
          · exact .inl (he.symm.trans (hu.interp_eq_zero hz))
          · right
            simpa [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hl, FLevel.toRaw_eq_some_iff.mpr hu,
              he] using hle
        · have hlt : f.val < count := by
            have : f.val ≠ count := fun he => h (Fin.ext he)
            omega
          rw [htele f.val hlt.le]
          simpa [ctor', h] using hf f hlt⟩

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
  ∃ fd : RecField ζ ι.nlevels n d,
    FRecField.Denotes E ffd fd ∧ Metalean.RecFieldWF E I Γ ps fd

partial def checkRecField (ι : IndSig) (fI : FBlock ι) (G : FCtx) :
    (fd : FRecField) → CheckM F ι.nlevels (PLift (RecFieldSpec F ι fI G fd))
  | .const t u => do
    let ⟨ht⟩ ← checkAgainst F ι.nlevels hints accel G t (.sort u)
    pure ⟨fun {_ _ _ _ _ _ _ _} hS _ _ _ _ (.const hd hl) =>
      have ⟨_, hd', ht'⟩ := ht.at hS hd (.sort hl) ⟨_, .sortDF⟩
      ⟨_, .const hd' hl, .const ht'⟩⟩
  | .pi t u b => do
    let ⟨ht⟩ ← checkAgainst F ι.nlevels hints accel G t (.sort u)
    let ⟨hb⟩ ← checkRecField ι fI (G.push t) b
    pure ⟨by
      intro ζ E I n Γ ps d fd hS hI hH hpd hpt hfd
      have .pi htd hu hbd := hfd
      have ⟨t', htd', hty⟩ := ht.at hS htd (.sort hu) ⟨_, .sortDF⟩
      have ⟨_, hbd', hbt⟩ := hb (hS.snoc htd' hty) hI hH (hpd.wkN 1)
        (Defeq.params_wkN (Θ := .snoc .nil t') hpt) hbd
      exact ⟨_, .pi htd' hu hbd', .pi hty hbt⟩⟩
  | .leaf s is => do
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
    let ⟨hi⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
    let ⟨hidx⟩ ← checkIdx F ι.nlevels hints accel G ι fI ⟨s, hs⟩
      (FLevel.params ι.nlevels) (FExpr.fvars 0 ι.nparams) is hi
    pure ⟨by
      intro ζ E I n Γ ps d fd hS hI hH hpd hpt hfd
      cases hfd with
      | leaf his =>
        have ⟨_, hid, hit⟩ := hidx (by simp) hS hI (hH.indices _) FLevel.denotes_params hpd hpt his
        exact ⟨_, .leaf hid, .leaf hit⟩⟩
  | .input i xs => do
    let ⟨hi⟩ ← guardProofOr (i < ι.nnestables) (.reject .shape)
    let k : Fin ι.nnestables := ⟨i, hi⟩
    let ⟨hx⟩ ← guardProofOr (xs.size = ι.arity k) (.reject .arity)
    let hxs ← Fin.sequenceM fun j : Fin (ι.arity k) =>
      checkAgainst F ι.nlevels hints accel G xs[j.cast hx.symm]
        (fI.inputs[k.cast fI.inputsSize.symm][j.cast (fI.inputSize k).symm].instFVars
          (FExpr.fvars 0 ι.nparams ++ xs.extract 0 j))
    have hxs := hxs.down
    pure ⟨by
      intro ζ E I n Γ ps d fd hS hI hH hpd hpt hfd
      cases hfd with
      | @input _ k' _ _ hxd =>
        have hσ : E[Γ] ⊢ ps ⊣ I.params := by
          simpa using (Inductive.paramSubstEq hpt).left
        have ⟨_, hargs, ht⟩ := CheckSpec.fixArgs hS (I.inputType Level.param ps k') hxd
          (fun _ hy j => by
            have h := (hI.inputs k').entry (Nat.le_add_right _ _)
              (Nat.add_lt_add_left j.isLt _)
            simp only [Nat.add_sub_cancel_left] at h
            rw [Inductive.inputType, Ctx.proj_eq_entry, Expr.instL_param]
            exact h.instFVars (hpd.append (hy.extract j.val j.isLt.le)))
          (fun ys j hys => by
            have h := (hH.inputs k').entry_isType j hσ
              (by simpa [Inductive.inputType, Ctx.proj_eq_entry] using hys)
            simpa [Inductive.inputType, Ctx.proj_eq_entry] using h)
          hxs
        exact ⟨_, .input hargs, .input ht⟩⟩
  | .nested pos s ls ps as is => do
    let ⟨.inductive κ J, hJ⟩ ← requireSome (.reject .shape) F[pos]? | throw (.reject .shape)
    let ⟨hs⟩ ← guardProofOr (s < κ.nsorts) (.reject .shape)
    let ⟨ha⟩ ← guardProofOr (as.size = κ.nnestables) (.reject .arity)
    let ⟨hi⟩ ← guardProofOr (is.size = κ.nindices ⟨s, hs⟩) (.reject .arity)
    let ⟨hp⟩ ← checkParams F ι.nlevels hints accel G κ J ls ps
    let hargs ← Fin.sequenceM fun i : Fin κ.nnestables => do
      let fd := as[i.cast ha.symm]
      let Δ := FCtx.instTele J.inputs[i.cast J.inputsSize.symm] ls ps G.size
      let h ← checkRecField ι fI (G ++ Δ) fd
      let ⟨l, hl⟩ ← requireSome (.reject .shape) (fd.level F fI (FLevel.params ι.nlevels))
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
        have ⟨ys, hyd, hyt⟩ := hp hls hS hJd hB hld hd
        have ⟨zs, hzd, hzt⟩ := hidx hls hS hJd (hB.indices t) hld hyd hyt hdi
        let us : Fin κ'.nlevels → Level ι.nlevels := (⟦ls' ·⟧)
        have hfields (i : Fin κ'.nnestables) :
            ∃ b : RecField ζ ι.nlevels (G.size + κ'.arity i) (ds i), FRecField.Denotes E (fas i) b ∧
              Metalean.RecFieldWF E I (Γ ++ (E.get η).block.inputTele us ys i)
                (σ.comp (Subst.wkN (κ'.arity i))) b ∧
              b.level E I Level.param = ((E.get η).block.inputLevels i){us} := by
          have ⟨hf, l, he, hlv⟩ := hargs.down i
          have hΔ := (hJd.inputs i).instTele hls hld hyd
          have hS' := hS.append hΔ (hB.inputTele i hyt)
          have hd' : FRecField.Denotes E (Array.ofFn fas)[i.cast ha.symm] (as' i) := by
            simpa using hda i
          have ⟨b, hb, hwf⟩ := hf hS' hI hH (hpd.wkN _) (Defeq.params_wkN hpt) hd'
          have hb' : FRecField.Denotes E (fas i) b := by simpa using hb
          have ⟨_, u, hfl, hlu, hu⟩ := hb'.level hS.env hI
          have ⟨v, hlv', hv⟩ := hJd.inputLevels i
          have hlo := (by simpa using he : (fas i).level F fI (FLevel.params ι.nlevels) = some l)
          obtain rfl := Option.some.inj (hlo.symm.trans hfl)
          exact ⟨b, hb', hwf, hu.symm.trans ((hlv hlu (hlv'.inst hls hld)).trans (by rw [Level.mk_inst, hv]))⟩
        choose bs hbs hbwf hbl using hfields
        exact ⟨_, .nested hη hl hyd hbs hzd, .nested hyt hbwf hbl hzt⟩⟩

def CtorDeclSpec (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fctor : FCtor) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I : Inductive ζ ι⦄ ⦃ctor₀ : Ctor ζ ι s c⦄,
  Sem F fI.params E I.params →
  FInductive.Denotes E fI I →
  HeaderWF E I →
  FCtor.Denotes E fctor ctor₀ →
  ∃ ctor : Ctor ζ ι s c, FCtor.Denotes E fctor ctor ∧ Metalean.CtorWF E I ctor

def checkCtorDecl (ι : IndSig) (fI : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    CheckM F ι.nlevels (PLift (CtorDeclSpec F ι fI s c (fI.ctor s c))) := do
  let fctor := fI.ctor s c
  have shape := fI.arity s c
  let ⟨hord⟩ ← checkOrdFields F hints accel ι fI s c fctor shape.ordinary
  let hrec ← Fin.sequenceM fun j : Fin (ι.ctors s c).nrecFields => do
    let fd := fctor.recursive[j.cast shape.recursive.symm]
    let h ← checkRecField F hints accel ι fI (fctor.ordinaryContext ι fI s c) fd
    let ⟨l, hl⟩ ← requireSome (.reject .shape) (fd.level F fI (FLevel.params ι.nlevels))
    let hOK ← guardProofOr (fI.level.alwaysZero = true ∨
      FLevel.leAt ι.nlevels l fI.level = true) (Failure.reject .fieldLevel)
    pure ⟨show RecFieldSpec F ι fI (fctor.ordinaryContext ι fI s c) fd ∧
      ∃ l, fd.level F fI (FLevel.params ι.nlevels) = some l ∧
        (fI.level.alwaysZero = true ∨ FLevel.leAt ι.nlevels l fI.level = true) from
      ⟨h.down, l, hl, hOK.down⟩⟩
  have hrec := hrec.down
  let ⟨htgt⟩ ← checkIdx F ι.nlevels hints accel (fctor.ordinaryContext ι fI s c) ι fI s
    (FLevel.params ι.nlevels) (FExpr.fvars 0 ι.nparams) fctor.targetIndices shape.target
  pure ⟨fun {_ E I _} hS hI hH hc₀ => by
    have ⟨ctor, hc, hpre⟩ := hord hS hI hc₀
    have hfields := fun f => hpre f f.isLt
    have hwf : Metalean.TeleWF _ _ _ ctor.ordinaryTele :=
      Ctor.wfOrdinaryTeleAux (ι.ctors s c).nfields le_rfl fun f => hfields (f.castLE le_rfl)
    choose rfs hrfD hrfWF using fun r => (hrec r).1
      (hS.append (hc.ordinaryTele (ι.ctors s c).nfields le_rfl) hwf)
      hI hH (ArgsDenote.params (by omega)) (Inductive.paramVars_typed hH.params) (hc.recursive r)
    have ⟨is', hisD, hisT⟩ := htgt (ls' := fun i => RawLevel.param i) (by simp)
      (hS.append (hc.ordinaryTele (ι.ctors s c).nfields le_rfl) hwf) hI (hH.indices s)
      (fun i => FLevel.denotes_params i) (ArgsDenote.params (by omega))
      (fun p => Inductive.paramVars_typed hH.params p) hc.targetIndices
    have hlevels r : I.LevelOK ((rfs r).level E I Level.param) := by
      have ⟨l, hl, hok⟩ := (hrec r).2
      have ⟨_, _, hfl, hld, he⟩ := (hrfD r).level hS.env hI
      obtain rfl := Option.some.inj (hl.symm.trans hfl)
      have ⟨_, hu, hu'⟩ := hI.level
      rcases hok with hz | hle
      · exact .inl (hu'.symm.trans (hu.interp_eq_zero hz))
      · right
        simpa [FLevel.leAt, FLevel.toRaw_eq_some_iff.mpr hld, FLevel.toRaw_eq_some_iff.mpr hu,
          he, hu'] using hle
    exact ⟨{ ctor with recursive := rfs, targetIndices := is' },
      ⟨hc.ordinarySize, hc.ordinary, hc.recursiveSize, hrfD, hisD⟩,
      ⟨hfields, hrfWF, hlevels, hisT⟩⟩⟩

def InductiveWFSpec (ι : IndSig) (fI : FInductive) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃I₀ : Inductive ζ ι⦄,
  FEnv.Denotes F E →
  EnvWF E →
  FInductive.Denotes E fI I₀ →
  ∃ I : Inductive ζ ι, FInductive.Denotes E fI I ∧ Metalean.InductiveWF E I

def checkInductive (ι : IndSig) (fI : FBlock ι) :
    CheckM F ι.nlevels (PLift (InductiveWFSpec F ι fI)) := do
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
    have ⟨Δp, hΔp, hwfp⟩ := hparams hSnil hI₀.params
    have hSp : Sem F fI.params E Δp := by
      simpa using hSnil.append hΔp hwfp
    choose Δa hΔa hwfa using fun i => hinputs.down i hSp (hI₀.inputs i)
    choose Δi hΔi hwfi using fun t => hindices.down t hSp (hI₀.indices t)
    let I₁ := { I₀ with params := Δp, inputs := Δa, indices := Δi }
    have hI₁ : FInductive.Denotes E fI I₁ :=
      { hI₀ with params := hΔp, inputs := hΔa, indices := hΔi }
    have hH : HeaderWF E I₁ := ⟨hSp.ctxWF, hwfa, hwfi⟩
    choose cs hcsD hcsWF using fun t c => hctors t c hSp hI₁ hH (hI₀.ctors t c)
    let I₂ := { I₁ with ctors := cs }
    have hlevel {n : Nat} {d : FieldSig ι.toIndArity} (fd : RecField ζ ι.nlevels n d) :
        fd.level E I₂ Level.param = fd.level E I₁ Level.param := by
      induction fd with
      | const | leaf | input | nested => rfl
      | pi _ u _ ih => exact congrArg (Level.imax u) ih
    have hfield {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {ps : Subst ζ ι.nlevels ι.nparams n}
        {d : FieldSig ι.toIndArity} {fd : RecField ζ ι.nlevels n d}
        (h : Metalean.RecFieldWF E I₁ Γ ps fd) : Metalean.RecFieldWF E I₂ Γ ps fd := by
      induction h with
      | const ht => exact .const ht
      | pi ht _ ih => exact .pi ht ih
      | leaf hi => exact .leaf hi
      | input hx => exact .input hx
      | @nested _ _ _ _ _ _ _ _ args _ _ _ hp _ hl hi ih =>
        exact .nested hp ih (fun i => (hlevel (args i)).trans (hl i)) hi
    have hctors' t c : Metalean.CtorWF E I₂ (I₂.ctors t c) := by
      have hwf := hcsWF t c
      have hlevels j : I₂.LevelOK (((I₂.ctors t c).recursive j).level E I₂ Level.param) := by
        rw [hlevel]
        exact hwf.levelOK j
      exact ⟨fun f => ⟨(hwf.ordinary f).typeExact, (hwf.ordinary f).levelOK⟩,
        fun j => hfield (hwf.recursive j), hlevels, hwf.targetIndices⟩
    exact ⟨I₂, { hI₁ with ctors := hcsD }, ⟨hwfp, hwfa, hwfi, hctors'⟩⟩⟩

end Metalean.Checker.Fast

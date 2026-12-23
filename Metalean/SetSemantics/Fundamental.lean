/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment

public section

universe u

namespace Metalean.SetSemantics

open ZFSet Inductive

variable {ζ : Sigs}
variable {E : Env ζ} (m : Env.Model.{u} E)
  (hsep : ∀ (η : Head ζ .init_quot) (l : Level 0), EqualitySeparates fun b x y =>
    (m.interp.get (E.get η).eqHead (fun _ => l)).block ![b, x] (fun i => i.elim0) ⟨0, ![y]⟩)

theorem var : modelRule% (model m.interp E) var :=
  fun {n Γ v _} _ _ => by
    intro γ hρ
    exact ⟨rfl, hρ.get v⟩

theorem symm : modelRule% (model m.interp E) symm :=
  fun _ ih => by
    intro γ hρ
    have h := ih γ hρ
    exact ⟨h.eq.symm, h.eq ▸ h.mem⟩

theorem trans : modelRule% (model m.interp E) trans :=
  fun _ _ ih₁ ih₂ => by
    intro γ hρ
    have h₁ := ih₁ γ hρ
    exact ⟨h₁.eq.trans (ih₂ γ hρ).eq, h₁.mem⟩

theorem sort : modelRule% (model m.interp E) sortDF :=
  fun {n Γ l} => by
    intro γ hρ
    refine ⟨rfl, ?_⟩
    simpa! using sort_mem_succ (l.eval ![])

theorem const : modelRule% (model m.interp E) constDF :=
  fun {n ℓ' kind Γ η ls _} _ _ => by
    intro γ hρ
    refine ⟨rfl, ?_⟩
    simpa! using m.semDecls η ls

theorem ind : modelRule% (model m.interp E) indDF :=
  fun {_ _ ι a₁ a₂ s is₁ is₂} hh hl _ _ _ ip ha ii => by
    intro γ hγ
    have h := m.inductiveModel a₁.head a₁.levels
    have hp := fun p => ip p γ hγ
    have hi := fun i => ii i γ hγ
    have ⟨hp₁, ha₁⟩ := a₁.denoteArgs hγ ip ha
    constructor
    · simp only [IndArgs.ind, Expr.denote, ← hh, ← hl, ← funext fun p => (hp p).eq,
        ← funext fun i => (hi i).eq]
      have he (i) (xs : Slots (ι.arity i))
          (hx : (Ctx.domains m.interp ![] (E.get a₁.head).block.params{a₁.levels}
            ((E.get a₁.head).block.inputs i){a₁.levels} (m.interp[γ]⟦a₁.params ·⟧)).Fits xs) :
          a₁.denoteInputs m.interp ![] γ i xs = a₂.denoteInputs m.interp ![] γ i xs := by
        have hδ := SemCtx.substN (Δ := ((E.get a₁.head).block.inputs i){a₁.levels})
          a₁.params rfl hp₁ hγ hx
        unfold IndArgs.denoteInputs
        rw [(ha i _ hδ).eq]
      exact ZFSet.ext fun _ => ⟨fun hx => h.regular.mono hp₁ (fun i xs hx => (he i xs hx).le) _ hx,
        fun hx => h.regular.mono hp₁ (fun i xs hx => (he i xs hx).ge) _ hx⟩
    · exact h.small hp₁ ha₁ _

theorem ctor : modelRule% (model m.interp E) ctorDF :=
  fun {_ _ _ a₁ a₂ s c _ _ _ _ _ _} hη hl _ _ _ _ _ _ _ ip ia jf jr _ _ _ => by
    intro γ hρ
    have ⟨hp, ha⟩ := a₁.denoteArgs hρ ip ia
    have h := m.inductiveModel a₁.head a₁.levels
    constructor
    · simp only [IndArgs.ctor, Expr.denote, hη, hl, funext fun f => (jf f γ hρ).eq,
        funext fun j => (jr j γ hρ).eq]
    · simp only [IndArgs.ctor, IndArgs.ind, Expr.denote, h.regular.level,
        Ctor.targetIndex, Expr.denote_subst, Fin.append_comp]
      exact h.mem hp ha (SemCtx.ordinary hp fun f => (jf f γ hρ).mem)
        (Ctor.positive_mem fun j => (jr j γ hρ).mem)

theorem proj : modelRule% (model m.interp E) projDF :=
  fun {_ _ ι a _ s c f maj _ _} hs _ _ _ _ _ _ ip ia im _ => by
    intro γ hρ
    have h := m.inductiveModel a.head a.levels
    have ⟨hp, ha⟩ := a.denoteArgs hρ ip ia
    have hm := im γ hρ
    refine ⟨by simp [Expr.denote, hm.eq], ?_⟩
    have ⟨d, fs, rs, hf, hr, he⟩ := h.cases (s := s) hp ha hm.mem
    obtain rfl := hs.ctor_unique d
    have hproj := h.projection hs hp ha hf hr he
    have hfield (g : Fin (ι.ctors s d).nfields) : m.interp[γ]⟦.proj g.val maj⟧ = fs g := hproj (.inl g)
    rw [hproj]
    cases f with
    | inl f =>
      have hv := hf f
      simp only [Ctx.domains, ite_eq_left hp] at hv
      rw [Ctx.proj_instL, Ctx.proj_ofEntries] at hv
      have hfs := congrArg (fun xs => fun i : Fin f.val => xs (i.castLE f.isLt.le)) (funext hfield)
      rw [Projectible.projectionType, Sum.elim_inl, Projectible.projType, Ctor.ordinaryFieldExpr,
        Ctor.fieldType, Expr.denote_subst, Fin.append_comp, hfs]
      exact hv
    | inr j =>
      have hv : rs j ∈ {x | x ∈ m.interp[γ]⟦hs.projPositiveType E a j maj⟧} := by
        rw [Projectible.projPositiveType, Ctor.positiveFieldExpr, PosField.instantiatedType,
          PosField.denote_type, PosField.values_subst, Fin.append_comp, funext hfield]
        exact hr j
      exact hv

theorem projCtor : modelRule% (model m.interp E) projCtor :=
  fun {_ _ _ a s c f fs xs _} h _ _ _ _ _ _ _ ip ia jf jr _ ij _ => by
    intro γ hρ
    have ⟨hp, ha⟩ := a.denoteArgs hρ ip ia
    have hi := m.inductiveModel a.head a.levels
    have he : propVal ((E.get a.head).block.level{a.levels}.eval ![])
        (entryValue s c (m.interp[γ]⟦fs ·⟧) (m.interp[γ]⟦xs ·⟧)) =
        m.interp[γ]⟦a.ctor s c fs xs⟧ := by
      rw [IndArgs.ctor, Expr.denote, hi.regular.level]
    have hpj := hi.projection h hp ha (SemCtx.ordinary hp fun f => (jf f γ hρ).mem)
      (Ctor.positive_mem fun j => (jr j γ hρ).mem) he f
    refine ⟨?_, (ij γ hρ).mem⟩
    cases f <;> exact hpj

theorem recr : modelRule% (model m.interp E) recrDF :=
  fun {_ _ _ F₁ F₂ s is₁ _ maj₁ _} hη hl _ _ _ _ _ _ hr _ _ _ _ _ _ ip ia _ ih im ic iq ii ix _ => by
    intro γ hρ
    have ⟨hp, ha⟩ := F₁.args.denoteArgs hρ ip ia
    have hx := ix γ hρ
    have hy := (m.inductiveModel _ _).run (F := F₁) (hs := F₂.denoteSections m.interp ![] γ)
      (mins := F₂.minor) (qs := F₂.choices) hρ hp ha le_rfl (fun i xs hxs x hx => by
        have hδ := SemCtx.substN F₁.args.params rfl hp hρ hxs
        have h := ih i _ (hδ.snoc hx)
        exact ⟨h.eq, h.mem⟩)
      hr (fun s => (im s γ hρ).mem) (fun s c => ic s c γ hρ) iq
      ⟨s, (m.interp[γ]⟦is₁ ·⟧)⟩ m.interp[γ]⟦maj₁⟧ hx.mem
    constructor
    · refine hy.1.trans ?_
      rw [hη, hl, funext fun p => (ip p γ hρ).eq, funext fun i => (ii i γ hρ).eq, hx.eq]
      rfl
    · simp only [Expr.denote, Expr.denote_apps]
      exact hy.2

theorem app : modelRule% (model m.interp E) appDF :=
  fun {n Γ _ _ f₁ f₂ a₁ a₂ t bt} _ _ _ _ _ _ _ ihf iha _ => by
    intro γ hρ
    have hf := ihf γ hρ
    have ha := iha γ hρ
    constructor
    · exact congr(Aczel.app $hf.eq $ha.eq)
    · simp
      exact Aczel.app_mem hf.mem ha.mem

theorem lam : modelRule% (model m.interp E) lamDF :=
  fun {n Γ _ _ t₁ t₂ body₁ body₂ bt} _ _ _ _ _ iht _ _ ihbody _ => by
    intro γ hρ
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.lam _ _ = Aczel.lam _ _
      rw [← ht.eq]
      exact Aczel.lam_congr fun x hx => (hbody x hx).eq
    · exact Aczel.lam_mem_pi fun x hx => (hbody x hx).mem

theorem pi : modelRule% (model m.interp E) forallEDF :=
  fun {n Γ l₁ l₂ t₁ t₂ body₁ body₂} _ _ _ iht ihbody _ => by
    intro γ hρ
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.pi _ _ = Aczel.pi _ _
      rw [← ht.eq]
      exact Aczel.pi_congr fun x hx => (hbody x hx).eq
    · change Aczel.pi _ _ ∈ S_ ((l₁.imax l₂).eval ![])
      rw [Level.eval_imax]
      exact pi_mem_sort_imax ht.mem fun x hx => (hbody x hx).mem

theorem conv : modelRule% (model m.interp E) defeqDF :=
  fun _ _ iht ihe => by
    intro γ hρ
    have ht := iht γ hρ
    have he := ihe γ hρ
    exact ⟨he.eq, ht.eq ▸ he.mem⟩

theorem beta : modelRule% (model m.interp E) beta :=
  fun {n Γ _ _ e t body bt} _ _ _ _ _ _ _ _ ihbody ihe _ _ => by
    intro γ hρ
    have he := ihe γ hρ
    have hbody := ihbody (γ.snoc m.interp[γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : m.interp[γ]⟦Expr.app (.lam t body) e⟧ =
        m.interp[γ]⟦body.inst e⟧ := by
      simpa! using Aczel.app_lam he.mem
    refine ⟨heq, ?_⟩
    simpa [heq] using hbody.mem

theorem zeta : modelRule% (model m.interp E) zeta :=
  fun _ _ _ _ _ _ _ ihbody => by
    intro γ hρ
    have hbody := ihbody γ hρ
    refine ⟨?_, ?_⟩
    · simp!
    · simpa! using hbody.mem

theorem eta : modelRule% (model m.interp E) eta :=
  fun {n Γ _ _ e t bt} _ _ _ _ _ _ _ _ _ ihe => by
    intro γ hρ
    have he := ihe γ hρ
    have heq : m.interp[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ =
        m.interp[γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩

theorem etaStruct : modelRule% (model m.interp E) etaStruct :=
  fun {_ _ ι a s c _ maj} hs _ _ _ _ ip ia ix _ => by
    intro γ hρ
    have ⟨hp, ha⟩ := a.denoteArgs hρ ip ia
    have h := m.inductiveModel a.head a.levels
    have hm := (ix γ hρ).mem
    have ⟨d, fs, rs, hf, hr, he⟩ := h.cases (s := s) hp ha hm
    obtain rfl := hs.ctor_unique d
    have hproj := h.projection hs.toProjectible hp ha hf hr he
    have hfs : (fun (f : Fin (ι.ctors s d).nfields) => m.interp[γ]⟦.proj f.val maj⟧) = fs :=
      funext fun f => hproj (.inl f)
    have hrs : (fun (j : Fin (ι.ctors s d).nposFields) =>
        m.interp[γ]⟦.proj ((ι.ctors s d).nfields + j.val) maj⟧) = rs := funext fun j => hproj (.inr j)
    suffices eq : m.interp[γ]⟦hs.rebuildTerm a maj⟧ = m.interp[γ]⟦maj⟧ from
      ⟨eq, eq.symm ▸ hm⟩
    rw [Projectible.rebuildTerm, IndArgs.ctor, Expr.denote, h.regular.level, hfs, hrs]
    exact he

theorem proofIrrel : modelRule% (model m.interp E) proofIrrel :=
  fun _ _ _ ihp ih₁ ih₂ => by
    intro γ hρ
    have hp := ihp γ hρ
    have h₁ := ih₁ γ hρ
    have h₂ := ih₂ γ hρ
    exact ⟨eq_of_mem_truth hp.mem h₁.mem h₂.mem, h₁.mem⟩

theorem iota : modelRule% (model m.interp E) iota :=
  fun {_ _ _ F s c fds posFds} hl _ _ _ _ _ _ _ _ _ _ _ _ ip ia _ _ _ _ _ jf jr _ il _ => by
    intro γ hρ
    have ⟨hp, ha⟩ := F.args.denoteArgs hρ ip ia
    refine ⟨?_, (il γ hρ).mem⟩
    have h := m.inductiveModel F.args.head F.args.levels
    have he := (h.ctor hp ha (SemCtx.ordinary hp fun f => (jf f γ hρ).mem)
      (Ctor.positive_mem fun j => (jr j γ hρ).mem)).2
      (F.denoteSections m.interp ![] γ) (m.interp[γ]⟦F.minor · ·⟧) (F.denoteChoices m.interp ![] γ)
    have hd : ¬ ((E.get F.args.head).block.level{F.args.levels}.eval ![] = 0 ∧
        ¬ (E.get F.args.head).block.Subsingleton E) := fun h => h.2 (hl.subsingleton h.1)
    simp only [StrongInductiveModel.result, ite_eq_right hd] at he
    simp only [Eliminator.iotaLhs, Eliminator.apply, Eliminator.targetIndices, IndArgs.ctor,
      Expr.denote, Ctor.targetIndex, Expr.denote_subst, Fin.append_comp, h.regular.level,
      Eliminator.iotaRhs, Expr.denote_apps, Fin.interleave_comp]
    refine he.trans ?_
    congr 2
    funext j
    refine (Eliminator.field_value (ε := m.interp) (γ := γ) E F
      (m.interp[γ]⟦fds ·⟧) j m.interp[γ]⟦posFds j⟧).symm.trans ?_
    simp [Eliminator.iotaIH, Subst.denote_extend, Fin.append_comp, Subst.id, Expr.denote]

theorem quot : modelRule% (model m.interp E) quotDF :=
  fun {_ _ _ _ _ _ r₁ _} _ _ ihα ihr => by
    intro γ hρ
    have hα := ihα γ hρ
    refine ⟨by simp! [hα.eq, (ihr γ hρ).eq], ?_⟩
    simpa! using quotientCarrier_mem_sort (r := m.interp[γ]⟦r₁⟧) hα.mem

theorem quotMk : modelRule% (model m.interp E) quotMkDF :=
  fun _ _ _ ihα ihr iha => by
    intro γ hρ
    have ha := iha γ hρ
    exact ⟨by simp! [(ihα γ hρ).eq, (ihr γ hρ).eq, ha.eq], quotientMk_mem ha.mem⟩

include hsep in
theorem quotLift : modelRule% (model m.interp E) quotLiftDF :=
  fun {_ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _ _ _ _ ihα _ _ ihf ihh iha => by
    intro γ hρ
    have hf := ihf γ hρ
    have ha := iha γ hρ
    have hp := (ihh γ hρ).mem
    rw [denote_compatType] at hp
    exact ⟨by simp! [hf.eq, ha.eq],
      quotientLiftResult_mem (hsep η _) (by simpa! using hf.mem) hp ha.mem⟩

theorem quotInd : modelRule% (model m.interp E) quotIndDF :=
  fun _ _ _ _ _ _ _ _ ihβ ihf iha _ => by
    intro γ hρ
    have hm := (ihβ γ hρ).mem
    have hn := (ihf γ hρ).mem
    have hx := (iha γ hρ).mem
    simp! [Quot.motiveType, Quot.minorType, Quot.minorQuotMk] at hm hn hx
    exact ⟨rfl, quotientIndResult_mem hm hn hx⟩

include hsep in
theorem quotIota : modelRule% (model m.interp E) quotIota :=
  fun {_ _ η _ _ _ _ _ _ _ _} _ _ _ _ _ _ _ _ ihα _ _ _ ihh iha ihlift _ => by
    intro γ hρ
    have hp := (ihh γ hρ).mem
    rw [denote_compatType] at hp
    exact ⟨quotientLift_equivClosure (iha γ hρ).mem (quotientCompat_respects (hsep η _) hp),
      (ihlift γ hρ).mem⟩

theorem delta : modelRule% (model m.interp E) delta :=
  fun {_ _ _ η ls _} _ _ _ _ => by
    intro γ hρ
    exact ⟨by simpa! using m.defEq η ls, by simpa! using m.semDecls η ls⟩

theorem skip : modelRule% (model m.interp E) skip :=
  fun {_ _ _ F _ _ fd _} => by
    constructor
    intro γ X as r hs hγ hp ha hf hX has hr hh x hx
    have hx' := fd.values_mono hX has hx
    rw [← PosField.denote_type fd F.args] at hx'
    simpa [PosField.skip, Lifting.const, FieldElim.denote, Expr.denote] using hx'

theorem fieldPi : modelRule% (model m.interp E) pi :=
  fun {_ _ _ F _ _ t _ _ b _ q₁ q₂} _ h => by
    constructor
    intro γ X as r hs hγ hp ha hf hX has hr hh x hx
    cases hf with
    | pi ht hb =>
      have ⟨f, hfb, hfx⟩ := hx
      let G := F.subst Subst.wk
      have hpoint (z : ZFSet) (hz : z ∈ m.interp[γ]⟦t⟧) :
          m.interp[(γ.snoc z).snoc (Aczel.app x z)]⟦(b.interpret E G q₁).value⟧ =
            b.hyp m.interp ![] r hs (γ.snoc z) (q₂.denote m.interp ![] (γ.snoc z)) (Aczel.app x z) ∧
          m.interp[(γ.snoc z).snoc (Aczel.app x z)]⟦(b.interpret E G q₁).value⟧ ∈
            m.interp[(γ.snoc z).snoc (Aczel.app x z)]⟦(b.interpret E G q₁).predicate⟧ := by
        apply h.subst (Subst.denote_wk γ z) (hγ.snoc hz) hp ha (hb z hz) hX has hr hh
        rw [hfx, Aczel.app_lam hz]
        exact hfb z hz
      rw [PosField.interpret, Lifting.denote_pi]
      simp only [PosField.hyp, FieldElim.denote]
      refine ⟨Aczel.lam_congr fun z hz => (hpoint z hz).1, ?_⟩
      simp only [Lifting.pi, Expr.denote, Expr.denote_wk, Expr.denote_subst, Lifting.denote_pi_subst]
      apply Aczel.lam_mem_pi
      exact fun z hz => (hpoint z hz).2

theorem leaf : modelRule% (model m.interp E) leaf :=
  fun {_ _ _ _ _ s is _} => by
    constructor
    intro γ X as r hs hγ hp ha hf hX has hr hh x hx
    rw [PosField.denote_interpret]
    simpa [PosField.hyp, FieldElim.denote, PosField.interpret, Lifting.ofEliminator,
      IndSig.applyMotive, Expr.denote] using hr ⟨s, (m.interp[γ]⟦is ·⟧)⟩ x hx

theorem input : modelRule% (model m.interp E) input :=
  fun {_ _ _ _ _ i xs _} => by
    constructor
    intro γ X as r hs hγ hp ha hf hX has hr hh x hx
    cases hf with
    | input hxs =>
      rw [PosField.denote_interpret]
      simpa [PosField.hyp, FieldElim.denote, PosField.interpret, inputLifting,
        Expr.denote_substLift, Fin.append_comp, Subst.id, Expr.denote]
        using hh i (m.interp[γ]⟦xs ·⟧) hxs x hx

theorem nested : modelRule% (model m.interp E) nested :=
  fun {_ _ _ F _ κ fields t η _ args _ ls ps _ is _ l ms₁ _ mins₁ mins₂ qs₁ qs₂ es₁ es₂}
    _ hl _ _ _ he hm hc hq => by
    have hE := @m.inductiveModel
    constructor
    intro γ X as r hs hγ hp ha hf hX has hr hh x hx
    cases hf with
    | nested hps hargs hlevels =>
      let L := fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es₁ i)
      let G := Eliminator.ofLiftings η ls ps L ⟨l, ms₁, mins₁, qs₁⟩
      let bs : (⟨κ, fields⟩ : IndSig).Inputs.{u} :=
        fun i xs => (args i).values m.interp ![] X as (Fin.append γ xs)
      let gs : (⟨κ, fields⟩ : IndSig).Sections.{u} :=
        fun i xs => (args i).hyp m.interp ![] r hs (Fin.append γ xs) ((es₂ i).denote m.interp ![] (Fin.append γ xs))
      have hbs (i) (xs : Slots (κ.arity i)) :
          G.args.denoteInputs m.interp ![] γ i xs =
            (args i).values m.interp ![] (F.args.denote m.interp ![] γ) (F.args.denoteInputs m.interp ![] γ) (Fin.append γ xs) := by
        change {x | x ∈ m.interp[Fin.append γ xs]⟦(L i).type⟧} = _
        rw [show (L i).type = (args i).type (F.args.subst (Subst.wkN _)) from
          PosField.interpret_type E (F.subst (Subst.wkN _)) _ _, PosField.denote_type]
        simp [Subst.wkN, Expr.denote]
      have hA : SmallInputs m.interp (E.get η).block ls (m.interp[γ]⟦ps ·⟧) (G.args.denoteInputs m.interp ![] γ) := by
        constructor
        intro i xs hxs
        rw [hbs, ← hlevels i]
        exact (hargs i xs hxs).small (fun η us => (hE η us).regular) ha fun key =>
          ⟨_, (hE _ _).small hp ha key, rfl⟩
      have hb : bs ≤ G.args.denoteInputs m.interp ![] γ := by
        intro i xs
        rw [hbs]
        exact (args i).values_mono hX has
      have h := (hE η ls).run (F := G) (hs := gs) (mins := mins₂) (qs := qs₂)
        hγ hps hA hb (fun i xs hxs y hy =>
          (he i).subst (Subst.denote_wkN γ xs) (SemCtx.substN ps rfl hps hγ hxs)
            hp ha (hargs i xs hxs) hX has hr hh y hy)
        hl (fun s => (hm s γ hγ).mem) (fun s c => hc s c γ hγ) hq ⟨t, (m.interp[γ]⟦is ·⟧)⟩ x hx
      change m.interp[γ.snoc x]⟦(Lifting.ofEliminator G t is).value⟧ = _ ∧
        m.interp[γ.snoc x]⟦(Lifting.ofEliminator G t is).value⟧ ∈ m.interp[γ.snoc x]⟦(Lifting.ofEliminator G t is).predicate⟧
      rw [Lifting.denote_ofEliminator]
      exact ⟨h.1, by simpa [Lifting.ofEliminator, IndSig.applyMotive, Expr.denote] using h.2⟩

include hsep in
theorem soundness :
    (model m.interp E).Laws where
  var := var m
  symm := symm m
  trans := trans m
  sort := sort m
  const := const m
  ind := ind m
  ctor := ctor m
  proj := proj m
  projCtor := projCtor m
  recr := recr m
  app := app m
  lam := lam m
  pi := pi m
  conv := conv m
  beta := beta m
  zeta := zeta m
  eta := eta m
  etaStruct := etaStruct m
  proofIrrel := proofIrrel m
  iota := iota m
  quot := quot m
  quotMk := quotMk m
  quotLift := quotLift m hsep
  quotInd := quotInd m
  quotIota := quotIota m hsep
  delta := delta m
  skip := skip m
  fieldPi := fieldPi m
  leaf := leaf m
  input := input m
  nested := nested m

end Metalean.SetSemantics

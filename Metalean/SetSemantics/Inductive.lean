/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.Typing.Inductive
public import Metalean.Typing.InstLevel
public import Metalean.Syntax.Sig
public import Metalean.SetTheory.ZFC.IndexedW
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

noncomputable def IndSig.applyMotive (ι : IndSig) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... value]

section

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0}

structure StrongInductiveModel (E₁ : Env ζ₁) (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level 0) where
  interp : SemEnv.{u} ζ₁ 0
  env : EnvWF E₁
  wf : InductiveWF E₁ I
  sound : SemSound E₁ interp ![]

namespace StrongInductiveModel

variable (model : StrongInductiveModel.{u} E₁ I ls)

noncomputable def targetValues (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  model.interp[γ]⟦((I.ctors s c).targetIndices i){ls}⟧

noncomputable abbrev ordinary (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
  Ctx.domains model.interp ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}

noncomputable abbrev recursive (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :=
  Ctx.domains model.interp ![] (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls})
    ((I.ctors s c).recursive f).tele{ls}

noncomputable def index (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (xs : Slots ((ι.ctors s c).recursiveArity f)) : ι.Key :=
  ⟨(ι.ctors s c).recursiveTarget f,
    (model.interp[Fin.append δ xs]⟦((I.ctors s c).recursive f).indices{ls} ·⟧)⟩

noncomputable abbrev container (ps : Slots ι.nparams) : IndexedContainer ι.Key where
  Label := (s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) × Subtype (model.ordinary s c ps).Fits
  Branch a := (f : Fin (ι.ctors a.1 a.2.1).nrecFields) ×
    Subtype (model.recursive a.1 a.2.1 f (Fin.append ps a.2.2.val)).Fits
  target a := ⟨a.1, model.targetValues a.1 a.2.1 (Fin.append ps a.2.2.val)⟩
  index a p := model.index a.1 a.2.1 p.1 (Fin.append ps a.2.2.val) p.2.val

open scoped Classical in
noncomputable def pack (ps : Slots ι.nparams) (a : (model.container ps).Label)
    (children : (model.container ps).Branch a → ZFSet) : Slots (ι.ctors a.1 a.2.1).nrecFields :=
  fun f =>
    let D := model.recursive a.1 a.2.1 f (Fin.append ps a.2.2.val)
    D.fold Aczel.lam fun xs => if h : D.Fits xs then children ⟨f, xs, h⟩ else ∅

noncomputable def node (ps : Slots ι.nparams) (a : (model.container ps).Label)
    (children : (model.container ps).Branch a → ZFSet) : ZFSet :=
  entryValue a.1 a.2.1 a.2.2.val (model.pack ps a children)

noncomputable abbrev value (ps : Slots ι.nparams) {key : ι.Key}
    (t : (model.container ps).Tree key) : ZFSet :=
  (model.container ps).value (I.level{ls}.eval ![]) (model.node ps) t

theorem domsIn (k : Nat) (hk : I.level{ls}.eval ![] = k + 1)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (∀ γ, (model.ordinary s c γ).Bounded (U_ k)) ∧
    (∀ f δ, (model.recursive s c f δ).Bounded (U_ k)) := by
  let P (l : Level 0) := l.eval ![] ≤ k + 1
  have hlevel {l} (hl : I.LevelOK l) : P l{ls} := by
    unfold P
    rw [← hk, Level.eval_inst, Level.eval_inst]
    exact Level.eval_le_of_imax_le hl (by rw [← Level.eval_inst, hk]; omega)
  have hctor := model.wf.ctors s c
  constructor
  · exact ((hctor.ordinaryTeleAux _ le_rfl).instLevel ls hlevel).domsIn
      model.sound
  · intro f
    have htele := (hctor.recursive f).tele.instLevel ls hlevel
    rw [Ctx.instL_append] at htele
    exact htele.domsIn model.sound

noncomputable def family (ps : Slots ι.nparams) :
    (model.container ps).Family (I.level{ls}.eval ![]) (model.node ps) := by
  apply (model.container ps).family
  · intro n hn
    have hdoms := model.domsIn n hn
    have hκ := Cardinal.inaccessible_isInaccessible.{u} n
    constructor
    · simp only [Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le) fun s => ?_
      exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
        fun c => Domains.card_lt hκ ((hdoms s c).1 ps)
    · intro a
      rw [Cardinal.mk_sigma]
      exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
        fun f => Domains.card_lt hκ ((hdoms a.1 a.2.1).2 f (Fin.append ps a.2.2.val))
  · intro n hn a xs hxs
    have hd := model.domsIn n hn a.1 a.2.1
    refine pair_mem_type (pair_mem_type (numeral_mem_type n _) (numeral_mem_type n _))
      (pair_mem_type (encode_mem_type fun f => ?_) (encode_mem_type fun f => ?_))
    · exact a.2.2.property.mem_type (hd.1 ps) f
    · refine Domains.lam_mem_type (hd.2 f _) fun δ hδ => ?_
      rw [dite_eq_left hδ]
      exact hxs ⟨f, δ, hδ⟩

section

variable {ps : Slots ι.nparams}

noncomputable def foldRec (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet) : ZFSet :=
  (model.recursive s c f δ).fold F fun xs => leaf (model.index s c f δ xs) xs

theorem apps_pack (a : (model.container ps).Label)
    (xs : (model.container ps).Branch a → ZFSet) (p : (model.container ps).Branch a) :
    Aczel.apps (model.pack ps a xs p.1) p.2.val = xs p := by
  simp [pack, p.2.property.apps_lam, p.2.property]

theorem fibre_cases {key : ι.Key} {value : ZFSet} (h : value ∈ (model.family ps).carrier key) :
    ∃ c, ∃ fields : Subtype (model.ordinary key.1 c ps).Fits,
      let a : (model.container ps).Label := ⟨key.1, c, fields⟩
      ∃ xs : (model.container ps).Branch a → ZFSet,
        (∀ p, xs p ∈ (model.family ps).carrier ((model.container ps).index a p)) ∧
        model.targetValues key.1 c (Fin.append ps fields.val) = key.2 ∧
        propVal (I.level{ls}.eval ![]) (model.node ps a xs) = value := by
  apply (model.family ps).cases h
  exact fun a xs hx => ⟨a.2.1, a.2.2, xs, hx, rfl, rfl⟩

end

noncomputable def step (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) (a : (model.container ps).Label)
    (xs ih : (model.container ps).Branch a → ZFSet) : ZFSet :=
  [zf|$(mins a.1 a.2.1) $(a.2.2.val)... $(model.pack ps a xs)... $(model.pack ps a ih)...]

noncomputable def meaning : ι.Interp where
  level := I.level{ls}.eval ![]
  block ps := (model.family ps).carrier
  run ps mins := IndexedContainer.Family.run (level := I.level{ls}.eval ![])
    (node := model.node ps) (model.step ps mins)

theorem ordinary_eq_proof
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Slots ι.nparams)
    (hps : model.interp[![]] ⊨ vps : I.params{ls})
    (values : Slots (ι.ctors s c).nfields)
    (hslots : (model.ordinary s c vps).Fits values)
    (f : Fin (ι.ctors s c).nfields)
    (hzero : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0) :
    values f = proof := by
  have hrealises := hps.append (Δ := (I.ctors s c).ordinaryTele{ls}) hslots
  rw [← Ctx.instL_append] at hrealises
  have hsorted := (model.sound
    (((model.wf.ctors s c).ordinaryTele_get f).instLevel ls) _ hrealises).mem
  have hslot := hrealises.get (Fin.natAdd ι.nparams f)
  simp only [Ctx.get_instL, Expr.inst_sort, Expr.denote] at hsorted hslot
  rw [hzero] at hsorted
  rw [Fin.append_right] at hslot
  exact mem_verum.mp (eq_verum_of_mem hsorted hslot ▸ hslot)

theorem large_ordinary_eq
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (heligible : (I.ctors s c).Eligible I.level)
    (vps : Slots ι.nparams)
    (hps : model.interp[![]] ⊨ vps : I.params{ls})
    {values₁ values₂ : Slots (ι.ctors s c).nfields}
    (h₁ : (model.ordinary s c vps).Fits values₁)
    (h₂ : (model.ordinary s c vps).Fits values₂)
    (htarget : model.targetValues s c (Fin.append vps values₁) =
      model.targetValues s c (Fin.append vps values₂)) :
    values₁ = values₂ := by
  funext f
  cases heligible.ordinary f with
  | inl hzero =>
    have hz : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0 := by simp [hzero]
    exact (model.ordinary_eq_proof s c vps hps _ h₁ f hz).trans
      (model.ordinary_eq_proof s c vps hps _ h₂ f hz).symm
  | inr hindex =>
    have ⟨index, hindex⟩ := hindex
    have hvar : (I.ctors s c).targetIndices index = .var (Fin.natAdd ι.nparams f) := by
      apply Expr.eq_var_of_isVar
      simpa using hindex
    have h := congrFun htarget index
    simpa [targetValues, hvar, Expr.denote] using h

theorem value_injective {ps : Slots ι.nparams} (hp : model.interp[![]] ⊨ ps : I.params{ls})
    (hlarge : I.level{ls}.eval ![] = 0 → I.Subsingleton) (key : ι.Key) :
    Function.Injective (model.value ps (key := key)) := by
  apply IndexedContainer.Tree.injective (C := model.container ps) (model.value ps)
  · rintro ⟨s₁, c₁, values₁, hv₁⟩ ⟨s₂, c₂, values₂, hv₂⟩ ts₁ ts₂ hk hv
    change (⟨s₁, model.targetValues s₁ c₁ (Fin.append ps values₁)⟩ : ι.Key) =
      ⟨s₂, model.targetValues s₂ c₂ (Fin.append ps values₂)⟩ at hk
    have ⟨hs, his⟩ := Sigma.mk.inj hk
    subst s₂
    by_cases hz : I.level{ls}.eval ![] = 0
    · have hsub := hlarge hz
      obtain rfl := hsub.unique s₁ c₁ c₂
      obtain rfl := model.large_ordinary_eq (hsub.eligible s₁ c₁) ps hp hv₁ hv₂ (eq_of_heq his)
      rfl
    · change propVal (I.level{ls}.eval ![]) (entryValue s₁ c₁ values₁ _) =
        propVal (I.level{ls}.eval ![]) (entryValue s₁ c₂ values₂ _) at hv
      simp only [propVal_of_ne_zero hz] at hv
      have ⟨htag, ha⟩ := pair_inj.mp hv
      obtain rfl := Fin.ext (numeral_injective (pair_inj.mp htag).2)
      obtain rfl := encode_injective (pair_inj.mp ha).1
      rfl
  · intro a ts₁ ts₂ hv p
    by_cases hz : I.level{ls}.eval ![] = 0
    · have he {i} (t : (model.container ps).Tree i) : model.value ps t = proof := by
        cases t
        simp [value, IndexedContainer.value, hz, IndexedContainer.Tree.fold]
      exact (he _).trans (he _).symm
    let xs₁ := fun p => model.value ps (ts₁ p)
    let xs₂ := fun p => model.value ps (ts₂ p)
    change propVal (I.level{ls}.eval ![]) (model.node ps a xs₁) =
      propVal (I.level{ls}.eval ![]) (model.node ps a xs₂) at hv
    simp only [propVal_of_ne_zero hz] at hv
    have he : model.pack ps a xs₁ = model.pack ps a xs₂ :=
      encode_injective (pair_inj.mp (pair_inj.mp hv).2).2
    change xs₁ p = xs₂ p
    rw [← model.apps_pack a xs₁ p, ← model.apps_pack a xs₂ p, he]

variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : SemEnv.{u} ζ₂ 0}
  {η : Head ζ₂ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (pre : E₁.as ⟶ E₂.as) (hmap : SemEnv.Agrees pre.sigs model.interp ε₂)
  {n : Nat} {γ : Slots n}

section

variable {ps : Slots ι.nparams} {values : Slots (ι.ctors s c).nfields}
  {σ : Subst ζ₂ 0 (ι.nparams + (ι.ctors s c).nfields) n}
  (hδ : model.interp[![]] ⊨ Fin.append ps values :
    (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls}))
  (hσ : (ε₂[γ]⟦σ ·⟧) = Fin.append ps values)

include hmap hδ hσ in
theorem denote_foldRec (f : Fin (ι.ctors s c).nrecFields)
    (K : {n : Nat} → Expr ζ₂ 0 n → Expr ζ₂ 0 (n + 1) → Expr ζ₂ 0 n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε₂[γ]⟦K t e⟧ = F ε₂[γ]⟦t⟧ (fun x => ε₂[γ.snoc x]⟦e⟧))
    {e : Expr ζ₂ 0 (n + (ι.ctors s c).recursiveArity f)}
    {leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet}
    (he : ∀ xs, (∀ i,
        ε₂[Fin.append γ xs]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedIndices ls σ i⟧ =
        model.interp[Fin.append (Fin.append ps values) xs]⟦(((I.ctors s c).recursive f).indices i){ls}⟧) →
      ε₂[Fin.append γ xs]⟦e⟧ = leaf (model.index s c f (Fin.append ps values) xs) xs) :
    ε₂[γ]⟦Tele.foldr K e ((((I.ctors s c).recursive f).map pre.sigs).instantiatedTelescope ls σ)⟧ =
      model.foldRec s c f (Fin.append ps values) F leaf := by
  refine Ctx.denotes_fold_subst ((I.ctors s c).recursive f).tele ls hmap K F hK
    σ γ _ hδ hσ (e := e) fun xs => he xs fun i => ?_
  rw [RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ]
  simp only [RecField.map]
  rw [← Expr.map_instL]
  exact Expr.denote_map pre.sigs hmap _ _

include hmap hδ hσ in
theorem type_denotes (f : Fin (ι.ctors s c).nrecFields)
    (hdecl : ε₂.get η ls = model.meaning) :
    ε₂[γ]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedType η ls
      (fun p => σ (p.castAdd (ι.ctors s c).nfields)) σ⟧ =
    model.foldRec s c f (Fin.append ps values) Aczel.pi (fun key _ => (model.family ps).carrier key) := by
  unfold RecField.instantiatedType Ctx.pi
  apply model.denote_foldRec pre hmap hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
  intro xs his
  have hp (p : Fin ι.nparams) : ε₂[γ]⟦σ (p.castAdd (ι.ctors s c).nfields)⟧ = ps p :=
    (congrFun hσ _).trans (Fin.append_left ps values p)
  simp [Expr.denote, hp, hdecl, meaning, his, index, -Expr.denote_instL]

end

variable {ps : Fin ι.nparams → Expr ζ₂ 0 n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
  (hdecl : ε₂.get η ls = model.meaning)
  (hparamReach : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
  (hfieldsReach : (model.ordinary s c (ε₂[γ]⟦ps ·⟧)).Fits (ε₂[γ]⟦fds ·⟧))

include hmap in
theorem paramsReachable {ps₂ : Fin ι.nparams → Expr ζ₂ 0 n}
    (hps : ∀ param, ε₂[γ] ⊨ ps param ≡ ps₂ param :
      (I.map pre.sigs).paramType ls ps param) :
    model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls} := by
  intro param
  simpa [Inductive.paramType, Inductive.map, ← Ctx.entry_instL, ← Ctx.entry_map,
    ← Expr.map_instL, Expr.denote_map pre.sigs hmap, -Expr.denote_instL] using (hps param).mem

include hmap hparamReach in
theorem fieldSlotsReachable
    {fds₁ : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
    (hfields : ∀ f, ε₂[γ] ⊨ fds f ≡ fds₁ f :
      ((((I.map pre.sigs).ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) :
    (model.ordinary s c (ε₂[γ]⟦ps ·⟧)).Fits (ε₂[γ]⟦fds ·⟧) := by
  intro f
  simp only [Ctx.domains, ite_eq_left hparamReach]
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries, ← Expr.denote_map pre.sigs hmap,
    Expr.map_instL]
  have hf := (hfields f).mem
  rw [Expr.denote_subst, Fin.append_comp] at hf
  exact hf

include hmap hdecl hparamReach hfieldsReach in
theorem ctorBranches
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n}
    (hrecFields : ∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      (((I.map pre.sigs).ctors s c).recursive f).instantiatedType η
        ls ps (Fin.append ps fds)) :
    let vps := (ε₂[γ]⟦ps ·⟧)
    let a : (model.container vps).Label := ⟨s, c, _, hfieldsReach⟩
    let xs (p : (model.container vps).Branch a) := Aczel.apps ε₂[γ]⟦recFds₁ p.1⟧ p.2.val
    (∀ p, xs p ∈ (model.family vps).carrier ((model.container vps).index a p)) ∧
    model.pack vps a xs = (ε₂[γ]⟦recFds₁ ·⟧) := by
  intro vps a xs
  have hr (f) := (hrecFields f).mem
  simp only [Inductive.map, Ctor.map] at hr
  have hm (f) := model.type_denotes pre hmap (s := s) (c := c)
    (σ := Fin.append ps fds) (γ := γ)
    (hparamReach.append (Δ := (I.ctors s c).ordinaryTele{ls}) hfieldsReach)
    (Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧) f hdecl
  simp only [Fin.append_left] at hm
  simp only [hm] at hr
  refine ⟨fun p => Domains.apps_mem (hr p.1) p.2.property, funext fun f => ?_⟩
  refine Eq.trans ?_ (Domains.lam_apps (hr f))
  unfold pack
  apply Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
  intro ys hys
  rw [dite_eq_left hys]

include hmap in
theorem targetIndexDenotes (index : Fin (ι.nindices s)) :
    ε₂[γ]⟦((I.map pre.sigs).ctors s c).targetIndex ls ps fds index⟧ =
      model.targetValues s c (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) index := by
  simp only [Inductive.map, Ctor.map, Ctor.targetIndex, Expr.denote_subst, Fin.append_comp,
    ← Expr.map_instL]
  exact Expr.denote_map pre.sigs hmap _ _

include hmap hdecl hparamReach in
theorem run_mem (ms : Fin ι.nsorts → Expr ζ₂ 0 n)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s))
    (hmins : ∀ s c, mins s c ∈ ε₂[γ]⟦(I.map pre.sigs).caseFnType η ls ps ms s c⟧)
    {key : ι.Key} {x : ZFSet} (hx : x ∈ model.meaning.block (ε₂[γ]⟦ps ·⟧) key) :
    model.meaning.run (ε₂[γ]⟦ps ·⟧) mins key x ∈ ι.applyMotive (ε₂[γ]⟦ms ·⟧) key x := by
  let vps := (ε₂[γ]⟦ps ·⟧)
  refine (model.family vps).run_mem (model.step vps mins) (ι.applyMotive (ε₂[γ]⟦ms ·⟧)) ?_ hx
  intro ⟨s, c, values, hv⟩ xs ih hxs hih
  let sig := ι.ctors s c
  let C := I.ctors s c
  let δ := Fin.append vps values
  let ξ := Fin.append γ values
  let fields := model.pack vps ⟨s, c, values, hv⟩ xs
  let ihs := model.pack vps ⟨s, c, values, hv⟩ ih
  have hδ := hparamReach.append (Δ := C.ordinaryTele{ls}) hv
  have hm := hmins s c
  simp only [Inductive.caseFnType, Inductive.caseTele, Ctor.fieldTele,
    Ctx.pi, Tele.foldr_append, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Inductive.map, ← Ctor.ordinaryTeleAux_map] at hm
  change _ ∈ ε₂[γ]⟦(Ctx.substN ps sig.nfields (C.ordinaryTele.map pre.sigs){ls}).pi
    ((Ctx.ofTypes _).pi ((Ctx.ofTypes _).pi _))⟧ at hm
  rw [Ctx.denote_pi_subst C.ordinaryTele ls hmap ps γ vps hparamReach rfl] at hm
  have ho := Domains.apps_mem hm hv
  rw [Expr.denote_pi_ofTypes] at ho
  have hr := Domains.apps_mem ho (xs := fields) (by
    intro f
    have h := model.type_denotes pre hmap (s := s) (c := c)
      (σ := Subst.liftN ps sig.nfields) (γ := ξ) hδ (by
        rw [Expr.denote_substLiftN]
        simp [ξ]) f hdecl
    simp only [Subst.liftN_eq_append, sig, Fin.append_left] at h
    refine Eq.mpr (congrArg (fields f ∈ ·) h) ?_
    unfold fields foldRec pack
    apply Domains.lam_mem_pi
    intro ys hys
    rw [dite_eq_left hys]
    exact hxs ⟨f, ys, hys⟩)
  rw [Expr.denote_pi_ofTypes] at hr
  have result := Domains.apps_mem hr (xs := ihs) (by
    intro f
    let σ := Fin.append (sig.fieldParams ps) (sig.fieldOrdinary (n := n))
    have hσ : (ε₂[Fin.append ξ fields]⟦σ ·⟧) = δ := by
      simp [σ, Fin.append_comp, δ, ξ, vps, sig, Expr.denote, CtorSig.fieldParams,
        CtorSig.fieldOrdinary]
    change ihs f ∈ ε₂[Fin.append ξ fields]⟦(C.map pre.sigs).ihType ls ps ms f⟧
    have he : ε₂[Fin.append ξ fields]⟦(C.map pre.sigs).ihType ls ps ms f⟧ =
        model.foldRec s c f δ Aczel.pi fun key ys =>
          ι.applyMotive (ε₂[γ]⟦ms ·⟧) key (Aczel.apps (fields f) ys) := by
      unfold Ctor.ihType Ctor.ihTypeWith RecField.ihType Ctx.pi
      apply model.denote_foldRec pre hmap hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
      intro ys his
      simp [Expr.denote, -Expr.denote_instL, IndSig.applyMotive, index, ξ, CtorSig.fieldRecursive]
      congr 2
      exact funext his
    rw [he]
    unfold ihs foldRec pack
    apply Domains.lam_mem_pi
    intro ys hys
    rw [dite_eq_left hys]
    have h := hih ⟨f, ys, hys⟩
    rw [← model.apps_pack _ xs ⟨f, ys, hys⟩] at h
    exact h)
  have ht := model.targetIndexDenotes pre hmap (s := s) (c := c)
    (γ := Fin.append (Fin.append ξ fields) ihs)
    (ps := sig.caseParams ps) (fds := sig.caseOrdinary)
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps] at result
  simp [CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, CtorSig.fieldParams,
    CtorSig.fieldOrdinary, CtorSig.fieldRecursive, ξ, sig, Expr.denote, hdecl, meaning,
    Inductive.map] at ht result
  rw [funext ht] at result
  exact result

end StrongInductiveModel

end

open CategoryTheory StrongInductiveModel

variable {ζ : Sigs}

inductive Inductive.Sound (E : Env ζ) (ε : SemEnv.{u} ζ 0) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop where
  | intro {ζ₀ : Sigs} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (pre : E₀.as ⟶ E.as) (model : StrongInductiveModel.{u} E₀ I ls) :
    SemEnv.Agrees pre.sigs model.interp ε →
    (E.get η).block = I.map pre.sigs →
    ε.get η ls = model.meaning →
    Inductive.Sound E ε η ls

theorem Inductive.Sound.map {ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
    {ε : SemEnv.{u} ζ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E ε η ls) (pre : E.as ⟶ E₂.as) (ha : SemEnv.Agrees pre.sigs ε ε₂) :
    Inductive.Sound E₂ ε₂ (η.map pre.sigs) ls := by
  have .intro p model hε hb hdecl := h
  refine .intro (p ≫ pre) model ?_ ?_ ((ha η ls).trans hdecl)
  · rw [dsimp% Env.forget.map_comp p pre]
    exact hε.trans ha
  · rw [dsimp% (Env.lookup _).naturality_apply pre η, Entry.block_map, hb]
    exact ((Env.forget ⋙ Inductive.functor ι).map_comp_apply p pre _).symm

theorem Inductive.Sound.invert {E : Env ζ} {ε : SemEnv.{u} ζ 0}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {I : Inductive ζ ι} {s : Fin ι.nsorts} {ps : Slots ι.nparams}
    {is : Slots (ι.nindices s)} {a : ZFSet}
    (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = I)
    (ha : a ∈ (ε.get η ls).block ps ⟨s, is⟩) :
    ∃ c, ∃ xs : Slots (ι.ctors s c).nfields,
      (∀ f, xs f ∈ ε[Fin.append ps (fun i : Fin f.val => xs (i.castLE f.isLt.le))]⟦
        ((I.ctors s c).ordinary f).type{ls}⟧) ∧
      ∀ i, ε[Fin.append ps xs]⟦((I.ctors s c).targetIndices i){ls}⟧ = is i := by
  have .intro (I := I₀) pre model hε hblock hdecl := h
  obtain rfl := hb.symm.trans hblock
  rw [hdecl] at ha
  have ⟨c, fields, _, _, hv, _⟩ := model.fibre_cases ha
  refine ⟨c, fields.val, ?_, ?_⟩
  · intro f
    have hf := fields.property f
    simp only [Ctx.domains] at hf
    split at hf
    · rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries,
        ← Expr.denote_map pre.sigs hε, Expr.map_instL] at hf
      exact hf
    · simp at hf
  · intro i
    simpa [Inductive.map, Ctor.map, StrongInductiveModel.targetValues] using
      (Expr.denote_map pre.sigs hε _ _).trans (congrFun hv i)

variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : SemEnv.{u} ζ₂ 0}
  {ι : IndSig} {η : Head ζ₂ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {n : Nat} {γ : Slots n}

theorem Inductive.Sound.ctor (h : Inductive.Sound E₂ ε₂ η ls)
    {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} :
    (∀ p, ε₂[γ] ⊨ ps₁ p ≡ ps₂ p : (E₂.get η).block.paramType ls ps₁ p) →
    (∀ f, ε₂[γ] ⊨ fds₁ f ≡ fds₂ f : ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) →
    (∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      ((E₂.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) →
    ε₂[γ] ⊨ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E₂.get η).block.ctors s c).targetIndex ls ps₁ fds₁) := by
  have .intro pre model hmap hb hdecl := h
  rw [hb]
  intro hps hfields hrecFields
  have hparamReach := model.paramsReachable pre hmap hps
  have hfieldsReach := model.fieldSlotsReachable pre hmap hparamReach hfields
  refine ⟨?_, ?_⟩
  · simp only [Expr.denote]
    rw [funext fun f => (hfields f).eq, funext fun f => (hrecFields f).eq]
  · simp only [Expr.denote, hdecl]
    rw [funext fun index => model.targetIndexDenotes pre hmap index]
    have ⟨hx, he⟩ := model.ctorBranches pre hmap hdecl hparamReach hfieldsReach hrecFields
    rw [← he]
    exact (model.family _).intro hx

theorem Inductive.Sound.iota (h : Inductive.Sound E₂ ε₂ η ls)
    {l ps ms mins s c fds recFds} :
    (E₂.get η).block.RecAllowed ls l →
    (∀ p, ε₂[γ] ⊨ ps p ≡ ps p : (E₂.get η).block.paramType ls ps p) →
    (∀ f, ε₂[γ] ⊨ fds f ≡ fds f : ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f) →
    (∀ f, ε₂[γ] ⊨ recFds f ≡ recFds f :
      ((E₂.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f) →
    ε₂[γ]⟦(E₂.get η).block.iotaType η ls ps ms s c fds recFds⟧ ∈ S_ (l.eval ![]) →
    ε₂[γ]⟦(E₂.get η).block.iotaLhs η ls l ps ms mins s c fds recFds⟧ ∈
      ε₂[γ]⟦(E₂.get η).block.iotaType η ls ps ms s c fds recFds⟧ →
    ε₂[γ]⟦(E₂.get η).block.iotaRhs η ls l ps ms mins s c fds recFds⟧ ∈
      ε₂[γ]⟦(E₂.get η).block.iotaType η ls ps ms s c fds recFds⟧ →
    ε₂[γ]⟦(E₂.get η).block.iotaLhs η ls l ps ms mins s c fds recFds⟧ =
      ε₂[γ]⟦(E₂.get η).block.iotaRhs η ls l ps ms mins s c fds recFds⟧ := by
  have .intro (I := I) pre model hmap hb hdecl := h
  rw [hb]
  intro hallowed hps hfields hrecFields ht hlhs hrhs
  by_cases hl : l.eval ![] = 0
  · rw [hl] at ht
    exact eq_of_mem_truth ht hlhs hrhs
  let vps := (ε₂[γ]⟦ps ·⟧)
  have hparamReach := model.paramsReachable pre hmap hps
  let vfds : Fin (ι.ctors s c).nfields → ZFSet := (ε₂[γ]⟦fds ·⟧)
  let vrecFds := (ε₂[γ]⟦recFds ·⟧)
  have hfieldsReach := model.fieldSlotsReachable pre hmap hparamReach hfields
  let run := model.meaning.run vps (ε₂[γ]⟦mins · ·⟧)
  have ⟨hx, he⟩ := model.ctorBranches pre hmap hdecl hparamReach hfieldsReach hrecFields
  have ht := funext (model.targetIndexDenotes pre hmap
    (s := s) (c := c) (γ := γ) (ps := ps) (fds := fds))
  rw [Inductive.iotaLhs, Expr.denote, Expr.denote, hdecl, ht]
  have hrun := (model.family vps).run_eq hx (model.step vps (ε₂[γ]⟦mins · ·⟧))
    (model.value_injective hparamReach (((I.recAllowed_map pre.sigs ls l).mp hallowed).subsingleton hl))
  unfold StrongInductiveModel.node StrongInductiveModel.step at hrun
  rw [he] at hrun
  refine hrun.trans ?_
  let fieldSlots := Fin.append vps vfds
  have hih (f) : ε₂[γ]⟦(I.map pre.sigs).iotaIHs η ls l ps ms mins
        s c fds recFds f⟧ =
      model.foldRec s c f fieldSlots Aczel.lam
        (fun key xs => run key (Aczel.apps (vrecFds f) xs)) := by
    have hfields := hparamReach.append (Δ := (I.ctors s c).ordinaryTele{ls}) hfieldsReach
    have hσ : (ε₂[γ]⟦Fin.append ps fds ·⟧) = fieldSlots :=
      Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧
    unfold Inductive.iotaIHs RecField.iotaIH Ctx.lam
    apply model.denote_foldRec pre hmap hfields hσ f Expr.lam Aczel.lam (fun _ _ _ => rfl)
    intro xs his
    simp [Expr.denote, hdecl, StrongInductiveModel.meaning, run, vps, vrecFds, StrongInductiveModel.index,
      Inductive.map, Ctor.map, -Expr.denote_instL] at his ⊢
    rw [funext his]
  simp only [Inductive.iotaRhs, Expr.denote_apps, hih]
  congr 1
  funext f
  unfold StrongInductiveModel.pack StrongInductiveModel.foldRec
  apply Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
  intro ys hys
  rw [dite_eq_left hys]
  rfl

theorem Inductive.Sound.etaStruct (h : Inductive.Sound E₂ ε₂ η ls) {s c ps is maj} :
    ∀ hstruct : (E₂.get η).block.IsStructure s c,
    (∀ p, ε₂[γ] ⊨ ps p ≡ ps p : (E₂.get η).block.paramType ls ps p) →
    ε₂[γ] ⊨ maj ≡ maj : .ind η s ls ps is →
    ε₂[γ]⟦hstruct.rebuildTerm η ls ps maj⟧ = ε₂[γ]⟦maj⟧ := by
  have .intro (I := I) pre model hmap hb hdecl := h
  rw [hb]
  intro hstruct hps hmaj
  let vps : Slots ι.nparams := (ε₂[γ]⟦ps ·⟧)
  let vis := (ε₂[γ]⟦is ·⟧)
  have hmajMem := hmaj.mem
  simp only [Expr.denote, hdecl, StrongInductiveModel.meaning] at hmajMem
  simp only [Inductive.IsStructure.rebuildTerm, Expr.denote, hdecl, StrongInductiveModel.meaning]
  have ⟨d, ⟨vfds, hv⟩, xs, hx, ht, he⟩ := model.fibre_cases hmajMem
  by_cases hlevel : (I.level{ls}.eval ![]) = 0
  · rw [← he, hlevel, propVal_zero, propVal_zero]
  obtain rfl := (hstruct.ctor_unique d).symm
  have hfields (f) : ε₂[γ]⟦hstruct.projTerm η ls ps f maj⟧ = vfds f := by
    let mot := hstruct.projectionMotives η ls ps f
    let mins := (ε₂[γ]⟦hstruct.projectionCases η ls ps f mot · ·⟧)
    have hp := model.paramsReachable pre hmap hps
    have hiota := (model.family vps).run_eq hx (model.step vps mins)
      (model.value_injective hp (fun hz => (hlevel hz).elim))
    change model.meaning.run vps mins ⟨s, model.targetValues s c (Fin.append vps vfds)⟩
      (propVal _ (model.node vps ⟨s, c, vfds, hv⟩ xs)) = _ at hiota
    unfold StrongInductiveModel.step at hiota
    rw [ht, he,
      Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive),
      Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive)] at hiota
    rw [hstruct.projTerm_eq_recr, Expr.denote, hdecl,
      show (ε₂[γ]⟦hstruct.indices ·⟧) = vis from funext hstruct.no_indices.elim]
    refine hiota.trans ?_
    change Aczel.apps ε₂[γ]⟦hstruct.projectionCases η ls ps f mot s c⟧ vfds = _
    rw [hstruct.projectionCases_self]
    have hden := Ctx.denotes_fold_subst (I.ctors s c).ordinaryTele ls hmap
      Expr.lam Aczel.lam (fun _ _ _ => rfl) ps γ vps hp rfl
      (e := Expr.boundVars n (ι.ctors s c).nfields 0 f)
      (leaf := fun values => values f)
      (fun values => by simp [Expr.boundVars, Expr.denote])
    rw [Ctor.ordinaryTele, Ctor.ordinaryTeleAux_map] at hden
    refine (congrArg (fun fn => Aczel.apps fn vfds) hden).trans ?_
    exact hv.apps_lam (leaf := fun values => values f)
  rw [funext hfields, ← he, propVal_of_ne_zero hlevel, propVal_of_ne_zero hlevel]
  exact congrArg (entryValue s c vfds) (funext hstruct.no_recursive.elim)

end Metalean

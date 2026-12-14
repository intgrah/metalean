/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Rules.EtaStruct
public import Metalean.SetSemantics.Environment.Quotient
public import Metalean.Typing.InstLevel
import Metalean.SetTheory.ZFC.Aczel.Universe
import Metalean.SetSemantics.Inductive.Recursion

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

variable {ζ : Sigs}

theorem Inductive.Sound.map {ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
    {ε : Atom ζ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E ε η ls) (pre : E.as ⟶ E₂.as) (ha : AtomsMap pre.sigs ε ε₂) :
    Inductive.Sound E₂ ε₂ (η.map pre.sigs) ls := by
  have .intro p model hε hb hs hc hu := h
  refine .intro (p ≫ pre) model ?_ ?_
    (fun s ps is => (congrFun ha (.ind η s ls ps is)).trans (hs s ps is))
    (fun s c ps fs gs => (congrFun ha (.ctor η s c ls ps fs gs)).trans (hc s c ps fs gs))
    (fun s l ps ms cs is a =>
      (congrFun ha (.recr η s ls l ps ms cs is a)).trans (hu s l ps ms cs is a))
  · simpa [dsimp% Env.forget.map_comp p pre] using hε.trans ha
  · rw [dsimp% (Env.lookup _).naturality_apply pre η, Entry.block_map, hb]
    exact ((Env.forget ⋙ Inductive.functor ι).map_comp_apply p pre _).symm

theorem Inductive.Sound.ctor {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ₂ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E₂ ε₂ η ls) {n : Nat} {γ : Slots n}
    {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} :
    (∀ p, ε₂[γ] ⊨ ps₁ p ≡ ps₂ p : (E₂.get η).block.paramType ls ps₁ p) →
    (∀ f, ε₂[γ] ⊨ fds₁ f ≡ fds₂ f : ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) →
    (∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      ((E₂.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) →
    ε₂[γ] ⊨ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E₂.get η).block.ctors s c).targetIndex ls ps₁ fds₁) := by
  have .intro pre model hatoms hb hsorts hctors _ := h
  rw [hb]
  intro hps hfields hrecFields
  let vps : Slots ι.nparams := (ε₂[γ]⟦ps₁ ·⟧)
  let vfds : Fin (ι.ctors s c).nfields → ZFSet := (ε₂[γ]⟦fds₁ ·⟧)
  let vrecFds : Fin (ι.ctors s c).nrecFields → ZFSet := (ε₂[γ]⟦recFds₁ ·⟧)
  have hparamReach := model.paramsReachable pre hatoms hps
  have hfieldsReach := model.fieldSlotsReachable pre hatoms hparamReach hfields
  refine ⟨?_, ?_⟩
  · simp only [Expr.denote]
    rw [funext fun p => (hps p).eq, funext fun f => (hfields f).eq,
      funext fun f => (hrecFields f).eq]
  · change ε₂ (.ctor η s c ls vps vfds vrecFds) ∈ ε₂ (.ind η s ls vps _)
    rw [hctors, funext fun index =>
      model.targetIndexDenotes pre hatoms index, hsorts]
    exact model.entry_mem_block (model.ctorValid pre hatoms hsorts
      hparamReach hfieldsReach hrecFields)

def atomBelow {sig : Sig} (previous : Atom ζ 0 → ZFSet.{u}) :
    (Atom (.snoc ζ sig) 0 → ZFSet.{u}) →
    Atom (.snoc ζ sig) 0 → ZFSet.{u} :=
  fun fresh a => match a.unstep sig with
    | some old => previous old
    | none => fresh a

inductive Entry.Sound (pre : Env ζ) : {sig : Sig} → Entry ζ sig →
    (Atom (.snoc ζ sig) 0 → ZFSet.{u}) → Prop
  | axiom {nlevels : Nat} {type : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ ε[![]]⟦(type.map (.step .refl)){ls}⟧) :
    Sound pre (.axiom type) ε
  | opaque {nlevels : Nat} {type : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ ε[![]]⟦(type.map (.step .refl)){ls}⟧) :
    Sound pre (.opaque type) ε
  | def {nlevels : Nat} {type value : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ ε[![]]⟦(type.map (.step .refl)){ls}⟧)
    (unfolds : ∀ ls, ε (.const .here ls) = ε[![]]⟦(value.map (.step .refl)){ls}⟧) :
    Sound pre (.def type value) ε
  | inductive {ι : IndSig} {block : Inductive ζ ι} {ε}
    (sound : ∀ ls, Inductive.Sound (pre.snoc (.inductive block)) ε .here ls) :
    Sound pre (.inductive block) ε
  | quot {eqHead : Head ζ (.inductive Eq.sig)} {ε}
    (sound : Quot.RulesSound (pre.snoc (.quot eqHead)) ε .here) :
    Sound pre (.quot eqHead) ε

theorem atomBelow.map {sig : Sig} (ε : Atom ζ 0 → ZFSet.{u})
    (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc sig) ε (atomBelow ε fresh) := by
  funext a
  change atomBelow ε fresh (a.map (.step .refl)) = _
  rw [atomBelow, Atom.unstep_map_step]

structure Env.Model (E : Env ζ) where
  atoms : Atom ζ 0 → ZFSet.{u}
  semDecls : SemDecls E atoms ![]
  defEq : ∀ {nlevels} (η : Head ζ (.const .def nlevels)) ls,
    atoms (.const η ls) = atoms[![]]⟦(E.get η).defValue{ls}⟧
  quotientRules : ∀ η, Quot.RulesSound E atoms η
  inductiveModel : ∀ {ι} (η : Head ζ (.inductive ι)) ls, Inductive.Sound E atoms η ls

def Env.Model.nil : Model.{u} .nil where
  atoms _ := ∅
  semDecls := fun η => nomatch η
  defEq := fun η => nomatch η
  quotientRules := fun η => nomatch η
  inductiveModel := fun η => nomatch η

def Env.Model.snoc {pre : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    (m : Model.{u} pre) (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u})
    (h : Entry.Sound pre entry (atomBelow m.atoms fresh)) : Model.{u} (pre.snoc entry) := by
  have ha := atomBelow.map m.atoms fresh
  let p : pre.as ⟶ (pre.snoc entry).as := .step .refl
  refine ⟨atomBelow m.atoms fresh, ?_, ?_, ?_, ?_⟩
  · intro kind n η ls
    cases η with
    | here =>
      cases h with
      | «axiom» hm | «opaque» hm | «def» hm _ => exact hm ls
    | there η =>
      change m.atoms (.const η ls) ∈ _
      have hm := m.semDecls η ls
      rw [Env.get]
      cases he : pre.get η <;> rw [he] at hm <;>
        simpa [Entry.map, Entry.constType, ← Expr.map_instL, Expr.denote_map _ ha] using hm
  · intro n η ls
    cases η with
    | here =>
      have .def _ he := h
      exact he ls
    | there η =>
      change m.atoms (.const η ls) = _
      have hd := m.defEq η ls
      rw [Env.get]
      cases he : pre.get η
      rw [he] at hd
      simpa [Entry.map, Entry.defValue, ← Expr.map_instL, Expr.denote_map _ ha] using hd
  · intro η
    cases η with
    | here =>
      have .quot hq := h
      exact hq
    | there η => exact (m.quotientRules η).map p ha
  · intro ι η ls
    cases η with
    | here =>
      have .inductive hi := h
      exact hi ls
    | there η => exact (m.inductiveModel η ls).map p ha

theorem Inductive.Sound.invert {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {I : Inductive ζ ι} {s : Fin ι.nsorts} {ps : Slots ι.nparams}
    {is : Slots (ι.nindices s)} {a : ZFSet}
    (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = I)
    (hps : ε[![]] ⊨ ps : I.params{ls}) (ha : a ∈ ε (.ind η s ls ps is)) :
    ∃ c, ∃ δ : Slots (ι.nparams + (ι.ctors s c).nfields),
      (∀ i, δ (i.castAdd (ι.ctors s c).nfields) = ps i) ∧
      (ε[![]] ⊨ δ : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      ∀ i, ε[δ]⟦((I.ctors s c).targetIndices i){ls}⟧ = is i := by
  have .intro pre model hε hblock hs _ _ := h
  obtain rfl := hb.symm.trans hblock
  have hp := hps
  simp only [Inductive.map, ← Ctx.map_instL, SemCtx, Ctx.get_map, Expr.denote_map pre.sigs hε] at hp
  rw [hs] at ha
  have ⟨c, args, hargs, hv, _⟩ := model.fibre_cases (s := s) ha
  have hf := hargs.ordinary
  refine ⟨c, Fin.append ps args.1, Fin.append_left ps args.1, ?_, ?_⟩
  · intro v
    have hfield := model.ordinarySemCtx (s := s) (c := c) hp hf v
    rw [← Expr.denote_map pre.sigs hε, ← Ctx.get_map] at hfield
    simpa [Inductive.map, Ctor.map, Field.map] using hfield
  · intro i
    simpa [Inductive.map, Ctor.map, StrongInductiveModel.targetValues] using
      (Expr.denote_map pre.sigs hε _ _).trans (congrFun hv i)

theorem Env.Model.soundness {E : Env ζ} (m : Env.Model.{u} E) :
    SemSound E m.atoms ![] := by
  intro n Γ e₁ e₂ t h γ hρ
  induction h with
  | @var n Γ v _ _ _ => exact ⟨rfl, hρ v⟩
  | symm _ ih => exact (ih γ hρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ hρ).trans (ih₂ γ hρ)
  | @sortDF n Γ l =>
    refine ⟨rfl, ?_⟩
    simpa! using sort_mem_succ (l.eval ![])
  | defeqDF _ _ iht ihe =>
    have ht := iht γ hρ
    have he := ihe γ hρ
    exact ⟨he.eq, ht.eq ▸ he.mem⟩
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    have hp := ihp γ hρ
    have h₁ := ih₁ γ hρ
    have h₂ := ih₂ γ hρ
    exact ⟨eq_of_mem_truth hp.mem h₁.mem h₂.mem, h₁.mem⟩
  | @forallEDF n Γ l₁ l₂ t₁ t₂ body₁ body₂ _ _ _ iht ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.pi _ _ = Aczel.pi _ _
      rw [← ht.eq]
      exact Aczel.pi_congr fun x hx => (hbody x hx).eq
    · change Aczel.pi _ _ ∈ S_ ((l₁.imax l₂).eval ![])
      rw [Level.eval_imax]
      exact pi_mem_sort_imax ht.mem fun x hx => (hbody x hx).mem
  | @lamDF n Γ _ _ t₁ t₂ body₁ body₂ bt _ _ _ _ _ iht _ _ ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.lam _ _ = Aczel.lam _ _
      rw [← ht.eq]
      exact Aczel.lam_congr fun x hx => (hbody x hx).eq
    · exact Aczel.lam_mem_pi fun x hx => (hbody x hx).mem
  | @appDF n Γ _ _ f₁ f₂ a₁ a₂ t bt _ _ _ _ _ _ _ ihf iha _ =>
    have hf := ihf γ hρ
    have ha := iha γ hρ
    constructor
    · exact congr(Aczel.app $hf.eq $ha.eq)
    · simp
      exact Aczel.app_mem hf.mem ha.mem
  | @beta n Γ _ _ e t body bt _ _ _ _ _ _ _ _ ihbody ihe _ _ =>
    have he := ihe γ hρ
    have hbody := ihbody (γ.snoc m.atoms[γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : m.atoms[γ]⟦Expr.app (.lam t body) e⟧ =
        m.atoms[γ]⟦body.inst e⟧ := by
      simpa! using Aczel.app_lam he.mem
    refine ⟨heq, ?_⟩
    simpa [heq] using hbody.mem
  | zeta _ _ _ _ _ _ _ ihbody =>
    have hbody := ihbody γ hρ
    refine ⟨?_, ?_⟩
    · simp!
    · simpa! using hbody.mem
  | @eta n Γ _ _ e t bt _ _ _ _ _ _ _ _ _ ihe =>
    have he := ihe γ hρ
    have heq : m.atoms[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ =
        m.atoms[γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩
  | @constDF n ℓ' kind Γ η ls _ _ _ =>
    refine ⟨rfl, ?_⟩
    simpa! using m.semDecls η ls
  | @indDF _ _ _ η _ ls _ _ _ _ _ _ ihps ihis =>
    have .intro pre model _ hb hs _ _ := m.inductiveModel η ls
    constructor
    · simp only [Expr.denote]
      rw [funext fun p => (ihps p γ hρ).eq, funext fun i => (ihis i γ hρ).eq]
    · simp only [Expr.denote, hs, hb]
      exact model.fibre_mem_sort _ _
  | ctorDF _ _ _ _ _ _ ihps ihfields ihrecFields _ _ _ =>
    exact (m.inductiveModel _ _).ctor (fun p => ihps p γ hρ) (fun f => ihfields f γ hρ)
      fun f => ihrecFields f γ hρ
  | @recrDF _ _ _ η _ ls l ps _ ms _ mins _ _ _ _ _ hallowed _ _ _ _ _ _
      ihps ihms ihmins ihis ihmaj _ =>
    have .intro (I := I) pre model hatoms hb hsorts hctors hrecr := m.inductiveModel η ls
    constructor
    · simp only [Expr.denote]
      rw [funext fun p => (ihps p γ hρ).eq, funext fun s => (ihms s γ hρ).eq,
        funext₂ fun s c => (ihmins s c γ hρ).eq, funext fun i => (ihis i γ hρ).eq,
        (ihmaj γ hρ).eq]
    · rw [hb] at ihps ihms ihmins hallowed
      simp only [Expr.denote, Expr.denote_apps, hrecr]
      have hp := model.paramsReachable pre hatoms fun p => ihps p γ hρ
      have hstep := model.stepSound pre hatoms hsorts hctors γ l
        ((I.recAllowed_map pre.sigs ls l).mp hallowed) ps ms mins hp
        (fun i => (ihms i γ hρ).mem) (fun i j => (ihmins i j γ hρ).mem)
      have hm := (ihmaj γ hρ).mem
      simp only [Expr.denote, hsorts] at hm
      exact hstep.mem hm
  | @quotDF _ _ η _ _ _ _ _ _ _ ihα ihr =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    refine ⟨by simp! [hα.eq, hr.eq], ?_⟩
    simpa! [h.quotAtom] using quotientCarrier_mem_sort (r := _) hα.mem
  | @quotMkDF _ _ η _ _ _ _ _ _ _ _ _ _ ihα ihr iha =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    have ha := iha γ hρ
    refine ⟨by simp! [hα.eq, hr.eq, ha.eq], ?_⟩
    simp only [Expr.denote, h.quotMkAtom, h.quotAtom]
    exact quotientMk_mem ha.mem
  | @quotLiftDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    have hβ := ihβ γ hρ
    have hf := ihf γ hρ
    have hh := ihh γ hρ
    have ha := iha γ hρ
    refine ⟨by simp! [hα.eq, hr.eq, hβ.eq, hf.eq, hh.eq, ha.eq], ?_⟩
    have hp := hh.mem
    rw [denote_compatType] at hp
    simp only [Expr.denote, h.liftAtom]
    exact quotientLiftResult_mem (h.separates _) hα.mem hβ.mem
      (by simpa! [quotientArrow] using hf.mem) hp (by simpa! [h.quotAtom] using ha.mem)
  | @quotIndDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    have hβ := ihβ γ hρ
    have hf := ihf γ hρ
    have ha := iha γ hρ
    refine ⟨by simp! [hα.eq, hr.eq, hβ.eq, hf.eq, ha.eq], ?_⟩
    simp only [Expr.denote, h.indAtom]
    have hm := hβ.mem
    have hn := hf.mem
    have hx := ha.mem
    simp! [Quot.motiveType, Quot.minorType, Quot.minorQuotMk, h.quotAtom, h.quotMkAtom] at hm hn hx
    exact quotientIndResult_mem hm hn hx
  | @quotIota _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα _ ihβ ihf ihh iha ihlift _ =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hβ := ihβ γ hρ
    have hf := ihf γ hρ
    have hh := ihh γ hρ
    have ha := iha γ hρ
    have hlift := ihlift γ hρ
    refine ⟨?_, hlift.mem⟩
    have hp := hh.mem
    rw [denote_compatType] at hp
    simp only [Expr.denote, h.quotMkAtom, h.liftAtom]
    exact quotientLiftResult_mk (h.separates _) hα.mem hβ.mem
      (by simpa! [quotientArrow] using hf.mem) hp ha.mem
  | iota hallowed _ _ _ _ _ _ _ _ ihps ihms ihmins ihfields ihrecFields _ ihlhs _ =>
    exact ⟨(m.inductiveModel _ _).iota hallowed (fun p => ihps p γ hρ) (fun s => ihms s γ hρ)
      (fun s c => ihmins s c γ hρ) (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ),
      (ihlhs γ hρ).mem⟩
  | etaStruct h _ _ _ ihps ihmaj _ =>
    have heq := (m.inductiveModel _ _).etaStruct h (fun p => ihps p γ hρ) (ihmaj γ hρ)
    exact ⟨heq, heq.symm ▸ (ihmaj γ hρ).mem⟩
  | @delta _ _ _ η ls _ _ _ _ _ =>
    exact ⟨by simpa! using m.defEq η ls, by simpa! using m.semDecls η ls⟩

theorem Env.Model.soundness_inst {E : Env ζ} (m : Env.Model.{u} E)
    {ℓ : Nat} (ls : Param ℓ → Level 0) :
    SemSound E (fun a => m.atoms a{ls}) (Level.eval ![] ∘ ls) := by
  intro n Γ e₁ e₂ t h γ hγ
  have hγ' : m.atoms[![]] ⊨ γ : Γ{ls} := by simpa [SemCtx, ← Ctx.get_instL] using hγ
  have hs := m.soundness (h.instLevel ls) γ hγ'
  exact ⟨by simpa using hs.eq, by simpa using hs.mem⟩

def Env.Model.addConst {pre : Env ζ} {kind : ConstKind} {nlevels : Nat}
    {entry : Entry ζ (.const kind nlevels)} (m : Model.{u} pre)
    (v : (Fin nlevels → Level 0) → ZFSet.{u})
    (hsound : ∀ ε : Atom (.snoc ζ (.const kind nlevels)) 0 → ZFSet.{u},
      AtomsMap (.step .refl) m.atoms ε →
      (∀ ls, ε (.const .here ls) = v ls) →
      Entry.Sound pre entry ε) : Model.{u} (pre.snoc entry) :=
  let fresh : Atom (.snoc ζ (.const kind nlevels)) 0 → ZFSet.{u}
    | .const .here ls => v ls
    | _ => ∅
  m.snoc fresh (hsound _ (atomBelow.map m.atoms fresh) fun _ => rfl)

noncomputable def Env.Model.addAxiom {pre : Env ζ} {nlevels : Nat}
    {type : Expr ζ nlevels 0} (m : Model.{u} pre)
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.atoms[![]]⟦type{ls}⟧) :
    Model.{u} (pre.snoc (.axiom type)) := by
  apply m.addConst fun ls => (hvalid ls).choose
  intro ε hatoms hvalue
  refine .axiom fun ls => ?_
  rw [hvalue, ← Expr.map_instL, Expr.denote_map _ hatoms]
  exact (hvalid ls).choose_spec

noncomputable def Env.Model.addOpaque {pre : Env ζ} {ℓ : Nat}
    {t : Expr ζ ℓ 0} (m : Model.{u} pre)
    (hwf : EntryWF pre (.opaque t)) : Model.{u} (pre.snoc (.opaque t)) := by
  have hex : ∃ e, pre[.nil] ⊢ e : t :=
    have @EntryWF.opaque _ _ _ e _ heq _ := hwf
    ⟨e, heq⟩
  apply m.addConst (m.atoms[![]]⟦hex.choose{·}⟧)
  intro ε hatoms heq
  refine .opaque fun ls => ?_
  rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]
  simpa using (m.soundness_inst ls hex.choose_spec ![] .nil).mem

noncomputable def Env.Model.addDef {pre : Env ζ} {ℓ : Nat}
    {t e : Expr ζ ℓ 0} (m : Model.{u} pre)
    (hwf : EntryWF pre (.def t e)) : Model.{u} (pre.snoc (.def t e)) := by
  apply m.addConst (m.atoms[![]]⟦e{·}⟧)
  intro ε hatoms heq
  refine .def (fun ls => ?_) fun ls => ?_
  · have .def _ htyped := hwf
    rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]
    simpa using (m.soundness_inst ls htyped ![] .nil).mem
  · rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]

end Metalean

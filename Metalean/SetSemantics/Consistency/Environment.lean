/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Rules.EtaStruct
public import Metalean.SetSemantics.Environment.Quotient
public import Metalean.Typing.InstLevel

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

variable {ζ : Sigs}

inductive Inductive.Sound (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop where
  | intro {ζ₀ : Sigs} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (pre : E₀.as ⟶ E.as) (model : StrongInductiveModel.{u} E₀ I ls) :
    AtomsMap pre.sigs model.atoms ε →
    (E.get η).block = I.map pre.sigs →
    (∀ s ps is, ε (.ind η s ls ps is) = model.sortValue s ps is) →
    (∀ s c ps fs gs, ε (.ctor η s c ls ps fs gs) = model.ctorResult s c ps fs gs) →
    (∀ s l ps ms cs is a, ε (.recr η s ls l ps ms cs is a) =
      model.recLeaf s (RecSlots.mk ps ms cs is a)) →
    Inductive.Sound E ε η ls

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

theorem Inductive.Sound.rules {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E ε η ls) :
    Inductive.SemRules ε ![] (E.get η).block η ls := by
  have .intro pre model hε hb hs hc hu := h
  rw [hb]
  exact model.semRules pre hε hs hc hu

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

inductive Env.Sound : {ζ : Sigs} → Env ζ → (Atom ζ 0 → ZFSet.{u}) → Prop
  | nil {ε} : Sound .nil ε
  | snoc {ζ : Sigs} {sig : Sig} {pre : Env ζ} {entry : Entry ζ sig}
    {ε : Atom ζ 0 → ZFSet.{u}} {fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}}
    (previous : Sound pre ε)
    (latest : Entry.Sound pre entry (atomBelow ε fresh)) :
    Sound (pre.snoc entry) (atomBelow ε fresh)

structure Env.Model (E : Env ζ) where
  atoms : Atom ζ 0 → ZFSet.{u}
  sound : E.Sound atoms

def Env.Model.nil : Model.{u} .nil := ⟨fun _ => ∅, .nil⟩

def Env.Model.snoc {pre : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    (m : Model.{u} pre) (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u})
    (h : Entry.Sound pre entry (atomBelow m.atoms fresh)) : Model.{u} (pre.snoc entry) :=
  ⟨atomBelow m.atoms fresh, .snoc m.sound h⟩

namespace Env.Sound

variable {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (h : Env.Sound E ε)

include h

theorem lookup {sig : Sig} (η : Head ζ sig) :
    ∃ (ζ₁ : Sigs) (E₁ : Env ζ₁) (entry : Entry ζ₁ sig)
      (ε₁ : Atom (ζ₁.snoc sig) 0 → ZFSet.{u}) (pre : (E₁.snoc entry).as ⟶ E.as),
      η = Head.map pre.sigs .here ∧ AtomsMap pre.sigs ε₁ ε ∧ Entry.Sound E₁ entry ε₁ := by
  induction h with
  | nil => nomatch η
  | @snoc ζ sig pre entry ε fresh _ latest ih =>
    cases η with
    | here =>
      refine ⟨_, pre, entry, _, .refl, rfl, ?_, latest⟩
      funext a
      exact congrArg _ ((Atom.functor 0).map_id_apply _ a)
    | there η =>
      obtain ⟨_, E₁, e, ε₁, p, rfl, ha, he⟩ := ih η
      exact ⟨_, E₁, e, ε₁, .step p, rfl, ha.trans (atomBelow.map ε fresh), he⟩

theorem constMem {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level 0) :
    ε (.const η ls) ∈ ε[![]]⟦(E.get η).constType{ls}⟧ := by
  obtain ⟨_, _, _, ε₁, p, rfl, ha, he⟩ := h.lookup η
  rw [Env.get_map p, dsimp% (Entry.constTypeNatTrans _ _).naturality_apply p.sigs _,
    ← Expr.map_instL, Expr.denote_map _ ha,
    show ε (.const (.map p.sigs .here) ls) = ε₁ (.const .here ls) from congrFun ha (.const .here ls)]
  cases he with
  | «axiom» hm | «opaque» hm | «def» hm _ => exact hm ls

theorem defEq {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0) :
    ε (.const η ls) = ε[![]]⟦(E.get η).defValue{ls}⟧ := by
  obtain ⟨_, _, _, _, p, rfl, ha, he⟩ := h.lookup η
  rw [Env.get_map p, dsimp% (Entry.defValueNatTrans _).naturality_apply p.sigs _,
    ← Expr.map_instL, Expr.denote_map _ ha]
  cases he with
  | «def» _ hunfolds => exact (congrFun ha (.const .here ls)).trans (hunfolds ls)

theorem quotientRules (η : Head ζ .quot) : Quot.RulesSound E ε η := by
  obtain ⟨_, _, _, _, p, rfl, ha, he⟩ := h.lookup η
  cases he with
  | quot hs => exact hs.map p ha

theorem inductiveModel {ι : IndSig} (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) : Inductive.Sound E ε η ls := by
  obtain ⟨_, _, _, _, p, rfl, ha, he⟩ := h.lookup η
  cases he with
  | «inductive» hs => exact (hs ls).map p ha

end Env.Sound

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
  rw [hs, StrongInductiveModel.sortValue] at ha
  have hx := mem_fibre.mp (propGet_mem ha)
  rw [StrongInductiveModel.block, ← indSet_unfold (model.mapsTo ps)] at hx
  have ⟨t, c, args, hargs, he⟩ := mem_indOp.mp hx
  rw [model.codeOf_targetIndex, entry_eq] at he
  have hk := sortKey_injective (pair_inj.mp he).1
  obtain rfl : s = t := Fin.ext (congrArg Prod.fst hk).symm
  have hv := Encode.injective (congrArg Prod.snd hk)
  have hf := (CtorCode.mem_argSet.mp hargs).1
  refine ⟨c, (model.codeOf s c).values ps args,
    fun i => congrFun (Reachable.base (reach := (· = ps)) hf) i, ?_, ?_⟩
  · intro v
    have hfield := model.ordinarySemCtx (s := s) (c := c) hp hf v
    rw [← Expr.denote_map pre.sigs hε, ← Ctx.get_map] at hfield
    simpa [Inductive.map, Ctor.map, Field.map] using hfield
  · intro i
    simpa [Inductive.map, Ctor.map] using (Expr.denote_map pre.sigs hε _ _).trans
      ((model.targetValues_denotes s c _ (Reachable.mono hf fun _ h => h ▸ hp) i).trans
        (congrFun hv i))

theorem Env.Model.semDecls {E : Env ζ} (m : Env.Model.{u} E) :
    SemDecls E m.atoms ![] :=
  fun η ls => m.sound.constMem η ls

theorem Env.Model.semDeclRules {E : Env ζ} (m : Env.Model.{u} E) :
    SemDeclRules E m.atoms ![] :=
  { inductiveRules := fun _ {ι} η ls => (m.sound.inductiveModel η ls).rules
    quotientRules := fun _ η => (m.sound.quotientRules η).rules
    delta := fun {_ _ _ η ls} _ =>
      ⟨by simpa! using m.sound.defEq η ls, by simpa! using m.sound.constMem η ls⟩ }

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
    {t : Expr ζ ℓ 0} (m : Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.opaque t)) : Model.{u} (pre.snoc (.opaque t)) := by
  have hex : ∃ e, pre[.nil] ⊢ e : t :=
    have @EntryWF.opaque _ _ _ e _ heq _ := hwf
    ⟨e, heq⟩
  apply m.addConst (m.atoms[![]]⟦hex.choose{·}⟧)
  intro ε hatoms heq
  refine .opaque fun ls => ?_
  rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]
  exact (soundness m.semDecls m.semDeclRules hE (hex.choose_spec.instLevel ls) ![] .nil).mem

noncomputable def Env.Model.addDef {pre : Env ζ} {ℓ : Nat}
    {t e : Expr ζ ℓ 0} (m : Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.def t e)) : Model.{u} (pre.snoc (.def t e)) := by
  apply m.addConst (m.atoms[![]]⟦e{·}⟧)
  intro ε hatoms heq
  refine .def (fun ls => ?_) fun ls => ?_
  · have .def _ htyped := hwf
    rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]
    exact (soundness m.semDecls m.semDeclRules hE (htyped.instLevel ls) ![] .nil).mem
  · rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]

end Metalean

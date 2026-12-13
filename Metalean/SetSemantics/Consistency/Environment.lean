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
  rw [hs, StrongInductiveModel.sortValue] at ha
  have ⟨c, args, hargs, hv, _⟩ := model.fibre_cases (s := s) (propGet_mem ha)
  have hf := hargs.ordinary
  refine ⟨c, Fin.append ps args.1, Fin.append_left ps args.1, ?_, ?_⟩
  · intro v
    have hfield := model.ordinarySemCtx (s := s) (c := c) hp hf v
    rw [← Expr.denote_map pre.sigs hε, ← Ctx.get_map] at hfield
    simpa [Inductive.map, Ctor.map, Field.map] using hfield
  · intro i
    simpa [Inductive.map, Ctor.map, StrongInductiveModel.targetValues] using
      (Expr.denote_map pre.sigs hε _ _).trans (congrFun hv i)

theorem Env.Model.semDeclRules {E : Env ζ} (m : Env.Model.{u} E) :
    SemDeclRules E m.atoms ![] :=
  { inductiveRules := fun _ {ι} η ls => (m.inductiveModel η ls).rules
    quotientRules := fun _ η => (m.quotientRules η).rules
    delta := fun {_ _ _ η ls} _ =>
      ⟨by simpa! using m.defEq η ls, by simpa! using m.semDecls η ls⟩ }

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

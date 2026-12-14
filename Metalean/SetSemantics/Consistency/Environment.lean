/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Rules
public import Metalean.SetSemantics.Quotient

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

variable {ζ : Sigs}

def atomBelow {sig : Sig} (previous : Atom ζ 0 → ZFSet.{u}) :
    (Atom (.snoc ζ sig) 0 → ZFSet.{u}) →
    Atom (.snoc ζ sig) 0 → ZFSet.{u} :=
  fun fresh a => match a.unstep sig with
    | some old => previous old
    | none => fresh a

inductive Entry.Sound (pre : Env ζ) (atoms : Atom ζ 0 → ZFSet.{u}) :
    {sig : Sig} → Entry ζ sig → (Atom (.snoc ζ sig) 0 → ZFSet.{u}) → Prop
  | axiom {nlevels : Nat} {type : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ atoms[![]]⟦type{ls}⟧) :
    Sound pre atoms (.axiom type) ε
  | opaque {nlevels : Nat} {type : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ atoms[![]]⟦type{ls}⟧) :
    Sound pre atoms (.opaque type) ε
  | def {nlevels : Nat} {type value : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ atoms[![]]⟦type{ls}⟧)
    (unfolds : ∀ ls, ε (.const .here ls) = atoms[![]]⟦value{ls}⟧) :
    Sound pre atoms (.def type value) ε
  | inductive {ι : IndSig} {block : Inductive ζ ι} {ε}
    (sound : ∀ ls, Inductive.Sound (pre.snoc (.inductive block)) ε .here ls) :
    Sound pre atoms (.inductive block) ε
  | quot {eqHead : Head ζ (.inductive Eq.sig)} {ε}
    (sound : Quot.RulesSound (pre.snoc (.quot eqHead)) ε .here) :
    Sound pre atoms (.quot eqHead) ε

theorem atomBelow.map {sig : Sig} (ε : Atom ζ 0 → ZFSet.{u})
    (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc sig) ε (atomBelow ε fresh) := by
  funext a
  change atomBelow ε fresh (a.map (.step .refl)) = _
  rw [atomBelow, Atom.unstep_map_step]

structure Env.Model (E : Env ζ) where
  atoms : Atom ζ 0 → ZFSet.{u}
  semDecls : ∀ {kind nlevels} (η : Head ζ (.const kind nlevels)) ls,
    atoms (.const η ls) ∈ atoms[![]]⟦(E.get η).constType{ls}⟧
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
    (h : Entry.Sound pre m.atoms entry (atomBelow m.atoms fresh)) : Model.{u} (pre.snoc entry) := by
  have ha := atomBelow.map m.atoms fresh
  let p : pre.as ⟶ (pre.snoc entry).as := .step .refl
  refine ⟨atomBelow m.atoms fresh, ?_, ?_, ?_, ?_⟩
  · intro kind n η ls
    cases η <;> rw [Env.get, dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← Expr.map_instL, Expr.denote_map _ ha]
    · cases h with
      | «axiom» hm | «opaque» hm | «def» hm _ => exact hm ls
    · exact m.semDecls _ ls
  · intro n η ls
    cases η <;> rw [Env.get, dsimp% (Entry.defValueNatTrans _).naturality_apply,
      ← Expr.map_instL, Expr.denote_map _ ha]
    · have .def _ he := h
      exact he ls
    · exact m.defEq _ ls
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

def constAtoms {kind : ConstKind} {ℓ : Nat} (v : (Fin ℓ → Level 0) → ZFSet.{u}) :
    Atom (.snoc ζ (.const kind ℓ)) 0 → ZFSet.{u}
  | .const .here ls => v ls
  | _ => ∅

noncomputable def Env.Model.addAxiom {pre : Env ζ} {nlevels : Nat}
    {type : Expr ζ nlevels 0} (m : Model.{u} pre)
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.atoms[![]]⟦type{ls}⟧) :
    Model.{u} (pre.snoc (.axiom type)) :=
  m.snoc (constAtoms fun ls => (hvalid ls).choose) (.axiom fun ls => (hvalid ls).choose_spec)

end Metalean

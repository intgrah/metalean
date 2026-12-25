/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Model.Basic
public import Metalean.SetSemantics.Inductive

import Metalean.Typing.Env

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs}

def SemEnv.snoc {sig : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig.levels → Level 0) → sig.Value.{u}) : SemEnv (.snoc ζ sig) 0 where
  get {s} η :=
    if h : η.position = ζ.length then
      have he : s = sig := η.valid.unique (h.symm ▸ Sigs.At.here)
      he.symm ▸ fresh
    else
      ε.get (sig := s) ⟨η.position, by
        have ⟨p, hp⟩ := η
        cases hp with
        | here => exact absurd rfl h
        | there hp => exact hp⟩

@[simp] theorem SemEnv.snoc_here {sig : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig.levels → Level 0) → sig.Value.{u}) :
    (ε.snoc fresh).get .here = fresh := by
  simp [snoc, Head.here]

@[simp] theorem SemEnv.snoc_there {sig sig₁ : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig₁.levels → Level 0) → sig₁.Value.{u}) (η : Head ζ sig) :
    (ε.snoc fresh).get η.there = ε.get η := by
  simp [snoc, Head.there, Nat.ne_of_lt η.position_lt]

/--
The proposed interpretation of the declaration satisfies its semantic obligations
over the preceding environment.
-/
inductive Entry.Sound (pre : Env ζ) (ε : SemEnv.{u} ζ 0) :
    {sig : Sig} → Entry ζ sig → ((Fin sig.levels → Level 0) → sig.Value.{u}) → Prop
  | axiom {nlevels : Nat} {type : Expr ζ nlevels 0} {v : (Fin nlevels → Level 0) → ZFSet.{u}}
    (mem : ∀ ls, v ls ∈ ε[![]]⟦type{ls}⟧) :
    Sound pre ε (.axiom type) v
  | opaque {nlevels : Nat} {type : Expr ζ nlevels 0} {v : (Fin nlevels → Level 0) → ZFSet.{u}}
    (mem : ∀ ls, v ls ∈ ε[![]]⟦type{ls}⟧) :
    Sound pre ε (.opaque type) v
  | def {nlevels : Nat} {type value : Expr ζ nlevels 0}
    (mem : ∀ ls : Fin nlevels → Level 0, ε[![]]⟦value{ls}⟧ ∈ ε[![]]⟦type{ls}⟧) :
    Sound pre ε (.def type value) (fun ls => ε[![]]⟦value{ls}⟧)
  | inductive {ι : IndSig} {block : Inductive ζ ι} {v : (Fin ι.nlevels → Level 0) → ι.Interp.{u}}
    (sound : ∀ ls, Inductive.Sound (pre.snoc (.inductive block))
      (ε.snoc (sig := .inductive ι) v) .here ls) :
    Sound pre ε (.inductive block) v
  | quot {eqHead : Head ζ (.inductive Eq.sig)} :
    Sound pre ε (.init_quot eqHead) (fun _ => PUnit.unit)

/--
Constants inhabit their declared types, definitions denote their bodies and inductive
blocks have sound interpretations.
-/
structure Env.Model (E : Env ζ) where
  interp : SemEnv.{u} ζ 0
  semDecls : ∀ {kind nlevels} (η : Head ζ (.const kind nlevels)) ls,
    interp.get η ls ∈ interp[![]]⟦(E.get η).constType{ls}⟧
  defEq : ∀ {nlevels} (η : Head ζ (.const .def nlevels)) ls,
    interp.get η ls = interp[![]]⟦(E.get η).defValue{ls}⟧
  inductiveModel : ∀ {ι} (η : Head ζ (.inductive ι)) ls, Inductive.Sound E interp η ls

def Env.Model.nil : Model.{u} .nil where
  interp := ⟨fun η => nomatch η.valid⟩
  semDecls η := nomatch η.valid
  defEq η := nomatch η.valid
  inductiveModel η := nomatch η.valid

def Env.Model.snoc {pre : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    (m : Model.{u} pre) (fresh : (Fin sig.levels → Level 0) → sig.Value.{u})
    (h : Entry.Sound pre m.interp entry fresh) : Model.{u} (pre.snoc entry) := by
  let p : Env.Prefix pre (pre.snoc entry) := .step .refl
  have ha : SemEnv.Agrees p.sigs m.interp (m.interp.snoc fresh) :=
    fun η ls => congrFun (m.interp.snoc_there fresh η) ls
  refine ⟨m.interp.snoc fresh, ?_, ?_, ?_⟩
  · intro kind n η ls
    cases η using Head.casesSnoc <;>
      simp only [Env.get_here, Env.get_there, SemEnv.snoc_here, SemEnv.snoc_there,
        Entry.constType_map, ← Expr.map_instL, Expr.denote_map _ ha]
    · cases h with
      | «axiom» hm | «opaque» hm | «def» hm => exact hm ls
    · exact m.semDecls _ ls
  · intro n η ls
    cases η using Head.casesSnoc <;>
      simp only [Env.get_here, Env.get_there, SemEnv.snoc_here, SemEnv.snoc_there,
        Entry.defValue_map, ← Expr.map_instL, Expr.denote_map _ ha]
    · cases h
      rfl
    · exact m.defEq _ ls
  · intro ι η ls
    cases η using Head.casesSnoc with
    | here =>
      have .inductive hi := h
      exact hi ls
    | there η => exact (m.inductiveModel η ls).map p ha

theorem Env.Model.separates {E : Env ζ} (m : Model.{u} E) (hE : E ⊢ ok)
    (η : Head ζ .init_quot) (l : Level 0) :
    EqualitySeparates fun b x y =>
      (m.interp.get (E.get η).eqHead (fun _ => l)).block ![b, x] (fun i => i.elim0) ⟨0, ![y]⟩ := by
  intro α x y _ hraw
  have ⟨c, _, _, ht⟩ := (m.inductiveModel (E.get η).eqHead (fun _ => l)).invert
    (hE.eqBlock η) (ps := ![α, x]) hraw
  obtain rfl := Fin.eq_zero c
  simpa! [Eq.ctorDecl, Fin.append] using ht 0

noncomputable def Env.Model.addAxiom {pre : Env ζ} {nlevels : Nat}
    {type : Expr ζ nlevels 0} (m : Model.{u} pre)
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.interp[![]]⟦type{ls}⟧) :
    Model.{u} (pre.snoc (.axiom type)) :=
  m.snoc (fun ls => (hvalid ls).choose) (.axiom fun ls => (hvalid ls).choose_spec)

/--
Term equality holds when every realisation of the context gives the two terms the
same value in the denotation of their type.
-/
def SetSemantics.model (ε : SemEnv.{u} ζ 0) (E : Env ζ) : Interpretation E 0 where
  termEq Γ a b A := ∀ γ, ε[![]] ⊨ γ : Γ → ε[![]; γ] ⊨ a ≡ b : A
  choiceEq {_} Γ {_} F₁ _ {_} fd₁ _ q₁ q₂ := SemChoiceEq E ε Γ F₁ fd₁ q₁ q₂

end Metalean

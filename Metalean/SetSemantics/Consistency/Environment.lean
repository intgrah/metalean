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

def SemEnv.snoc {sig : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig.levels → Level 0) → sig.Value.{u}) : SemEnv (.snoc ζ sig) 0 where
  get
    | .here => fresh
    | .there η => ε.get η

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
  | quot {eqHead : Head ζ (.inductive Eq.sig)}
    (separates : ∀ l : Level 0, EqualitySeparates (l.eval ![]) fun b x y =>
      (ε.get eqHead (fun _ => l)).block ![b, x] ⟨0, ![y]⟩) :
    Sound pre ε (.quot eqHead) (fun _ => PUnit.unit)

structure Env.Model (E : Env ζ) where
  interp : SemEnv.{u} ζ 0
  semDecls : ∀ {kind nlevels} (η : Head ζ (.const kind nlevels)) ls,
    interp.get η ls ∈ interp[![]]⟦(E.get η).constType{ls}⟧
  defEq : ∀ {nlevels} (η : Head ζ (.const .def nlevels)) ls,
    interp.get η ls = interp[![]]⟦(E.get η).defValue{ls}⟧
  separates : ∀ (η : Head ζ .quot) (l : Level 0), EqualitySeparates (l.eval ![]) fun b x y =>
    (interp.get (E.get η).eqHead (fun _ => l)).block ![b, x] ⟨0, ![y]⟩
  inductiveModel : ∀ {ι} (η : Head ζ (.inductive ι)) ls, Inductive.Sound E interp η ls

def Env.Model.nil : Model.{u} .nil where
  interp := ⟨fun η => nomatch η⟩
  semDecls := fun η => nomatch η
  defEq := fun η => nomatch η
  separates := fun η => nomatch η
  inductiveModel := fun η => nomatch η

def Env.Model.snoc {pre : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    (m : Model.{u} pre) (fresh : (Fin sig.levels → Level 0) → sig.Value.{u})
    (h : Entry.Sound pre m.interp entry fresh) : Model.{u} (pre.snoc entry) := by
  let p : pre.as ⟶ (pre.snoc entry).as := .step .refl
  have ha : SemEnv.Agrees (.step .refl : ζ ⟶ ζ.snoc sig) m.interp (m.interp.snoc fresh) :=
    fun _ _ => rfl
  refine ⟨m.interp.snoc fresh, ?_, ?_, ?_, ?_⟩
  · intro kind n η ls
    cases η <;> rw [Env.get, dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← Expr.map_instL, Expr.denote_map _ ha]
    · cases h with
      | «axiom» hm | «opaque» hm | «def» hm => exact hm ls
    · exact m.semDecls _ ls
  · intro n η ls
    cases η <;> rw [Env.get, dsimp% (Entry.defValueNatTrans _).naturality_apply,
      ← Expr.map_instL, Expr.denote_map _ ha]
    · cases h
      rfl
    · exact m.defEq _ ls
  · intro η
    cases η with
    | here =>
      have .quot hq := h
      exact hq
    | there η =>
      rw [Env.get, dsimp% Entry.eqHeadNatTrans.naturality_apply]
      exact m.separates η
  · intro ι η ls
    cases η with
    | here =>
      have .inductive hi := h
      exact hi ls
    | there η => exact (m.inductiveModel η ls).map p ha

noncomputable def Env.Model.addAxiom {pre : Env ζ} {nlevels : Nat}
    {type : Expr ζ nlevels 0} (m : Model.{u} pre)
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.interp[![]]⟦type{ls}⟧) :
    Model.{u} (pre.snoc (.axiom type)) :=
  m.snoc (fun ls => (hvalid ls).choose) (.axiom fun ls => (hvalid ls).choose_spec)

end Metalean

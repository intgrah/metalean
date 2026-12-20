/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Quot

import Metalean.Meta.Typing

@[expose] public section

/-! # Built in environment
Here we define and check the builtins, then assemble a base environment.
-/

namespace Metalean

universe u

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ}

/-
We already had to define Eq much earlier because of quotient types,
so here we only need to prove well formedness
-/

variable (E) in
theorem Eq.wf : InductiveWF E Eq.block where
  flags := by simp [IndSig.flagsWF_iff, Eq.sig, Eq.ctorSig]
  params := (Tele.Forall.nil.snoc ⟨_, trivial, .sortDF⟩).snoc ⟨_, trivial, .var .sortDF⟩
  inputs := nofun
  indices | ⟨0, _⟩ => Tele.Forall.nil.snoc ⟨_, trivial, .var .sortDF⟩
  ctors | ⟨0, _⟩, ⟨0, _⟩ => {
    ordinary := nofun
    recursive := nofun
    levelOK := nofun
    targetIndices | ⟨0, _⟩ => .var (.var .sortDF)
  }

namespace Iff

@[reducible] def ctorSig : CtorSig where
  nfields := 2
  nrecFields := 0

@[reducible] def sig : IndSig where
  nlevels := 0
  nparams := 2
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _ _ := nofun

/-- `Iff (a b : Prop) : Prop` -/
@[reducible] def block : Inductive ζ sig where
  params := #t[.prop, .prop]
  inputs := nofun
  inputLevels := nofun
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨.forallE (.var ⟨0, by simp⟩) (.var ⟨1, by simp⟩), .zero⟩
      | ⟨1, _⟩ => ⟨.forallE (.var ⟨1, by simp⟩) (.var ⟨0, by simp⟩), .zero⟩
    recursive := nofun
    targetIndices := nofun
  }

@[simp] theorem block_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map]
  congr
  · exact Subsingleton.elim _ _
  funext s c
  refine Fin.cases ?_ (fun i => Fin.elim0 i) s
  refine Fin.cases ?_ (fun i => Fin.elim0 i) c
  dsimp [Ctor.map, Field.map]
  congr
  · funext f
    refine Fin.cases ?_ (fun f => ?_) f
    · simp
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f
      simp
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

variable (E) in
theorem wf : InductiveWF E block where
  flags := by simp [IndSig.flagsWF_iff, sig, ctorSig]
  params := (Tele.Forall.nil.snoc ⟨_, trivial, .sortDF⟩).snoc ⟨_, trivial, .sortDF⟩
  inputs := nofun
  indices _ := .nil
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨by typing, .inr le_rfl⟩
      | ⟨1, _⟩ => ⟨by typing, .inr le_rfl⟩
    recursive := nofun
    levelOK := nofun
    targetIndices := nofun
  }

end Iff

namespace Nonempty

@[reducible] def ctorSig : CtorSig where
  nfields := 0
  nrecFields := 1

@[reducible] def sig : IndSig where
  nlevels := 1
  nparams := 0
  nnestables := 1
  arity _ := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  isImpredicative := true
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := false
  fields _ _ _ := .input 0

/-- `Nonempty.{u} (α : Sort u) : Prop` -/
@[reducible] def block : Inductive ζ sig where
  params := .nil
  inputs _ := .nil
  inputLevels _ := .param 0
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary := nofun
    recursive _ := .input ![]
    targetIndices := nofun
  }

@[simp] theorem block_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map]
  congr
  funext s c
  refine Fin.cases ?_ (fun i => Fin.elim0 i) s
  refine Fin.cases ?_ (fun i => Fin.elim0 i) c
  dsimp [Ctor.map]
  congr
  · exact Subsingleton.elim _ _
  · funext j
    simp [RecField.map]
    exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

variable (E) in
theorem wf : InductiveWF E block where
  flags := by simp [IndSig.flagsWF_iff, sig]
  params := .nil
  inputs _ := .nil
  indices _ := .nil
  ctors _ _ := {
    ordinary := nofun
    recursive _ := .input nofun
    levelOK _ := .inl ⟨rfl, rfl⟩
    targetIndices := nofun
  }

end Nonempty

namespace ClassicalEnv

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot}
  {ηiff : Head ζ (.inductive Iff.sig)} {η : Head ζ (.inductive Nonempty.sig)}

recall Quot.sound : ∀ {α : Sort u} {r : α → α → Prop} {a b : α},
  r a b → @Quot.mk.{u} α r a = @Quot.mk.{u} α r b

variable (ηeq ηquot) in
def quotSoundType : Expr ζ 1 0 :=
  let r : Expr ζ 1 5 := .var 1
  .forallE (.sort (.param ⟨0, by decide⟩)) <|
    .forallE (.forallE (.var 0) (.forallE (.var 0) .prop)) <|
      .forallE (.var 0) <|
        .forallE (.var 0) <|
          .forallE (.appList (.var 1) [.var 2, .var 3]) <|
            Quot.eqApp ηeq (.max .one (.param ⟨0, by decide⟩))
              (.quot ηquot (.param ⟨0, by decide⟩) (.var 0) r)
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 2))
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 3))

recall propext : ∀ {a b : Prop}, Iff a b → @Eq.{1} Prop a b

variable (ηeq ηiff) in
def propextType : Expr ζ 0 0 :=
  .forallE .prop <| .forallE .prop <| .forallE
      (.ind ηiff 0 nofun ![.var 0, .var 1] nofun nofun) <|
        Quot.eqApp ηeq .one .prop (.var 0) (.var 1)

recall Classical.choice : ∀ {α : Sort u}, Nonempty.{u} α → α

variable (η) in
def classicalChoiceType : Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) <|
    .forallE (.ind η 0 (fun _ => .param 0) nofun (fun _ => .var 0) nofun) (.var 0)

/-! ## Environment construction -/

abbrev sigs₁ : Sigs := Sigs.nil.snoc (.inductive Eq.sig)
abbrev env₁ : Env sigs₁ := Env.nil.snoc (.inductive Eq.block)
theorem wf₁ : EnvWF env₁ := EnvWF.nil.snoc (.inductive (Eq.wf _))

abbrev sigs₂ : Sigs := sigs₁.snoc .init_quot
abbrev env₂ : Env sigs₂ := env₁.snoc (.quot (by repeat econstructor))
theorem wf₂ : EnvWF env₂ := wf₁.snoc (.quot (Eq.block_map _))

abbrev sigs₃ : Sigs := sigs₂.snoc (.inductive Iff.sig)
abbrev env₃ : Env sigs₃ := env₂.snoc (.inductive Iff.block)
theorem wf₃ : EnvWF env₃ := wf₂.snoc (.inductive (Iff.wf _))

abbrev sigs₄ : Sigs := sigs₃.snoc (.inductive Nonempty.sig)
abbrev env₄ : Env sigs₄ := env₃.snoc (.inductive Nonempty.block)
theorem wf₄ : EnvWF env₄ := wf₃.snoc (.inductive (Nonempty.wf _))

abbrev sigs₅ : Sigs := sigs₄.snoc (.const .axiom 1)
abbrev env₅ : Env sigs₅ := env₄.snoc (.axiom (quotSoundType (by repeat econstructor) (by repeat econstructor)))
theorem wf₅ : EnvWF env₅ := wf₄.snoc (.axiom (by typing))

abbrev sigs₆ : Sigs := sigs₅.snoc (.const .axiom 0)
abbrev env₆ : Env sigs₆ :=
  env₅.snoc (.axiom (propextType (by repeat econstructor) (by repeat econstructor)))
theorem wf₆ : EnvWF env₆ := wf₅.snoc (.axiom (by typing))

abbrev sigs₇ : Sigs := sigs₆.snoc (.const .axiom 1)
abbrev env₇ : Env sigs₇ := env₆.snoc (.axiom (classicalChoiceType (by repeat econstructor)))
theorem wf₇ : EnvWF env₇ := wf₆.snoc (.axiom (by typing))

protected abbrev ζ : Sigs := sigs₇
protected abbrev E : Env ClassicalEnv.ζ := env₇

end Metalean.ClassicalEnv

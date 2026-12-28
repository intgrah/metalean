/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Presentation

@[expose] public section

namespace Metalean.Checker.Safe

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

def presentation (ℓ : Nat) : Acceleration.Presentation ℓ where
  Model := Unit
  sigs _ := ζ
  env _ := E
  Term := Expr ζ ℓ
  Context := Ctx ζ ℓ 0
  Denotes _ := Eq
  Interprets _ := Eq

def modelSyntax : (presentation E ℓ).Syntax where
  nil := ⟨.nil, fun _ => rfl⟩
  snoc G a := ⟨Ctx.snoc G.val a.val, fun w => congr(Ctx.snoc $(G.property w) $(a.property w))⟩
  var i := ⟨.var i, fun _ => rfl⟩
  app g a := ⟨Expr.app g.val a.val, fun w => congr(Expr.app $(g.property w) $(a.property w))⟩

def modelDef (f : Head ζ (.const .def 0)) : (presentation E ℓ).Definition where
  head _ := f
  code := ⟨Expr.const f ![], fun _ => rfl⟩

variable {E} {m : Type → Type*} [Monad m]

def modelCheck (check : Acceleration.Rule.Check E m) : (presentation E ℓ).Check m :=
  fun G hΓ x y t => do
    let ⟨h⟩ ← check ((G.property ()).symm ▸ hΓ ()) x.val y.val t.val
    pure ⟨fun w => G.property w ▸ x.property w ▸ y.property w ▸ t.property w ▸ h⟩

end Metalean.Checker.Safe

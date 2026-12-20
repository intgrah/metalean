/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule

@[expose] public section

namespace Metalean.Checker.Acceleration

structure Presentation (ℓ : Nat) where
  Model : Type
  sigs (w : Model) : Sigs
  env (w : Model) : Env (sigs w)
  Term (n : Nat) : Type
  Context (n : Nat) : Type
  Denotes (w : Model) {n : Nat} (t : Term n) (e : Expr (sigs w) ℓ n) : Prop
  Interprets (w : Model) {n : Nat} (G : Context n) (Γ : Ctx (sigs w) ℓ 0 n) : Prop

namespace Presentation

variable {ℓ : Nat} (P : Presentation ℓ) {n : Nat}

abbrev Code (e : (w : P.Model) → Expr (P.sigs w) ℓ n) :=
  {t : P.Term n // ∀ w, P.Denotes w t (e w)}

abbrev Telescope (Γ : (w : P.Model) → Ctx (P.sigs w) ℓ 0 n) :=
  {G : P.Context n // ∀ w, P.Interprets w G (Γ w)}

abbrev Check (m : Type → Type*) :=
  ∀ {n : Nat} {Γ : (w : P.Model) → Ctx (P.sigs w) ℓ 0 n}
    {x y t : (w : P.Model) → Expr (P.sigs w) ℓ n},
    P.Telescope Γ → (∀ w, (P.env w)[Γ w] ⊢ ok) → P.Code x → P.Code y → P.Code t →
    m (PLift (∀ w, Rule (P.env w) (Γ w) (x w) (y w) (t w)))

structure Definition where
  head (w : P.Model) : Head (P.sigs w) (.const .def 0)
  code {n : Nat} : P.Code (n := n) fun w => .const (head w) ![]

structure Syntax where
  nil : P.Telescope fun _ => .nil
  snoc {n : Nat} {Γ : (w : P.Model) → Ctx (P.sigs w) ℓ 0 n}
    {t : (w : P.Model) → Expr (P.sigs w) ℓ n} (G : P.Telescope Γ) (a : P.Code t) :
    P.Telescope fun w => (Γ w).snoc (t w)
  var {n : Nat} (i : Fin n) : P.Code fun _ => .var i
  app {n : Nat} {f x : (w : P.Model) → Expr (P.sigs w) ℓ n} (g : P.Code f) (a : P.Code x) :
    P.Code fun w => .app (f w) (x w)

variable {ζ : Sigs} (E : Env ζ)

def intrinsic (ℓ : Nat) : Presentation ℓ where
  Model := Unit
  sigs _ := ζ
  env _ := E
  Term := Expr ζ ℓ
  Context := Ctx ζ ℓ 0
  Denotes _ := Eq
  Interprets _ := Eq

def intrinsicSyntax : (intrinsic E ℓ).Syntax where
  nil := ⟨.nil, fun _ => rfl⟩
  snoc G a := ⟨Ctx.snoc G.val a.val, fun w => congr(Ctx.snoc $(G.property w) $(a.property w))⟩
  var i := ⟨.var i, fun _ => rfl⟩
  app g a := ⟨Expr.app g.val a.val, fun w => congr(Expr.app $(g.property w) $(a.property w))⟩

def intrinsicDef (f : Head ζ (.const .def 0)) : (intrinsic E ℓ).Definition where
  head _ := f
  code := ⟨Expr.const f ![], fun _ => rfl⟩

variable {E} {m : Type → Type*} [Monad m]

def intrinsicCheck (check : Rule.Check E m) : (intrinsic E ℓ).Check m :=
  fun G hΓ x y t => do
    let ⟨h⟩ ← check (Γ := G.val) ((G.property ()).symm ▸ hΓ ()) x.val y.val t.val
    pure ⟨fun w => G.property w ▸ x.property w ▸ y.property w ▸ t.property w ▸ h⟩

end Presentation

end Metalean.Checker.Acceleration

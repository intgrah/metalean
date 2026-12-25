/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Acceleration.Signature

@[expose] public section

namespace Metalean.Checker.Acceleration

structure Native (C : Type → Type) where
  {α : Type}
  signature : Signature C α
  eval : α

abbrev Native.Key {κ : Type*} {C : Type → Type} (library : κ → Option (Native C)) :=
  {k : κ // (library k).isSome}

def Native.Key.decl {κ : Type*} {C : Type → Type} {library : κ → Option (Native C)}
    (k : Native.Key library) : Native C :=
  (library k.val).get k.property

namespace Literal

variable {I O : Type}

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}

structure Primitive (E : Env ζ) (input : I → Expr ζ 0 0) (output : O → Expr ζ 0 0) where
  fn : Head ζ (.const .def 0)
  eval (args : List I) : Option O
  correct : ∀ args y, eval args = some y →
    ∃ t, E[#t[]] ⊢ Expr.appList (.const fn ![]) (args.map input) ≡ output y : t

namespace Primitive

variable {input : I → Expr ζ 0 0} {output : O → Expr ζ 0 0} {ζ' : Sigs} {E' : Env ζ'}

theorem appList_hom {ℓ' n' : Nat} (g : Expr ζ ℓ n → Expr ζ' ℓ' n')
    (hg : ∀ f a, g (.app f a) = .app (g f) (g a)) (e : Expr ζ ℓ n)
    {a : I → Expr ζ ℓ n} {b : I → Expr ζ' ℓ' n'} (h : ∀ x, g (a x) = b x) (xs : List I) :
    g (e.appList (xs.map a)) = (g e).appList (xs.map b) := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih => simp [ih, hg, h]

@[macro_inline] def map (p : ζ ≤ ζ') (hp : Nonempty (Env.Prefix E E'))
    {input' : I → Expr ζ' 0 0} {output' : O → Expr ζ' 0 0}
    (hi : ∀ x, (input x).map p = input' x) (ho : ∀ y, (output y).map p = output' y)
    (o : Primitive E input output) : Primitive E' input' output' where
  fn := ⟨o.fn.position, o.fn.valid.map p⟩
  eval := o.eval
  correct := by
    intro args y he
    have ⟨t, ht⟩ := o.correct args y he
    have ⟨pre⟩ := hp
    refine ⟨t.map p, ?_⟩
    simpa [appList_hom (Expr.map p) (fun _ _ => rfl) _ hi, ho] using! ht.map pre

variable {M : Type → Type} [Alternative M] [Bind M]

def readArgs {a : I → Expr ζ ℓ n} (read : RewriteM M (fun e x => Step E e (a x))) :
    (args : List (Expr ζ ℓ n)) → M {xs : List I // ∀ {f g : Expr ζ ℓ n},
      Step E f g → Step E (f.appList args) (g.appList (xs.map a))}
  | [] => pure ⟨[], fun h => h⟩
  | x :: args => do
    let ⟨i, hi⟩ ← read x
    let ⟨xs, hs⟩ ← readArgs read args
    pure ⟨i :: xs, fun h => hs (h.app hi)⟩

def run (hE : E ⊢ ok) (o : Primitive E input output)
    {a : I → Expr ζ ℓ n} {b : O → Expr ζ ℓ n}
    (hi : ∀ x, (input x){(![] : Fin 0 → Level ℓ)}.wkClosed = a x)
    (ho : ∀ y, (output y){(![] : Fin 0 → Level ℓ)}.wkClosed = b y)
    (read : RewriteM M (fun e x => Step E e (a x))) (args : List (Expr ζ ℓ n)) :
    M {y // Step E (Expr.appList (.const o.fn ![]) args) (b y)} := do
  let ⟨xs, hs⟩ ← readArgs (a := a) read args
  let ⟨y, hy⟩ ← (o.eval xs).attach.getM
  pure ⟨y, (hs .refl).trans ⟨fun {Γ t} hΓ hx => by
    have ⟨_, h⟩ := o.correct xs y hy
    have he := (h.instLevel (![] : Fin 0 → Level ℓ)).wkClosed (Γ := Γ)
    rw [ho, appList_hom (fun e : Expr ζ 0 0 => e{(![] : Fin 0 → Level ℓ)}.wkClosed)
      (fun _ _ => by simp) _ hi] at he
    simp only [Expr.inst_const, InstLevel.inst_vecEmpty, Expr.wkClosed_const] at he
    exact Defeq.retype hE hΓ he hx⟩⟩

end Primitive

structure Call (e : Expr ζ ℓ n) where
  fn : Head ζ (.const .def 0)
  args : List (Expr ζ ℓ n)
  eq : e = Expr.appList (.const fn ![]) args

def call (args : List (Expr ζ ℓ n)) : (e : Expr ζ ℓ n) → Option (Call (e.appList args))
  | .app f x => call (x :: args) f
  | .const (kind := .def) (nlevels := 0) f ls =>
    some ⟨f, args, by rw [Matrix.empty_eq ls]⟩
  | _ => none

def Primitive.rewrite {M : Type → Type} [Alternative M] [Bind M]
    {input : I → Expr ζ 0 0} {output : O → Expr ζ 0 0}
    (hE : E ⊢ ok) (o : Primitive E input output)
    {a : I → Expr ζ ℓ n} (b : O → Expr ζ ℓ n)
    (hi : ∀ x, (input x){(![] : Fin 0 → Level ℓ)}.wkClosed = a x)
    (ho : ∀ y, (output y){(![] : Fin 0 → Level ℓ)}.wkClosed = b y)
    (read : RewriteM M (fun e x => Step E e (a x))) : RewriteM M (Step E (ℓ := ℓ) (m := n)) :=
  fun x => do
    let ⟨f, args, he⟩ ← (call [] x).getM
    if h : f = o.fn then
      let ⟨y, hy⟩ ← o.run hE hi ho read args
      pure ⟨b y, by rw [show x = _ from he, h]; exact hy⟩
    else failure

end Literal

end Metalean.Checker.Acceleration

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Program
public import Metalean.NormalForm.Determinism
public import Metalean.Syntax.Structure.Projection
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Metalean.Checker.Slow

open Normalisation Program

variable {ζ : Sigs} {ℓ n : Nat}

inductive Query (E : Env ζ) (ℓ : Nat) : Type → Type 1 where
  | head {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Query E ℓ (Expr ζ ℓ n)
  | type {n : Nat} (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    Query E ℓ ((Form E ℓ n .normal × Level ℓ) × Expr ζ ℓ n)
  | term {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Query E ℓ (Form E ℓ n .normal)
  | neutral {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Query E ℓ (Form E ℓ n .neutral × Expr ζ ℓ n)

namespace Query

section

variable {α : Type*}

def select {k : Nat} (P : Fin k → Prop) [DecidablePred P]
    (yes : ∀ i, P i → α) (no : α) : α :=
  if h : ∃ i, P i then yes _ (Fin.find_spec h) else no

theorem select_yes {k : Nat} {P : Fin k → Prop} [DecidablePred P] {i : Fin k}
    {yes : ∀ j, P j → α} {no : α} (h : P i) (hu : ∀ j, P j → j = i) :
    select P yes no = yes i h := by
  unfold select
  rw [dite_eq_left (show ∃ j, P j from ⟨i, h⟩)]
  exact congrArg (fun j : Subtype P => yes j.val j.property)
    (show (⟨_, Fin.find_spec (show ∃ j, P j from ⟨i, h⟩)⟩ : Subtype P) = ⟨i, h⟩ from
      Subtype.ext (hu _ (Fin.find_spec _)))

theorem select_no {k : Nat} {P : Fin k → Prop} [DecidablePred P]
    {yes : ∀ j, P j → α} {no : α} (h : ∀ j, ¬P j) : select P yes no = no :=
  dite_eq_right (not_exists.mpr h)

end

variable {E : Env ζ} {α : Type} {ι : IndSig}

scoped instance (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Decidable (SingletonCase (E := E) η (s := s) c) :=
  decidable_of_iff
    ((∀ j, j = c) ∧ (∀ _ : Fin (ι.ctors s c).nfields, False) ∧
      (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧ ¬(E.get η).block.IsStructure s c)
    ⟨fun ⟨hu, hf, hr, hn⟩ => ⟨hu, ⟨hf⟩, ⟨hr⟩, hn⟩,
      fun h => ⟨h.unique, h.fields.elim, h.recursive.elim, h.nonstruct⟩⟩

section

variable (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
  (cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n)
  (is : Fin (ι.nindices s) → Expr ζ ℓ n)
  (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α)

def params :=
  Fin.mapM fun p => ask (Query.term (E := E) Γ (ps p) ((E.get η).block.paramType ls ps p))

def indices :=
  Fin.mapM fun i => ask (Query.term (E := E) Γ (is i) ((E.get η).block.indexType ls s ps is i))

def proofRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) α :=
  let D := (E.get η).block
  select (D.IsStructure s)
    (fun c h => next (D.iotaRhs η ls u ps ms cs s c (fun f => h.projTerm η ls ps f a) h.recursive))
    (select (SingletonCase (E := E) η (s := s)) (fun c h => do
      let js := (D.ctors s c).targetIndex ls ps h.fields.elim
      let xs ← indices Γ η s ls ps is
      let ys ← indices Γ η s ls ps js
      if xs = ys then next (D.iotaRhs η ls u ps ms cs s c h.fields.elim h.recursive.elim)
      else stop) stop)

def stuckRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) α :=
  let D := (E.get η).block
  select (D.IsStructure s) (fun c h =>
    let fs := fun f => h.projTerm η ls ps f a
    if ∃ f, Expr.recr η s ls u ps ms cs is a = fs f then stop
    else next (D.iotaRhs η ls u ps ms cs s c fs h.recursive)) stop

def dataRecr : Expr ζ ℓ n → Program (Query E ℓ) α
  | .ctor (ι := ι') _ t c _ _ fs rs =>
    if he : ι' = ι then by
      subst ι'
      exact if ht : t = s then by
        subst t
        exact next ((E.get η).block.iotaRhs η ls u ps ms cs s c fs rs)
      else .invalid
    else .invalid
  | a => stuckRecr η s ls u ps ms cs is stop next a

def applyFn (a : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) α
  | .lam _ b => next (b.inst a)
  | _ => stop

def liftQuot (f : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) α
  | .quotMk _ _ _ _ b => next (.app f b)
  | _ => stop

def reduce (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α) :
    Expr ζ ℓ n → Program (Query E ℓ) α
  | .const (kind := .def) η ls => next (E.get η).defValue{ls}.wkClosed
  | .letE _ v b => next (b.inst v)
  | .app f a => reduce (applyFn stop next a f) (fun g => next (.app g a)) f
  | .quotLift η u v d r b f h a =>
    reduce (liftQuot stop next f a) (fun a' => next (.quotLift η u v d r b f h a')) a
  | .recr η s ls u ps ms cs is a =>
    if (E.get η).block.level{ls} = .zero then proofRecr Γ η s ls u ps ms cs is stop next a
    else reduce (dataRecr η s ls u ps ms cs is stop next a)
      (fun a' => next (.recr η s ls u ps ms cs is a')) a
  | _ => stop

def readRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n) :=
  let D := (E.get η).block
  select (D.IsStructure s) (fun _ h =>
    select (fun f => Expr.recr η s ls u ps ms cs is a = h.projTerm η ls ps f a) (fun f _ => do
      let ps' ← params Γ η ls ps
      let (a', _) ← ask (.neutral Γ a)
      pure (.proj η h ls ps' f a', h.projType η ls ps f a)) .invalid) do
    let ps' ← params Γ η ls ps
    let ms' ← Fin.mapM fun t => ask (.term Γ (ms t) (D.motiveType η ls ps u t))
    let cs' ← Fin.mapM fun t => Fin.mapM fun c => ask (.term Γ (cs t c) (D.caseFnType η ls ps ms t c))
    let is' ← indices Γ η s ls ps is
    let a' ← ask (.term Γ a (.ind η s ls ps is))
    pure (.recr η s ls u ps' ms' cs' is' a', Inductive.motiveResult (ms s) is a)

def readNeutral : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n)
  | .var i => pure (.var i, Γ.get i)
  | .const (kind := kind) η ls =>
    if h : kind ≠ .def then pure (.const η ls h, (E.get η).constType{ls}.wkClosed)
    else .invalid
  | .app f a => do
    let (f', F) ← ask (.neutral Γ f)
    let .forallE A B ← ask (.head Γ F) | .invalid
    pure (.app f' (← ask (.term Γ a A)), B.inst a)
  | .quotLift η u v d r b f h a => do
    let (d', _) ← ask (.type Γ d)
    let r' ← ask (.term Γ r (Quot.relType d))
    let (b', _) ← ask (.type Γ b)
    let f' ← ask (.term Γ f (.forallE d b.wk))
    let h' ← ask (.term Γ h (Quot.compatType (E.get η).eqHead v d r b f))
    let (a', _) ← ask (.neutral Γ a)
    pure (.quotLift η u v d'.1 r' b'.1 f' h' a', b)
  | .recr η s ls u ps ms cs is a => readRecr Γ η s ls u ps ms cs is a
  | _ => .invalid

def readType : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal × Level ℓ)
  | .sort u => pure (.sort u, .succ u)
  | .forallE A B => do
    let ((d, u), _) ← ask (.type Γ A)
    let ((c, v), _) ← ask (.type (Γ.snoc A) B)
    pure (.forallE d c, .imax u v)
  | .ind η s ls ps is => do
    let ps' ← params Γ η ls ps
    let is' ← indices Γ η s ls ps is
    pure (.ind η s ls ps' is', (E.get η).block.level{ls})
  | .quot η u d r => do
    let ((d', _), _) ← ask (.type Γ d)
    pure (.quot η u d' (← ask (.term Γ r (Quot.relType d))), .max .one u)
  | a => do
    let (z, T) ← ask (.neutral Γ a)
    let .sort u ← ask (.head Γ T) | .invalid
    pure (.ne z, u)

def readData : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal)
  | .ctor η s c ls ps fs rs => do
    let C := (E.get η).block.ctors s c
    let ps' ← params Γ η ls ps
    let fs' ← Fin.mapM fun f => ask (.term Γ (fs f) (C.ordinaryFieldExpr ls ps fs f))
    let rs' ← Fin.mapM fun r => ask (.term Γ (rs r) (C.recursiveFieldExpr η ls ps fs r))
    pure (.ctor η s c ls ps' fs' rs')
  | .quotMk η u d r a => do
    let ((d', _), _) ← ask (.type Γ d)
    let r' ← ask (.term Γ r (Quot.relType d))
    pure (.quotMk η u d' r' (← ask (.term Γ a d)))
  | a => do pure (.ne (← ask (.neutral Γ a)).1)

def canonical (a : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal)
  | .sort _ => do pure (← readType Γ a).1
  | .forallE A B => do
    let ((d, _), _) ← ask (.type Γ A)
    let b ← ask (.term (Γ.snoc A) (.app a.wk (.var (Fin.last n))) B)
    pure (.lam d b)
  | .ind η s ls ps _ => select ((E.get η).block.IsStructure s) (fun c h => do
    let ps' ← params Γ η ls ps
    let fs' ← Fin.mapM fun f => ask (.term Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a))
    pure (.ctor η s c ls ps' fs' h.no_recursive.elim)) (readData Γ a)
  | _ => readData Γ a

end

def body : Query E ℓ α → Program (Query E ℓ) α
  | .head Γ a => reduce Γ (pure a) (fun b => ask (.head Γ b)) a
  | .type Γ A => do
    let T ← ask (.head Γ A)
    pure (← readType Γ T, T)
  | .term Γ a A => do
    let T ← ask (.head Γ A)
    let (d, u) ← readType Γ T
    if u = .zero then pure (.proof d)
    else canonical Γ (← ask (.head Γ a)) T
  | .neutral Γ a => readNeutral Γ a

end Query

end Metalean.Checker.Slow

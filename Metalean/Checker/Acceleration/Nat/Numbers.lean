/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Arithmetic
public import Metalean.Checker.Acceleration.ByteArray.Table
public import Metalean.Checker.Acceleration.Intrinsic.Conversion
public import Metalean.Checker.Acceleration.Intrinsic.Rules
public import Metalean.Checker.Acceleration.Literal.Entry
public import Metalean.Checker.Acceleration.Nat.Catalogue
public import Metalean.Checker.Acceleration.Nat.Normal

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

open Shared Literal

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ n : Nat}
  {η : Head ζ (.inductive Nat.sig)} {β : Head ζ (.inductive Bool.sig)}
  {op : Head ζ (.const .def 0)}

abbrev Domain := Scope (.inductive Nat.sig)

abbrev Read (s : Domain) (ℓ n : Nat) :=
  Rewrite (fun (x : Expr s.ζ ℓ n) k => Step s.env x (.natLit s.head k))

structure Predicate (s : Domain) where
  bool : Head s.ζ (.inductive Bool.sig)
  op : Primitive s.env (Expr.natLit s.head) (Expr.boolLit bool)

attribute [local simp↓] nat_map

@[macro_inline] def Arithmetic.map (o : Arithmetic E η) (s : Domain) (h : Scope.Extends ⟨E, η⟩ s) :
    Arithmetic s.env s.head :=
  ⟨⟨o.fn.position, o.fn.valid.map h.sigs.valid⟩, o.scope, ⟨o.pre.valid.trans h.sigs.valid⟩,
    o.base, o.next,
    by
      have ⟨pre⟩ := h.env
      change Rule _ _ (Expr.op₂ (o.fn.map h.sigs) _ _) (o.base.map (o.pre.trans h.sigs)) _
      rw [← h.head, show h.sigs = pre.sigs from rfl]
      convert o.zero.map pre using 1 <;> simp [Expr.op₂, Expr.appList, funext_iff],
    by
      have ⟨pre⟩ := h.env
      change Rule _ _ (Expr.op₂ (o.fn.map h.sigs) _ _) (o.next.map (o.pre.trans h.sigs)) _
      rw [← h.head, show h.sigs = pre.sigs from rfl]
      convert o.succ.map pre using 1 <;> simp [Expr.op₂, Expr.appList, funext_iff]⟩

def IsNumeral (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) (p k : Nat) : Prop :=
  ∃ f : Head ζ (.const .def 0), f.position = p ∧ (E.get f).defValue = .natLit η k

structure Numbers (E : Env ζ) where
  nat : Head ζ (.inductive Nat.sig)
  arrays : Option (ByteArray.Table E nat) := none
  values : Registry (IsNumeral E nat) := {}
  proofs : Registry (Provides (lib := required) E nat) := {}
  ops : Scope.Table (fun s : Domain => Primitive s.env (Expr.natLit s.head) (Expr.natLit s.head))
    ⟨E, nat⟩ := {}
  offsets : Scope.Table (fun s : Domain => Arithmetic s.env s.head) ⟨E, nat⟩ := {}
  predicates : Scope.Table Predicate ⟨E, nat⟩ := {}

def Numbers.empty (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) : Numbers E where
  nat := η

@[inline] def Numbers.map (pre : Env.Prefix E E') (r : Numbers E) : Numbers E' where
  nat := r.nat.map pre.sigs
  arrays := r.arrays.map (·.map pre)
  values := r.values.imp <| by
    intro p k h
    have ⟨f, hf, hv⟩ := h
    exact ⟨f.map pre.sigs, by simp [hf], by rw [Env.get_map pre, Entry.defValue_map, hv]; simp⟩
  proofs := r.proofs.imp fun _ _ h => h.map pre
  ops := r.ops.map ⟨pre, rfl⟩
  offsets := r.offsets.map ⟨pre, rfl⟩
  predicates := r.predicates.map ⟨pre, rfl⟩

def Numbers.snoc {sig : Sig} (entry : Entry ζ sig) (r : Numbers E) :
    Numbers (E.snoc entry) :=
  r.map (.step .refl)

def Numbers.push (r : Numbers E) (k : Nat) :
    Numbers (E.snoc (natEntry (E := E) r.nat k).val) :=
  let r' := r.snoc (natEntry (E := E) r.nat k).val
  { r' with
    values := r'.values.insert E.size k <| by
      refine ⟨.here, E.size_eq.symm, ?_⟩
      rw [Env.get_here]
      change (numeral r.nat k).map (.step .refl) = _
      rw [numeral_eq, Expr.natLit_map]
      rfl }

variable {x y : Expr ζ ℓ n} {a b : Nat}

@[local simp↓] theorem nat_inst (ls : Fin 0 → Level ℓ) :
    (Expr.nat η : Expr ζ 0 n){ls} = Expr.nat η := by simp [funext_iff]

@[local simp↓] theorem zero_inst (ls : Fin 0 → Level ℓ) :
    (Expr.zero η : Expr ζ 0 n){ls} = Expr.zero η := by simp [funext_iff]

@[local simp↓] theorem succ_inst (ls : Fin 0 → Level ℓ) (e : Expr ζ 0 n) :
    (Expr.succ η e){ls} = Expr.succ η e{ls} := by simp [funext_iff]

theorem Arithmetic.leftTyped {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) (h : E[Γ] ⊢ Expr.op₂ o.fn x y : t) :
    E[Γ] ⊢ x : .nat η := by
  have ⟨_, _, hf, _, _⟩ := h.app_inv
  have ⟨_, _, hg, hx, _⟩ := hf.app_inv
  have ⟨_, hu⟩ := (hE.entryWF o.fn).constType (Γ := Γ) (![] : Fin 0 → Level ℓ)
  have ho : E[Γ] ⊢ .const o.fn ![] : .natToNatToNat η := by
    have hc := Defeq.constDF hu
    rw [constType_eq] at ht
    have hw := Expr.wkClosed_of_rename (ℓ := ℓ) (f := fun _ => Expr.natToNatToNat η)
      (by intros; simp [Expr.natToNatToNat, Expr.natToNat, funext_iff]) n
    rw [← hw]
    simpa [ht, Expr.natToNatToNat, Expr.natToNat] using hc
  exact ((Defeq.uniqTy hE hΓ hg ho).forallE_inj hE hΓ).1.conv hx

def Arithmetic.baseStep (hE : EnvWF E) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) :
    {z // Step E (.op₂ o.fn x (.zero η)) z} := by
  have he := o.zero.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at he
  refine he.rewrite hE (Subst.extend Fin.elim0 x) ⟨?_, ?_⟩
  · simp [Expr.op₂, Expr.appList, Subst.extend, Fin.snoc, ↓zero_subst]
  intro Γ t hΓ h
  have hx := Arithmetic.leftTyped hE hΓ o ht h
  exact SubstEq.extend (by rw [nat_subst]; exact hx) .nil

def Arithmetic.nextStep (hE : EnvWF E) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) :
    {z // Step E (.op₂ o.fn x (.succ η y)) z} := by
  have he := o.succ.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at he
  refine he.rewrite hE ((Subst.extend Fin.elim0 x).extend y) ⟨?_, ?_⟩
  · simp [Expr.op₂, Expr.appList, Subst.extend, Fin.snoc, ↓succ_subst]
  intro Γ t hΓ h
  have hx := Arithmetic.leftTyped hE hΓ o ht h
  have ⟨_, _, _, hs, _⟩ := h.app_inv
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ hs
  have hy : E[Γ] ⊢ y : .nat η := by
    have he : ((E.get η).block.ctors 0 1).recursive 0 = .leaf ![] := by
      cases ((E.get η).block.ctors 0 1).recursive 0 with
      | leaf is => rw [Matrix.empty_eq is]
    convert hr 0 using 1 <;>
      simp [Ctor.recursiveFieldExpr, he, RecField.instantiatedType, InstLevel.inst, RecField.instL,
        RecField.subst, RecField.type, IndArgs.ind, Expr.nat, funext_iff]
  exact SubstEq.extend (by rw [nat_subst]; exact hy)
    (SubstEq.extend (by rw [nat_subst]; exact hx) .nil)

theorem Numbers.literal (hE : EnvWF E) (r : Numbers E) (h : IsNumeral E r.nat op.position a) :
    Step E (.const op ![] : Expr ζ ℓ n) (.natLit r.nat a) := by
  have ⟨f, hp, hv⟩ := h
  obtain rfl := Sigs.lookup_head_eq (η₁ := f) (η₂ := op)
    (Sigs.lookup_position f) (hp.symm ▸ Sigs.lookup_position op)
  constructor
  intro Γ t hΓ hx
  simpa [hv] using WHRed.delta_defeq hE hx

theorem succStep (hE : EnvWF E) (h : Step E x (.natLit η a)) :
    Step E (.succ η x) (.natLit η (a + 1)) := by
  constructor
  intro Γ t hΓ ht
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ ht
  have he := h.eq hΓ (hr 0)
  have hs := succ_congr ((Defeq.uniqTy hE hΓ he.right (Expr.natLit_typed η a)).conv he)
  exact (Defeq.uniqTy hE hΓ hs.left ht).conv hs

namespace Numbers

variable (hE : EnvWF E) (r : Numbers E)

def key : Expr ζ ℓ n → Option Nat
  | .app f _ => key f
  | .const (kind := .def) (nlevels := 0) f _ => some f.position
  | _ => none

def registered (x : Expr ζ ℓ n) : Bool :=
  (key x).any r.ops.contains

abbrev Read (r : Numbers E) (ℓ n : Nat) :=
  Nat.Read ⟨E, r.nat⟩ ℓ n

def eval (next : Read r ℓ n) (f : Head ζ (.const .def 0)) (args : List (Expr ζ ℓ n)) :
    Option {k // Step E (Expr.appList (.const f ![]) args) (.natLit r.nat k)} := do
  let some o := r.ops.lookup f.position | (← r.arrays).eval hE next f args
  let ⟨rfl⟩ ← guardProof (f = o.fn)
  o.run hE (a := Expr.natLit r.nat) (b := Expr.natLit r.nat) (by simp) (by simp) next args

def direct (next : Read r ℓ n) : Read r ℓ n
  | .const (kind := .def) (nlevels := 0) f ls =>
    ((r.values.lookup f.position).map fun ⟨a, h⟩ =>
      ⟨a, by rw [Matrix.empty_eq ls]; exact r.literal hE h⟩) <|>
      (r.eval hE next f []).map fun ⟨a, h⟩ => ⟨a, by rw [Matrix.empty_eq ls]; exact h⟩
  | .ctor (ι := ι) f s c ls ps as fs rs => do
    let ⟨rfl⟩ ← guardProof (ι = Nat.sig)
    let ⟨rfl⟩ ← guardProof (f = r.nat)
    by
      have hs : s = 0 := Fin.fin_one_eq_zero s
      subst s
      rcases c with ⟨_ | _ | c, h⟩
      · refine some ⟨0, ?_⟩
        have he : Expr.ctor r.nat 0 0 ls ps as fs rs = Expr.zero r.nat := by
          simp [Expr.zero, funext_iff]
        change Step E (.ctor r.nat 0 0 ls ps as fs rs) _
        rw [he]
        exact .refl
      · exact (next (rs 0)).map fun ⟨k, h⟩ => ⟨k + 1, by
          have he : Expr.ctor r.nat 0 1 ls ps as fs rs = Expr.succ r.nat (rs 0) := by
            simp [Expr.succ, funext_iff]
          change Step E (.ctor r.nat 0 1 ls ps as fs rs) _
          rw [he]
          exact succStep hE h⟩
      · exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 c))
  | .app g x => do
    let some ⟨f, args, he⟩ := call [x] g | none
    let ⟨y, h⟩ ← r.eval hE next f args
    pure ⟨y, by rw [show Expr.app g x = _ from he]; exact h⟩
  | _ => none

def read : Nat → Read r ℓ n
  | 0 => fun _ => none
  | k + 1 => fun x =>
    direct hE r (read k) x <|> do
      guard (!r.registered x)
      let ⟨y, hy⟩ ← headStep E x
      let ⟨b, hb⟩ ← read k y
      pure ⟨b, (Step.red hE hy).trans hb⟩

def readArg : Read r ℓ n := read hE r (UInt8.size + 64)

def rewrite (next : Read r ℓ n) : Rewrite (Step E (ℓ := ℓ) (m := n)) := fun x => do
  let p ← r.predicates.lookup (← key x)
  p.op.rewrite hE (a := Expr.natLit r.nat) (fun b => Expr.boolLit p.bool b)
    (by simp) (by simp) next x

def compare (x y : Expr ζ ℓ n) : Option (PLift (Convertible E x y)) := do
  let ⟨a, ha⟩ ← direct hE r (readArg hE r) x
  let ⟨b, hb⟩ ← readArg hE r y
  let ⟨rfl⟩ ← guardProof (a = b)
  pure ⟨.common hE ha hb⟩

include hE in
theorem asSucc (ha : Step E x (.natLit r.nat (a + 1)))
    (hb : IsNumeral E r.nat op.position a) :
    Step E x (.succ r.nat (.const op ![])) := by
  constructor
  intro Γ t hΓ h
  have ⟨_, ht⟩ := (hE.entryWF op).constType (Γ := Γ) ![]
  have he := (r.literal hE hb).eq hΓ (.constDF ht)
  have hs := succ_congr ((Defeq.uniqTy hE hΓ he.right (Expr.natLit_typed r.nat a)).conv he)
  have hx := ha.eq hΓ h
  exact hx.trans ((Defeq.uniqTy hE hΓ hs.right hx.right).conv hs.symm)

variable (resolve : Nat → Option (Head ζ (.const .def 0)))

def offset : (x : Expr ζ ℓ n) → Option {y // Step E x y}
  | .app (.app (.const (kind := .def) (nlevels := 0) f ls) x) y => do
    let o ← r.offsets.lookup f.position
    let ⟨rfl⟩ ← guardProof (f = o.fn)
    let value ← r.read hE 12 y
    let ⟨ht⟩ ← guardProof (constType E o.fn = .natToNatToNat r.nat)
    have h : Step E (.app (.const o.fn ls) x) (.app (.const o.fn ![]) x) := by
      rw [Matrix.empty_eq ls]
      exact .refl
    match value with
    | ⟨0, ha⟩ =>
      let ⟨z, hz⟩ := Arithmetic.baseStep (x := x) hE o ht
      pure ⟨z, (h.app ha).trans hz⟩
    | ⟨k + 1, ha⟩ =>
      if let some p := resolve k then do
        let ⟨j, hb⟩ ← r.values.lookup p.position
        let ⟨rfl⟩ ← guardProof (j = k)
        let ⟨z, hz⟩ := Arithmetic.nextStep (x := x) (y := .const p ![]) hE o ht
        pure ⟨z, (h.app (r.asSucc hE ha hb)).trans hz⟩
      else do
        guard (k ≤ 256)
        let ⟨z, hz⟩ := Arithmetic.nextStep (x := x) (y := .natLit r.nat k) hE o ht
        pure ⟨z, (h.app ha).trans hz⟩
  | _ => none

def force (next : Read r ℓ n) : Rewrite (Step E (ℓ := ℓ) (m := n))
  | .proj 0 (.const (kind := .def) (nlevels := 0) f ls) => do
    let a ← r.arrays
    let ⟨bs, h⟩ ← a.bytes hE (.proj 0 (.const f ls))
    return ⟨ByteArray.Table.expand a.code bs, h⟩
  | .app f a =>
    rewrite hE r next (.app f a) <|> do
      let ⟨k, h⟩ ← direct hE r next (.app f a)
      pure ⟨numeral r.nat k, by rw [numeral_eq]; exact h⟩
  | _ => none

def compute : Nat → Read r ℓ n
  | 0 => fun _ => none
  | k + 1 => fun x =>
    direct hE r (compute k) x <|> do
      guard (!r.registered x)
      let ⟨y, hy⟩ ← reduce hE (force hE r (compute k)) x <|>
        (headStep E x).map fun ⟨y, h⟩ => ⟨y, Step.red hE h⟩
      let ⟨b, hb⟩ ← compute k y
      pure ⟨b, hy.trans hb⟩

variable (observe : Nat → Option Nat → Option (Expr ζ 0 1))

abbrev Distinct (E : Env ζ) (x y : Expr ζ ℓ n) :=
  ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → ¬E[Γ] ⊢ x ≡ y : t

def observation (p : Nat) : Expr ζ ℓ n → Option (Expr ζ 0 1)
  | .const (kind := .def) (nlevels := 0) g _ => observe p (some g.position)
  | .app .. => observe p none
  | _ => none

variable (check : Check E Option)

def distinguish (y : Expr ζ ℓ n) : (x : Expr ζ ℓ n) → Option (PLift (Distinct E x y))
  | .const (kind := .def) (nlevels := 0) f ls => do
    let body ← observation observe f.position y
    have hΔ : E[#t[constType E f]] ⊢ ok := .snoc .nil (by
      rw [constType_eq]
      exact (hE.entryWF f).type)
    let ⟨ho⟩ ← check hΔ body (.nat r.nat)
    let e : Expr ζ ℓ 1 := body{ls}
    let ⟨a, ha⟩ ← compute hE r 512 (e.subst (Subst.extend Fin.elim0 (.const f ls) (n := n)))
    let ⟨b, hb⟩ ← compute hE r 512 (e.subst (Subst.extend Fin.elim0 y))
    let ⟨hne⟩ ← guardProof (a ≠ b)
    let ⟨hz⟩ ← guardProof ((E.get r.nat).block.level{ls} ≠ .zero)
    pure ⟨by
      intro Γ t hΓ h
      have ⟨_, ht⟩ := (hE.entryWF f).constType (Γ := Γ) ls
      have hσ : E[Γ] ⊢ Subst.extend Fin.elim0 (.const f ls) ≡
          Subst.extend Fin.elim0 y ⊣ (#t[constType E f] : Ctx ζ 0 0 1){ls} := by
        apply SubstEq.extend _ .nil
        rw [Expr.subst_closed, constType_eq]
        exact (Defeq.uniqTy hE hΓ h.left (.constDF ht)).conv h
      have he := (ho.instLevel ls).substitution_congr (hΔ.instLevel ls) hσ
      rw [nat_inst, nat_subst] at he
      rw [Matrix.empty_eq ls] at hz
      exact hne (natLit_inj hE hΓ hz
        (((ha.eq hΓ he.left).symm.trans he).trans (hb.eq hΓ he.right)))⟩
  | _ => none

@[instance_reducible] def reductions : Shortcuts E where
  reduce := force hE r (readArg hE r)
  compare x y := compare hE r x y <|> (compare hE r y x).map fun ⟨h⟩ => ⟨h.symm hE⟩

@[instance_reducible] def literalReductions : Shortcuts E :=
  let literals := { r with arrays := none }
  { reduce := force hE literals (compute hE literals 512)
    compare x y := do
      let ⟨a, ha⟩ ← compute hE literals 512 x
      let ⟨b, hb⟩ ← compute hE literals 512 y
      let ⟨rfl⟩ ← guardProof (a = b)
      pure ⟨.common hE ha hb⟩ }

@[instance_reducible] def shortcuts : Shortcuts E where
  reduce x := (r.reductions hE).reduce x <|> offset hE r resolve x
  compare := (r.reductions hE).compare
  refute {ℓ n} x y := distinguish hE r observe check y x <|>
    (distinguish hE r observe check x y).map (fun ⟨h⟩ => ⟨fun hΓ he => h hΓ he.symm⟩) <|> do
    let ⟨a, ha⟩ ← read hE r 16 x
    let ⟨b, hb⟩ ← read hE r 16 y
    let ⟨hne⟩ ← guardProof (a ≠ b)
    let ⟨hz⟩ ← guardProof ((E.get r.nat).block.level{(![] : Fin 0 → Level ℓ)} ≠ .zero)
    pure ⟨by
      intro Γ t hΓ h
      have he := ((ha.eq hΓ h.left).symm.trans h).trans (hb.eq hΓ h.right)
      exact hne (natLit_inj hE hΓ hz
        ((Defeq.uniqTy hE hΓ he.left (Expr.natLit_typed r.nat a)).conv he))⟩

end Numbers

end Metalean.Checker.Acceleration.Nat

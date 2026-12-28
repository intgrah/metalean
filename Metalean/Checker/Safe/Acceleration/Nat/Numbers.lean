/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Arithmetic
public import Metalean.Checker.Acceleration.Nat.Catalogue
public import Metalean.Checker.Acceleration.Nat.Normal
public import Metalean.Checker.Safe.Acceleration.ByteArray.Table
public import Metalean.Checker.Safe.Acceleration.Literal.Entry
public import Metalean.Checker.Safe.Acceleration.Literal.Primitive
public import Metalean.Checker.Safe.Acceleration.Presentation
public import Metalean.Checker.Safe.Acceleration.Rules
public import Metalean.Checker.Safe.Conversion

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Safe.Nat

open Acceleration
open Acceleration.Nat
open Safe.Literal

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ n : Nat}
  {η : Head ζ (.inductive Nat.sig)} {β : Head ζ (.inductive Bool.sig)}
  {op : Head ζ (.const .def 0)}

abbrev Domain := Scope (.inductive Nat.sig)

structure Predicate (s : Domain) where
  bool : Head s.ζ (.inductive Bool.sig)
  op : Primitive s.env (Expr.natLit s.head) (Expr.boolLit bool)

attribute [local simp↓] nat_map

@[macro_inline] def Arithmetic.map (o : Arithmetic E η) (s : Domain) (h : Scope.Extends ⟨E, η⟩ s) :
    Arithmetic s.env s.head :=
  ⟨⟨o.fn.position, o.fn.valid.map h.sigs⟩, o.scope, o.pre.trans h.sigs,
    o.base, o.next,
    by
      have ⟨pre⟩ := h.env
      rw [← h.head]
      convert o.zero.map pre using 1 <;> simp [Expr.op₂, Expr.appList, funext_iff, Head.map],
    by
      have ⟨pre⟩ := h.env
      rw [← h.head]
      convert o.succ.map pre using 1 <;> simp [Expr.op₂, Expr.appList, funext_iff, Head.map]⟩

variable {lib : Library}

def Provides (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) (k : Native.Key lib) (pos : Nat) :
    Prop :=
  ∃ f : Head ζ (.const .def 0), f.position = pos ∧
    Meaning E η f k.decl

theorem Provides.map {η : Head ζ (.inductive Nat.sig)} {k : Native.Key lib} {pos : Nat}
    (pre : Env.Prefix E E') (h : Provides E η k pos) :
    Provides E' (η.map pre.sigs) k pos := by
  have ⟨f, hp, β, hf⟩ := h
  refine ⟨f.map pre.sigs, hp, β.map (Head.map pre.sigs), ?_⟩
  unfold Realizes at *
  have he : (some (.const f ![] : Expr ζ 0 0)).map (Expr.map pre.sigs) =
      some (.const (f.map pre.sigs) ![] : Expr ζ' 0 0) := by simp
  rw [← he]
  refine hf.map (Option.map (Expr.map pre.sigs)) ?_ ?_
  · intro e v
    cases v <;> cases e <;> cases β <;> simp [applyValue]
  intro α c p e v h
  cases e with
  | none => exact False.elim h
  | some e =>
    cases v with
    | inl k => simpa [Result] using h.map pre
    | inr b =>
      have ⟨q, hq, hd⟩ := h
      have ht : (Expr.bool q : Expr ζ 0 0).map pre.sigs = .bool (q.map pre.sigs) := by
        simp [Expr.bool, funext_iff]
      exact ⟨q.map pre.sigs, by rw [hq]; rfl, by simpa [↓ht] using hd.map pre⟩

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
  let r' := r.snoc (natEntry r.nat k).val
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
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (o : Arithmetic E η)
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

def Arithmetic.baseStep (hE : E ⊢ ok) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) :
    {z // Step E (.op₂ o.fn x (.zero η)) z} := by
  have he := o.zero.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at he
  refine he.rewrite hE (Subst.extend Fin.elim0 x) ⟨?_, ?_⟩
  · simp [Expr.op₂, Expr.appList, Subst.extend, Fin.snoc, ↓zero_subst]
  intro Γ t hΓ h
  have hx := Arithmetic.leftTyped hE hΓ o ht h
  exact SubstEq.extend (by rw [nat_subst]; exact hx) .nil

def Arithmetic.nextStep (hE : E ⊢ ok) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) :
    {z // Step E (.op₂ o.fn x (.succ η y)) z} := by
  have he := o.succ.instLevel (![] : Fin 0 → Level ℓ)
  simp only [instL_simps, Nat.reduceAdd, ↓nat_inst, Expr.op₂, Expr.appList, Fin.isValue,
    List.foldl_cons, List.foldl_nil, ↓succ_inst] at he
  refine he.rewrite hE ((Subst.extend Fin.elim0 x).extend y) ⟨?_, ?_⟩
  · simp [Expr.op₂, Expr.appList, Subst.extend, Fin.snoc, ↓succ_subst]
  intro Γ t hΓ h
  have hx := Arithmetic.leftTyped hE hΓ o ht h
  have ⟨_, _, _, hs, _⟩ := h.app_inv
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ hs
  have hy : E[Γ] ⊢ y : .nat η := by
    have he : ((E.get η).block.ctors 0 1).positive 0 = .leaf ![] := by
      cases ((E.get η).block.ctors 0 1).positive 0 with
      | leaf is => rw [Matrix.empty_eq is]
    convert hr 0 using 1 <;>
      simp [Ctor.positiveFieldExpr, he, PosField.instantiatedType, InstLevel.inst, PosField.instL,
        PosField.subst, PosField.type, IndArgs.ind, Expr.nat, funext_iff]
  exact SubstEq.extend (by rw [nat_subst]; exact hy)
    (SubstEq.extend (by rw [nat_subst]; exact hx) .nil)

theorem Numbers.literal (hE : E ⊢ ok) (r : Numbers E) (h : IsNumeral E r.nat op.position a) :
    Step E (.const op ![] : Expr ζ ℓ n) (.natLit r.nat a) := by
  have ⟨f, hp, hv⟩ := h
  obtain rfl := Sigs.lookup_head_eq (Sigs.lookup_position f) (hp.symm ▸ Sigs.lookup_position op)
  constructor
  intro Γ t hΓ hx
  simpa [hv] using WHRed.delta_defeq hE hx

theorem succStep (hE : E ⊢ ok) (h : Step E x (.natLit η a)) :
    Step E (.succ η x) (.natLit η (a + 1)) := by
  constructor
  intro Γ t hΓ ht
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ ht
  have he := h.eq hΓ (hr 0)
  have hs := succ_congr ((Defeq.uniqTy hE hΓ he.right (Expr.natLit_typed η a)).conv he)
  exact (Defeq.uniqTy hE hΓ hs.left ht).conv hs

namespace Numbers

variable (hE : E ⊢ ok) (r : Numbers E)

def require {d : Native Kind} (k : Ref required d) :
    Option {f : (presentation E 0).Definition // Meaning E r.nat (f.head ()) d} := do
  let ⟨p, hp⟩ ← r.proofs.lookup k.key
  have valid : Sigs.At (.const .def 0) ζ p := by
    have ⟨op, he, _⟩ := hp
    exact he ▸ op.valid
  pure ⟨modelDef E ⟨p, valid⟩, by
    have ⟨op, he, h⟩ := hp
    subst p
    rw [k.eq] at h
    exact h⟩

include hE in
theorem splitStep {g : Nat → Nat → Nat} (h : Meaning E r.nat op (native g)) (a b : Nat) :
    Step E (.natLit r.nat (g a b) : Expr ζ ℓ n)
      (.op₂ op (.natLit r.nat a) (.natLit r.nat b)) := by
  constructor
  intro Γ t hΓ ht
  have he : E[(#t[] : Ctx ζ 0 0 0)] ⊢
      .op₂ op (.natLit r.nat a) (.natLit r.nat b) ≡ .natLit r.nat (g a b) : .nat r.nat :=
    h.choose_spec a b
  refine Defeq.retype hE hΓ (t₁ := .nat r.nat) ?_ ht
  simpa [Expr.op₂, Expr.appList] using (he.symm.instLevel (![] : Fin 0 → Level ℓ)).wkClosed

def digits {add mul : Head ζ (.const .def 0)}
    (ha : Meaning E r.nat add (native Nat.add)) (hm : Meaning E r.nat mul (native Nat.mul))
    (k : Nat) : {z // Step E (.natLit r.nat k : Expr ζ ℓ n) z} :=
  if h : k < 16 then ⟨_, .refl⟩
  else
    let ⟨q, hq⟩ := digits ha hm (k / 16)
    have he := (splitStep hE r hm (k / 16) 16).trans ((Step.refl.app hq).app .refl)
    ⟨.op₂ add (.op₂ mul q (.natLit r.nat 16)) (.natLit r.nat (k % 16)), by
      have hs := (splitStep hE r ha (k / 16 * 16) (k % 16)).trans ((Step.refl.app he).app .refl)
      rwa [show Nat.add (k / 16 * 16) (k % 16) = k by
        change k / 16 * 16 + k % 16 = k
        omega] at hs⟩
termination_by k

def expose : (k : Nat) → {z // Step E (.natLit r.nat k : Expr ζ ℓ n) z}
  | 0 => ⟨_, .refl⟩
  | k + 1 =>
    let tail : {z // Step E (.natLit r.nat k : Expr ζ ℓ n) z} :=
      if k < UInt8.size then ⟨numeral r.nat k, by rw [numeral_eq]; exact .refl⟩
      else
        match r.require (ref ``Nat.add),
            r.require (ref ``Nat.mul) with
        | some ⟨_, ha⟩, some ⟨_, hm⟩ => digits hE r ha hm k
        | _, _ => ⟨numeral r.nat k, by rw [numeral_eq]; exact .refl⟩
    ⟨.succ r.nat tail.val, by
      constructor
      intro Γ t hΓ ht
      exact Defeq.retype hE hΓ (succ_congr (tail.property.eq hΓ (Expr.natLit_typed r.nat k))) ht⟩

def key : Expr ζ ℓ n → Option Nat
  | .app f _ => key f
  | .const (kind := .def) (nlevels := 0) f _ => some f.position
  | _ => none

def registered (x : Expr ζ ℓ n) : Bool :=
  (key x).any r.ops.contains

abbrev Read (M : Type → Type) (r : Numbers E) (ℓ n : Nat) :=
  RewriteM M (fun (x : Expr ζ ℓ n) k => Step E x (.natLit r.nat k))

variable {M : Type → Type} [Alternative M] [Bind M]

def eval (next : Read M r ℓ n) (f : Head ζ (.const .def 0)) (args : List (Expr ζ ℓ n)) :
    M {k // Step E (Expr.appList (.const f ![]) args) (.natLit r.nat k)} := do
  let some o := r.ops.lookup f.position | (← r.arrays.getM).eval hE next f args
  let ⟨rfl⟩ ← guardProof (f = o.fn)
  o.run hE (by simp) (by simp) next args

def direct (next : Read M r ℓ n) : Read M r ℓ n
  | .const (kind := .def) (nlevels := 0) f ls => do
    if let some ⟨a, h⟩ := r.values.lookup f.position then
      return ⟨a, by rw [Matrix.empty_eq ls]; exact r.literal hE h⟩
    let ⟨a, h⟩ ← r.eval hE next f []
    return ⟨a, by rw [Matrix.empty_eq ls]; exact h⟩
  | .ctor (ι := ι) f s c ls ps as fs rs => do
    let ⟨rfl⟩ ← guardProof (ι = Nat.sig)
    let ⟨rfl⟩ ← guardProof (f = r.nat)
    by
      have hs : s = 0 := Fin.fin_one_eq_zero s
      subst s
      rcases c with ⟨_ | _ | c, h⟩
      · refine pure ⟨0, ?_⟩
        have he : Expr.ctor r.nat 0 0 ls ps as fs rs = Expr.zero r.nat := by
          simp [Expr.zero, funext_iff]
        change Step E (.ctor r.nat 0 0 ls ps as fs rs) _
        rw [he]
        exact .refl
      · exact (fun ⟨k, h⟩ => ⟨k + 1, by
          have he : Expr.ctor r.nat 0 1 ls ps as fs rs = Expr.succ r.nat (rs 0) := by
            simp [Expr.succ, funext_iff]
          change Step E (.ctor r.nat 0 1 ls ps as fs rs) _
          rw [he]
          exact succStep hE h⟩) <$> next (rs 0)
      · exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 c))
  | .app g x => do
    guard (key g).isSome
    let ⟨f, args, he⟩ ← (call [x] g).getM
    let ⟨y, h⟩ ← r.eval hE next f args
    pure ⟨y, by rw [show Expr.app g x = _ from he]; exact h⟩
  | _ => failure

def read (normalize : Normalize M E ℓ n) : Nat → Read M r ℓ n
  | 0 => fun _ => failure
  | k + 1 => fun x =>
    direct hE r (read normalize k) x <|> do
      guard (!(x matches .ctor .. | .quotMk .. | .var ..) && !r.registered x)
      let ⟨y, hy⟩ ← normalize x
      let ⟨b, hb⟩ ← read normalize k y
      pure ⟨b, hy.trans hb⟩

def readArg (normalize : Normalize M E ℓ n) : Read M r ℓ n :=
  read hE r normalize (UInt8.size + 64)

def rewrite (next : Read M r ℓ n) : Normalize M E ℓ n := fun x => do
  let p ← (r.predicates.lookup (← (key x).getM)).getM
  p.op.rewrite hE (fun b => Expr.boolLit p.bool b) (by simp) (by simp) next x

def compare (left right : Read M r ℓ n) (x y : Expr ζ ℓ n) : M (Verdict E x y) := do
  let ⟨a, ha⟩ ← left x
  let ⟨b, hb⟩ ← right y
  if h : a = b then
    return .equal (.common hE ha (h.symm ▸ hb))
  else
    let ⟨hz⟩ ← guardProof ((E.get r.nat).block.level{(![] : Fin 0 → Level ℓ)} ≠ .zero)
    return .distinct (by
      intro Γ t hΓ he
      have he := ((ha.eq hΓ he.left).symm.trans he).trans (hb.eq hΓ he.right)
      exact h (natLit_inj hE hΓ hz
        ((Defeq.uniqTy hE hΓ he.left (Expr.natLit_typed r.nat a)).conv he)))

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

def offset (normalize : Normalize M E ℓ n) : Normalize M E ℓ n
  | .app (.app (.const (kind := .def) (nlevels := 0) f ls) x) y => do
    let o ← (r.offsets.lookup f.position).getM
    let ⟨rfl⟩ ← guardProof (f = o.fn)
    let value ← r.read hE normalize 12 y
    let ⟨ht⟩ ← guardProof (constType E o.fn = .natToNatToNat r.nat)
    have h : Step E (.app (.const o.fn ls) x) (.app (.const o.fn ![]) x) := by
      rw [Matrix.empty_eq ls]
      exact .refl
    match value with
    | ⟨0, ha⟩ =>
      let ⟨z, hz⟩ := Arithmetic.baseStep hE o ht
      pure ⟨z, (h.app ha).trans hz⟩
    | ⟨k + 1, ha⟩ =>
      if let some p := resolve k then do
        let ⟨j, hb⟩ ← (r.values.lookup p.position).getM
        let ⟨rfl⟩ ← guardProof (j = k)
        let ⟨z, hz⟩ := Arithmetic.nextStep hE o ht
        pure ⟨z, (h.app (r.asSucc hE ha hb)).trans hz⟩
      else do
        guard (k ≤ 256)
        let ⟨z, hz⟩ := Arithmetic.nextStep hE o ht
        pure ⟨z, (h.app ha).trans hz⟩
  | _ => failure

def force (next : Read M r ℓ n) : Normalize M E ℓ n
  | .const (kind := .def) (nlevels := 0) f ls => do
    let ⟨k, h⟩ ← (r.values.lookup f.position).getM
    guard (k > UInt8.size)
    let ⟨z, hz⟩ := expose hE r k
    return ⟨z, by rw [Matrix.empty_eq ls]; exact (r.literal hE h).trans hz⟩
  | .proj 0 (.const (kind := .def) (nlevels := 0) f ls) => do
    let a ← r.arrays.getM
    let ⟨bs, h⟩ ← (a.bytes hE (.proj 0 (.const f ls))).getM
    return ⟨ByteArray.Table.expand a.code bs, h⟩
  | .app f a =>
    rewrite hE r next (.app f a) <|> do
      let ⟨k, h⟩ ← direct hE r next (.app f a)
      let ⟨z, hz⟩ := expose hE r k
      pure ⟨z, h.trans hz⟩
  | _ => failure

variable (observe : Nat → Option Nat → Option (Expr ζ 0 1))

def observation (p : Nat) : Expr ζ ℓ n → Option (Expr ζ 0 1)
  | .const (kind := .def) (nlevels := 0) g _ => observe p (some g.position)
  | .app .. => observe p none
  | _ => none

def distinguish (y : Expr ζ ℓ n) : (x : Expr ζ ℓ n) → Option (PLift (Distinct E x y))
  | .const (kind := .def) (nlevels := 0) f ls => do
    let body ← observation observe f.position y
    have hΔ : E[#t[constType E f]] ⊢ ok := .snoc .nil (by
      rw [constType_eq]
      exact (hE.entryWF f).type)
    let .isTrue _ ho := checkValue hE hΔ body (.nat r.nat) | none
    let e : Expr ζ ℓ 1 := body{ls}
    let normalize := reduceWith hE (fun step => force hE r (readArg hE r step)) 512
    let ⟨a, ha⟩ ← read hE r normalize 512 (e.subst (Subst.extend Fin.elim0 (.const f ls)))
    let ⟨b, hb⟩ ← read hE r normalize 512 (e.subst (Subst.extend Fin.elim0 y))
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
      have he := (ho.2.instLevel ls).substitution_congr (.ofEq (hΔ.instLevel ls) hσ)
      rw [nat_inst, nat_subst] at he
      rw [Matrix.empty_eq ls] at hz
      exact hne (natLit_inj hE hΓ hz
        (((ha.eq hΓ he.left).symm.trans he).trans (hb.eq hΓ he.right)))⟩
  | _ => none

@[instance_reducible] def reductions : Shortcuts E where
  reduce normalize := force hE r (readArg hE r normalize)
  compare normalize x y :=
    let next := readArg hE r normalize
    let first := direct hE r next
    compare hE r first next x y <|> Verdict.symm hE <$> compare hE r first next y x

@[instance_reducible] def literalReductions : Shortcuts E :=
  let literals := { r with arrays := none }
  { reduce normalize := force hE literals (read hE literals normalize 512)
    compare normalize :=
      let next := read hE literals normalize 512
      compare hE literals next next }

@[instance_reducible] def shortcuts : Shortcuts E where
  reduce normalize x := (r.reductions hE).reduce normalize x <|> offset hE r resolve normalize x
  compare normalize := (r.reductions hE).compare normalize
  refute {ℓ n} x y := distinguish hE r observe y x <|>
    (distinguish hE r observe x y).map (fun ⟨h⟩ => ⟨fun hΓ he => h hΓ he.symm⟩) <|> do
    let step : Normalize Option E ℓ n := fun e =>
      (headStep E e).map fun ⟨z, h⟩ => ⟨z, .red hE h⟩
    let next := read hE r step 16
    let .distinct h ← compare hE r next next x y | none
    return ⟨h⟩

end Numbers

end Metalean.Checker.Safe.Nat

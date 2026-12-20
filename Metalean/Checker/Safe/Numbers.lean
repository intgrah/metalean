/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Safe.Arithmetic
public import Metalean.Checker.Safe.Literal
public import Metalean.Checker.Safe.NatNormal
public import Std.Data.HashMap

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Safe

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ n : Nat}
  {η : Head ζ (.inductive Nat.sig)} {β : Head ζ (.inductive Bool.sig)}
  {op : Head ζ (.const .def 0)}

abbrev NatOp (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) :=
  Binary E η (.nat η) (Expr.natLit η)

structure TestOp (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) where
  bool : Head ζ (.inductive Bool.sig)
  test : Binary E η (.bool bool) (Expr.boolLit bool)

@[local simp↓] theorem nat_map (pre : Sigs.Prefix ζ ζ') :
    (Expr.nat η : Expr ζ ℓ n).map pre = Expr.nat (η.map pre) := by simp [funext_iff]

@[local simp↓] theorem bool_map (pre : Sigs.Prefix ζ ζ') :
    (Expr.bool β : Expr ζ ℓ n).map pre = Expr.bool (β.map pre) := by simp [funext_iff]

def NatOp.map (pre : Env.Prefix E E') (o : NatOp E η) : NatOp E' (η.map pre.sigs) :=
  ⟨o.fn.map pre.sigs, o.eval, fun a b => by
    simpa [Expr.op₂, Expr.appList] using (o.correct a b).map pre⟩

def Arithmetic.map (pre : Env.Prefix E E') (o : Arithmetic E η) : Arithmetic E' (η.map pre.sigs) :=
  ⟨NatOp.map pre o.toBinary, o.kind, o.spec, o.scope, o.pre.trans pre.sigs, o.base, o.next,
    by convert o.zero.map pre using 1 <;> simp [Expr.op₂, Expr.appList, NatOp.map, funext_iff],
    by convert o.succ.map pre using 1 <;> simp [Expr.op₂, Expr.appList, NatOp.map, funext_iff]⟩

def TestOp.map (pre : Env.Prefix E E') (o : TestOp E η) : TestOp E' (η.map pre.sigs) :=
  ⟨o.bool.map pre.sigs, o.test.fn.map pre.sigs, o.test.eval, fun a b => by
    simpa [Expr.op₂, Expr.appList] using (o.test.correct a b).map pre⟩

structure Numbers (E : Env ζ) where
  nat : Head ζ (.inductive Nat.sig)
  values : Std.HashMap Nat Nat
  valid : ∀ p k, values[p]? = some k →
    ∃ f : Head ζ (.const .def 0), f.position = p ∧ (E.get f).defValue = .natLit nat k
  ops : List (Arithmetic E nat) := []
  tests : List (TestOp E nat) := []

def Numbers.empty (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) : Numbers E where
  nat := η
  values := ∅
  valid := by simp

@[inline] def Numbers.map (pre : Env.Prefix E E') (r : Numbers E) : Numbers E' where
  nat := r.nat.map pre.sigs
  values := r.values
  valid := by
    intro p k h
    have ⟨f, hf, hv⟩ := r.valid p k h
    exact ⟨f.map pre.sigs, by simp [hf], by rw [Env.get_map pre, Entry.defValue_map, hv]; simp⟩
  ops := r.ops.map (Arithmetic.map pre)
  tests := r.tests.map (TestOp.map pre)

def Numbers.snoc {sig : Sig} (entry : Entry ζ sig) (r : Numbers E) :
    Numbers (E.snoc entry) :=
  r.map (.step .refl)

def Numbers.push (r : Numbers E) (k : Nat) :
    Numbers (E.snoc (natEntry (E := E) r.nat k).val) :=
  let r' := r.snoc (natEntry (E := E) r.nat k).val
  { r' with
    values := r.values.insert E.size k
    valid := by
      intro p j h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i he
        obtain rfl := eq_of_beq he
        obtain rfl := Option.some.inj h
        refine ⟨.here, E.size_eq.symm, ?_⟩
        rw [Env.get_here]
        change (numeral r.nat k).map (.step .refl) = _
        rw [numeral_eq, Expr.natLit_map]
        rfl
      · exact r'.valid p j h }

variable {x y f g : Expr ζ ℓ n} {a b : Nat}

theorem Step.app (hf : Step E f g) (hx : Step E x y) : Step E (.app f x) (.app g y) := by
  constructor
  intro Γ t hΓ h
  have ⟨_, _, h₁, h₂, ht⟩ := h.app_inv
  exact ht.symm.conv (.app (hf.eq hΓ h₁) (hx.eq hΓ h₂))

theorem Step.refl : Step E x x := ⟨fun _ h => h⟩

theorem NatOp.step (hE : EnvWF E) (o : NatOp E η)
    (hx : Step E x (.natLit η a)) (hy : Step E y (.natLit η b)) :
    Step E (.op₂ o.fn x y) (.natLit η (o.eval a b)) := by
  refine ((Step.refl.app hx).app hy).trans ?_
  constructor
  intro Γ t hΓ h
  have he := ((o.correct a b).instLevel (![] : Fin 0 → Level ℓ)).wkClosed (Γ := Γ)
  simp [Expr.op₂, Expr.appList] at he
  exact (Defeq.uniqTy hE hΓ he.left h).conv he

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

theorem Arithmetic.baseStep (hE : EnvWF E) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) :
    Step E (.op₂ o.fn x (.zero η))
      (Expr.subst (Subst.extend Fin.elim0 x) (o.base.map o.pre){(![] : Fin 0 → Level ℓ)}) := by
  constructor
  intro Γ t hΓ h
  have hx := o.leftTyped hE hΓ ht h
  have hσ : E[Γ] ⊢ Subst.extend Fin.elim0 x ⊣ #t[.nat η] :=
    SubstEq.extend (by rw [nat_subst]; exact hx) .nil
  have he := o.zero.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at he
  have hr := he.substitution hσ
  simp [Subst.extend, Fin.snoc, ↓nat_subst, ↓zero_subst] at hr
  exact (Defeq.uniqTy hE hΓ hr.left h).conv hr

theorem Arithmetic.nextStep (hE : EnvWF E) (o : Arithmetic E η)
    (ht : constType E o.fn = .natToNatToNat η) :
    Step E (.op₂ o.fn x (.succ η y))
      (Expr.subst ((Subst.extend Fin.elim0 x).extend y) (o.next.map o.pre){(![] : Fin 0 → Level ℓ)}) := by
  constructor
  intro Γ t hΓ h
  have hx := o.leftTyped hE hΓ ht h
  have ⟨_, _, _, hs, _⟩ := h.app_inv
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ hs
  have hy : E[Γ] ⊢ y : .nat η := by
    have he : ((E.get η).block.ctors 0 1).recursive 0 = .leaf ![] := by
      cases ((E.get η).block.ctors 0 1).recursive 0 with
      | leaf is => rw [Matrix.empty_eq is]
    convert hr 0 using 1 <;>
      simp [Ctor.recursiveFieldExpr, he, RecField.instantiatedType, InstLevel.inst, RecField.instL,
        RecField.subst, RecField.type, IndArgs.ind, Expr.nat, funext_iff]
  have hσ : E[Γ] ⊢ (Subst.extend Fin.elim0 x).extend y ⊣ #t[.nat η, .nat η] :=
    SubstEq.extend (by rw [nat_subst]; exact hy)
      (SubstEq.extend (by rw [nat_subst]; exact hx) .nil)
  have he := o.succ.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at he
  have hv := he.substitution hσ
  simp [Subst.extend, Fin.snoc, ↓nat_subst, ↓succ_subst] at hv
  exact (Defeq.uniqTy hE hΓ hv.left h).conv hv

theorem TestOp.step (hE : EnvWF E) (o : TestOp E η)
    (hx : Step E x (.natLit η a)) (hy : Step E y (.natLit η b)) :
    Step E (.op₂ o.test.fn x y) (.boolLit o.bool (o.test.eval a b)) := by
  refine ((Step.refl.app hx).app hy).trans ?_
  constructor
  intro Γ t hΓ h
  have he := ((o.test.correct a b).instLevel (![] : Fin 0 → Level ℓ)).wkClosed (Γ := Γ)
  simp [Expr.op₂, Expr.appList] at he
  exact (Defeq.uniqTy hE hΓ he.left h).conv he

theorem Numbers.literal (hE : EnvWF E) (r : Numbers E) (h : r.values[op.position]? = some a) :
    Step E (.const op ![] : Expr ζ ℓ n) (.natLit r.nat a) := by
  have ⟨f, hp, hv⟩ := r.valid _ _ h
  obtain rfl := Sigs.lookup_head_eq (η₁ := f) (η₂ := op)
    (Sigs.lookup_position f) (hp.symm ▸ Sigs.lookup_position op)
  constructor
  intro Γ t hΓ hx
  simpa [hv] using WHRed.delta_defeq hE hx

theorem Step.succ (hE : EnvWF E) (h : Step E x (.natLit η a)) :
    Step E (.succ η x) (.natLit η (a + 1)) := by
  constructor
  intro Γ t hΓ ht
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ ht
  have he := h.eq hΓ (hr 0)
  have hs := succ_congr ((Defeq.uniqTy hE hΓ he.right (Expr.natLit_typed η a)).conv he)
  exact (Defeq.uniqTy hE hΓ hs.left ht).conv hs

namespace Numbers

variable (hE : EnvWF E) (r : Numbers E)

abbrev Read (r : Numbers E) (ℓ n : Nat) :=
  (x : Expr ζ ℓ n) → Option {k : Nat // Step E x (.natLit r.nat k)}

def direct (next : Read r ℓ n) : Read r ℓ n
  | .const (kind := .def) (nlevels := 0) f ls =>
    match h : r.values[f.position]? with
    | none => none
    | some a => some ⟨a, by rw [Matrix.empty_eq ls]; exact r.literal hE h⟩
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
          exact h.succ hE⟩
      · exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 c))
  | .app (.app (.const (kind := .def) (nlevels := 0) f ls) x) y => do
    let o ← r.ops.find? (·.fn == f)
    let ⟨rfl⟩ ← guardProof (f = o.fn)
    let ⟨a, ha⟩ ← next x
    let ⟨b, hb⟩ ← next y
    guard (o.kind ≠ .pow ∨ b * (a.log2 + 1) ≤ 1048576)
    pure ⟨o.eval a b, by rw [Matrix.empty_eq ls]; exact NatOp.step hE o.toBinary ha hb⟩
  | _ => none

def read : Nat → Read r ℓ n
  | 0 => fun _ => none
  | k + 1 => fun x =>
    direct hE r (read k) x <|> do
      if let .app (.app (.const (kind := .def) (nlevels := 0) f _) _) _ := x then
        guard (!r.ops.any (·.fn == f))
      let ⟨y, hy⟩ ← headStep E x
      let ⟨b, hb⟩ ← read k y
      pure ⟨b, (Step.red hE hy).trans hb⟩

def readArg : Read r ℓ n := read hE r 64

def test (next : Read r ℓ n) : (x : Expr ζ ℓ n) → Option {y // Step E x y}
  | .app (.app (.const (kind := .def) (nlevels := 0) f ls) x) y => do
    let o ← r.tests.find? (·.test.fn == f)
    let ⟨rfl⟩ ← guardProof (f = o.test.fn)
    let ⟨a, ha⟩ ← next x
    let ⟨b, hb⟩ ← next y
    pure ⟨.boolLit o.bool (o.test.eval a b), by rw [Matrix.empty_eq ls]; exact o.step hE ha hb⟩
  | _ => none

def compare (x y : Expr ζ ℓ n) : Option (PLift (Convertible E x y)) := do
  let ⟨a, ha⟩ ← direct hE r (readArg hE r) x
  let ⟨b, hb⟩ ← readArg hE r y
  let ⟨rfl⟩ ← guardProof (a = b)
  pure ⟨ha.common hE hb⟩

include hE in
theorem asSucc (ha : Step E x (.natLit r.nat (a + 1)))
    (hb : r.values[op.position]? = some a) :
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
    let o ← r.ops.find? (·.fn == f)
    let ⟨rfl⟩ ← guardProof (f = o.fn)
    let value ← r.read hE 12 y
    let ⟨ht⟩ ← guardProof (constType E o.fn = .natToNatToNat r.nat)
    have h : Step E (.app (.const o.fn ls) x) (.app (.const o.fn ![]) x) := by
      rw [Matrix.empty_eq ls]
      exact .refl
    match value with
    | ⟨0, ha⟩ => pure ⟨_, (h.app ha).trans (o.baseStep hE ht)⟩
    | ⟨k + 1, ha⟩ =>
      if let some p := resolve k then do
        let ⟨hb⟩ ← guardProof (r.values[p.position]? = some k)
        pure ⟨_, (h.app (r.asSucc hE ha hb)).trans (o.nextStep hE ht)⟩
      else do
        guard (k ≤ 256)
        pure ⟨_, (h.app ha).trans (o.nextStep hE ht)⟩
  | _ => none

def force (next : Read r ℓ n) (x : Expr ζ ℓ n) : Option {y // Step E x y} :=
  test hE r next x <|> do
    let ⟨k, h⟩ ← direct hE r next x
    pure ⟨numeral r.nat k, by rw [numeral_eq]; exact h⟩

def compute : Nat → Read r ℓ n
  | 0 => fun _ => none
  | k + 1 => fun x =>
    direct hE r (compute k) x <|> do
      if let .app (.app (.const (kind := .def) (nlevels := 0) f _) _) _ := x then
        guard (!r.ops.any (·.fn == f))
      let ⟨y, hy⟩ ← reduce hE (force hE r (compute k)) x <|>
        (headStep E x).map fun ⟨y, h⟩ => ⟨y, Step.red hE h⟩
      let ⟨b, hb⟩ ← compute k y
      pure ⟨b, hy.trans hb⟩

variable (observe : Nat → Option Nat → Option (Expr ζ 0 1))

abbrev Distinct (E : Env ζ) (x y : Expr ζ ℓ n) :=
  ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x ≡ y : t → False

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
    let .isTrue ho := checkAgainst hE hΔ body (.nat r.nat)
      (Expr.natLit_typed r.nat 0).regular | none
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

@[instance_reducible] def shortcuts : Shortcuts E where
  reduce x := test hE r (readArg hE r) x <|> offset hE r resolve x
  compare x y := compare hE r x y <|> (compare hE r y x).map fun ⟨h⟩ => ⟨h.symm hE⟩
  refute {ℓ n} x y := distinguish hE r observe y x <|>
    (distinguish hE r observe x y).map (fun ⟨h⟩ => ⟨fun hΓ he => h hΓ he.symm⟩) <|> do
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

end Metalean.Checker.Safe

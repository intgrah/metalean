/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Acceleration.Intrinsic.Reduce
public import Metalean.Control.Fin
public import Metalean.Syntax.Lookup
public import Metalean.SubjectReduction
public import Metalean.Injectivity.Inversion

import Metalean.Meta.IfRfl
import Metalean.Strengthening.Basic
import Metalean.Typing.Structure
import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Acceleration.Intrinsic

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {ι : IndSig}
  {x y z f₁ f₂ a₁ a₂ : Expr ζ ℓ n}

def constType {kind : ConstKind} {k : Nat} (E : Env ζ) (η : Head ζ (.const kind k)) :
    Expr ζ k 0 :=
  let ⟨_, entry, pre⟩ := E.find η
  entry.constType.map pre

theorem constType_eq {kind : ConstKind} {k : Nat} (η : Head ζ (.const kind k)) :
    constType E η = (E.get η).constType :=
  (Entry.constType_map (E.find η).entry (E.find η).pre).symm

structure Known (E : Env ζ) (x A : Expr ζ ℓ n) : Prop where
  typed : ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ x : A

def typeSteps (E : Env ζ) (A : Expr ζ ℓ n) : Nat → Option {B // E ⊢ A ⤳* B}
  | 0 => none
  | k + 1 => do
    let ⟨B, h⟩ ← headStep E A
    if B matches .ind .. | .forallE .. | .sort .. then return ⟨B, h⟩
    let some ⟨C, r⟩ := typeSteps E B k | return ⟨B, h⟩
    return ⟨C, h.trans r⟩

def Known.reduce {A : Expr ζ ℓ n} (h : Known E x A) (hE : E ⊢ ok) :
    {B // Known E x B} :=
  if A matches .ind .. | .forallE .. | .sort .. then ⟨A, h⟩
  else if let some ⟨B, r⟩ := typeSteps E A 32 then
    ⟨B, ⟨by
      intro Γ t hΓ ht
      have he := h.typed hΓ ht
      exact (TypeEq.ofDefEq (r.defeq hE hΓ he.regular.choose_spec)).conv he⟩⟩
  else ⟨A, h⟩

def knownType (hE : E ⊢ ok) {n : Nat} : (x : Expr ζ ℓ n) → Option {A // Known E x A}
  | .const η ls =>
    let d := E.find η
    let source := Source.constant d.pre ls
    some ⟨source.apply Fin.elim0 d.entry.constType, by
      constructor
      intro Γ t hΓ ht
      change E[Γ] ⊢ .const η ls : Expr.subst Fin.elim0 (constType E η){ls}
      rw [constType_eq, Expr.subst_closed]
      have ⟨_, h⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      exact .constDF h⟩
  | .lam A b => do
    let ⟨B, h⟩ ← knownType hE b
    pure ⟨.forallE A B, by
      constructor
      intro Γ t hΓ ht
      have ⟨_, ha, hb, _⟩ := ht.lam_inv
      have he := h.typed (hΓ.snoc ha) hb
      have ⟨_, hB⟩ := he.regular
      exact .lamDF ha.choose_spec hB hB he he⟩
  | .app f a => do
    let ⟨_, hf⟩ ← knownType hE f
    let ⟨.forallE A B, h⟩ := hf.reduce hE | none
    pure ⟨Source.localType.apply (Subst.id.extend a) B, by
      constructor
      intro Γ t hΓ ht
      have ⟨_, _, hf, ha, _⟩ := ht.app_inv
      have he := h.typed hΓ hf
      exact he.app (((Defeq.uniqTy hE hΓ hf he).forallE_inj hE hΓ).1.conv ha)⟩
  | .ind η s ls ps as is => some ⟨.sort (E.get η).block.level{ls}, by
      constructor
      intro Γ t hΓ ht
      let a := IndArgs.mk η ls ps as
      have ⟨hp, ha, hi⟩ := Defeq.ind_typed (a := a) hE hΓ ht
      exact .indDF rfl rfl hp ha hi⟩
  | .ctor η s c ls ps as fs rs =>
    let a := IndArgs.mk η ls ps as
    some ⟨a.ind s (((E.get η).block.ctors s c).targetIndex ls ps fs), by
      constructor
      intro Γ t hΓ ht
      have ⟨hp, ha, hf, hr⟩ := Defeq.ctor_typed (a := a) hE hΓ ht
      exact .ctor_congr hE (.id hΓ) ⟨rfl, rfl, hp, ha⟩ hf hr⟩
  | _ => none

def isProp (hE : E ⊢ ok) {n : Nat} : (A : Expr ζ ℓ n) → Option (PLift (Known E A .prop))
  | .app (.lam A B) a => do
    let ⟨hp⟩ ← isProp hE B
    pure ⟨⟨by
      intro Γ t hΓ ht
      have ⟨_, _, hf, ha, _⟩ := ht.app_inv
      have ⟨_, hA, hB, he⟩ := hf.lam_inv
      have h := hp.typed (hΓ.snoc hA) hB
      exact (Defeq.lamDF hA.choose_spec .sortDF .sortDF h h).app
        ((he.forallE_inj hE hΓ).1.conv ha)⟩⟩
  | .forallE A B => do
    let ⟨hp⟩ ← isProp hE B
    pure ⟨⟨by
      intro Γ t hΓ ht
      have ⟨ha, ⟨_, hb⟩⟩ := ht.forallE_inv
      have h := hp.typed (hΓ.snoc ha) hb
      simpa [Expr.prop, Level.imax_zero] using Defeq.forallEDF ha.choose_spec h h⟩⟩
  | A => do
    let ⟨_, ha⟩ ← knownType hE A
    let ⟨T, h⟩ := ha.reduce hE
    let ⟨rfl⟩ ← guardProof (T = .prop)
    pure ⟨h⟩

structure Convertible (E : Env ζ) (x y : Expr ζ ℓ n) : Prop where
  eq : ∀ {Γ : Ctx ζ ℓ 0 n} {t₁ t₂}, E[Γ] ⊢ ok →
    E[Γ] ⊢ x : t₁ → E[Γ] ⊢ y : t₂ → E[Γ] ⊢ x ≡ y : t₁

theorem Convertible.refl : Convertible E x x :=
  ⟨fun _ h _ => h⟩

theorem Convertible.symm (hE : E ⊢ ok) (h : Convertible E x y) : Convertible E y x := by
  constructor
  intro Γ t₁ t₂ hΓ hy hx
  have he := h.eq hΓ hx hy
  exact (Defeq.uniqTy hE hΓ he.right hy).conv he.symm

theorem Convertible.wkN_iff (hE : E ⊢ ok) (k : Nat) :
    Convertible E (x.wkN k) (y.wkN k) ↔ Convertible E x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Expr.wkN, Expr.wkN, ← ih]
    constructor
    · intro he
      constructor
      intro Γ t₁ t₂ hΓ ha hb
      have hΔ := hΓ.snoc (A := .prop) ⟨_, .sortDF⟩
      exact Defeq.strengthen hE hΔ (he.eq hΔ (ha.wk _) (hb.wk _))
    · intro he
      constructor
      intro Γ t₁ t₂ hΓ ha hb
      cases hΓ with
      | @snoc _ _ A hΔ hA =>
        have hΓ := hΔ.snoc hA
        have ⟨_, ha'⟩ := Defeq.infer_wkN (Ξ := .snoc .nil A) hE hΔ hΓ ha
        have ⟨_, hb'⟩ := Defeq.infer_wkN (Ξ := .snoc .nil A) hE hΔ hΓ hb
        have he := (he.eq hΔ ha' hb').wk A
        exact (Defeq.uniqTy hE hΓ he.left ha).conv he

abbrev Normalize (M : Type → Type) (E : Env ζ) (ℓ n : Nat) :=
  RewriteM M (Step E (ℓ := ℓ) (m := n))

abbrev Distinct (E : Env ζ) (x y : Expr ζ ℓ n) :=
  ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → ¬E[Γ] ⊢ x ≡ y : t

inductive Verdict (E : Env ζ) (x y : Expr ζ ℓ n) where
  | equal (h : Convertible E x y)
  | distinct (h : Distinct E x y)

def Verdict.symm (hE : E ⊢ ok) : Verdict E x y → Verdict E y x
  | .equal h => .equal (h.symm hE)
  | .distinct h => .distinct fun hΓ he => h hΓ he.symm

@[nospecialize] class Shortcuts (E : Env ζ) where
  reduce {M : Type → Type} [Alternative M] [Bind M] {ℓ n : Nat}
    (normalize : Normalize M E ℓ n) : Normalize M E ℓ n := fun _ => failure
  compare {M : Type → Type} [Alternative M] [Bind M] {ℓ n : Nat}
    (normalize : Normalize M E ℓ n) (x y : Expr ζ ℓ n) : M (Verdict E x y) := failure
  refute {ℓ n : Nat} (x y : Expr ζ ℓ n) : Option (PLift (Distinct E x y)) := none

instance (priority := low) : Shortcuts E := {}

theorem Convertible.step (r : Step E x y) (h : Convertible E y z) :
    Convertible E x z := by
  constructor
  intro Γ t₁ t₂ hΓ hx hz
  have he := r.eq hΓ hx
  exact he.trans (h.eq hΓ he.right hz)

theorem Convertible.ofSteps (hE : E ⊢ ok) {u v : Expr ζ ℓ n}
    (hu : Step E x u) (hv : Step E y v) (h : Convertible E u v) : Convertible E x y :=
  ((h.symm hE).step hv).symm hE |>.step hu

theorem Convertible.common (hE : E ⊢ ok) (hx : Step E x z) (hy : Step E y z) : Convertible E x y :=
  Convertible.ofSteps hE hx hy .refl

theorem Convertible.app (hf : Convertible E f₁ f₂) (ha : Convertible E a₁ a₂) :
    Convertible E (.app f₁ a₁) (.app f₂ a₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, ht⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  exact ht.symm.conv (.app (hf.eq hΓ hf₁ hf₂) (ha.eq hΓ ha₁ ha₂))

structure EqualAt (E : Env ζ) (x y A : Expr ζ ℓ n) : Prop where
  eq : ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ x : A → E[Γ] ⊢ y : A → E[Γ] ⊢ x ≡ y : A

structure ProofTerm (E : Env ζ) (x : Expr ζ ℓ n) : Prop where
  prop : ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ t : .prop

theorem ProofTerm.irrel (h : ProofTerm E x) (y A : Expr ζ ℓ n) : EqualAt E x y A :=
  ⟨fun hΓ ha hb => .proofIrrel (h.prop hΓ ha) ha hb⟩

theorem Convertible.appCongr (hE : E ⊢ ok) (ha : ∀ A, EqualAt E a₁ a₂ A)
    (hf : Convertible E f₁ f₂) : Convertible E (.app f₁ a₁) (.app f₂ a₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, ht⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  have he := hf.eq hΓ hf₁ hf₂
  have hd := ((Defeq.uniqTy hE hΓ hf₂ he.right).forallE_inj hE hΓ).1
  exact ht.symm.conv (he.app ((ha _).eq hΓ ha₁ (hd.conv ha₂)))

theorem Convertible.appAt {A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : E ⊢ ok) (hf : Convertible E f₁ f₂) (hk : Known E f₁ (.forallE A B))
    (ha : EqualAt E a₁ a₂ A) :
    Convertible E (.app f₁ a₁) (.app f₂ a₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, _⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  have he := hf.eq hΓ (hk.typed hΓ hf₁) hf₂
  have h₁' := ((Defeq.uniqTy hE hΓ hf₁ he.left).forallE_inj hE hΓ).1.conv ha₁
  have h₂' := ((Defeq.uniqTy hE hΓ hf₂ he.right).forallE_inj hE hΓ).1.conv ha₂
  have h := he.app (ha.eq hΓ h₁' h₂')
  exact (Defeq.uniqTy hE hΓ h.left h₁).conv h

theorem Convertible.appArg {A : Expr ζ ℓ n}
    (hE : E ⊢ ok) (hf : Convertible E f₁ f₂) (hk : Known E a₁ A)
    (ha : EqualAt E a₁ a₂ A) :
    Convertible E (.app f₁ a₁) (.app f₂ a₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, ht⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  have he := hf.eq hΓ hf₁ hf₂
  have hd := ((Defeq.uniqTy hE hΓ hf₂ he.right).forallE_inj hE hΓ).1
  have hx := hk.typed hΓ ha₁
  have hA := Defeq.uniqTy hE hΓ ha₁ hx
  exact ht.symm.conv (he.app (hA.symm.conv (ha.eq hΓ hx (hA.conv (hd.conv ha₂)))))

theorem Convertible.proj (hE : E ⊢ ok) (idx : Nat) (h : Convertible E x y) :
    Convertible E (.proj idx x) (.proj idx y) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := h₂.proj_typed hE hΓ
  exact Defeq.proj_congr_defeq hE hΓ h₁ fun hx => h.eq hΓ hx hm

theorem Convertible.lam {b₁ b₂ : Expr ζ ℓ (n + 1)}
    (ha : Convertible E a₁ a₂) (hb : Convertible E b₁ b₂) :
    Convertible E (.lam a₁ b₁) (.lam a₂ b₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, ⟨_, ha₁⟩, hb₁, ht⟩ := h₁.lam_inv
  have ⟨_, ⟨_, ha₂⟩, hb₂, _⟩ := h₂.lam_inv
  have hd := ha.eq hΓ ha₁ ha₂
  have he := hb.eq (hΓ.snoc ⟨_, ha₁⟩) hb₁ (hd.symm.snocConv hb₂)
  have ⟨_, hc⟩ := hb₁.regular
  exact ht.symm.conv (.lamDF hd hc (hd.snocConv hc) he (hd.snocConv he))

theorem Convertible.pi {b₁ b₂ : Expr ζ ℓ (n + 1)} (hE : E ⊢ ok)
    (ha : Convertible E a₁ a₂) (hb : Convertible E b₁ b₂) :
    Convertible E (.forallE a₁ b₁) (.forallE a₂ b₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨⟨_, ha₁⟩, ⟨_, hb₁⟩⟩ := h₁.forallE_inv
  have ⟨⟨_, ha₂⟩, ⟨_, hb₂⟩⟩ := h₂.forallE_inv
  have hd := ha.eq hΓ ha₁ ha₂
  have he := hb.eq (hΓ.snoc ⟨_, ha₁⟩) hb₁ (hd.symm.snocConv hb₂)
  have h := Defeq.forallEDF hd he (hd.snocConv he)
  exact (Defeq.uniqTy hE hΓ h.left h₁).conv h

theorem Convertible.indArgs (hE : E ⊢ ok) {Γ : Ctx ζ ℓ 0 n} {a : IndArgs ζ ℓ n ι}
    {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hp : ∀ p, EqualAt E (a.params p) (ps p)
      ((E.get a.head).block.paramType a.levels a.params p))
    (ha : ∀ i, Convertible E (a.inputs i) (as i)) :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ a ≡ a args →
    E[Γ] ⊢ { a with params := ps, inputs := as } ≡ { a with params := ps, inputs := as } args →
    E[Γ] ⊢ a ≡ { a with params := ps, inputs := as } args := by
  intro hΓ ⟨_, _, hp₁, ha₁⟩ ⟨_, _, hp₂, ha₂⟩
  have hB := (hE.entryWF a.head).block
  have hps p : E[Γ] ⊢ a.params p ≡ ps p : (E.get a.head).block.paramType a.levels a.params p := by
    induction p using Fin.strong_induction_on with
    | ind p ih =>
      have ht := Inductive.paramType_congrLt hB p hp₁ ih
      exact (hp p).eq hΓ (hp₁ p) (ht.symm.conv (hp₂ p))
  refine ⟨rfl, rfl, hps, fun i => ?_⟩
  have h := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hps)
  exact (ha i).eq ((hB.inputTele i hp₁).appendCtxWF hΓ) (ha₁ i)
    (by simpa using (ha₂ i).substitution h.1)

theorem Convertible.ind (hE : E ⊢ ok) {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {ps : Subst ζ ℓ ι.nparams n} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hp : ∀ p, EqualAt E (a.params p) (ps p)
      ((E.get a.head).block.paramType a.levels a.params p))
    (ha : ∀ i, Convertible E (a.inputs i) (as i))
    (hi : ∀ i, EqualAt E (is₁ i) (is₂ i)
      ((E.get a.head).block.indexType a.levels s a.params is₁ i)) :
    Convertible E (a.ind s is₁) (({ a with params := ps, inputs := as } :
      IndArgs ζ ℓ n ι).ind s is₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  let a₂ := { a with params := ps, inputs := as }
  have ⟨hp₁, ha₁, hi₁⟩ := Defeq.ind_typed hE hΓ h₁
  have ⟨hp₂, ha₂, hi₂⟩ := Defeq.ind_typed hE hΓ h₂
  have hB := (hE.entryWF a.head).block
  have hargs : E[Γ] ⊢ a ≡ a₂ args :=
    indArgs hE hp ha hΓ ⟨rfl, rfl, hp₁, ha₁⟩ ⟨rfl, rfl, hp₂, ha₂⟩
  have his i : E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get a.head).block.indexType a.levels s a.params is₁ i := by
    induction i using Fin.strong_induction_on with
    | ind i ih =>
      have ht := Inductive.indexType_congrLt hB i hargs.params hi₁ ih
      exact (hi i).eq hΓ (hi₁ i) (ht.symm.conv (hi₂ i))
  have he := Defeq.indDF (a₁ := a) (a₂ := a₂) rfl rfl hargs.params hargs.inputs his
  exact (Defeq.uniqTy hE hΓ he.left h₁).conv he

theorem Convertible.ctor (hE : E ⊢ ok) {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields n}
    {rs₁ rs₂ : Subst ζ ℓ (ι.ctors s c).nposFields n}
    (hp : ∀ p, EqualAt E (a.params p) (ps p)
      ((E.get a.head).block.paramType a.levels a.params p))
    (ha : ∀ i, Convertible E (a.inputs i) (as i))
    (hf : ∀ i, EqualAt E (fs₁ i) (fs₂ i)
      (((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs₁ i))
    (hr : ∀ i, EqualAt E (rs₁ i) (rs₂ i)
      (((E.get a.head).block.ctors s c).positiveFieldExpr a fs₁ i)) :
    Convertible E (a.ctor s c fs₁ rs₁)
      (({ a with params := ps, inputs := as } : IndArgs ζ ℓ n ι).ctor s c fs₂ rs₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  let a₂ := { a with params := ps, inputs := as }
  have ⟨hp₁, ha₁, hf₁, hr₁⟩ := Defeq.ctor_typed hE hΓ h₁
  have ⟨hp₂, ha₂, hf₂, hr₂⟩ := Defeq.ctor_typed hE hΓ h₂
  have hB := (hE.entryWF a.head).block
  have hargs : E[Γ] ⊢ a ≡ a₂ args :=
    indArgs hE hp ha hΓ ⟨rfl, rfl, hp₁, ha₁⟩ ⟨rfl, rfl, hp₂, ha₂⟩
  have hC := hB.ctors s c
  have hfs i : E[Γ] ⊢ fs₁ i ≡ fs₂ i :
      ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs₁ i := by
    induction i using Fin.strong_induction_on with
    | ind i ih =>
      have ht := hC.ordinaryFieldExpr_congr hB.params i hargs.params ih
      exact (hf i).eq hΓ (hf₁ i) (.defeqDF ht.symm (hf₂ i))
  have he := Defeq.ctor_congr hE (.id hΓ) hargs hfs fun i =>
      have ht := hC.positiveFieldExpr_congr hE (.id hΓ) i hargs hfs
      (hr i).eq hΓ (hr₁ i) (.defeqDF ht.symm (hr₂ i))
  exact (Defeq.uniqTy hE hΓ he.left h₁).conv he

abbrev SameChoice {d : FieldSig ι.toIndArity} (q₁ q₂ : FieldElim ζ ℓ n d) :=
  ∀ {Γ : Ctx ζ ℓ 0 n} {F₁ F₂ : Eliminator ζ ℓ n ι} {fd₁ fd₂ : PosField ζ ℓ n d},
    E[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂

def compareChoice {d : FieldSig ι.toIndArity} :
    (q₁ q₂ : FieldElim ζ ℓ n d) → Option (PLift (SameChoice (E := E) q₁ q₂))
  | .skip, .skip => some ⟨.skip⟩
  | .leaf, .leaf => some ⟨by
      intro Γ F₁ F₂ fd₁ fd₂
      cases fd₁
      cases fd₂
      exact .leaf⟩
  | .input, .input => some ⟨by
      intro Γ F₁ F₂ fd₁ fd₂
      cases fd₁
      cases fd₂
      exact .input⟩
  | _, _ => none

theorem Convertible.recr (hE : E ⊢ ok) {F₁ F₂ : Eliminator ζ ℓ n ι}
    {s : Fin ι.nsorts} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
    (hh : F₁.args.head = F₂.args.head)
    (ht : Convertible E (F₁.args.ind s is₁) (F₂.args.ind s is₂))
    (hv : F₁.predLevels = F₂.predLevels)
    (hp : ∀ i, Convertible E (F₁.predicates i) (F₂.predicates i))
    (hs : ∀ i, EqualAt E (F₁.sections i) (F₂.sections i) (F₁.predicates i))
    (hu : F₁.level = F₂.level) (hm : ∀ t, Convertible E (F₁.motive t) (F₂.motive t))
    (hc : F₁.level = .zero ∨ ∀ t c, Convertible E (F₁.minor t c) (F₂.minor t c))
    (hq : F₁ = F₂ ∨ ∀ t c j,
      SameChoice (E := E) (F₁.choices t c j) (F₂.choices t c j))
    (h : EqualAt E x y (F₁.args.ind s is₁)) :
    Convertible E (F₁.apply s is₁ x) (F₂.apply s is₂ y) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨hp₁, ha₁, hP₁, hS₁, hr, hm₁, hc₁, hq₁, _, hx⟩ := Defeq.recr_typed hE hΓ h₁
  have ⟨_, _, hP₂, hS₂, _, hm₂, hc₂, _, _, hy⟩ := Defeq.recr_typed hE hΓ h₂
  have ht := TypeEq.ofDefEq (ht.eq hΓ hx.regular.choose_spec hy.regular.choose_spec)
  have hxy := h.eq hΓ hx (ht.symm.conv hy)
  unfold IndArgs.ind at ht
  rw [← hh] at ht
  have ⟨hl, hps, ha, hi⟩ := ht.ind_inj hE hΓ
  have hargs : E[Γ] ⊢ F₁.args ≡ F₂.args args := ⟨hh, hl, hps, ha⟩
  have hm' t := (hm t).eq hΓ (hm₁ t) (hm₂ t)
  rcases hc with hz | hc
  · have hres := Inductive.motiveResult_congr (hm' s) hi hxy
    rw [hz] at hres
    have hleft := Defeq.recr_result h₁
    have hright := Defeq.recr_result h₂
    exact hleft.symm.conv (.proofIrrel hres.left (hleft.conv h₁)
      (.defeqDF hres.symm (hright.conv h₂)))
  have hB := (hE.entryWF F₁.args.head).block
  have hσ i := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hps)
  have hτ i := ((hσ i).1.snoc_congr_id (hσ i).2 (ha i)).1
  have hΔ i := ((hB.inputTele i hp₁).appendCtxWF hΓ).snoc ⟨_, ha₁ i⟩
  simp only [← hh, ← hl] at hP₂ hS₂
  have hP i := (hp i).eq (hΔ i) (hP₁ i)
    (by simpa using (hP₂ i).substitution (hτ i))
  have hS i := (hs i).eq (hΔ i) (hS₁ i)
    (.defeqDF (hP i).symm (by simpa using (hS₂ i).substitution (hτ i)))
  have he := Defeq.recr hargs hv hP hS hu hr hm'
    (fun t c => (hc t c).eq hΓ (hc₁ t c) (hc₂ t c)) (by
      rcases hq with rfl | hq
      · exact hq₁
      · intro t c j
        exact hq t c j) hi hxy
  exact (Defeq.uniqTy hE hΓ he.left h₁).conv he

abbrev Compare (E : Env ζ) (ℓ n : Nat) (M : Type → Type := Option) :=
  (x y : Expr ζ ℓ n) → M (PLift (Convertible E x y))

def structureCtor (ι : IndSig) (s : Fin ι.nsorts) : Option {c // IsStructure ι s c} := do
  let ⟨hc⟩ ← guardProof (0 < ι.nctors s)
  let c : Fin (ι.nctors s) := ⟨0, hc⟩
  let ⟨hs⟩ ← guardProof (IsStructure ι s c)
  pure ⟨c, hs⟩

def compareProof (hE : E ⊢ ok) (x y A : Expr ζ ℓ n) :
    Option (PLift (EqualAt E x y A)) := do
  let ⟨hp⟩ ← isProp hE A
  pure ⟨⟨fun hΓ hx hy => .proofIrrel (hp.typed hΓ hx.regular.choose_spec) hx hy⟩⟩

section

variable {M : Type → Type} [Alternative M] [Bind M]

def compareEta (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m M) {n : Nat}
    (x y : Expr ζ ℓ n) : Nat → (A : Expr ζ ℓ n) → M (PLift (EqualAt E x y A))
  | k + 1, .forallE A B => do
    let a := x.applyBound 1
    let b := y.applyBound 1
    let ⟨h⟩ ← ((fun ⟨h⟩ => PLift.up (EqualAt.mk h.eq)) <$> cmp a b) <|> compareEta hE cmp a b k B
    pure ⟨⟨by
      intro Γ hΓ hx hy
      have ⟨_, ht⟩ := hx.regular
      have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := ht.forallE_inv
      have hΔ := hΓ.snoc ⟨_, hd⟩
      have he := h.eq hΔ (Ctx.pi_applyBound (Δ := .snoc .nil A) hΔ hx)
        (Ctx.pi_applyBound (Δ := .snoc .nil A) hΔ hy)
      have h₁ := Defeq.eta hd hc (hd.wk A) (by simpa [Expr.wk] using hx.wk A) hx
      have h₂ := Defeq.eta hd hc (hd.wk A) (by simpa [Expr.wk] using hy.wk A) hy
      exact h₁.symm.trans ((Defeq.lamDF hd hc hc he he).trans h₂)⟩⟩
  | k + 1, .ind (ι := ι) η s ls ps as is => do
    let ⟨c, hs⟩ ← (structureCtor ι s).getM
    let a := IndArgs.mk η ls ps as
    let field (i : Nat) (T : Expr ζ ℓ n) :
        M (PLift (EqualAt E (.proj i x) (.proj i y) T)) :=
      (compareProof hE (.proj i x) (.proj i y) T).getM <|>
        ((fun ⟨h⟩ => ⟨⟨h.eq⟩⟩) <$> cmp (.proj i x) (.proj i y)) <|>
        compareEta hE cmp (.proj i x) (.proj i y) k T
    let ⟨hf⟩ ← Fin.sequenceM fun f : Fin (ι.ctors s c).nfields =>
      field f.val (hs.projType E a f x)
    let ⟨hr⟩ ← Fin.sequenceM fun j : Fin (ι.ctors s c).nposFields =>
      field ((ι.ctors s c).nfields + j.val) (hs.projPositiveType E a j x)
    pure ⟨⟨by
      intro Γ hΓ hx hy
      have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hE hΓ hx.regular.choose_spec
      exact hs.ext hE (.id hΓ) hp ha hx hy (fun i => (hf i).eq hΓ) (fun j => (hr j).eq hΓ)⟩⟩
  | k + 1, A => do
    let ⟨B, r⟩ ← (typeSteps E A 32).getM
    let ⟨h⟩ ← (compareProof hE x y B).getM <|> compareEta hE cmp x y k B
    pure ⟨⟨by
      intro Γ hΓ hx hy
      have he := TypeEq.ofDefEq (r.defeq hE hΓ hx.regular.choose_spec)
      exact he.symm.conv (h.eq hΓ (he.conv hx) (he.conv hy))⟩⟩
  | 0, _ => failure

def compareAt (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m M) (x y : Expr ζ ℓ n)
    (A : Unit → Expr ζ ℓ n) : M (PLift (EqualAt E x y (A ()))) := do
  let T := A ()
  if let some h := compareProof hE x y T then return h
  ((fun ⟨h⟩ => ⟨⟨h.eq⟩⟩) <$> cmp x y) <|> do
    guard (!((x matches .ctor ..) && (y matches .ctor ..)))
    compareEta hE cmp x y 8 T

def compareRec (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m M) (F₁ F₂ : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (is₁ is₂ : Subst ζ ℓ (ι.nindices s) n) (x y : Expr ζ ℓ n) :
    M (PLift (Convertible E (F₁.apply s is₁ x) (F₂.apply s is₂ y))) := do
  let ⟨hh⟩ ← guardProof (F₁.args.head = F₂.args.head)
  let ⟨hv⟩ ← guardProof (F₁.predLevels = F₂.predLevels)
  let ⟨hp⟩ ← Fin.sequenceM fun i => cmp (F₁.predicates i) (F₂.predicates i)
  let ⟨hs⟩ ← Fin.sequenceM fun i =>
    compareAt hE cmp (F₁.sections i) (F₂.sections i) (fun _ => F₁.predicates i)
  let ⟨hu⟩ ← guardProof (F₁.level = F₂.level)
  let ⟨hq⟩ ← ((Fin.sequenceM fun t => Fin.sequenceM fun c => Fin.sequenceM fun j =>
    compareChoice (E := E) (F₁.choices t c j) (F₂.choices t c j)).map
      fun ⟨h⟩ => PLift.up (Or.inr h)).getM <|> do
        let ⟨h⟩ ← guardProof (F₁ = F₂)
        pure ⟨Or.inl h⟩
  let t := F₁.args.ind s is₁
  let ⟨ht⟩ ← cmp t (F₂.args.ind s is₂)
  let ⟨h⟩ ← compareAt hE cmp x y (fun _ => t)
  let ⟨hm⟩ ← Fin.sequenceM fun t => cmp (F₁.motive t) (F₂.motive t)
  let ⟨hc⟩ ← if hz : F₁.level = .zero then pure (PLift.up (Or.inl hz)) else do
    let ⟨hc⟩ ← Fin.sequenceM fun t => Fin.sequenceM fun c => cmp (F₁.minor t c) (F₂.minor t c)
    pure (PLift.up (Or.inr hc))
  pure ⟨.recr hE hh ht hv hp hs hu hm hc hq h⟩

def propArgument (hE : E ⊢ ok) (A : Expr ζ ℓ n) :
    (x : Expr ζ ℓ n) → Option (PLift (∀ {Γ : Ctx ζ ℓ 0 n} {t},
      E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ A : .prop))
  | .app f a => do
    if h : A = a then
      let ⟨.forallE B _, hk⟩ ← knownType hE f | none
      let ⟨hb⟩ ← guardProof (B = .prop)
      return ⟨by
        intro Γ t hΓ ht
        have ⟨_, _, hf, ha, _⟩ := ht.app_inv
        rw [h, ← hb]
        exact ((Defeq.uniqTy hE hΓ hf (hk.typed hΓ hf)).forallE_inj hE hΓ).1.conv ha⟩
    let ⟨hp⟩ ← propArgument hE A f
    return ⟨by
      intro Γ t hΓ ht
      have ⟨_, _, hf, _, _⟩ := ht.app_inv
      exact hp hΓ hf⟩
  | _ => none

def compareArgument (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m M)
    (hf : Convertible E f₁ f₂) (a b : Expr ζ ℓ n) :
    M (PLift (Convertible E (.app f₁ a) (.app f₂ b))) := do
  let ⟨A, hk⟩ ← (knownType hE a).getM
  let ⟨ha⟩ ← (compareProof hE a b A).getM <|> do
    if (a matches .lam ..) || ((a matches .ctor ..) && !(b matches .ctor ..)) then
      return ← compareEta hE cmp a b 8 A
    let ⟨hp⟩ ← (propArgument hE A a).getM
    return ⟨⟨fun hΓ hx hy => .proofIrrel (hp hΓ hx) hx hy⟩⟩
  pure ⟨hf.appArg hE hk ha⟩

def congruentWith (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m M)
    (field : (a b : Expr ζ ℓ n) → (T : Unit → Expr ζ ℓ n) → M (PLift (EqualAt E a b (T ())))) :
    Compare E ℓ n M
  | .lam A b, .lam B c => do
    let ⟨ha⟩ ← cmp A B
    let ⟨hb⟩ ← cmp b c
    pure ⟨ha.lam hb⟩
  | .forallE A b, .forallE B c => do
    let ⟨ha⟩ ← cmp A B
    let ⟨hb⟩ ← cmp b c
    pure ⟨ha.pi hE hb⟩
  | .app f a, .app g b => do
    let ⟨hf⟩ ← if h : f = g then pure ⟨h ▸ Convertible.refl⟩
      else if f matches .app .. then congruentWith hE cmp field f g
      else cmp f g
    if h : a = b then return ⟨hf.app (h ▸ Convertible.refl)⟩
    if let some ⟨.forallE A _, hk⟩ := knownType hE f then
      if let some ⟨h⟩ := compareProof hE a b A then return ⟨hf.appAt hE hk h⟩
    ((fun ⟨ha⟩ => ⟨hf.app ha⟩) <$> cmp a b) <|>
      compareArgument hE cmp hf a b <|>
      ((fun ⟨h⟩ => ⟨h.symm hE⟩) <$> compareArgument hE cmp (hf.symm hE) b a)
  | .proj i a, .proj j b => do
    let ⟨rfl⟩ ← guardProof (i = j)
    let ⟨h⟩ ← cmp a b
    pure ⟨h.proj hE i⟩
  | .quot η u A r, .quot θ v B s => do
    let ⟨rfl⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (u = v)
    let ⟨hd⟩ ← cmp A B
    let ⟨hr⟩ ← cmp r s
    pure ⟨⟨fun hΓ hx hy =>
      have ⟨hA, h₁⟩ := hx.quot_formation_inv
      have ⟨hB, h₂⟩ := hy.quot_formation_inv
      have h := Defeq.quotDF (hd.eq hΓ hA hB) (hr.eq hΓ h₁ h₂)
      (Defeq.uniqTy hE hΓ h.left hx).conv h⟩⟩
  | .quotMk η u A r a, .quotMk θ v B s b => do
    let ⟨rfl⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (u = v)
    let ⟨hd⟩ ← cmp A B
    let ⟨hr⟩ ← cmp r s
    let ⟨ha⟩ ← cmp a b
    pure ⟨⟨fun hΓ hx hy =>
      have ⟨hA, h₁, h₂⟩ := hx.quotMk_typed
      have ⟨hB, h₃, h₄⟩ := hy.quotMk_typed
      hx.quotMk_inv.symm.conv (.quotMkDF (hd.eq hΓ hA hB) (hr.eq hΓ h₁ h₃) (ha.eq hΓ h₂ h₄))⟩⟩
  | .quotLift η u v A r B f _ a, .quotLift θ u' v' A' r' B' f' _ a' => do
    let ⟨rfl⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (u = u')
    let ⟨rfl⟩ ← guardProof (v = v')
    let ⟨hd⟩ ← cmp A A'
    let ⟨hr⟩ ← cmp r r'
    let ⟨hc⟩ ← cmp B B'
    let ⟨hf⟩ ← cmp f f'
    let ⟨ha⟩ ← cmp a a'
    pure ⟨⟨fun hΓ hx hy =>
      have hq := hE.eqBlock η
      have ⟨hA, h₁, hB, h₂, h₃, h₄⟩ := hx.quotLift_typed hq
      have ⟨hA', h₁', hB', h₂', h₃', h₄'⟩ := hy.quotLift_typed hq
      have hp := Quot.compatType_congr hq (hd.eq hΓ hA hA') (hr.eq hΓ h₁ h₁')
        (hc.eq hΓ hB hB') (hf.eq hΓ h₂ h₂')
      hx.quotLift_inv.symm.conv (.quotLiftDF (hd.eq hΓ hA hA') (hr.eq hΓ h₁ h₁')
        (hc.eq hΓ hB hB') (hf.eq hΓ h₂ h₂')
        (.proofIrrel hp.left h₃ (.defeqDF hp.symm h₃')) (ha.eq hΓ h₄ h₄'))⟩⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x,
    .recr η' s' ls' ps' as' vs' preds' secs' ⟨u', ms', cs', qs'⟩ is' y => do
    let ⟨rfl⟩ ← (sameHead η η').getM
    let ⟨rfl⟩ ← guardProof (s = s')
    compareRec hE cmp ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
      ⟨⟨η', ls', ps', as'⟩, vs', preds', secs', u', ms', cs', qs'⟩ s is is' x y
  | .ind η s ls ps as is, .ind η' s' ls' ps' as' is' => do
    let ⟨rfl⟩ ← (sameHead η η').getM
    let ⟨rfl⟩ ← guardProof (η = η')
    let ⟨rfl⟩ ← guardProof (s = s')
    let ⟨rfl⟩ ← guardProof (ls = ls')
    let ⟨hp⟩ ← Fin.sequenceM fun i => compareAt hE cmp (ps i) (ps' i)
      (fun _ => (E.get η).block.paramType ls ps i)
    let ⟨ha⟩ ← Fin.sequenceM fun i => cmp (as i) (as' i)
    let ⟨hi⟩ ← Fin.sequenceM fun i => compareAt hE cmp (is i) (is' i)
      (fun _ => (E.get η).block.indexType ls s ps is i)
    pure ⟨.ind (a := ⟨η, ls, ps, as⟩) hE hp ha hi⟩
  | .ctor η s c ls ps as fs rs, .ctor η' s' c' ls' ps' as' fs' rs' => do
    let ⟨rfl⟩ ← (sameHead η η').getM
    let ⟨rfl⟩ ← guardProof (η = η')
    let ⟨rfl⟩ ← guardProof (s = s')
    let ⟨rfl⟩ ← guardProof (c = c')
    let ⟨rfl⟩ ← guardProof (ls = ls')
    let ⟨hp⟩ ← Fin.sequenceM fun i => compareAt hE cmp (ps i) (ps' i)
      (fun _ => (E.get η).block.paramType ls ps i)
    let ⟨ha⟩ ← Fin.sequenceM fun i => cmp (as i) (as' i)
    let ⟨hf⟩ ← Fin.sequenceM fun i => field (fs i) (fs' i)
      (fun _ => ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    let ⟨hr⟩ ← Fin.sequenceM fun i => field (rs i) (rs' i)
      (fun _ => ((E.get η).block.ctors s c).positiveFieldExpr ⟨η, ls, ps, as⟩ fs i)
    pure ⟨.ctor (a := ⟨η, ls, ps, as⟩) hE hp ha hf hr⟩
  | _, _ => failure

def congruent (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m M) : Compare E ℓ n M :=
  congruentWith hE cmp (compareAt hE cmp)

end

def reduce {M : Type → Type} [Alternative M] [Bind M] (hE : E ⊢ ok)
    (op : Normalize M E ℓ n) : Normalize M E ℓ n
  | .app f a =>
    op (.app f a) <|> (fun ⟨_, h⟩ => ⟨_, h.frame hE (.app a)⟩) <$> reduce hE op f
  | .proj i a =>
    op (.proj i a) <|> (fun ⟨_, h⟩ => ⟨_, h.frame hE (.proj i)⟩) <$> reduce hE op a
  | .recr (ι := ι) η s ls ps as vs preds secs ⟨u, ms, mins, qs⟩ is maj =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, mins, qs⟩
    op ((Frame.recr F s is).plug maj) <|>
      ((fun ⟨_, h⟩ => ⟨_, h.frame hE (.recr F s is)⟩) <$> reduce hE op maj) <|> do
      guard (!(maj matches .ctor ..))
      let ⟨c, hs⟩ ← (structureCtor ι s).getM
      pure ⟨F.iotaRhs E s c (fun f => .proj f.val maj)
        (fun j => .proj ((ι.ctors s c).nfields + j.val) maj), by
          constructor
          intro Γ t hΓ h
          have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := Defeq.recr_typed hE hΓ h
          have he := hs.rebuildTerm_eta hE (.id hΓ) hp ha hm
          have hr := (Frame.recr F s is).plug_defeq hE hΓ (he.retype hE hΓ) h
          exact hr.trans (WHRed.iota_defeq hE hΓ hr.right)⟩
  | e => op e

variable [Shortcuts E]

omit [Shortcuts E] in
def reduceWith (hE : E ⊢ ok) (op : Normalize Option E ℓ n → Normalize Option E ℓ n) :
    Nat → Normalize Option E ℓ n
  | 0 => fun _ => none
  | k + 1 => fun x =>
    reduce hE (op (reduceWith hE op k)) x <|> (headStep E x).map fun ⟨y, r⟩ => ⟨y, .red hE r⟩

def tryStep (hE : E ⊢ ok) : Normalize Option E ℓ n
  | .const f ls => (headStep E (.const f ls)).map fun ⟨y, h⟩ => ⟨y, .red hE h⟩
  | x => reduceWith hE Shortcuts.reduce 512 x

def priorityOf : Expr ζ ℓ n → Nat × Nat
  | .lam .. | .letE .. => (5, 0)
  | .const f _ => (2, f.position)
  | .app f (.ctor ..) | .app f (.app _ (.ctor ..)) => max (3, 0) (priorityOf f)
  | .app f _ => priorityOf f
  | .proj _ (.ctor ..) | .recr _ _ _ _ _ _ _ _ _ _ (.ctor ..) => (5, 0)
  | .recr .. | .proj .. => (4, 0)
  | _ => (0, 0)

def sameDefinition {m : Nat} : Expr ζ ℓ n → Expr ζ ℓ m → Bool
  | .app f _, .app g _ => sameDefinition f g
  | .proj i a, .proj j b => i == j && sameDefinition a b
  | .const (kind := .def) (nlevels := l₁) f _, .const (kind := .def) (nlevels := l₂) g _ =>
    if h : l₁ = l₂ then (h ▸ f) == g else false
  | _, _ => false

def branchHead (x : Expr ζ ℓ n) {m : Nat} : Expr ζ ℓ m → Bool
  | .lam _ b => branchHead x b
  | b => sameDefinition x b

def branchOf (x : Expr ζ ℓ n) : Expr ζ ℓ n → Bool
  | .app f (.lam _ b) => branchHead x b || branchOf x f
  | .app f a => (sameDefinition x a && x == a) || branchOf x f
  | _ => false

def unfoldsTo (E : Env ζ) (x y : Expr ζ ℓ n) : Bool :=
  match headStep E x with
  | some ⟨x', _⟩ => sameDefinition x' y || x' == y
  | none => false

def unfoldRight (E : Env ζ) (x y : Expr ζ ℓ n) : Bool :=
  let p := priorityOf x
  let q := priorityOf y
  if p.1 < q.1 || (p.1 == q.1 && p.2 < q.2) then
    !(branchOf y x || (p.1 == 2 && p.2 > q.2 && unfoldsTo E x y))
  else
    branchOf x y || (q.1 == 2 && q.2 > p.2 && unfoldsTo E y x)

def reduceUntil (hE : E ⊢ ok) (stop : Expr ζ ℓ n → Bool) (k : Nat) (x : Expr ζ ℓ n) :
    Option {y // Step E x y} :=
  (tryStep hE x).map (go k)
where
  go : Nat → {y // Step E x y} → {y // Step E x y}
    | 0 => fun y => y
    | k + 1 => fun y =>
      if stop y.val then y
      else if let some ⟨z, h⟩ := tryStep hE y.val then go k ⟨z, y.property.trans h⟩
      else y

def compareStep (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m) (x y : Expr ζ ℓ n) :
    Option (PLift (Convertible E x y)) :=
  let step (a b : Expr ζ ℓ n) :=
    if b matches .ctor .. then
      let ctor (c : Expr ζ ℓ n) := c matches .ctor ..
      (reduceUntil hE ctor 16384 a).filter fun c => ctor c.val
    else if (priorityOf a).1 == 4 then
      reduceUntil hE (fun c => (priorityOf c).1 != 4 || sameDefinition c b) 256 a
    else tryStep hE a
  let right := unfoldRight E x y
  if let some ⟨y', r⟩ := if right then step y x else none then
    (cmp x y').map fun ⟨h⟩ => ⟨((h.symm hE).step r).symm hE⟩
  else if let some ⟨x', r⟩ := step x y then
    (cmp x' y).map fun ⟨h⟩ => ⟨h.step r⟩
  else if let some ⟨y', r⟩ := if right then none else step y x then
    (cmp x y').map fun ⟨h⟩ => ⟨((h.symm hE).step r).symm hE⟩
  else congruent hE cmp x y

def compareHeads (hE : E ⊢ ok) (unfoldSame : Bool) : Nat → ∀ {m}, Compare E ℓ m
  | 0 => fun _ _ => none
  | k + 1 => fun x y =>
    if h : x = y then some ⟨h ▸ Convertible.refl⟩
    else
      let cmp : ∀ {m}, Compare E ℓ m := compareHeads hE unfoldSame k
      match Shortcuts.compare (tryStep hE) x y with
      | some (.equal h) => some ⟨h⟩
      | some (.distinct _) => none
      | none =>
        if sameDefinition x y then do
          if !unfoldSame then return ← congruent hE cmp x y
          let some ⟨x', r₁⟩ := tryStep hE x | congruent hE cmp x y
          let some ⟨y', r₂⟩ := tryStep hE y | congruent hE cmp x y
          if h : x' = y' then return ⟨.common hE r₁ (h.symm ▸ r₂)⟩
          let projection := (x' matches .proj _ (.ctor ..)) ||
            ((x matches .app ..) && (x' matches .proj ..))
          (if projection then none else congruent hE cmp x y) <|>
            (cmp x' y').map fun ⟨h⟩ =>
              ⟨((h.symm hE).step r₂).symm hE |>.step r₁⟩
        else compareStep hE cmp x y

def refuteInd {Γ : Ctx ζ ℓ 0 n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) :
    (x y : Expr ζ ℓ n) → Option (PLift (¬E[Γ] ⊢ x ≡ y typ))
  | .ind (ι := ι) η s _ ps _ is, .ind η' s' _ ps' _ is' => do
    let ⟨rfl⟩ ← sameHead η η'
    let ⟨rfl⟩ ← guardProof (η = η')
    let ⟨rfl⟩ ← guardProof (s = s')
    (List.finRange ι.nparams).findSome? (fun i => do
      guard (ps i ≠ ps' i)
      let ⟨h⟩ ← Shortcuts.refute (ps i) (ps' i)
      pure ⟨fun he => h hΓ ((he.ind_inj hE hΓ).2.1 i)⟩) <|>
      (List.finRange (ι.nindices s)).findSome? fun i => do
        guard (is i ≠ is' i)
        let ⟨h⟩ ← Shortcuts.refute (is i) (is' i)
        pure ⟨fun he => h hΓ ((he.ind_inj hE hΓ).2.2.2 i)⟩
  | _, _ => none

end Metalean.Checker.Acceleration.Intrinsic

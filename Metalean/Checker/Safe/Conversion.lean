/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Safe.Reduce
public import Metalean.Control.Fin
public import Metalean.SubjectReduction
public import Metalean.Injectivity.Inversion

import Metalean.Meta.IfRfl
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Checker.Safe

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {ι : IndSig}
  {x y z f₁ f₂ a₁ a₂ : Expr ζ ℓ n}

def constType {kind : ConstKind} {k : Nat} (E : Env ζ) (η : Head ζ (.const kind k)) :
    Expr ζ k 0 :=
  let ⟨_, entry, pre⟩ := E.find η
  entry.constType.map pre

theorem constType_eq {kind : ConstKind} {k : Nat} (η : Head ζ (.const kind k)) :
    constType E η = (E.get η).constType :=
  (Entry.constType_map (E.find η).2.1 (E.find η).2.2).symm

structure Known (E : Env ζ) (x A : Expr ζ ℓ n) : Prop where
  typed : ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ x : A

def knownType (hE : EnvWF E) {n : Nat} : (x : Expr ζ ℓ n) → Option {A // Known E x A}
  | .const η ls => some ⟨Expr.subst Fin.elim0 (constType E η){ls}, by
      constructor
      intro Γ t hΓ ht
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
    let ⟨.forallE A B, h⟩ ← knownType hE f | none
    pure ⟨B.inst a, by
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
      exact .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩
  | _ => none

def isProp (hE : EnvWF E) {n : Nat} : (A : Expr ζ ℓ n) → Option (PLift (Known E A .prop))
  | .forallE A B => do
    let ⟨hp⟩ ← isProp hE B
    pure ⟨⟨by
      intro Γ t hΓ ht
      have ⟨ha, ⟨_, hb⟩⟩ := ht.forallE_inv
      have h := hp.typed (hΓ.snoc ha) hb
      simpa [Expr.prop, Level.imax_zero] using Defeq.forallEDF ha.choose_spec h h⟩⟩
  | A => do
    let ⟨T, h⟩ ← knownType hE A
    let ⟨rfl⟩ ← guardProof (T = .prop)
    pure ⟨h⟩

structure Convertible (E : Env ζ) (x y : Expr ζ ℓ n) : Prop where
  eq : ∀ {Γ : Ctx ζ ℓ 0 n} {t₁ t₂}, E[Γ] ⊢ ok →
    E[Γ] ⊢ x : t₁ → E[Γ] ⊢ y : t₂ → E[Γ] ⊢ x ≡ y : t₁

theorem Convertible.refl : Convertible E x x :=
  ⟨fun _ h _ => h⟩

theorem Convertible.symm (hE : EnvWF E) (h : Convertible E x y) : Convertible E y x := by
  constructor
  intro Γ t₁ t₂ hΓ hy hx
  have he := h.eq hΓ hx hy
  exact (Defeq.uniqTy hE hΓ he.right hy).conv he.symm

structure Step (E : Env ζ) (x y : Expr ζ ℓ n) : Prop where
  eq : ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ x ≡ y : t

theorem Step.trans (h : Step E x y) (g : Step E y z) : Step E x z :=
  ⟨fun hΓ hx => have hxy := h.eq hΓ hx; hxy.trans (g.eq hΓ hxy.right)⟩

theorem Step.frame (hE : EnvWF E) (K : Frame ζ ℓ n) (r : Step E x y) :
    Step E (K.plug x) (K.plug y) :=
  ⟨fun hΓ => K.plug_defeq hE hΓ (r.eq hΓ)⟩

theorem Step.red (hE : EnvWF E) (r : E ⊢ x ⤳* y) : Step E x y :=
  ⟨fun hΓ => r.defeq hE hΓ⟩

class Shortcuts (E : Env ζ) where
  reduce {ℓ n : Nat} (e : Expr ζ ℓ n) : Option {e' // Step E e e'} := none
  compare {ℓ n : Nat} (x y : Expr ζ ℓ n) : Option (PLift (Convertible E x y)) := none
  refute {ℓ n : Nat} (x y : Expr ζ ℓ n) : Option (PLift
    (∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x ≡ y : t → False)) := none

instance (priority := low) : Shortcuts E := {}

theorem Convertible.step (r : Step E x y) (h : Convertible E y z) :
    Convertible E x z := by
  constructor
  intro Γ t₁ t₂ hΓ hx hz
  have he := r.eq hΓ hx
  exact he.trans (h.eq hΓ he.right hz)

theorem Step.common (hE : EnvWF E) (hx : Step E x z) (hy : Step E y z) : Convertible E x y :=
  ((Convertible.refl.step hy).symm hE).step hx

theorem Convertible.app (hf : Convertible E f₁ f₂) (ha : Convertible E a₁ a₂) :
    Convertible E (.app f₁ a₁) (.app f₂ a₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, ht⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  exact ht.symm.conv (.app (hf.eq hΓ hf₁ hf₂) (ha.eq hΓ ha₁ ha₂))

theorem Convertible.proofApp {A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hf : Convertible E f₁ f₂) (hk : Known E f₁ (.forallE A B))
    (hp : Known E A .prop) :
    Convertible E (.app f₁ a₁) (.app f₂ a₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, _⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  have he := hf.eq hΓ (hk.typed hΓ hf₁) hf₂
  have h₁' := ((Defeq.uniqTy hE hΓ hf₁ he.left).forallE_inj hE hΓ).1.conv ha₁
  have h₂' := ((Defeq.uniqTy hE hΓ hf₂ he.right).forallE_inj hE hΓ).1.conv ha₂
  have h := he.app (.proofIrrel (hp.typed hΓ h₁'.regular.choose_spec) h₁' h₂')
  exact (Defeq.uniqTy hE hΓ h.left h₁).conv h

theorem Convertible.proj (hE : EnvWF E) (idx : Nat) (h : Convertible E x y) :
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

theorem Convertible.pi {b₁ b₂ : Expr ζ ℓ (n + 1)} (hE : EnvWF E)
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

structure EqualAt (E : Env ζ) (x y A B : Expr ζ ℓ n) : Prop where
  eq : ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ x : A → E[Γ] ⊢ y : B → E[Γ] ⊢ x ≡ y : A

theorem Convertible.ind (hE : EnvWF E) {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {ps : Subst ζ ℓ ι.nparams n} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hp : ∀ p, EqualAt E (a.params p) (ps p)
      ((E.get a.head).block.paramType a.levels a.params p)
      ((E.get a.head).block.paramType a.levels ps p))
    (ha : ∀ i, Convertible E (a.inputs i) (as i))
    (hi : ∀ i, EqualAt E (is₁ i) (is₂ i)
      ((E.get a.head).block.indexType a.levels s a.params is₁ i)
      ((E.get a.head).block.indexType a.levels s ps is₂ i)) :
    Convertible E (a.ind s is₁) (({ a with params := ps, inputs := as } : IndArgs ζ ℓ n ι).ind s is₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  let a₂ := { a with params := ps, inputs := as }
  have ⟨hp₁, ha₁, hi₁⟩ := Defeq.ind_typed (a := a) hE hΓ h₁
  have ⟨hp₂, ha₂, hi₂⟩ := Defeq.ind_typed (a := a₂) hE hΓ h₂
  have hps := fun p => (hp p).eq hΓ (hp₁ p) (hp₂ p)
  have hB := (hE.entryWF a.head).block
  have he := Defeq.indDF (a₁ := a) (a₂ := a₂)
    (s := s) (is₁ := is₁) (is₂ := is₂) rfl rfl
    hps (fun i =>
      have h := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hps)
      (ha i).eq ((hB.inputTele i hp₁).appendCtxWF hΓ) (ha₁ i)
        (by simpa using (ha₂ i).substitution h.1)) (fun i => (hi i).eq hΓ (hi₁ i) (hi₂ i))
  exact (Defeq.uniqTy hE hΓ he.left h₁).conv he

theorem Convertible.ctor (hE : EnvWF E) {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {ps : Subst ζ ℓ ι.nparams n}
    {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields n}
    {rs₁ rs₂ : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (hp : ∀ p, Convertible E (a.params p) (ps p))
    (hf : ∀ i, EqualAt E (fs₁ i) (fs₂ i)
      (((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs₁ i)
      (((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels ps fs₂ i))
    (hr : ∀ i, EqualAt E (rs₁ i) (rs₂ i)
      (((E.get a.head).block.ctors s c).recursiveFieldExpr a fs₁ i)
      (((E.get a.head).block.ctors s c).recursiveFieldExpr { a with params := ps } fs₂ i)) :
    Convertible E (a.ctor s c fs₁ rs₁) (({ a with params := ps } : IndArgs ζ ℓ n ι).ctor s c fs₂ rs₂) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  let a₂ := { a with params := ps }
  have ⟨hp₁, ha, hf₁, hr₁⟩ := Defeq.ctor_typed (a := a) hE hΓ h₁
  have ⟨hp₂, _, hf₂, hr₂⟩ := Defeq.ctor_typed (a := a₂) hE hΓ h₂
  have he := Defeq.ctor_congr (a₁ := a) (a₂ := a₂) (s := s) (c := c)
    (fds₁ := fs₁) (fds₂ := fs₂) (recFds₁ := rs₁) (recFds₂ := rs₂) hE (.id hΓ)
    ⟨rfl, rfl, fun p => (hp p).eq hΓ (hp₁ p) (hp₂ p), ha⟩
    (fun i => (hf i).eq hΓ (hf₁ i) (hf₂ i)) (fun i => (hr i).eq hΓ (hr₁ i) (hr₂ i))
  exact (Defeq.uniqTy hE hΓ he.left h₁).conv he

abbrev SameChoice {d : FieldSig ι.toIndArity} (q₁ q₂ : FieldElim ζ ℓ n d) :=
  ∀ {Γ : Ctx ζ ℓ 0 n} {F₁ F₂ : Eliminator ζ ℓ n ι} {fd₁ fd₂ : RecField ζ ℓ n d},
    ChoiceEq E Γ F₁ F₂ fd₁ fd₂ q₁ q₂

def compareChoice {d : FieldSig ι.toIndArity} :
    (q₁ q₂ : FieldElim ζ ℓ n d) → Option (PLift (SameChoice (E := E) (ι := ι) q₁ q₂))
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

theorem Convertible.recr (hE : EnvWF E) {F₁ F₂ : Eliminator ζ ℓ n ι}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
    (hh : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (hps : ∀ p, Convertible E (F₁.args.params p) (F₂.args.params p))
    (ha : F₁.args.inputs = F₂.args.inputs) (hv : F₁.predLevels = F₂.predLevels)
    (hp : F₁.predicates = F₂.predicates) (hs : F₁.sections = F₂.sections)
    (hu : F₁.level = F₂.level) (hm : ∀ t, Convertible E (F₁.motive t) (F₂.motive t))
    (hc : ∀ t c, Convertible E (F₁.minor t c) (F₂.minor t c))
    (hq : F₁ = F₂ ∨ ∀ t c j,
      SameChoice (E := E) (ι := ι) (F₁.choices t c j) (F₂.choices t c j))
    (h : EqualAt E x y (F₁.args.ind s is) (F₂.args.ind s is)) :
    Convertible E (F₁.apply s is x) (F₂.apply s is y) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨hp₁, has, hP, hS, hr, hm₁, hc₁, hq₁, hi, hx⟩ := Defeq.recr_typed (F := F₁) hE hΓ h₁
  have ⟨hp₂, _, _, _, _, hm₂, hc₂, _, _, hy⟩ := Defeq.recr_typed (F := F₂) hE hΓ h₂
  have he := Defeq.recr (F₁ := F₁) (F₂ := F₂) (s := s) (is₁ := is) (is₂ := is)
    ⟨hh, hl, fun p => (hps p).eq hΓ (hp₁ p) (hp₂ p), by rw [← ha]; exact has⟩
    hv (by rw [← hp]; exact hP) (by rw [← hs]; exact hS)
    hu hr (fun t => (hm t).eq hΓ (hm₁ t) (hm₂ t))
    (fun t c => (hc t c).eq hΓ (hc₁ t c) (hc₂ t c)) (by
      rcases hq with rfl | hq
      · exact hq₁
      · intro t c j
        exact hq t c j) hi (h.eq hΓ hx hy)
  exact (Defeq.uniqTy hE hΓ he.left h₁).conv he

abbrev Compare (E : Env ζ) (ℓ n : Nat) :=
  (x y : Expr ζ ℓ n) → Option (PLift (Convertible E x y))

def structureCtor (ι : IndSig) (s : Fin ι.nsorts) : Option {c // IsStructure ι s c} := do
  let ⟨hc⟩ ← guardProof (0 < ι.nctors s)
  let c : Fin (ι.nctors s) := ⟨0, hc⟩
  let ⟨hs⟩ ← guardProof (IsStructure ι s c)
  pure ⟨c, hs⟩

def compareProof (hE : EnvWF E) (x y A : Expr ζ ℓ n) :
    Option (PLift (EqualAt E x y A A)) := do
  let ⟨hp⟩ ← isProp hE A
  pure ⟨⟨fun hΓ hx hy => .proofIrrel (hp.typed hΓ hx.regular.choose_spec) hx hy⟩⟩

def compareFields (hE : EnvWF E) (cmp : Compare E ℓ n) (x y : Expr ζ ℓ n) :
    (A : Expr ζ ℓ n) → Option (PLift (EqualAt E x y A A))
  | .ind (ι := ι) η s ls ps as is => do
    let ⟨c, hs⟩ ← structureCtor ι s
    let a := IndArgs.mk η ls ps as
    let field (i : Nat) (T : Expr ζ ℓ n) :
        Option (PLift (EqualAt E (.proj i x) (.proj i y) T T)) :=
      compareProof hE (.proj i x) (.proj i y) T <|>
        (cmp (.proj i x) (.proj i y)).map fun ⟨h⟩ => ⟨⟨h.eq⟩⟩
    let ⟨hf⟩ ← Fin.sequenceM fun f : Fin (ι.ctors s c).nfields =>
      field f.val (hs.projType E a f x)
    let ⟨hr⟩ ← Fin.sequenceM fun j : Fin (ι.ctors s c).nrecFields =>
      field ((ι.ctors s c).nfields + j.val) (hs.projRecursiveType E a j x)
    pure ⟨⟨by
      intro Γ hΓ hx hy
      have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hE hΓ hx.regular.choose_spec
      exact hs.ext hE (.id hΓ) hp ha hx hy (fun i => (hf i).eq hΓ) (fun j => (hr j).eq hΓ)⟩⟩
  | _ => none

def compareAt (hE : EnvWF E) (cmp : Compare E ℓ n) (x y : Expr ζ ℓ n)
    (A B : Unit → Expr ζ ℓ n) : Option (PLift (EqualAt E x y (A ()) (B ()))) :=
  if h : x = y then some ⟨⟨fun _ hx _ => h ▸ hx⟩⟩
  else
    let T := A ()
    let typed (r : Option (PLift (EqualAt E x y T T))) :
        Option (PLift (EqualAt E x y T (B ()))) := do
      let ⟨he⟩ ← r
      let ⟨h⟩ ← cmp T (B ())
      pure ⟨⟨fun hΓ hx hy =>
        have ht := TypeEq.ofDefEq (h.eq hΓ hx.regular.choose_spec hy.regular.choose_spec)
        he.eq hΓ hx (ht.symm.conv hy)⟩⟩
    typed (compareProof hE x y T) <|> ((cmp x y).map fun ⟨h⟩ => ⟨⟨h.eq⟩⟩) <|>
      typed (compareFields hE cmp x y T)

def compareRec (hE : EnvWF E) (cmp : Compare E ℓ n) (F₁ F₂ : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) (x y : Expr ζ ℓ n) :
    Option (PLift (Convertible E (F₁.apply s is x) (F₂.apply s is y))) := do
  let ⟨hh⟩ ← guardProof (F₁.args.head = F₂.args.head)
  let ⟨hl⟩ ← guardProof (F₁.args.levels = F₂.args.levels)
  let ⟨ha⟩ ← guardProof (F₁.args.inputs = F₂.args.inputs)
  let ⟨hv⟩ ← guardProof (F₁.predLevels = F₂.predLevels)
  let ⟨hp⟩ ← guardProof (F₁.predicates = F₂.predicates)
  let ⟨hs⟩ ← guardProof (F₁.sections = F₂.sections)
  let ⟨hu⟩ ← guardProof (F₁.level = F₂.level)
  let ⟨hq⟩ ← ((Fin.sequenceM fun t => Fin.sequenceM fun c => Fin.sequenceM fun j =>
    compareChoice (E := E) (ι := ι) (F₁.choices t c j) (F₂.choices t c j)).map
      fun ⟨h⟩ => PLift.up (Or.inr h)) <|> do
        let ⟨h⟩ ← guardProof (F₁ = F₂)
        pure ⟨Or.inl h⟩
  let ⟨h⟩ ← compareAt hE cmp x y (fun _ => F₁.args.ind s is) (fun _ => F₂.args.ind s is)
  let ⟨hps⟩ ← Fin.sequenceM fun p => cmp (F₁.args.params p) (F₂.args.params p)
  let ⟨hm⟩ ← Fin.sequenceM fun t => cmp (F₁.motive t) (F₂.motive t)
  let ⟨hc⟩ ← Fin.sequenceM fun t => Fin.sequenceM fun c => cmp (F₁.minor t c) (F₂.minor t c)
  pure ⟨.recr hE hh hl hps ha hv hp hs hu hm hc hq h⟩

def congruent (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m) : Compare E ℓ n
  | .lam A b, .lam B c => do
    let ⟨ha⟩ ← cmp A B
    let ⟨hb⟩ ← cmp b c
    pure ⟨ha.lam hb⟩
  | .forallE A b, .forallE B c => do
    let ⟨ha⟩ ← cmp A B
    let ⟨hb⟩ ← cmp b c
    pure ⟨ha.pi hE hb⟩
  | .app f a, .app g b => do
    let ⟨hf⟩ ← if h : f = g then some ⟨h ▸ Convertible.refl⟩
      else if f matches .app .. then congruent hE cmp f g
      else cmp f g
    if h : a = b then return ⟨hf.app (h ▸ Convertible.refl)⟩
    if let some ⟨.forallE A _, hk⟩ := knownType hE f then
      if let some ⟨hp⟩ := isProp hE A then return ⟨hf.proofApp hE hk hp⟩
    let ⟨ha⟩ ← cmp a b
    pure ⟨hf.app ha⟩
  | .proj i a, .proj j b => do
    let ⟨rfl⟩ ← guardProof (i = j)
    let ⟨h⟩ ← cmp a b
    pure ⟨h.proj hE i⟩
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
  | .recr (ι := ι) η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x,
    .recr (ι := κ) η' s' ls' ps' as' vs' preds' secs' ⟨u', ms', cs', qs'⟩ is' y => do
    let ⟨rfl⟩ ← guardProof (ι = κ)
    let ⟨rfl⟩ ← guardProof (s = s')
    let ⟨rfl⟩ ← guardProof (is = is')
    compareRec hE cmp ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
      ⟨⟨η', ls', ps', as'⟩, vs', preds', secs', u', ms', cs', qs'⟩ s is x y
  | .ind (ι := ι) η s ls ps as is, .ind (ι := κ) η' s' ls' ps' as' is' => do
    let ⟨rfl⟩ ← guardProof (ι = κ)
    let ⟨rfl⟩ ← guardProof (η = η')
    let ⟨rfl⟩ ← guardProof (s = s')
    let ⟨rfl⟩ ← guardProof (ls = ls')
    let ⟨hp⟩ ← Fin.sequenceM fun i => compareAt hE cmp (ps i) (ps' i)
      (fun _ => (E.get η).block.paramType ls ps i)
      (fun _ => (E.get η).block.paramType ls ps' i)
    let ⟨ha⟩ ← Fin.sequenceM fun i => cmp (as i) (as' i)
    let ⟨hi⟩ ← Fin.sequenceM fun i => compareAt hE cmp (is i) (is' i)
      (fun _ => (E.get η).block.indexType ls s ps is i)
      (fun _ => (E.get η).block.indexType ls s ps' is' i)
    pure ⟨.ind (a := ⟨η, ls, ps, as⟩) hE hp ha hi⟩
  | .ctor (ι := ι) η s c ls ps as fs rs, .ctor (ι := κ) η' s' c' ls' ps' as' fs' rs' => do
    let ⟨rfl⟩ ← guardProof (ι = κ)
    let ⟨rfl⟩ ← guardProof (η = η')
    let ⟨rfl⟩ ← guardProof (s = s')
    let ⟨rfl⟩ ← guardProof (c = c')
    let ⟨rfl⟩ ← guardProof (ls = ls')
    let ⟨rfl⟩ ← guardProof (as = as')
    let ⟨hp⟩ ← Fin.sequenceM fun i => cmp (ps i) (ps' i)
    let ⟨hf⟩ ← Fin.sequenceM fun i => compareAt hE cmp (fs i) (fs' i)
      (fun _ => ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
      (fun _ => ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps' fs' i)
    let ⟨hr⟩ ← Fin.sequenceM fun i => compareAt hE cmp (rs i) (rs' i)
      (fun _ => ((E.get η).block.ctors s c).recursiveFieldExpr ⟨η, ls, ps, as⟩ fs i)
      (fun _ => ((E.get η).block.ctors s c).recursiveFieldExpr ⟨η, ls, ps', as⟩ fs' i)
    pure ⟨.ctor (a := ⟨η, ls, ps, as⟩) hE hp hf hr⟩
  | _, _ => none

abbrev Reduce (E : Env ζ) (ℓ n : Nat) :=
  (x : Expr ζ ℓ n) → Option {y // Step E x y}

def reduce (hE : EnvWF E) (op : Reduce E ℓ n) : Reduce E ℓ n
  | .app f a =>
    op (.app f a) <|> (reduce hE op f).map fun ⟨_, h⟩ => ⟨_, h.frame hE (.app a)⟩
  | .proj i a => (reduce hE op a).map fun ⟨_, h⟩ => ⟨_, h.frame hE (.proj i)⟩
  | .recr (ι := ι) η s ls ps as vs preds secs ⟨u, ms, mins, qs⟩ is maj =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, mins, qs⟩
    ((reduce hE op maj).map fun ⟨_, h⟩ => ⟨_, h.frame hE (.recr F s is)⟩) <|> do
      guard (!(maj matches .ctor ..))
      let ⟨c, hs⟩ ← structureCtor ι s
      pure ⟨F.iotaRhs E s c (fun f => .proj f.val maj)
        (fun j => .proj ((ι.ctors s c).nfields + j.val) maj), by
          constructor
          intro Γ t hΓ h
          have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := Defeq.recr_typed (F := F) hE hΓ h
          have he := hs.rebuildTerm_eta hE (.id hΓ) hp ha hm
          have hr := (Frame.recr F s is).plug_defeq hE hΓ (he.retype hE hΓ) h
          exact hr.trans (WHRed.iota_defeq (F := F) hE hΓ hr.right)⟩
  | _ => none

variable [Shortcuts E]

def tryStep (hE : EnvWF E) (x : Expr ζ ℓ n) : Option {y // Step E x y} :=
  reduce hE Shortcuts.reduce x <|> (headStep E x).map fun ⟨y, r⟩ => ⟨y, .red hE r⟩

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

def reduceUntil (hE : EnvWF E) (stop : Expr ζ ℓ n → Bool) (k : Nat) (x : Expr ζ ℓ n) :
    Option {y // Step E x y} :=
  (tryStep hE x).map (go k)
where
  go : Nat → {y // Step E x y} → {y // Step E x y}
    | 0 => fun y => y
    | k + 1 => fun y =>
      if stop y.val then y
      else if let some ⟨z, h⟩ := tryStep hE y.val then go k ⟨z, y.property.trans h⟩
      else y

def compareStep (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m) (x y : Expr ζ ℓ n) :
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

def compareHeads (hE : EnvWF E) : Nat → ∀ {m}, Compare E ℓ m
  | 0 => fun _ _ => none
  | k + 1 => fun x y =>
    if h : x = y then some ⟨h ▸ Convertible.refl⟩
    else
      let cmp : ∀ {m}, Compare E ℓ m := compareHeads hE k
      Shortcuts.compare x y <|>
        if sameDefinition x y then do
          let some ⟨x', r₁⟩ := tryStep hE x | congruent hE cmp x y
          let some ⟨y', r₂⟩ := tryStep hE y | congruent hE cmp x y
          if h : x' = y' then return ⟨r₁.common hE (h.symm ▸ r₂)⟩
          let projection := (x' matches .proj _ (.ctor ..)) ||
            ((x matches .app ..) && (x' matches .proj ..))
          (if projection then none else congruent hE cmp x y) <|>
            (cmp x' y').map fun ⟨h⟩ =>
              ⟨((h.symm hE).step r₂).symm hE |>.step r₁⟩
        else compareStep hE cmp x y

def refuteInd {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (x y : Expr ζ ℓ n) → Option (PLift (¬E[Γ] ⊢ x ≡ y typ))
  | .ind (ι := ι) η s _ ps _ is, .ind (ι := κ) η' s' _ ps' _ is' => do
    let ⟨rfl⟩ ← guardProof (ι = κ)
    let ⟨rfl⟩ ← guardProof (η = η')
    let ⟨rfl⟩ ← guardProof (s = s')
    (List.finRange ι.nparams).findSome? (fun i => do
      guard (ps i ≠ ps' i)
      let ⟨h⟩ ← Shortcuts.refute (E := E) (ps i) (ps' i)
      pure ⟨fun he => h hΓ ((he.ind_inj hE hΓ).2.1 i)⟩) <|>
      (List.finRange (ι.nindices s)).findSome? fun i => do
        guard (is i ≠ is' i)
        let ⟨h⟩ ← Shortcuts.refute (E := E) (is i) (is' i)
        pure ⟨fun he => h hΓ ((he.ind_inj hE hΓ).2.2.2 i)⟩
  | _, _ => none

end Metalean.Checker.Safe

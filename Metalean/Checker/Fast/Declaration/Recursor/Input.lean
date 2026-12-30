/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Inductive.Constructor
public import Metalean.Checker.Fast.Declaration.Recursor.Linearisation

import Metalean.Meta.Judgement
import Mathlib.Data.List.OfFn
import Metalean.Data.List
import Metalean.Injectivity.Inversion

@[expose] public section

namespace Metalean.Checker.Fast

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps : List Lean.Name} {n k m : Nat} {ι : IndSig}

def ReadsLevels (lps : List Lean.Name) (ls : List ELevel) (us : Fin k → Level lps.length) :
    Prop :=
  ls.length = k ∧ ∀ i : Fin k, ∃ l, ls[i.val]? = some l ∧ ReadsLevel lps l (us i)

theorem ReadsLevels.unique {ls : List ELevel} {us vs : Fin k → Level lps.length}
    (h : ReadsLevels lps ls us) (h' : ReadsLevels lps ls vs) :
    us = vs := by
  funext i
  have ⟨_, he, _, hr, hu⟩ := h.2 i
  have ⟨_, he', _, hr', hv⟩ := h'.2 i
  cases he.symm.trans he'
  cases hr.symm.trans hr'
  exact hu.symm.trans hv

namespace FEnv.GeneratesArgs

variable {xs : List EExpr} {es ts : Fin k → Expr ζ lps.length n}

theorem unique (h : F.GeneratesArgs D lps xs es) (h' : F.GeneratesArgs D lps xs ts) :
    es = ts := by
  funext i
  have ⟨_, he, ht⟩ := h.2 i
  have ⟨_, he', ht'⟩ := h'.2 i
  cases he.symm.trans he'
  exact ht.unique ht'

theorem ofFn {xs : Fin k → EExpr} (h : ∀ i, F.Generates D lps (xs i) (es i)) :
    F.GeneratesArgs D lps (List.ofFn xs) es :=
  ⟨by simp, fun i => ⟨_, by simp, h i⟩⟩

theorem subst {ys : Fin n → EExpr} {σ : Metalean.Subst ζ lps.length n m}
    (h : F.GeneratesArgs D lps xs es) (hy : ∀ i, F.Generates D lps (ys i) (σ i)) :
    F.GeneratesArgs D lps (xs.map (·.subst (Template.image ys))) (Metalean.Subst.comp es σ) := by
  have ⟨_, he, ht⟩ := Template.generates_args hy h
  rw [he]
  exact ofFn ht

end FEnv.GeneratesArgs

end

namespace FRecursor

open Frontend (Declaration Specialization)

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps : List Lean.Name} {n k m : Nat} {ι : IndSig}

variable {S : Declaration m}

structure Arguments (S : Declaration m) where
  levels : List ELevel
  params : Fin S.sig.nparams → EExpr
  inputs : Fin S.sig.nnestables → EExpr

structure Arguments.Generates (a : Arguments S) (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (A : IndArgs ζ lps.length n S.sig) : Prop where
  levels : ReadsLevels lps a.levels A.levels
  params : ∀ i, F.Generates D lps (a.params i) (A.params i)
  inputs : ∀ i, F.GeneratesUniform D E lps (a.inputs i) (A.inputs i)

structure Lift where
  type : EExpr
  predicate : EExpr
  value : EExpr

structure Lift.Generates (l : Lift) (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (L : Lifting ζ lps.length n) : Prop where
  type : F.GeneratesUniform D E lps l.type L.type
  predicate : F.GeneratesUniform D E lps l.predicate L.predicate

def Arguments.functions (a : Arguments S) (i : Fin S.sig.nnestables) : EExpr :=
  Template.inputFunction S a.levels a.params i (a.inputs i)

theorem Arguments.Generates.functions {a : Arguments S} {A : IndArgs ζ lps.length n S.sig}
    (h : a.Generates F D E lps A) {start : Nat}
    (hb : F.DeclaresBlock D E start S A.head) (i : Fin S.sig.nnestables) :
    ∃ Δ : Ctx ζ lps.length n (n + S.sig.arity i),
      F.GeneratesUniform D E lps (a.functions i) (Δ.lam (A.inputs i)) :=
  Template.inputFunction_spec hb.templates.toGeneratesHeader h.levels.2 h.params i (h.inputs i)

mutual

inductive Domain where
  | raw (type : EExpr)
  | pi (type : EExpr) (body : Domain)
  | ind (pos sort : Nat) (levels : List ELevel) (params : List EExpr)
    (inputs : Domains) (indices : List EExpr)

inductive Domains where
  | nil
  | cons (arity : Nat) (type : Domain) (rest : Domains)

end

inductive Input where
  | skip (type : Domain)
  | pi (type : EExpr) (body : Input)
  | call (index sort : Nat) (indices : List EExpr) (type : Domain)

def Input.type : Input → Domain
  | .skip t | .call _ _ _ t => t
  | .pi t b => .pi t b.type

structure Parameters where
  pos : Nat
  levels : List ELevel
  params : List EExpr
  inputs : List (Nat × Input)

def Parameters.ind (a : Parameters) (s : Nat) (indices : List EExpr) : Domain :=
  .ind a.pos s a.levels a.params (a.inputs.foldr (fun (k, i) => .cons k i.type) .nil) indices

mutual

def Domain.subst {n : Nat} (xs : Fin n → EExpr) : Domain → Domain
  | .raw t => .raw (t.subst (Template.image xs))
  | .pi t b => .pi (t.subst (Template.image xs)) (b.subst (Template.under xs 1))
  | .ind p s us ps as is =>
    .ind p s us (ps.map (·.subst (Template.image xs)))
      (as.subst xs) (is.map (·.subst (Template.image xs)))

def Domains.subst {n : Nat} (xs : Fin n → EExpr) : Domains → Domains
  | .nil => .nil
  | .cons k d ds => .cons k (d.subst (Template.under xs k)) (ds.subst xs)

end

def Input.subst {n : Nat} (xs : Fin n → EExpr) : Input → Input
  | .skip t => .skip (t.subst xs)
  | .pi t b => .pi (t.subst (Template.image xs)) (b.subst (Template.under xs 1))
  | .call i s is t => .call i s (is.map (·.subst (Template.image xs))) (t.subst xs)

def Parameters.subst (xs : Fin n → EExpr) (a : Parameters) : Parameters :=
  { a with
    params := a.params.map (·.subst (Template.image xs))
    inputs := a.inputs.map fun (k, i) => (k, i.subst (Template.under xs k)) }

def Domains.toList : Domains → List (Nat × Domain)
  | .nil => []
  | .cons k t ds => (k, t) :: ds.toList

theorem Domains.toList_fold {α : Type} (xs : List (Nat × α)) (f : α → Domain) :
    (xs.foldr (fun (k, x) => Domains.cons k (f x)) .nil).toList =
      xs.map fun (k, x) => (k, f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Domains.toList, ih]

theorem inputs_eq {α : Type} {k : Nat} {ds : List (Nat × α)} {ar : Fin k → Nat}
    (h : ds.map Prod.fst = List.ofFn ar) :
    ∃ xs : Fin k → α, ds = List.ofFn fun i => (ar i, xs i) := by
  obtain ⟨xs, rfl⟩ := List.exists_ofFn (show ds.length = k by simpa using congrArg List.length h)
  rw [List.map_ofFn, List.ofFn_inj] at h
  cases h
  exact ⟨Prod.snd ∘ xs, rfl⟩

@[simp] theorem Domains.toList_subst (ds : Domains) (xs : Fin n → EExpr) :
    (ds.subst xs).toList = ds.toList.map fun (k, d) => (k, d.subst (Template.under xs k)) := by
  induction ds using Domains.rec (motive_1 := fun _ => True) <;> simp [subst, toList, *]

judgement Domain.Denotes (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name) :
    {n : Nat} → Domain → Expr ζ lps.length n → Prop where

  F.Generates D lps x t
  ──────────────────── raw {n x} {t : Expr ζ lps.length n}
  Domain.Denotes F D lps (.raw x) t

  F.Generates D lps x t
  Domain.Denotes F D lps d b
  ──────────────────── pi {n x d} {t : Expr ζ lps.length n} {b : Expr ζ lps.length (n + 1)}
  Domain.Denotes F D lps (.pi x d) (.forallE t b)

  F.Resolves D p η
  sort = s.val
  ReadsLevels lps ls us
  F.GeneratesArgs D lps ps qs
  ds.toList = List.ofFn (fun i => (ι.arity i, raw i))
  ∀ i, Domain.Denotes F D lps (raw i) (as i)
  F.GeneratesArgs D lps is js
  ──────────────────── ind {n p sort} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls} {us : Fin ι.nlevels → Level lps.length} {ps} {qs : Metalean.Subst ζ lps.length ι.nparams n}
    {ds : Domains} {raw : Fin ι.nnestables → Domain}
    {as : (i : Fin ι.nnestables) → Expr ζ lps.length (n + ι.arity i)} {is js}
  Domain.Denotes F D lps (.ind p sort ls ps ds is) (.ind η s us qs as js)

variable {d : Domain} {t u : Expr ζ lps.length n}

theorem Domain.Denotes.subst {xs : Fin n → EExpr} {σ : Metalean.Subst ζ lps.length n m}
    (h : d.Denotes F D lps t) (hx : ∀ i, F.Generates D lps (xs i) (σ i)) :
    (d.subst xs).Denotes F D lps (t.subst σ) := by
  induction h generalizing m with
  | raw h => exact .raw (h.subst _ _ (Template.generates_image hx))
  | pi h _ ih =>
    exact .pi (h.subst _ _ (Template.generates_image hx)) (ih (Template.generates_under hx 1))
  | ind hr hs hl hp hd _ hi ih =>
    refine .ind hr hs hl (hp.subst hx) ?_ (fun i => ih i (Template.generates_under hx _))
      (hi.subst hx)
    simp [hd, Function.comp_def]

theorem Domain.Denotes.unique (h : d.Denotes F D lps t) (h' : d.Denotes F D lps u) :
    t = u := by
  induction h with
  | raw h =>
    cases h' with
    | raw ht => exact h.unique ht
  | pi h _ ih =>
    cases h' with
    | pi ht hb => rw [h.unique ht, ih hb]
  | @ind n p sort ι η s ls us ps qs ds raw as is js hr hs hl hp hd _ hi ih =>
    cases h' with
    | @ind _ _ _ κ μ s' _ vs _ qs' _ raw' _ _ js' hr' hs' hl' hp' hd' ha' hi' =>
      obtain ⟨rfl, hh⟩ := hr.unique hr'
      cases hh
      have heq : s = s' := Fin.ext (hs.symm.trans hs')
      subst s'
      have : raw = raw' := congrArg (Prod.snd ∘ ·) (List.ofFn_injective (hd.symm.trans hd'))
      subst raw'
      rw [hl.unique hl', hp.unique hp', hi.unique hi', funext fun i => ih i (ha' i)]

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {lps : List Lean.Name}
  {ℓ n m k : Nat} {ι : IndSig}

inductive Input.Denotes (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (r : Assignment ζ lps.length n) :
    {m : Nat} → Metalean.Subst ζ lps.length n m → Input → Lifting ζ lps.length m → Prop where
  | skip {m : Nat} {σ : Metalean.Subst ζ lps.length n m} {d : Domain} {t u} :
    d.Denotes F D lps t →
    Input.Denotes F D lps r σ (.skip d) (.const t u)
  | pi {m : Nat} {σ : Metalean.Subst ζ lps.length n m} {x b t v L u} :
    F.Generates D lps x t →
    Input.Denotes F D lps r (σ.comp .wk) b L →
    Input.Denotes F D lps r σ (.pi x b) { Lifting.pi t v L with level := u }
  | call {m : Nat} {σ : Metalean.Subst ζ lps.length n m} {i sort is} {d : Domain}
      {ι : IndSig} {R : Eliminator ζ lps.length n ι} {s : Fin ι.nsorts} {js u} :
    r i = some ⟨ι, R⟩ →
    sort = s.val →
    F.GeneratesArgs D lps is js →
    d.Denotes F D lps ((R.subst σ).args.ind s js) →
    Input.Denotes F D lps r σ (.call i sort is d)
      { Lifting.ofEliminator (R.subst σ) s js with level := u }

variable {r r' : Assignment ζ lps.length n} {σ : Metalean.Subst ζ lps.length n m}
  {d : Input} {a b : Lifting ζ lps.length m}

namespace Input.Denotes

theorem type (h : d.Denotes F D lps r σ a) : d.type.Denotes F D lps a.type := by
  induction h with
  | skip ht => exact ht
  | pi h _ ih => exact .pi h ih
  | call _ _ _ hd => exact hd

theorem level (h : d.Denotes F D lps r σ a) (u : Level lps.length) :
    d.Denotes F D lps r σ { a with level := u } := by
  cases h with
  | skip ht => exact .skip ht
  | pi h hb => exact .pi (v := u) h hb
  | call h hs hi hd => exact .call h hs hi hd

theorem unique (h : d.Denotes F D lps r σ a) (h' : d.Denotes F D lps r σ b) :
    a.type = b.type ∧ a.predicate = b.predicate ∧ a.value = b.value := by
  induction h with
  | skip ht =>
    cases h' with
    | skip ht' => simp [Lifting.const, ht.unique ht']
  | pi ht _ ih =>
    cases h' with
    | pi ht' hb =>
      have ⟨hx, hp, hv⟩ := ih hb
      simp [Lifting.pi, ht.unique ht', hx, hp, hv]
  | @call _ _ _ _ _ _ _ R s _ _ hr hs hi _ =>
    cases h' with
    | @call _ _ _ _ _ _ _ R' s' _ _ hr' hs' hi' _ =>
      cases hr.symm.trans hr'
      have h : s = s' := Fin.ext (hs.symm.trans hs')
      subst s'
      cases hi.unique hi'
      exact ⟨rfl, rfl, rfl⟩

theorem mono (h : d.Denotes F D lps r σ a)
    (hr : ∀ i v, r i = some v → r' i = some v) :
    d.Denotes F D lps r' σ a := by
  induction h with
  | skip ht => exact .skip ht
  | @pi _ _ _ _ _ v _ _ h _ ih => exact .pi (v := v) h ih
  | call h hs hi hd => exact .call (hr _ _ h) hs hi hd

theorem subst {xs : Fin m → EExpr} {τ : Metalean.Subst ζ lps.length m k}
    (h : d.Denotes F D lps r σ a) (hx : ∀ i, F.Generates D lps (xs i) (τ i)) :
    (d.subst xs).Denotes F D lps r (σ.comp τ) (a.subst τ) := by
  induction h generalizing k with
  | skip ht =>
    rw [Lifting.const_subst]
    exact .skip (ht.subst hx)
  | @pi m σ x d t v L u ht hb ih =>
    refine level (a := (Lifting.pi t v L).subst τ) ?_ u
    rw [Lifting.pi_subst]
    refine .pi (v := v) (ht.subst _ _ (Template.generates_image hx)) ?_
    simpa [Metalean.Subst.comp_assoc] using ih (τ := τ.lift) (Template.generates_under hx 1)
  | @call m σ i sort is d ι R s js u hr hs hi hd =>
    refine level (a := (Lifting.ofEliminator (R.subst σ) s js).subst τ) ?_ u
    rw [Lifting.ofEliminator_subst, Eliminator.subst_subst]
    exact .call hr hs (hi.subst hx) (by simpa using hd.subst hx)

end Input.Denotes

structure Parameters.Denotes (p : Parameters) (F : FEnv) (D : Interpretation ζ)
    (lps : List Lean.Name) (r : Assignment ζ lps.length n)
    (σ : Metalean.Subst ζ lps.length n m) (R : Eliminator ζ lps.length m ι) : Prop where
  head : F.Resolves D p.pos R.args.head
  levels : ReadsLevels lps p.levels R.args.levels
  params : F.GeneratesArgs D lps p.params R.args.params
  inputs : ∃ xs : Fin ι.nnestables → Input, p.inputs = List.ofFn (fun i => (ι.arity i, xs i)) ∧
    ∀ i, (xs i).Denotes F D lps r (σ.comp (.wkN (ι.arity i))) (inputLifting R i)

variable {p : Parameters} {R Q : Eliminator ζ lps.length m ι}

namespace Parameters.Denotes

theorem mono (h : p.Denotes F D lps r σ R)
    (hr : ∀ i v, r i = some v → r' i = some v) :
    p.Denotes F D lps r' σ R := by
  have ⟨xs, he, hs⟩ := h.inputs
  exact ⟨h.head, h.levels, h.params, xs, he, fun i => (hs i).mono hr⟩

theorem subst {xs : Fin m → EExpr} {τ : Metalean.Subst ζ lps.length m k}
    (h : p.Denotes F D lps r σ R) (hx : ∀ i, F.Generates D lps (xs i) (τ i)) :
    (p.subst xs).Denotes F D lps r (σ.comp τ) (R.subst τ) := by
  have ⟨ys, he, hs⟩ := h.inputs
  refine ⟨h.head, h.levels, h.params.subst hx,
    fun i => (ys i).subst (Template.under xs (ι.arity i)), ?_, ?_⟩
  · simp [Parameters.subst, he, Function.comp_def]
  intro i
  have ht := (hs i).subst (Template.generates_under hx _)
  rw [Metalean.Subst.comp_wkN_liftN rfl] at ht
  exact ht

theorem ind {s : Fin ι.nsorts} {is : List EExpr} {js : Metalean.Subst ζ lps.length (ι.nindices s) m}
    (h : p.Denotes F D lps r σ R) (hi : F.GeneratesArgs D lps is js) :
    (p.ind s.val is).Denotes F D lps (R.args.ind s js) := by
  have ⟨xs, he, hs⟩ := h.inputs
  exact .ind h.head rfl h.levels h.params
    (by simp [Domains.toList_fold, he, Function.comp_def]) (fun i => (hs i).type) hi

theorem unique {Γ : Ctx ζ lps.length 0 m} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : p.Denotes F D lps r σ R) (h' : p.Denotes F D lps r σ Q)
    (hb : R.blockElim = Q.blockElim) (hr : PredicatesWF E Γ R) (hq : PredicatesWF E Γ Q) :
    R = Q := by
  have hη := eq_of_heq (h.head.unique h'.head).2
  have hl := h.levels.unique h'.levels
  have hp := h.params.unique h'.params
  have ⟨xs, he, hs⟩ := h.inputs
  have ⟨ys, he', hs'⟩ := h'.inputs
  have heq : xs = ys := congrArg (Prod.snd ∘ ·) (List.ofFn_injective (he.symm.trans he'))
  subst ys
  have hx := fun i => (hs i).unique (hs' i)
  simp only [inputLifting, forall_and, ← funext_iff] at hx
  have ⟨ht, hi, hv⟩ := hx
  have ha : R.args = Q.args := congr(IndArgs.mk $hη $hl $hp $ht)
  have hu : R.predLevels = Q.predLevels := by
    funext i
    have hΔ := (((hE.entryWF R.args.head).block.inputTele i hr.params).appendCtxWF hΓ).snoc
      ⟨_, (hr.inputs i).type⟩
    have h₁ := (hr.inputs i).predicate
    have h₂ := (hq.inputs i).predicate
    simp only [inputLifting, ← ha, ← hi] at h₁ h₂
    exact (Defeq.uniqTy hE hΔ h₁ h₂).sort_inj hE hΔ
  have ⟨hℓ, hm, hc, he⟩ := BlockElim.mk.inj hb
  exact congr(Eliminator.mk $ha $hu $hi $hv $hℓ $hm $hc $he)

end Parameters.Denotes

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps : List Lean.Name} {n m k : Nat} {ι : IndSig} {d : Domain} {t : Expr ζ lps.length n}

mutual

def Domain.render (F : FEnv) : Domain → Option EExpr
  | .raw t => some t
  | .pi t b => .forallE t <$> b.render F
  | .ind p s ls ps ds is => do
    let I ← F.inductive? p
    if hs : s < I.shape.sig.nsorts then
      guard (ls.length == I.shape.sig.nlevels)
      guard (is.length == I.shape.sig.nindices ⟨s, hs⟩)
      guard (ds.toList.map Prod.fst == List.ofFn I.shape.sig.arity)
      Template.nestedType I.shape ⟨s, hs⟩ ls ps
        (fun i => (ds.render F)[i.val]?.join) is
    else none

def Domains.render (F : FEnv) : Domains → List (Option EExpr)
  | .nil => []
  | .cons _ t ds => t.render F :: ds.render F

end

@[simp] theorem Domains.render_eq (F : FEnv) (ds : Domains) :
    ds.render F = ds.toList.map fun (_, d) => d.render F := by
  induction ds using Domains.rec (motive_1 := fun _ => True) <;> simp [render, toList, *]

theorem Domain.Denotes.render (hv : F.Valid D E) (hr : F.Registrations D E)
    (hE : E ⊢ ok) (h : d.Denotes F D lps t) :
    ∃ x, d.render F = some x ∧ F.GeneratesUniform D E lps x t := by
  induction h with
  | raw h => exact ⟨_, rfl, .refl h⟩
  | pi h _ ih =>
    have ⟨_, he, ht⟩ := ih
    exact ⟨_, by simp [Domain.render, he], .forallE (.refl h) ht⟩
  | @ind n p sort ι η s ls us ps qs ds raw as is js hη hs hl hp hd _ hi ih =>
    subst sort
    have ⟨I, _, hI, _⟩ := hη
    have ⟨μ, hb, hμ⟩ := hr.declaration hv hI
    have ⟨hκ, he⟩ := hη.unique hμ
    subst ι
    cases he
    obtain ⟨ps, rfl, hps⟩ := hp.repr
    obtain ⟨is, rfl, his⟩ := hi.repr
    let ys := fun i : Fin I.shape.sig.nnestables => (ds.render F)[i.val]?.join
    have hy (i) : ∃ y, ys i = some y ∧ F.GeneratesUniform D E lps y (as i) := by
      have ⟨_, he, ht⟩ := ih i
      exact ⟨_, by simp [ys, hd, Function.comp_def, he], ht⟩
    have ⟨e, he, hg⟩ := Template.nestedType_spec (.refl D) (.refl F) hE
      hb s hl.1 hl.2 hps hy his
    refine ⟨_, ?_, hg⟩
    simpa [Domain.render, hI, hl.1, hd, Function.comp_def, s.isLt, guard, ys] using! he

theorem mapM_some {α : Fin k → Type} {f : (i : Fin k) → Option (α i)}
    {ys : (i : Fin k) → α i} (h : Fin.mapM f = some ys) (i : Fin k) :
    f i = some (ys i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [Fin.mapM, seq_eq_bind_map, bind_map_left] at h
    have ⟨a, ha, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ht
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact ih hb i

private theorem applyArgs_inv {f : EExpr} {xs : List EExpr}
    (h : F.Generates D lps (Frontend.applyArgs f xs) t) :
    (∃ v : Expr ζ lps.length n, F.Generates D lps f v) ∧
    ∀ x ∈ xs, ∃ v : Expr ζ lps.length n, F.Generates D lps x v := by
  induction xs generalizing f with
  | nil => exact ⟨⟨t, h⟩, by simp⟩
  | cons x xs ih =>
    have ⟨⟨_, hf⟩, hs⟩ := ih (f := .app f x) h
    cases hf with
    | app hf hx =>
      rw [List.forall_mem_cons]
      exact ⟨⟨_, hf⟩, ⟨_, hx⟩, hs⟩

private theorem foldr_lam_inv {x : EExpr} {xs : List EExpr}
    (h : F.Generates D lps (xs.foldr .lam x) t) :
    ∃ v : Expr ζ lps.length (n + xs.length), F.Generates D lps x v := by
  induction xs generalizing n with
  | nil => exact ⟨t, h⟩
  | cons a xs ih =>
    rw [List.foldr_cons] at h
    cases h with
    | lam _ hb =>
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact ih hb

private theorem levels_inv {name : Lean.Name} {ls : List ELevel} (hl : ls.length = k)
    (h : F.Generates D lps (.const name ls) t) :
    ∃ us : Fin k → Level lps.length, ReadsLevels lps ls us := by
  subst k
  cases h with
  | @const _ _ _ _ _ us _ _ hu =>
    exact ⟨fun i => ⟦us i⟧, rfl, fun i => ⟨_, List.getElem?_eq_getElem i.isLt, _, hu i, rfl⟩⟩

private theorem generates_args {xs : List EExpr} (hl : xs.length = k)
    (h : ∀ i : Fin k, ∃ t : Expr ζ lps.length n,
      F.Generates D lps (xs[i.val]'(hl.symm ▸ i.isLt)) t) :
    ∃ es : Fin k → Expr ζ lps.length n, F.GeneratesArgs D lps xs es := by
  choose es he using h
  exact ⟨es, hl, fun i => ⟨_, List.getElem?_eq_getElem (hl.symm ▸ i.isLt), he i⟩⟩

private theorem nested_inv {S : Declaration m} {s : Fin S.sig.nsorts}
    {ls : List ELevel} {ps is : List EExpr} {args : Fin S.sig.nnestables → Option EExpr}
    {x : EExpr} (hl : ls.length = S.sig.nlevels) (hi : is.length = S.sig.nindices s)
    (h : Template.nestedType S s ls ps args is = some x) (hg : F.Generates D lps x t) :
    ∃ (us : Fin S.sig.nlevels → Level lps.length) (qs : Metalean.Subst ζ lps.length S.sig.nparams n)
      (js : Metalean.Subst ζ lps.length (S.sig.nindices s) n),
      ReadsLevels lps ls us ∧ F.GeneratesArgs D lps ps qs ∧ F.GeneratesArgs D lps is js ∧
      ∀ i, ∃ y, args i = some y ∧ ∃ v : Expr ζ lps.length (n + S.sig.arity i),
        F.Generates D lps y v := by
  unfold Template.nestedType at h
  have ⟨π, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next hp =>
    have ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ⟨⟨_, ht⟩, ha⟩ := applyArgs_inv hg
    have ⟨_, hu⟩ := levels_inv hl ht
    have ⟨ha, his⟩ := List.forall_mem_append.mp ha
    have ⟨_, hj⟩ := generates_args hi fun i => his _ (List.get_mem is (i.cast hi.symm))
    have ⟨_, hq⟩ := generates_args hp fun i =>
      ha _ (List.mem_ofFn.mpr ⟨π.symm (i.castAdd _), by simp⟩)
    refine ⟨_, _, _, hu, hq, hj, ?_⟩
    intro i
    have ⟨_, hv⟩ := ha (xs i) (List.mem_ofFn.mpr ⟨π.symm (i.natAdd _), by simp⟩)
    have ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp (mapM_some hx i)
    have he := Option.some.inj he
    rw [← he, Template.inputFunction] at hv
    have ht := foldr_lam_inv hv
    rw [List.length_ofFn] at ht
    exact ⟨y, hy, ht⟩
  cases h

theorem guard_eq_some {α : Type} {x : Option α} {y : α} {P : Prop} [Decidable P]
    (h : (do guard P; x) = some y) : P ∧ x = some y := by
  by_cases hp : P
  · exact ⟨hp, by simpa [guard, hp] using h⟩
  simp [guard, hp] at h

theorem Domain.of_render {x : EExpr} (hv : F.Valid D E) (hr : F.Registrations D E)
    (hx : d.render F = some x) (hg : F.Generates D lps x t) :
    ∃ v : Expr ζ lps.length n, d.Denotes F D lps v := by
  induction d using Domain.rec
      (motive_2 := fun ds => ∀ k d, (k, d) ∈ ds.toList →
        ∀ {n} {x : EExpr} {t : Expr ζ lps.length n}, d.render F = some x →
        F.Generates D lps x t → ∃ v : Expr ζ lps.length n, d.Denotes F D lps v)
      generalizing n x with
  | raw t =>
    cases hx
    exact ⟨_, .raw hg⟩
  | pi x d ih =>
    rw [Domain.render] at hx
    obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases hg with
    | forallE ht hb =>
      have ⟨_, hd⟩ := ih hy hb
      exact ⟨_, .pi ht hd⟩
  | nil _ _ hd => cases hd
  | cons k t ds ih ih' k' d hd hx hg =>
    rcases List.mem_cons.mp hd with he | h
    · cases he
      exact ih hx hg
    exact ih' _ _ h hx hg
  | ind p s ls ps ds is ih =>
    rw [Domain.render] at hx
    have ⟨I, hI, hx⟩ := Option.bind_eq_some_iff.mp hx
    split at hx
    · next hs =>
      have ⟨η, _, hη⟩ := hr.declaration hv hI
      have ⟨hl, hx⟩ := guard_eq_some hx
      have ⟨hi, hx⟩ := guard_eq_some hx
      have ⟨hd, hx⟩ := guard_eq_some hx
      have ⟨us, qs, js, hu, hp, hj, ht⟩ :=
        nested_inv (s := ⟨s, hs⟩) (eq_of_beq hl) (eq_of_beq hi) hx hg
      have ⟨es, he⟩ := inputs_eq (eq_of_beq hd)
      have ha (i : Fin I.shape.sig.nnestables) :
          ∃ v : Expr ζ lps.length (n + I.shape.sig.arity i), (es i).Denotes F D lps v := by
        have ⟨_, hy, _, hg⟩ := ht i
        refine ih (I.shape.sig.arity i) _ ?_ ?_ hg
        · rw [he]
          exact List.mem_ofFn.mpr ⟨i, rfl⟩
        simpa [he, Function.comp_def] using hy
      choose as ha using ha
      exact ⟨_, .ind hη (s := ⟨s, hs⟩) rfl hu hp he ha hj⟩
    cases hx

end

section

variable {ζ : Sigs} {F G : FEnv} {D D' : Interpretation ζ} {E : Env ζ} {lps : List Lean.Name}
  {ℓ n m k : Nat} {ι : IndSig} {s : Fin ι.nsorts} {d : Input}
  {R : Eliminator ζ lps.length n ι} {a : Lifting ζ lps.length m}
  {σ : Metalean.Subst ζ lps.length n m} {xs : Fin n → EExpr}

def piSubst : Nat → EExpr
  | 0 => .app (.bvar 1) (.bvar 0)
  | 1 => .bvar 0
  | j + 2 => .bvar (j + 2)

private theorem piSubst_spec (i : Fin (n + 1 + 1)) (j : Nat) (hj : i.val + j + 1 = n + 1 + 1) :
    let x : Expr ζ lps.length (n + 1) := .var (Fin.last n)
    F.GeneratesUniform D E lps (piSubst j)
      ((Metalean.Subst.wk.lift).extend (x.applyBound 1) i) := by
  dsimp only
  cases i using Fin.lastCases with
  | last =>
    have : j = 0 := by simp at hj; omega
    subst j
    rw [Metalean.Subst.extend_last, Expr.applyBound, Expr.applyBound, ← Expr.subst_wk]
    rw [Expr.subst]
    exact .app (.bvar (j := 1) (Fin.last n).castSucc (by simp))
      (.bvar (j := 0) (Fin.last _) (by simp))
  | cast i =>
    rw [Metalean.Subst.extend_castSucc]
    cases i using Fin.lastCases with
    | last =>
      have : j = 1 := by simp at hj; omega
      subst j
      rw [Metalean.Subst.lift_last]
      exact .bvar _ (by simp)
    | cast i =>
      rw [Metalean.Subst.lift_castSucc]
      have hi : i.val + j + 1 = n + 1 + 1 := hj
      have h : j = j - 2 + 2 := by omega
      rw [h, piSubst, ← Expr.subst_wk]
      simp only [Metalean.Subst.wk, Expr.subst]
      exact .bvar (j := j - 2 + 2) i.castSucc.castSucc (by simp; omega)

private theorem call_spec {p : Nat} {name : Lean.Name} {js : List EExpr}
    {is : Metalean.Subst ζ lps.length (ι.nindices s) m} (hE : E ⊢ ok) (hn : lps.Nodup)
    (hp : F.lookup name = some p) (hd : D.Declares p (term R s))
    (hx : ∀ i, F.Generates D lps (xs i) (σ i))
    (hi : F.GeneratesArgs D lps js is) :
    F.GeneratesUniform D E lps
      (Frontend.applyArgs (.const name (lps.map .param))
        (((List.ofFn xs ++ js).map (·.rename (· + 1))) ++ [.bvar 0]))
      ((R.subst (σ.comp .wk)).apply s (fun j => (is j).wk) (.var (Fin.last m))) := by
  obtain ⟨ys, rfl, hy⟩ := hi.repr
  let τ := Metalean.Subst.lift (Fin.append σ is)
  have hc := FEnv.GeneratesUniform.const (xs := Template.under (Fin.append xs ys) 1) (ys := τ)
    hE hp hd (List.length_map (f := ELevel.param)) (Template.levelParams_spec hn)
    (fun i => .refl (Template.generates_under (Template.generates_append hx hy) 1 i))
  have ht : Metalean.Subst.comp (Expr.boundVars (ζ := ζ) (ℓ := lps.length) n (ι.nindices s) 1) τ =
      fun j => (is j).wk := by
    funext j
    change τ (j.natAdd n).castSucc = (is j).wk
    unfold τ
    rw [Metalean.Subst.lift_castSucc, Fin.append_right]
  have he : List.ofFn (Template.under (Fin.append xs ys) 1) =
      (List.ofFn xs ++ List.ofFn ys).map (·.rename (· + 1)) ++ [.bvar 0] := by
    rw [← List.ofFn_fin_append xs ys, List.map_ofFn, Template.under, List.ofFn_fin_append]
    rfl
  rw [he, Expr.instL_param] at hc
  simpa [term, Metalean.Subst.comp_assoc, ht, τ] using hc

def Input.render (F : FEnv) (lps : List Lean.Name) (blocks : Array Frontend.Specialization)
    (elim : Frontend.Elimination) (generated : Array ERecursor) (xs : Fin n → EExpr) :
    Input → Option Lift
  | .skip d => do
    let t ← d.render F
    return ⟨t, t.rename (· + 1), .bvar 0⟩
  | .pi t b => do
    let l ← b.render F lps blocks elim generated fun i => (xs i).rename (· + 1)
    return ⟨.forallE t l.type, .forallE (t.rename (· + 1)) (l.predicate.subst piSubst),
      .lam (t.rename (· + 1)) (l.value.subst piSubst)⟩
  | .call i s is d => do
    let t ← d.render F
    let S ← blocks[i]?
    let e ← generated[S.motiveStart + s]?
    let ⟨h⟩ ← guardProof (elim.params.length + S.motiveStart + s < n)
    let motive := xs ⟨_, h⟩
    let pred := Frontend.applyArgs (motive.rename (· + 1)) (is.map (·.rename (· + 1)))
    let value := Frontend.applyArgs (.const e.name (lps.map .param))
      (((List.ofFn xs ++ is).map (·.rename (· + 1))) ++ [.bvar 0])
    return ⟨t, .app pred (.bvar 0), value⟩

def Declared (F : FEnv) (D : Interpretation ζ) (r : Assignment ζ ℓ n)
    (blocks : Array Frontend.Specialization) (generated : Array ERecursor) : Prop :=
  ∀ i {ι} (R : Eliminator ζ ℓ n ι), r i = some ⟨ι, R⟩ →
    ∀ S, blocks[i]? = some S → ∀ (s : Fin ι.nsorts) e, generated[S.motiveStart + s.val]? = some e →
      ∃ p, F.lookup e.name = some p ∧ D.Declares p (term R s)

variable {r : Assignment ζ lps.length n} {b : Elimination ζ lps.length n}
  {blocks : Array Frontend.Specialization} {elim : Frontend.Elimination}
  {generated : Array ERecursor} {l : Lift}

theorem Input.Denotes.render (hv : F.Valid D E) (hr : F.Registrations D E)
    (hE : E ⊢ ok) (hn : lps.Nodup) (hb : b.blocks = blocks) (he : b.elim = elim)
    (hblock : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
      b.Block .id i R.blockElim)
    (h : d.Denotes F D lps r σ a) (hx : ∀ i, F.Generates D lps (xs i) (σ i))
    (hl : d.render F lps blocks elim generated xs = some l) :
    l.Generates F D E lps a ∧
      ∀ {G D'}, G.Extends F → D'.Extends le_rfl D → Declared G D' r blocks generated →
        G.GeneratesUniform D' E lps l.value a.value := by
  induction h generalizing xs l with
  | skip ht =>
    have ⟨x, he, hg⟩ := ht.render hv hr hE
    rw [Input.render, he] at hl
    cases hl
    exact ⟨⟨hg, hg.wk⟩, fun _ _ _ => .bvar (Fin.last _) (by simp)⟩
  | pi ht _ ih =>
    rw [Input.render] at hl
    have ⟨y, hy, hl⟩ := Option.bind_eq_some_iff.mp hl
    cases hl
    have ⟨hg, hv⟩ := ih (fun i => Template.generates_wkN (hx i) 1) hy
    refine ⟨⟨.forallE (.refl ht) hg.type,
      .forallE (.refl ht.wk) (hg.predicate.subst hE _ _ piSubst_spec)⟩, ?_⟩
    intro G D' hF hd hq
    exact .lam ((FEnv.GeneratesUniform.refl ht.wk).mono hd hF)
      ((hv hF hd hq).subst hE _ _ piSubst_spec)
  | @call m σ i sort is d ι R s js u hR hs hi ht =>
    subst sort
    have ⟨t, he', hg⟩ := ht.render hv hr hE
    rw [Input.render, he', Option.bind_eq_bind, Option.bind_some] at hl
    have ⟨S, hS, hl⟩ := Option.bind_eq_some_iff.mp hl
    have ⟨e, hec, hl⟩ := Option.bind_eq_some_iff.mp hl
    have ⟨⟨hlt⟩, _, hl⟩ := Option.bind_eq_some_iff.mp hl
    cases hl
    subst blocks elim
    have ⟨hm, hm'⟩ := (hblock i R hR).motive hS s
    have hm : F.Generates D lps (xs ⟨_, hlt⟩) ((R.subst σ).motive s) := by
      change F.Generates D lps _ ((R.motive s).subst σ)
      rw [hm']
      exact hx _
    refine ⟨⟨hg, .app ?_ (.bvar (j := 0) (Fin.last m) (by simp))⟩, ?_⟩
    · obtain ⟨ys, rfl, hy⟩ := hi.repr
      rw [List.map_ofFn]
      exact FEnv.GeneratesUniform.apps (.refl hm.wk) (fun i => .refl (hy i).wk)
    intro G D' hF hd hq
    have ⟨p, hp, hdecl⟩ := hq i R hR S hS s e hec
    change G.GeneratesUniform D' E lps _
      (((R.subst σ).subst .wk).apply s (fun j => (js j).wk) (.var (Fin.last m)))
    rw [Eliminator.subst_subst]
    exact call_spec (xs := xs) (js := is) hE hn hp hdecl
      (fun i => by simpa using (hx i).map hd hF) (by simpa using hi.map hd hF)

end

section

open Frontend (Elimination Traversal Scope FieldShape)

variable {m n k : Nat} {α : IndArity}

structure Need (n : Nat) where
  index : Nat
  m : Nat
  xs : Fin n → EExpr
  params : Parameters

def specialize (ls : Lean.Name → ELevel) (δ : Scope k) (xs : Fin k → EExpr) (e : EExpr) :
    EExpr :=
  ((reorder δ e).instLevels ls).subst (Template.image xs)

def arguments (m : Nat) (xs : List EExpr) : Fin (m + xs.length) → EExpr :=
  Fin.append (fun i => .bvar i.rev.val) fun i => xs[i]

def fieldDomain (m : Nat) (p : Parameters) (ls : Lean.Name → ELevel) {k : Nat}
    (δ : Scope k) (xs : Fin k → EExpr) : FieldShape α → Option Domain
  | .const t => some (.raw (specialize ls δ xs t))
  | .pi t d => do
    let b ← fieldDomain (m + 1) (p.subst (fun i : Fin m => .bvar (1 + i.rev.val)))
      ls δ.push (Template.under xs 1) d
    return .pi (specialize ls δ xs t) b
  | .leaf s is => some (p.ind s.val (is.map (specialize ls δ xs)))
  | .input i ys => do
    let (_, d) ← p.inputs[i.val]?
    return d.type.subst (arguments m (ys.map (specialize ls δ xs)))
  | .nested pos κ s us ps ds is => do
    let as ← Fin.mapM fun i : Fin κ.nnestables =>
      fieldDomain (m + κ.arity i) (p.subst (fun j : Fin m => .bvar (κ.arity i + j.rev.val)))
        ls (δ.pushN (κ.arity i)) (Template.under xs (κ.arity i)) (ds i)
    let args := (List.ofFn fun i => (κ.arity i, as i)).foldr
      (fun (a, d) => Domains.cons a d) .nil
    return .ind pos s.val (us.map (fun u => u{ls})) (ps.map (specialize ls δ xs))
      args (is.map (specialize ls δ xs))

def process (index m : Nat) (vs : Fin n → EExpr) (p : Parameters)
    (ls : Lean.Name → ELevel) {k : Nat} (δ : Scope k) (xs : Fin k → EExpr) :
    FieldShape α → Traversal → Option (Input × List (Need n))
  | d, .skip => do return (.skip (← fieldDomain m p ls δ xs d), [])
  | .pi t d, .pi q => do
    let (b, ns) ← process index (m + 1) (fun i => (vs i).rename (· + 1))
      (p.subst (fun i : Fin m => .bvar (1 + i.rev.val))) ls δ.push (Template.under xs 1) d q
    return (.pi (specialize ls δ xs t) b, ns)
  | .leaf s is, .leaf =>
    let js := is.map (specialize ls δ xs)
    some (.call index s.val js (p.ind s.val js), [])
  | .input i ys, .input => do
    let (_, d) ← p.inputs[i.val]?
    return (d.subst (arguments m (ys.map (specialize ls δ xs))), [])
  | .nested pos κ s us ps ds is, .nested idx qs => do
    let as ← Fin.mapM fun i : Fin κ.nnestables => do
      process index (m + κ.arity i) (fun j => (vs j).rename (· + κ.arity i))
        (p.subst (fun j : Fin m => .bvar (κ.arity i + j.rev.val))) ls (δ.pushN (κ.arity i))
        (Template.under xs (κ.arity i)) (ds i) (← qs[i.val]?)
    let p' : Parameters := ⟨pos, us.map (fun u => u{ls}), ps.map (specialize ls δ xs),
      List.ofFn fun i => (κ.arity i, (as i).1)⟩
    let js := is.map (specialize ls δ xs)
    let need : Need n := ⟨idx, m, vs, p'⟩
    return (.call idx s.val js (p'.ind s.val js), (List.ofFn as).flatMap Prod.snd ++ [need])
  | _, _ => none
termination_by structural d _ => d

def field (S : Declaration m) (index : Nat) (p : Parameters) (B : Specialization)
    (elim : Frontend.Elimination) (s : Fin m) (c : Fin (S.sig.nctors s))
    (j : Fin (S.sig.ctors s c).nposFields) :
    Option (Input × List (Need elim.common.toArray.size)) := do
  let minor ← elim.minors[Elimination.minorPos S.sig B s c]?
  let q ← minor.choices[j.val]?
  let ⟨h⟩ ← guardProof (p.params.length = S.sig.nparams)
  let xs := fun i : Fin S.sig.nparams => p.params[i.val]'(h.symm ▸ i.isLt)
  let n := elim.common.toArray.size
  let k := (S.sig.ctors s c).nfields
  let vs := fun i : Fin n => EExpr.bvar (k + i.rev.val)
  process index (n + k) vs (p.subst vs)
    (Template.levelMap S.levelParams p.levels) (Template.positive S s c j)
    (Template.under xs k) (S.fields s c j) q

def lifts (F : FEnv) (lps : List Lean.Name) (S : Declaration m) (index : Nat) (p : Parameters)
    (blocks : Array Specialization) (elim : Frontend.Elimination) (generated : Array ERecursor)
    (B : Specialization) (s : Fin m) (c : Fin (S.sig.nctors s)) :
    Option (Fin (S.sig.ctors s c).nposFields → Lift) :=
  Fin.mapM fun j => do
    let (d, _) ← field S index p B elim s c j
    d.render F lps blocks elim generated fun i : Fin elim.common.toArray.size =>
      .bvar ((S.sig.ctors s c).nfields + i.rev.val)

end

def gather (F : FEnv) (start : Nat) {m : Nat} (S : Declaration m)
    (blocks : Array Specialization) (elim : Frontend.Elimination) :
    Option (List (Nat × Parameters)) := do
  let n := elim.common.toArray.size
  guard (S.sig.nparams + S.sig.nnestables ≤ n)
  let π ← S.order.perm (S.sig.nparams + S.sig.nnestables)
  let var := fun i => EExpr.bvar (n - 1 - (π.symm i).val)
  let params := List.ofFn fun j : Fin S.sig.nparams => var (j.castAdd _)
  let inputs := List.ofFn fun i : Fin S.sig.nnestables =>
    let k := S.sig.arity i
    (k, Input.skip (.raw (Frontend.applyBound (var (i.natAdd _)) k)))
  let root : Parameters := ⟨start, S.levelParams.map .param, params, inputs⟩
  let mut ps := [(0, root)]
  for i in [:blocks.size] do
    let p ← ps.lookup i
    let I ← F.inductive? p.pos
    let B ← blocks[i]?
    let K := I.shape
    for s in List.finRange K.sig.nsorts do
      for c in List.finRange (K.sig.nctors s) do
        for j in List.finRange (K.sig.ctors s c).nposFields do
          let (_, needs) ← field K i p B elim s c j
          for d in needs do
            if (ps.lookup d.index).isNone then
              guard (n ≤ d.m)
              let q := d.params.subst (fun x : Fin d.m => .bvar (x.rev.val - (d.m - n)))
              ps := (d.index, q) :: ps
  return ps

end FRecursor

end Metalean.Checker.Fast

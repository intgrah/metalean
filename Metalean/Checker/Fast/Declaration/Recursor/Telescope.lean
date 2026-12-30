/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Recursor.Input

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Meta.Judgement
import Metalean.Typing.Env
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP Acceleration
open Frontend (Declaration)

set_option experimental.vcgen true

section

variable {ζ : Sigs}

judgement FEnv.GeneratesTele (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) : {n m : Nat} → List EExpr → Ctx ζ lps.length n m → Prop where

  ──────────────────── nil {n : Nat}
  FEnv.GeneratesTele F D E lps [] (.nil : Ctx ζ lps.length n n)

  F.GeneratesTele D E lps xs Γ
  F.GeneratesUniform D E lps x t
  ──────────────────── snoc {n m : Nat} {xs} {Γ : Ctx ζ lps.length n m} {x t}
  FEnv.GeneratesTele F D E lps (xs ++ [x]) (Γ.snoc t)

variable {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps : List Lean.Name} {n m k : Nat} {Γ : Ctx ζ lps.length n m} {Δ : Ctx ζ lps.length m k}
  {xs ys : List EExpr} {x : EExpr}

namespace FEnv.GeneratesTele

theorem length (h : F.GeneratesTele D E lps xs Γ) : n + xs.length = m := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simpa [← Nat.add_assoc] using ih

theorem append (h : F.GeneratesTele D E lps xs Γ)
    (h' : F.GeneratesTele D E lps ys Δ) :
    F.GeneratesTele D E lps (xs ++ ys) (Γ ++ Δ) := by
  induction h' with
  | nil => simpa using h
  | snoc _ ht ih => simpa using ih.snoc ht

theorem mono {H : FEnv} {D' : Interpretation ζ} (h : F.GeneratesTele D E lps xs Γ)
    (hd : D'.Extends le_rfl D) (hf : H.Extends F) :
    H.GeneratesTele D' E lps xs Γ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact ih.snoc (ht.mono hd hf)

theorem ofFn {Δ : Ctx ζ lps.length n (n + k)} {f : Fin k → EExpr}
    (h : ∀ i, F.GeneratesUniform D E lps (f i) (Δ.proj i)) :
    F.GeneratesTele D E lps (List.ofFn f) Δ := by
  induction Δ using Tele.addInduction with
  | nil => simpa using (nil (F := F) (D := D) (E := E) (lps := lps) (n := n))
  | snoc k Δ t ih =>
    rw [List.ofFn_succ_last]
    exact .snoc (ih fun i => by simpa using h i.castSucc)
      (by simpa using h (Fin.last k))

theorem ofArray (xs : Array EExpr) {Γ : Ctx ζ lps.length 0 xs.size}
    (hg : ∀ i : Fin xs.size, F.Generates D lps xs[i] (Γ.entry (Nat.zero_le i.val) i.isLt)) :
    F.GeneratesTele D E lps xs.toList Γ := by
  have h (Δ : Ctx ζ lps.length 0 (0 + xs.size))
      (hx : ∀ i : Fin xs.size, F.Generates D lps xs[i] (Δ.proj i)) :
      F.GeneratesTele D E lps xs.toList Δ := by
    rw [← List.ofFn_get xs.toList]
    exact ofFn fun i => .refl (hx i)
  simp only [generates_proj_iff] at h
  rw [Nat.zero_add] at h
  exact h Γ fun i _ => hg i

theorem lam {e : Expr ζ lps.length m} (h : F.GeneratesTele D E lps xs Γ)
    (he : F.GeneratesUniform D E lps x e) :
    F.GeneratesUniform D E lps (xs.foldr .lam x) (Γ.lam e) := by
  induction h generalizing x with
  | nil => exact he
  | snoc _ ht ih =>
    rw [List.foldr_append]
    exact ih (ht.lam he)

theorem pi {t : Expr ζ lps.length m} (h : F.GeneratesTele D E lps xs Γ)
    (ht : F.GeneratesUniform D E lps x t) :
    F.GeneratesUniform D E lps (xs.foldr .forallE x) (Γ.pi t) := by
  induction h generalizing x with
  | nil => exact ht
  | snoc _ hu ih =>
    rw [List.foldr_append]
    exact ih (hu.forallE ht)

theorem of_lam {e : Expr ζ lps.length n} (h : F.GeneratesTele D E lps xs Γ)
    (he : F.Generates D lps (xs.foldr .lam x) e) :
    ∃ u, F.Generates D lps x u ∧ ∀ v, Step E u v → Step E e (Γ.lam v) := by
  induction h generalizing x with
  | nil => exact ⟨e, he, fun _ => id⟩
  | snoc _ ht ih =>
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil] at he
    have ⟨u, hu, hs⟩ := ih he
    cases hu with
    | lam ha hb =>
      exact ⟨_, hb, fun _ h => hs _ ((ht.step.of_generates ha).lam h)⟩

end FEnv.GeneratesTele

theorem FEnv.Generates.of_apps {f : EExpr} {x : Fin k → EExpr} {e : Expr ζ lps.length n}
    {ys : Fin k → Expr ζ lps.length n}
    (h : F.Generates D lps (Frontend.applyArgs f (List.ofFn x)) e)
    (hx : ∀ i, F.Generates D lps (x i) (ys i)) :
    ∃ t, F.Generates D lps f t ∧ e = t.apps ys := by
  induction k generalizing e with
  | zero => exact ⟨e, by simpa [Frontend.applyArgs] using h, by simp⟩
  | succ k ih =>
    rw [List.ofFn_succ_last, Frontend.applyArgs, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at h
    cases h with
    | app hf ha =>
      have ⟨t, ht, he⟩ := ih hf fun i => hx i.castSucc
      cases (hx (Fin.last k)).unique ha
      exact ⟨t, ht, by rw [he, Expr.apps_last]⟩

def FRecursor.binders (F : FEnv) (lps : List Lean.Name) (xs : Array EExpr) : CheckM FCtx :=
  Template.telescope F lps #[] (fun i : Fin xs.size => some xs[i]) fun _ => true

theorem FRecursor.binders_spec {P : Caches → Prop} (h : Inference F D E P)
    (lps : List Lean.Name) (xs : Array EExpr) (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧
      ∀ G s', P s' → s'.arena.Extends s.arena →
        ∀ Γ : Ctx ζ lps.length 0 xs.size, E[Γ] ⊢ ok → F.GeneratesTele D E lps xs.toList Γ →
          ∀ ρ used, FCtx.Binders s'.arena D Γ ρ G used → post G s' ⦄
    binders F lps xs
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hp⟩
  refine (Template.context_spec h lps (fun i : Fin xs.size => some xs[i]) post).le_wp s ⟨hs, ?_⟩
  intro G s' hv he Γ hΓ hh
  refine hp G s' hv he Γ hΓ (.ofArray xs ?_)
  intro i
  have ⟨_, hx, ht⟩ := hh i
  cases hx
  exact ht

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {n m k r start : Nat} {S : Declaration m}

theorem FEnv.DeclaresBlock.ctor {η : Head ζ (.inductive S.sig)}
    (hb : F.DeclaresBlock D E start S η) (s : Fin m) (c : Fin (S.sig.nctors s)) :
    ∃ p cs q decl, ∃ (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
      (τ : Frontend.FieldPerm (S.sig.ctors s c)),
      F.inductive? p = some (.ofSort start S s cs) ∧
      F.lookup (Template.shape S s c).decl.name = some q ∧ cs[c.val]? = some q ∧
      F.get? q = some decl ∧ decl.entry = .ctor p
        ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields) ∧
      S.order.perm _ = some π ∧ (Template.shape S s c).decl.order.perm _ = some τ ∧
      D.Declares q (FInductive.ctor η s c π τ) := by
  have ⟨cs, _, hi, _, ⟨π, sort, hπ, _, hs, _, hc⟩, hn⟩ := hb.sorts s
  have ⟨q, hq, hj, decl, hd, he⟩ := hn c
  have ⟨q', ctor, τ, hq', ht, hτ, _, h⟩ := hc c
  cases hj.symm.trans hq'
  simp only [Frontend.Declaration.block, Array.getElem?_ofFn, dite_eq_left s.isLt] at hs
  cases hs
  have hlt : c.val < (S.sorts s).shapes.size := c.isLt
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hlt, Option.map_some] at ht
  cases ht
  exact ⟨_, _, _, _, π, τ, hi, hq, hj, hd, he, hπ, hτ, h⟩

end

namespace FRecursor

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {P : Caches → Prop} {lps : List Lean.Name} {n m ℓ : Nat}
  {Γ : Ctx ζ lps.length 0 n} {ρ : Nat → Option Nat} {G : FCtx} {used : UInt64}
  {x y b : EExpr} {e t : Expr ζ lps.length n}

def checkTerm (F : FEnv) (lps : List Lean.Name) (G : FCtx) (x b : EExpr) :
    CheckM Unit := do
  let i ← Template.instantiate F lps G #[] b
  discard (Template.against F lps G x i)

private theorem instantiate_spec (h : Inference F D E P)
    (ht : F.Generates D lps b t) (G : FCtx) (ρ : Nat → Option Nat)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ FCtx.Denotes s.arena D ρ G
      (Metalean.Subst.id : Metalean.Subst ζ lps.length n n) ∧
      ∀ i s', P s' → s'.arena.Extends s.arena → ExprId.Denotes s'.arena D ρ 0 i t →
        post i s' ⦄
    Template.instantiate F lps G #[] b
    ⦃ post; fun _ _ => True ⦄ := by
  have hi := Template.instantiate_spec h ht G #[] Metalean.Subst.id
    (RawLevel.param : Param lps.length → RawLevel lps.length) ρ
  vcgen [hi]
  all_goals try assumption
  case vc3 => exact .nil
  case vc4 hp i s hs he hd =>
    refine hp _ _ hs he ?_
    change ExprId.Denotes _ _ _ _ _
      (t{(Level.param : Param lps.length → Level lps.length)}.subst Metalean.Subst.id) at hd
    simpa using hd

theorem checkTerm_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (x : EExpr)
    (ht : F.GeneratesUniform D E lps b t) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        ∀ e, F.Generates D lps x e → E[Γ] ⊢ e : t → post () s' ⦄
    checkTerm F lps G x b
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨u, hu, hs⟩ := ht.step
  constructor
  intro s ⟨_, hg, hp⟩
  vcgen [checkTerm, instantiate_spec h hu G ρ, Template.against_spec h hΓ ρ G used x _ u]
  all_goals try assumption
  case vc2 => exact hg.denotes
  case vc4 ha _ => exact hg.mono ha
  case vc6 hv _ e he _ hty =>
    have ⟨_, ht⟩ := hty.regular
    exact hp _ hv (by arena_mono) e he ((TypeEq.ofDefEq (hs.eq hΓ ht)).conv hty)

def checkEquation (F : FEnv) (lps : List Lean.Name) (G : FCtx) (x y b : EExpr) :
    CheckM Unit := do
  let i ← Template.instantiate F lps G #[] b
  let u ← Template.against F lps G x i
  let v ← Template.against F lps G y i
  guard (← isDefEq F lps.length u v)

theorem checkEquation_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    (he : F.GeneratesUniform D E lps x e) (y : EExpr) (ht : F.GeneratesUniform D E lps b t)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        ∀ v, F.Generates D lps y v → E[Γ] ⊢ e ≡ v : t → post () s' ⦄
    checkEquation F lps G x y b
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨t', ht', hs⟩ := ht.step
  have ht := hc.terms (ρ := ρ) hΓ
  have ha := fun x i => Template.against_spec h hΓ ρ G used x i t'
  constructor
  intro s ⟨_, hg, hp⟩
  vcgen [checkEquation, instantiate_spec h ht' G ρ, ha, ht]
  all_goals try assumption
  case vc2 => exact hg.denotes
  case vc4 | vc7 => exact hg.mono (by arena_mono)
  case vc8 hi _ _ h₂ _ _ _ _ => exact hi.mono h₂
  case vc10 => exact hg.locals.mono (by arena_mono)
  case vc11 hx hu' htu _ _ h₃ v hy hv htv =>
    have hs₁ := he.step.of_generates hx
    refine ⟨_, _, _, hu'.mono h₃, hv, htu, htv, ?_⟩
    intro flag s hv _ heq
    simp only [binderNameHint]
    vcgen
    next hok =>
      have ⟨_, hty⟩ := htv.regular
      exact hp _ hv (by arena_mono) v hy
        ((TypeEq.ofDefEq (hs.eq hΓ hty)).conv ((hs₁.eq hΓ htu).symm.trans (heq hok)))

theorem lam_defeq_inv {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
    {x y t : Expr ζ ℓ m} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ Δ.lam x ≡ Δ.lam y : Δ.pi t) :
    E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ x ≡ y : t := by
  induction Δ with
  | nil => exact ⟨hΓ, h⟩
  | @snoc k Δ a ih =>
    have ⟨hΔ, he⟩ := ih h
    have ⟨_, ha, _, _⟩ := he.left.lam_inv
    have hΔ' := hΔ.snoc ha
    have hw : E[(Γ ++ Δ).snoc a] ⊢ (Expr.lam a x).wk ≡
        (Expr.lam a y).wk : (Expr.forallE a t).wk := he.wk a
    simp only [Expr.wk, Expr.wkFrom_lam (le_refl k), Expr.wkFrom_forallE (le_refl k)] at hw
    have h' := hw.app (CtxWF.varLast hΔ')
    have h₁ := WHRed.beta_defeq hE hΔ' h'.left
    have h₂ := WHRed.beta_defeq hE hΔ' h'.right
    exact ⟨hΔ', by simpa [Expr.inst_wkFrom_last] using h₁.symm.trans h' |>.trans h₂⟩

def checkType (F : FEnv) (lps : List Lean.Name) (G : FCtx) (x b : EExpr) :
    CheckM Unit := do
  let (i, _) ← Template.sorted F lps G x
  let (j, _) ← Template.sorted F lps G b
  guard (← isDefEq F lps.length i j .types)

theorem checkType_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (x : EExpr)
    (ht : F.GeneratesUniform D E lps b t) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        ∀ u, F.Generates D lps x u → E[Γ] ⊢ u ≡ t typ → post () s' ⦄
    checkType F lps G x b
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, hp⟩
  have he := hc.types (ρ := ρ) hΓ
  vcgen [checkType, Template.sorted_spec h, he]
  · exact hs
  refine ⟨_, Γ, ρ, used, hΓ, hg, ?_⟩
  intro i _ s₁ hs₁ ha₁ u hu hi htu
  simp only [binderNameHint]
  vcgen [Template.sorted_spec h, he]
  · exact hs₁
  refine ⟨_, Γ, ρ, used, hΓ, hg.mono ha₁, ?_⟩
  intro j _ s₂ hs₂ _ w hw hj htw
  arena_mono s₂ at hg hi
  simp only [binderNameHint]
  vcgen [he]
  · exact hs₂
  · exact hg.locals
  refine ⟨u, w, hi, hj, ⟨_, htu⟩, ⟨_, htw⟩, ?_⟩
  intro flag s₃ hs₃ _ heq
  simp only [binderNameHint]
  vcgen
  next hok =>
    exact hp s₃ hs₃ (by arena_mono) u hu
      ((heq hok).trans (.ofDefEq ((ht.step.of_generates hw).eq hΓ htw)))

end

open Frontend (applyArgs)

section

variable {m : Nat}

def Arguments.binder {S : Declaration m} (a : Arguments S) (k : Nat) (e : EExpr) : EExpr :=
  (e.instLevels (Template.levelMap S.levelParams a.levels)).subst
    (Template.image (Template.under a.params k))

def Arguments.apply {S : Declaration m} (a : Arguments S) (ρ : Nat → Nat)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) :
    Fin (S.sig.nparams + S.sig.nnestables) → EExpr :=
  Fin.append (fun i => (a.params i).rename ρ) (fun i => (a.functions i).rename ρ) ∘ π

def majorTele (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts) :
    Option (List EExpr) := do
  let π ← S.order.perm (S.sig.nparams + S.sig.nnestables)
  let k := S.sig.nindices s
  let is := List.ofFn fun i : Fin k => a.binder i.val (Template.index S s i)
  let major := applyArgs (.const (S.sorts s).name a.levels)
    (List.ofFn (Fin.append (a.apply (· + k) π) (fun i : Fin k => .bvar i.rev.val)))
  return is ++ [major]

def motiveType (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts) (level : ELevel) :
    Option EExpr := do
  return (← majorTele S a s).foldr .forallE (.sort level)

def ordinaryTele (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts)
    (c : Fin (S.sig.nctors s)) : List EExpr :=
  List.ofFn fun f : Fin (S.sig.ctors s c).nfields => a.binder f.val (Template.ordinary S s c f)

def fieldTele (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts)
    (c : Fin (S.sig.nctors s)) (ls : Fin (S.sig.ctors s c).nposFields → Lift) : List EExpr :=
  ordinaryTele S a s c ++ List.ofFn fun i => (ls i).type.rename (· + i.val)

def liftingTele {k : Nat} (ls : Fin k → Lift) : List EExpr :=
  (List.ofFn fun i => [(ls i).type.rename (· + 2 * i.val),
    (ls i).predicate.rename fun | 0 => 0 | j + 1 => j + 2 * i.val + 1]).flatten

def caseResult (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts)
    (c : Fin (S.sig.nctors s)) (k : Nat) (xs : Fin (S.sig.ctors s c).nposFields → EExpr)
    (motive : EExpr) : Option EExpr := do
  let χ := S.sig.ctors s c
  let ctor := (Template.shape S s c).decl
  let π ← S.order.perm (S.sig.nparams + S.sig.nnestables)
  let τ ← ctor.order.perm (χ.nfields + χ.nposFields)
  let ρ := fun i => i + χ.nfields + k
  let fs := fun i : Fin χ.nfields => EExpr.bvar (i.rev.val + k)
  let ys := Fin.append (fun i => (a.params i).rename ρ) fs
  let is := (Template.target S s c).map fun t =>
    (t.instLevels (Template.levelMap S.levelParams a.levels)).subst (Template.image ys)
  let major := applyArgs (.const ctor.name a.levels)
    (List.ofFn (Fin.append (a.apply ρ π) (Fin.append fs xs ∘ τ)))
  return .app (applyArgs (motive.rename ρ) is) major

def caseFnType (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts)
    (c : Fin (S.sig.nctors s)) (ls : Fin (S.sig.ctors s c).nposFields → Lift)
    (motive : EExpr) : Option EExpr := do
  let k := (S.sig.ctors s c).nposFields
  let xs := fun i : Fin k => EExpr.bvar (2 * k - 1 - 2 * i.val)
  let result ← caseResult S a s c (2 * k) xs motive
  return (ordinaryTele S a s c ++ liftingTele ls).foldr .forallE result

def iotaType (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts)
    (c : Fin (S.sig.nctors s)) (motive : EExpr) : Option EExpr :=
  caseResult S a s c (S.sig.ctors s c).nposFields (fun i => .bvar i.rev.val) motive

def iotaRhs (S : Declaration m) (s : Fin S.sig.nsorts)
    (c : Fin (S.sig.nctors s)) (ls : Fin (S.sig.ctors s c).nposFields → Lift)
    (minor : EExpr) : EExpr :=
  let χ := S.sig.ctors s c
  let fs := List.ofFn fun i : Fin χ.nfields => EExpr.bvar (i.rev.val + χ.nposFields)
  let xs := fun i : Fin χ.nposFields => EExpr.bvar i.rev.val
  let hs := fun i => (ls i).value.rename fun | 0 => i.rev.val | j + 1 => j + χ.nposFields
  applyArgs (applyArgs (minor.rename (· + χ.nfields + χ.nposFields)) fs)
    (List.ofFn (Fin.interleave xs hs))

def resultType (S : Declaration m) (a : Arguments S) (s : Fin S.sig.nsorts)
    (common : List EExpr) (motive : EExpr) : Option EExpr := do
  let k := S.sig.nindices s
  let is := List.ofFn fun i : Fin k => EExpr.bvar (i.rev.val + 1)
  let result := (applyArgs (motive.rename (· + k + 1)) is).app (.bvar 0)
  return (common ++ (← majorTele S a s)).foldr .forallE result

def checkResult (F : FEnv) (lps : List Lean.Name) (S : Declaration m) (a : Arguments S)
    (s : Fin S.sig.nsorts) (common : List EExpr) (motive ty : EExpr) : CheckM Unit := do
  checkType F lps #[] ty (← resultType S a s common motive)

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {n m k r start : Nat} {S : Declaration m}

variable {a : Arguments S} {A : IndArgs ζ lps.length n S.sig}
  {R : Eliminator ζ lps.length n S.sig}

theorem Arguments.Generates.rename {ρ : Nat → Nat} {σ : Metalean.Subst ζ lps.length n r}
    (h : a.Generates F D E lps A) (hb : F.DeclaresBlock D E start S A.head)
    (hρ : ∀ (i : Fin n) j, i.val + j + 1 = n →
      ∃ y : Fin r, σ i = .var y ∧ y.val + ρ j + 1 = r) :
    ∃ Δ : (i : Fin S.sig.nnestables) → Ctx ζ lps.length r (r + S.sig.arity i),
      ∀ i, F.GeneratesUniform D E lps ((a.functions i).rename ρ)
        ((Δ i).lam ((A.subst σ).inputs i)) := by
  choose Γ hg using h.functions hb
  refine ⟨fun i => (Γ i).substN σ (S.sig.arity i), fun i => ?_⟩
  simpa using (hg i).rename hρ

theorem Arguments.Generates.levelMap (h : a.Generates F D E lps A) (p i)
    (hi : S.levelParams.finIdxOf? p = some i) :
    ReadsLevel lps (Template.levelMap S.levelParams a.levels p) (A.levels i) := by
  have ⟨u, hu, hr⟩ := h.levels.2 i
  unfold Template.levelMap
  rw [hi, Option.bind_some, hu]
  exact hr

theorem Arguments.Generates.binder (h : a.Generates F D E lps A)
    {x : EExpr} {e : Expr ζ S.sig.nlevels (S.sig.nparams + k)}
    (hx : F.Generates D S.levelParams x e) :
    F.Generates D lps (a.binder k x) (e{A.levels}.subst (A.params.liftN k)) :=
  (hx.instLevel _ _ h.levelMap).subst _ _
    (Template.generates_image (Template.generates_under h.params k))

theorem majorTele_spec (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S A.head)
    (ha : a.Generates F D E lps A) (s : Fin S.sig.nsorts) :
    ∃ xs, majorTele S a s = some xs ∧ F.GeneratesTele D E lps xs
      (((E.get A.head).block.indexTele A.levels s A.params).snoc
        ((A.subst (Metalean.Subst.wkN _)).ind s (Expr.boundVars n _ 0))) := by
  have ⟨_, hn, _, _, ⟨π, _, hπ, _, _, hc, _⟩, _⟩ := hb.sorts s
  change S.order.perm (S.sig.nparams + S.sig.nnestables) = some π at hπ
  unfold majorTele
  rw [hπ]
  refine ⟨_, rfl, .snoc (.ofFn ?_) ?_⟩
  · intro i
    simp only [Inductive.indexTele, Ctx.proj_substN, Ctx.proj_instL]
    exact .refl (ha.binder (hb.templates.indices s i))
  have ⟨Δ, hargs⟩ := ha.rename (ρ := (· + S.sig.nindices s)) (σ := .wkN (S.sig.nindices s))
    hb fun i j h => ⟨i.castAdd _, rfl, by simp; omega⟩
  exact .ind hE hn hc ha.levels.1 ha.levels.2
    (fun i => .refl (Template.generates_wkN (ha.params i) _)) hargs
    (fun i => .bvar _ (by simp; omega))

theorem motiveType_spec (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts) {level : ELevel}
    (hl : ReadsLevel lps level R.level) :
    ∃ t, motiveType S a s level = some t ∧
      F.GeneratesUniform D E lps t (R.motiveType s E) := by
  have ⟨xs, hx, hg⟩ := majorTele_spec hE hb ha s
  exact ⟨_, by rw [motiveType, hx]; rfl, hg.pi (.sort hl)⟩

theorem ordinaryTele_spec (hb : F.DeclaresBlock D E start S A.head)
    (ha : a.Generates F D E lps A) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s)) :
    F.GeneratesTele D E lps (ordinaryTele S a s c)
      (((E.get A.head).block.ctors s c).ordinaryFieldTele A.levels A.params) := by
  apply FEnv.GeneratesTele.ofFn
  intro i
  rw [Ctor.ordinaryFieldTeleAux_proj]
  exact .refl (ha.binder (hb.templates.ordinary s c i))

theorem fieldTele_spec (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    {ls : Fin (S.sig.ctors s c).nposFields → Lift}
    (hls : ∀ i, (ls i).Generates F D E lps (R.field E s c i)) :
    F.GeneratesTele D E lps (fieldTele S a s c ls)
      (((E.get R.args.head).block.ctors s c).fieldTele R.args) := by
  rw [IndArgs.fieldTele_eq]
  refine (ordinaryTele_spec hb ha s c).append (.ofFn ?_)
  intro i
  rw [Ctx.proj_ofEntries]
  have ht := (hls i).type.wkN i.val
  rw [Eliminator.field, PosField.interpret_type] at ht
  exact ht

private theorem iota_value {x : EExpr} {e : Expr ζ lps.length (n + 1)}
    (h : F.GeneratesUniform D E lps x e) (i : Fin k) :
    F.GeneratesUniform D E lps (x.rename fun | 0 => i.rev.val | j + 1 => j + k)
      (e.subst ((Metalean.Subst.wkN k).extend (Expr.boundVars n k 0 i))) := by
  apply h.rename
  intro j l hj
  cases j using Fin.lastCases with
  | last =>
    have hl : l = 0 := by simp at hj; omega
    refine ⟨i.natAdd n, ?_, ?_⟩
    · rw [Metalean.Subst.extend_last]
      rfl
    · simp [hl]
      omega
  | cast j =>
    cases l with
    | zero => simp at hj; omega
    | succ l =>
      refine ⟨j.castAdd k, ?_, ?_⟩
      · rw [Metalean.Subst.extend_castSucc]
        rfl
      · simp at hj ⊢
        omega

private theorem predicate_spec {x : EExpr} {e : Expr ζ lps.length (n + 1)}
    (h : F.GeneratesUniform D E lps x e) (k : Nat) :
    F.GeneratesUniform D E lps (x.rename fun | 0 => 0 | j + 1 => j + k + 1)
      (e.subst (Metalean.Subst.wkN k).lift) := by
  rw [← Metalean.Subst.extend_comp_wk]
  have hi := iota_value h (Fin.last k)
  rw [Fin.rev_last] at hi
  exact hi

theorem liftingTele_spec {ls : Fin k → Lift} {L : Fin k → Lifting ζ lps.length n}
    (h : ∀ i, (ls i).Generates F D E lps (L i)) :
    F.GeneratesTele D E lps (liftingTele ls) (Lifting.tele L) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ht := (h (Fin.last k)).type.wkN (2 * k)
    rw [Expr.wkN_eq_subst] at ht
    have hp := predicate_spec (h (Fin.last k)).predicate (2 * k)
    rw [liftingTele, List.ofFn_succ_last, List.flatten_append]
    have hh := ((ih fun i => h i.castSucc).snoc ht).snoc hp
    rw [List.append_assoc] at hh
    exact hh

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {n m k start : Nat} {S : Declaration m} {a : Arguments S}
  {R : Eliminator ζ lps.length n S.sig} {motive : EExpr}

theorem boundVars_spec (n k : Nat) (i : Fin m) :
    F.Generates D lps (.bvar (i.rev.val + k))
      (Expr.boundVars (ζ := ζ) (ℓ := lps.length) n m k i) :=
  .bvar _ (by simp; omega)

theorem fields_rename {ℓ : Nat} (f k : Nat) (i : Fin n) (j : Nat) (h : i.val + j + 1 = n) :
    ∃ y : Fin (n + f + k),
      ((Metalean.Subst.wkN (ζ := ζ) (ℓ := ℓ) f).comp (Metalean.Subst.wkN k)) i = .var y ∧
        y.val + (j + f + k) + 1 = n + f + k :=
  ⟨(i.castAdd f).castAdd k, rfl, by simp; omega⟩

private theorem caseResult_spec (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (k : Nat) {xs : Fin (S.sig.ctors s c).nposFields → EExpr}
    {ys : Metalean.Subst ζ lps.length (S.sig.ctors s c).nposFields
      (n + (S.sig.ctors s c).nfields + k)}
    (hx : ∀ i, F.GeneratesUniform D E lps (xs i) (ys i))
    (hm : F.GeneratesUniform D E lps motive (R.motive s)) :
    let f := (S.sig.ctors s c).nfields
    let σ := (Metalean.Subst.wkN (ζ := ζ) (ℓ := lps.length) (n := n) f).comp
      (Metalean.Subst.wkN k)
    ∃ t, caseResult S a s c k xs motive = some t ∧ F.GeneratesUniform D E lps t
      ((R.subst σ).iotaType E s c (Expr.boundVars n f k) ys) := by
  intro f σ
  have ⟨_, _, q, _, π, τ, _, hn, _, _, _, hπ, hτ, hc⟩ := hb.ctor s c
  let ρ := fun i => i + f + k
  let fs := fun i : Fin f => EExpr.bvar (i.rev.val + k)
  have hρ := fields_rename (ζ := ζ) (ℓ := lps.length) (n := n) f k
  have hp i := (ha.params i).rename (ρ := ρ) (σ := σ) hρ
  have hfs (i) : F.Generates D lps (fs i) (Expr.boundVars n f k i) :=
    boundVars_spec n k i
  have ⟨Δ, hargs⟩ := ha.rename (ρ := ρ) (σ := σ) hb hρ
  have hctor := FEnv.GeneratesUniform.ctor hE hn hc ha.levels.1 ha.levels.2
    (fun i => .refl (hp i)) hargs (fun i => .refl (hfs i)) hx
  have ⟨raw, hr, hg⟩ := (hb.templates.targets s c).repr
  let us := fun i => (a.params i).rename ρ
  let is := fun i =>
    ((raw i).instLevels (Template.levelMap S.levelParams a.levels)).subst
      (Template.image (Fin.append us fs))
  have hi (i) : F.GeneratesUniform D E lps (is i)
      ((R.subst σ).targetIndices E s c (Expr.boundVars n f k) i) :=
    .refl (((hg i).instLevel _ _ ha.levelMap).subst _ _
      (Template.generates_image (Template.generates_append hp hfs)))
  refine ⟨_, ?_, ((hm.rename (ρ := ρ) (σ := σ) hρ).apps hi).app hctor⟩
  unfold caseResult
  simp only [hπ, hτ, Option.bind_eq_bind, Option.bind_some, hr, List.map_ofFn]
  rfl

theorem caseFnType_spec (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    {ls : Fin (S.sig.ctors s c).nposFields → Lift}
    (hls : ∀ i, (ls i).Generates F D E lps (R.field E s c i))
    (hm : F.GeneratesUniform D E lps motive (R.motive s)) :
    ∃ t, caseFnType S a s c ls motive = some t ∧
      F.GeneratesUniform D E lps t (R.caseFnType E s c) := by
  let χ := S.sig.ctors s c
  let xs := fun i : Fin χ.nposFields => EExpr.bvar (2 * χ.nposFields - 1 - 2 * i.val)
  have hx (i) : F.GeneratesUniform D E lps (xs i) (χ.casePositive (n := n) i) :=
    .bvar _ (by simp; omega)
  have ⟨t, ht, hg⟩ := caseResult_spec hE hb ha s c (2 * χ.nposFields) hx hm
  have hΔ := (ordinaryTele_spec hb ha s c).append (liftingTele_spec hls)
  exact ⟨_, congrArg (fun y => y.bind fun x =>
    some ((ordinaryTele S a s c ++ liftingTele ls).foldr EExpr.forallE x)) ht, hΔ.pi hg⟩

theorem iotaType_spec (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (hm : F.GeneratesUniform D E lps motive (R.motive s)) :
    let χ := S.sig.ctors s c
    let σ := (Metalean.Subst.wkN (ζ := ζ) (ℓ := lps.length) (n := n) χ.nfields).comp
      (Metalean.Subst.wkN χ.nposFields)
    ∃ t, iotaType S a s c motive = some t ∧ F.GeneratesUniform D E lps t
      ((R.subst σ).iotaType E s c (Expr.boundVars n χ.nfields χ.nposFields)
        (Expr.boundVars (n + χ.nfields) χ.nposFields 0)) :=
  caseResult_spec hE hb ha s c (S.sig.ctors s c).nposFields
    (fun i => .refl (boundVars_spec (n + (S.sig.ctors s c).nfields) 0 i)) hm

private theorem iotaIH_spec (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (i : Fin (S.sig.ctors s c).nposFields) {x : EExpr}
    (h : F.GeneratesUniform D E lps x (R.field E s c i).value) :
    let χ := S.sig.ctors s c
    let σ := (Metalean.Subst.wkN (ζ := ζ) (ℓ := lps.length) (n := n) χ.nfields).comp
      (Metalean.Subst.wkN χ.nposFields)
    F.GeneratesUniform D E lps (x.rename fun | 0 => i.rev.val | j + 1 => j + χ.nposFields)
      ((R.subst σ).iotaIH E s c (Expr.boundVars n χ.nfields χ.nposFields)
        (Expr.boundVars (n + χ.nfields) χ.nposFields 0) i) := by
  intro χ σ
  have he : Fin.append σ (Expr.boundVars n χ.nfields χ.nposFields) =
      Metalean.Subst.wkN χ.nposFields := by
    change Fin.append ((Metalean.Subst.wkN χ.nfields).comp (.wkN χ.nposFields))
      (Metalean.Subst.comp (Expr.boundVars n χ.nfields 0) (.wkN χ.nposFields)) = _
    rw [← Metalean.Subst.append_comp]
    simp
  simp only [Eliminator.iotaIH, ← Eliminator.field_subst, Lifting.subst_subst,
    Metalean.Subst.liftN_comp_append, Metalean.Subst.comp_id, he, Lifting.subst_value,
    Expr.inst_subst_lift]
  exact iota_value h i

theorem iotaRhs_spec (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    {ls : Fin (S.sig.ctors s c).nposFields → Lift} {minor : EExpr}
    (hls : ∀ i, F.GeneratesUniform D E lps (ls i).value (R.field E s c i).value)
    (hm : F.GeneratesUniform D E lps minor (R.minor s c)) :
    let χ := S.sig.ctors s c
    let σ := (Metalean.Subst.wkN (ζ := ζ) (ℓ := lps.length) (n := n) χ.nfields).comp
      (Metalean.Subst.wkN χ.nposFields)
    F.GeneratesUniform D E lps (iotaRhs S s c ls minor)
      ((R.subst σ).iotaRhs E s c (Expr.boundVars n χ.nfields χ.nposFields)
        (Expr.boundVars (n + χ.nfields) χ.nposFields 0)) := by
  let χ := S.sig.ctors s c
  have hm' := hm.rename (ρ := (· + χ.nfields + χ.nposFields))
    (fields_rename χ.nfields χ.nposFields)
  have hf := hm'.apps (fun i : Fin χ.nfields => .refl (boundVars_spec n χ.nposFields i))
  refine hf.apps ?_
  intro i
  unfold Fin.interleave
  split
  · exact .refl (boundVars_spec (n + χ.nfields) 0 _)
  exact iotaIH_spec s c _ (hls _)

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {ℓ n m start : Nat} {S : Declaration m} {a : Arguments S} {P : Caches → Prop}

theorem Typed.term {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {R : Eliminator ζ ℓ n ι}
    (h : Typed E Γ R) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (s : Fin ι.nsorts) :
    let k := ι.nindices s
    let Δ := (E.get R.args.head).block.indexTele R.args.levels s R.args.params
    let t := (R.args.subst (Metalean.Subst.wkN k)).ind s (Expr.boundVars n k 0)
    let σ := (Metalean.Subst.wkN (ζ := ζ) (ℓ := ℓ) (n := n) k).comp Metalean.Subst.wk
    E[.nil] ⊢ (Γ ++ Δ.snoc t).lam (FRecursor.term R s) :
      (Γ ++ Δ.snoc t).pi
        (Inductive.motiveResult ((R.subst σ).motive s) (Expr.boundVars n k 1)
          (.var (Fin.last _))) := by
  intro k Δ t σ
  have hΔ : E[Γ] ⊢ (Δ.snoc t) ctx :=
    (hE.entryWF R.args.head).block.motiveTele h.args.params h.args.inputs
  have hΓ' : E[(Γ ++ Δ).snoc t] ⊢ ok := hΔ.appendCtxWF hΓ
  have hmaj := hΓ'.varLast
  have ht : t.wk = (R.subst σ).args.ind s (Expr.boundVars n k 1) := by
    change t.wkN 1 = _
    rw [Expr.wkN_eq_subst, IndArgs.ind_subst, IndArgs.subst_subst]
    rfl
  rw [ht] at hmaj
  have ⟨_, ht⟩ := hmaj.regular
  have ⟨_, _, hi⟩ := Defeq.ind_typed (a := (R.subst σ).args) hE hΓ' ht
  have hr : Typed E ((Γ ++ Δ).snoc t) (R.subst σ) := by
    have h' := (h.wkN Δ).wkN (k := 1) (.snoc .nil t)
    rw [Eliminator.subst_subst] at h'
    exact h'
  have he := Defeq.recr (F₁ := R.subst σ) (F₂ := R.subst σ) hr.args rfl
    hr.predicates hr.sections rfl hr.allowed hr.motives hr.minors hr.choices hi hmaj
  rw [← Tele.nil_append ((Γ ++ Δ).snoc t)] at he
  exact Ctx.lam_congr hΓ'.teleWF he

variable {Γ : Ctx ζ lps.length 0 n} {R : Eliminator ζ lps.length n S.sig}
  {motive : EExpr} {common : List EExpr}

theorem resultType_spec (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts)
    (hm : F.GeneratesUniform D E lps motive (R.motive s))
    (hs : F.GeneratesTele D E lps common Γ) (hΓ : E[Γ] ⊢ ok) (ht : Typed E Γ R) :
    ∃ t, ∃ (Δ : Ctx ζ lps.length 0 (n + S.sig.nindices s + 1)) (u : Expr ζ lps.length 0),
      resultType S a s common motive = some t ∧ F.GeneratesUniform D E lps t u ∧
      E[.nil] ⊢ Δ.lam (term R s) : u := by
  have ⟨xs, hx, hxs⟩ := majorTele_spec hE hb ha s
  let k := S.sig.nindices s
  have hm' := hm.rename (ρ := (· + k + 1)) (fields_rename k 1)
  have hi := hm'.apps fun i : Fin k => .refl (boundVars_spec n 1 i)
  have h := (hs.append hxs).pi (hi.app (.bvar (Fin.last _) (j := 0) (by simp)))
  refine ⟨_, _, _, ?_, h, ht.term hE hΓ s⟩
  simp only [resultType, hx]
  rfl

theorem checkResult_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts)
    (hm : F.GeneratesUniform D E lps motive (R.motive s))
    (hs : F.GeneratesTele D E lps common Γ) (hΓ : E[Γ] ⊢ ok) (ht : Typed E Γ R)
    (ty : EExpr) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ t', P t' → t'.arena.Extends t.arena →
      ∀ (Δ : Ctx ζ lps.length 0 (n + S.sig.nindices s + 1)) u,
        F.Generates D lps ty u → E[.nil] ⊢ Δ.lam (term R s) : u → post () t' ⦄
    checkResult F lps S a s common motive ty
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨b, Δ, u, hb, hg, hu⟩ := resultType_spec hE hb ha s hm hs hΓ ht
  constructor
  intro t ⟨ht, hp⟩
  rw [checkResult, hb]
  refine (checkType_spec h hc .nil (fun _ => none) #[] 0 ty hg post).le_wp t
    ⟨ht, .nil, ?_⟩
  intro t' ht' hv u' hg' he
  exact hp t' ht' hv Δ u' hg' (he.symm.conv hu)

end FRecursor

end Metalean.Checker.Fast

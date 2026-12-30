/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Uniform
public import Metalean.Checker.Fast.Declaration.Telescope
public import Metalean.Checker.Fast.Typing.Open

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP
open Export (ExprRef)
open Frontend (Declaration)

set_option experimental.vcgen true

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n k : Nat} {t : EExpr}

def Template.pi (f : Fin k → EExpr) (t : EExpr) : EExpr :=
  (List.ofFn f).foldr EExpr.forallE t

theorem FEnv.Generates.pi {u : Expr ζ lps.length (n + k)} {t : EExpr}
    {Δ : Ctx ζ lps.length n (n + k)} {f : Fin k → EExpr}
    (ht : F.Generates D lps t u) (hf : ∀ j, F.Generates D lps (f j) (Δ.proj j)) :
    F.Generates D lps (Template.pi f t) (Δ.pi u) := by
  induction Δ using Tele.addInduction generalizing t with
  | nil => simpa [Template.pi] using ht
  | snoc k Δ v ih =>
    have hv : F.Generates D lps (f (Fin.last k)) v := by simpa using hf (Fin.last k)
    rw [Template.pi, List.ofFn_succ_last, List.foldr_append]
    exact ih (f := fun i => f i.castSucc) (.forallE hv ht)
      (fun i => by simpa using hf i.castSucc)

theorem FEnv.GeneratesStep.pi {u : Expr ζ lps.length (n + k)}
    {Δ : Ctx ζ lps.length n (n + k)} {f : Fin k → EExpr}
    (ht : F.GeneratesStep D E lps t u)
    (hf : ∀ j, F.Generates D lps (f j) (Δ.proj j)) :
    F.GeneratesStep D E lps (Template.pi f t) (Δ.pi u) := by
  have ⟨v, hv, hs⟩ := ht
  refine ⟨_, hv.pi hf, ?_⟩
  clear ht hv hf f
  induction Δ using Tele.addInduction with
  | nil => exact hs
  | snoc _ _ _ ih => exact ih _ (Acceleration.Step.forallE .refl hs)

end

section

variable {ζ ζ' : Sigs} {F : FEnv} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {E : Env ζ} {P : Caches → Prop} {lps : List Lean.Name} {ℓ m n k : Nat}
  {a : LocalArena} {ρ : Nat → Option Nat} {G : FCtx} {used : UInt64} {pre : ζ ≤ ζ'}

theorem FCtx.Denotes.map {σ : Metalean.Subst ζ ℓ m n} (h : G.Denotes a D ρ σ)
    (hd : D'.Extends pre D) : G.Denotes a D' ρ (σ.map pre) := by
  induction h with
  | nil =>
    exact Eq.mpr (congrArg (FCtx.Denotes a D' ρ #[]) (Subsingleton.elim _ _)) .nil
  | @push m G σ x e _ hx ih =>
    change FCtx.Denotes a D' ρ (G.push x) ((σ.extend e).map pre)
    rw [Metalean.Subst.map_extend]
    exact .push ih (hx.map hd)

theorem FCtx.Binders.map {Γ : Ctx ζ ℓ 0 n} (h : G.Binders a D Γ ρ used)
    (hd : D'.Extends pre D) : G.Binders a D' (Γ.map pre) ρ used :=
  ⟨by simpa using h.denotes.map hd, h.locals.map hd, h.live, h.mask⟩

theorem generates_proj_iff {Γ : Ctx ζ lps.length 0 (0 + k)} {e : EExpr} {i : Fin k} :
    F.Generates D lps e (Γ.proj i) ↔
    ∀ h : i.val < 0 + k, F.Generates D lps e (Γ.entry (Nat.zero_le _) h) := by
  rw [Ctx.proj_eq_entry]
  have get (j : Nat) (hj : j = i.val) (hi : j < 0 + k) :
      F.Generates D lps e (Γ.entry (Nat.zero_le j) hi) ↔
      ∀ h : i.val < 0 + k, F.Generates D lps e (Γ.entry (Nat.zero_le _) h) := by
    subst j
    exact ⟨fun h _ => h, fun h => h hi⟩
  exact get _ (Nat.zero_add i.val) (by omega)

theorem FEnv.GeneratesStep.piClosed {Γ : Ctx ζ lps.length 0 k} {f : Fin k → EExpr}
    {t : EExpr} {u : Expr ζ lps.length k}
    (ht : F.GeneratesStep D E lps t u)
    (hf : ∀ i, F.Generates D lps (f i) (Γ.entry (Nat.zero_le i.val) i.isLt)) :
    F.GeneratesStep D E lps (Template.pi f t) (Γ.pi u) := by
  have h := @FEnv.GeneratesStep.pi ζ F D E lps 0 k t
  simp only [generates_proj_iff] at h
  rw [Nat.zero_add] at h
  exact h (Δ := Γ) (f := f) ht fun i _ => hf i

def Template.context (F : FEnv) (lps : List Lean.Name) (f : Fin k → Option EExpr) :
    CheckM FCtx :=
  telescope F lps #[] f fun _ => true

theorem Template.context_spec (h : Inference F D E P) (lps : List Lean.Name)
    (f : Fin k → Option EExpr) (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ G s', P s' → s'.arena.Extends s.arena →
      ∀ Γ : Ctx ζ lps.length 0 k, E[Γ] ⊢ ok →
      (∀ i, ∃ e, f i = some e ∧ F.Generates D lps e (Γ.entry (Nat.zero_le i.val) i.isLt)) →
      ∀ ρ used, FCtx.Binders s'.arena D Γ ρ G used → post G s' ⦄
    context F lps f
    ⦃ post; fun _ _ => True ⦄ := by
  have hc := telescope_spec h (lps := lps) (Γ := .nil) .nil (fun _ => none) #[] 0
    f (fun _ => true) (fun _ => True) (fun _ _ => trivial) post
  simp only [generates_proj_iff] at hc
  rw [Nat.zero_add] at hc
  simp at hc
  constructor
  intro s ⟨hv, hp⟩
  refine hc.le_wp s ⟨hv, .nil, ?_⟩
  intro G s' hv' he Γ hΓ hf
  exact hp G s' hv' he Γ hΓ.ctxWF hf

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n m k : Nat} {S : Declaration m} {I : Inductive ζ S.sig}

@[simp] theorem FInductive.args_subst {ι : IndSig} (η : Head ζ (.inductive ι))
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables)))
    (xs : Metalean.Subst ζ ι.nlevels (ι.nparams + ι.nnestables) n)
    (σ : Metalean.Subst ζ ι.nlevels n k) :
    (FInductive.args η π xs).subst σ = FInductive.args η π (xs.comp σ) := by
  simp [args, IndArgs.subst, Frontend.splitPermuted, Function.comp_def]

end

namespace Template

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n k : Nat} {t : EExpr}

def checkType (F : FEnv) (lps : List Lean.Name) (v : Export.ExprRef) (t : EExpr) :
    CheckM Unit := do
  let i ← translateClosed F lps #[] #[] v
  let j ← translateGenerated F lps t
  let _ ← inferSortedLevel F lps.length i
  let _ ← inferSortedLevel F lps.length j
  guard (← isDefEq F lps.length i j .types)

theorem checkType_spec {u : Expr ζ lps.length 0}
    (h : Inference F D E P) (hc : Conversion F D E P)
    (hgen : F.GeneratesStep D E lps t u) (v : Export.ExprRef) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ s', P s' → s'.arena.Extends s.arena →
      ∀ e, F.Reads D lps v e → E[.nil] ⊢ e ≡ u typ → post () s' ⦄
    checkType F lps v t
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  have ⟨u', hg, hstep⟩ := hgen
  have hs := h.sorted (Γ := .nil (ℓ := lps.length)) (ρ := fun _ => none) .nil
  have he := hc.types (Γ := .nil (ℓ := lps.length)) (ρ := fun _ => none) .nil
  have htr := h.closed (lps := lps) (n := 0) (fun _ => none) Metalean.Subst.id #[]
  vcgen [checkType, htr, hs, he]
  all_goals try assumption
  case vc2 => exact .id
  case vc3 hv' _ _ _ _ h₂ _ => exact h.mono hv' h₂
  case vc4 | vc7 | vc10 => exact .nil
  case vc5 hf _ _ h₂ _ => exact hf.mono h₂.arena
  case vc8 hd _ _ _ h₃ _ _ => exact ((hd hg).mono h₃).allFVars
  case vc11 ht _ _ hd _ s₃ _ _ hl hs₁ _ s₄ _ _ _ hs₂ =>
    have ⟨e, hr, hi⟩ := ht (by arena_mono) s₃.arenaWF hl
    rw [Expr.subst_id] at hi
    have ⟨_, _, he⟩ := hs₁ hi
    have hj := hd hg
    arena_mono s₄ at hi hj
    have ⟨_, _, hu'⟩ := hs₂ hj
    refine ⟨e, u', hi, hj, ⟨_, he⟩, ⟨_, hu'⟩, ?_⟩
    intro b s' hv' _ heq
    simp only [binderNameHint]
    vcgen
    next hb =>
      exact hp _ hv' (by arena_mono)
        e hr ((heq hb).trans (TypeEq.ofDefEq (hstep.eq .nil hu')))

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a : LocalArena} {lps : List Lean.Name} {ℓ n m k : Nat} {Γ : Ctx ζ lps.length 0 n}
  {G : FCtx} {ρ : Nat → Option Nat} {used : UInt64}

def checkVariable (F : FEnv) (lps : List Lean.Name) (G : FCtx)
    (j : Fin n) (σ : Fin m → Fin n) (t : EExpr) : CheckM Unit := do
  if h : n = G.size then
    let xs := Array.ofFn fun i => G[(σ i).val]'((σ i).isLt.trans_eq h)
    let u ← instantiate F lps xs #[] t
    discard (inferSortedLevel F lps.length u)
    checkAgainst F lps.length #[] (G[j.val]'(j.isLt.trans_eq h)) u
  else failure

theorem checkVariable_spec {t : EExpr} {u : Expr ζ lps.length m}
    (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx)
    (used : UInt64) (j : Fin n) (σ : Fin m → Fin n) (ht : F.GeneratesUniform D E lps t u)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        E[Γ] ⊢ .var j : u.subst (fun i => .var (σ i)) → post () s' ⦄
    checkVariable F lps G j σ t
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hg, hp⟩
  have ⟨v, hv', hs⟩ := ht
  have hn := hg.denotes.size.symm
  have hi := h.sorted (ρ := ρ) hΓ
  let τ : Metalean.Subst ζ lps.length m n := fun i => .var (σ i)
  rw [checkVariable, dite_eq_left hn]
  vcgen [instantiate_spec h hv' _ #[] τ RawLevel.param ρ, hi] until checkAgainst _ _ _ _ _
  all_goals try assumption
  case vc2 => exact .ofFn fun i => hg.denotes.getElem (σ i)
  case vc3 => exact .nil
  case vc5 he _ => exact hg.locals.mono he
  case vc6 he => exact he.allFVars
  case vc7 ht _ s₂ hv₂ _ _ hu =>
    rw [show (fun p => (⟦RawLevel.param p⟧ : Level lps.length)) = Level.param from rfl,
      Expr.instL_param] at ht
    have hx := hg.denotes.getElem j
    have hρ := hg.locals
    arena_mono s₂ at ht hx hρ
    have ⟨_, _, hw⟩ := hu ht
    refine (h.against (ρ := ρ) hΓ _ _ _).le_wp s₂
      ⟨hv₂, hρ, hx.allFVars, ⟨_, ht, _, hw⟩, ?_⟩
    intro s₃ hv₃ _ _ hy
    arena_mono s₃ at ht hx
    exact hp _ hv₃ (by arena_mono)
      ((TypeEq.ofDefEq ((hs τ).eq hΓ hw)).conv (hy ht hx))

theorem checkBinders_spec (Γ : Ctx ζ lps.length 0 n) (ρ : Nat → Option Nat) (G : FCtx)
    (used : UInt64) (f : Fin k → CheckM Unit) (P : Caches → Prop) (Q : Fin k → Prop)
    (hf : ∀ i post, ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena → Q i → post () s' ⦄
      f i ⦃ post; fun _ _ => True ⦄) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena → (∀ i, Q i) → post () s' ⦄
    checkAll f
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, hp⟩
  refine (checkAll_spec f (fun s => P s ∧ G.Binders s.arena D Γ ρ used) Q ?_ post).le_wp s
    ⟨⟨hs, hg⟩, fun s' h' => hp s' h'.1⟩
  intro i post
  constructor
  intro s ⟨⟨hs, hg⟩, hp⟩
  exact (hf i post).le_wp s ⟨hs, hg, fun s' hs' he => hp s' ⟨hs', hg.mono he⟩ he⟩

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n m k : Nat} {S : Declaration m} {I : Inductive ζ S.sig}

private theorem applyInput {ℓ : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {e : Expr ζ ℓ n}
    (Δ : Ctx ζ ℓ m (m + k)) (σ : Metalean.Subst ζ ℓ m n) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ e : (Δ.pi (.sort u)).subst σ) :
    E[Γ ++ Δ.substN σ k] ⊢ e.applyBound k : .sort u := by
  rw [Ctx.pi_subst] at hx
  have ⟨_, ht⟩ := hx.regular
  exact Ctx.pi_applyBound (Ctx.pi_isType_inv _ hΓ ht).1 hx

def paramVar {p q : Nat} (π : Equiv.Perm (Fin (p + q))) (k : Nat) (i : Fin p) :
    Fin (p + q + k) :=
  (π.symm (i.castAdd q)).castAdd k

def checkParameter (F : FEnv) (S : Declaration m) (G : FCtx)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (k : Nat)
    (i : Fin S.sig.nparams) : CheckM Unit := do
  let t ← parameter S i
  checkVariable F S.levelParams G (paramVar π k i)
    (fun j : Fin i.val => paramVar π k (j.castLE i.isLt.le)) t

def checkInput (F : FEnv) (S : Declaration m) (G : FCtx)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (k : Nat)
    (i : Fin S.sig.nnestables) : CheckM Unit :=
  checkVariable F S.levelParams G ((π.symm (i.natAdd S.sig.nparams)).castAdd k)
    (paramVar π k) (pi (input S i) (.sort S.inputs[i].level))

section

variable {Γ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables + k)}
  (h : Inference F D E P) (hg : F.GeneratesHeader D S I) (hΓ : E[Γ] ⊢ ok)
  (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
  (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))

include h hg hΓ

theorem checkParameter_spec (i : Fin S.sig.nparams) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        E[Γ] ⊢ .var (paramVar π k i) :
          I.paramType Level.param (fun j => .var (paramVar π k j)) i → post () s' ⦄
    checkParameter F S G π k i
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨t, ht, hv⟩ := hg.params i
  simp only [checkParameter, ht, Inductive.paramType, Expr.instL_param]
  exact checkVariable_spec h hΓ ρ G used (paramVar π k i)
    (fun j : Fin i.val => paramVar π k (j.castLE i.isLt.le)) (.refl hv) post

theorem checkInput_spec (i : Fin S.sig.nnestables) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        E[Γ ++ I.inputTele Level.param (fun j => .var (paramVar π k j)) i] ⊢
          (Expr.var ((π.symm (i.natAdd S.sig.nparams)).castAdd k)).applyBound (S.sig.arity i) :
            .sort (I.inputLevels i) → post () s' ⦄
    checkInput F S G π k i
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hb, hp⟩
  have hl : F.Generates D S.levelParams (.sort S.inputs[i].level)
      (.sort (I.inputLevels i) : Expr ζ S.sig.nlevels (S.sig.nparams + S.sig.arity i)) := by
    have ⟨v, hv, hv'⟩ := hg.inputLevels i
    rw [← hv']
    exact .sort hv
  refine (checkVariable_spec h hΓ ρ G used ((π.symm (i.natAdd S.sig.nparams)).castAdd k)
    (paramVar π k) (.refl (hl.pi (hg.inputs i))) post).le_wp s ⟨hv, hb, ?_⟩
  intro s' hs he hx
  apply hp _ hs he
  rw [Inductive.inputTele, Ctx.instL_param]
  exact applyInput (I.inputs i) _ hΓ hx

end

def checkParameters (F : FEnv) (S : Declaration m) (G : FCtx)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) : CheckM Unit := do
  checkAll (checkParameter F S G π 0)
  checkAll (checkInput F S G π 0)

theorem checkParameters_spec {Γ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)}
    (h : Inference F D E P) (hg : F.GeneratesHeader D S I) (hΓ : E[Γ] ⊢ ok)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        let a := FInductive.args (ι := S.sig) (ζ := ζ.snoc (.inductive S.sig)) .here π
          Metalean.Subst.id
        ((E.snoc (.inductive I))[Γ.map (.step .refl)] ⊢ a ≡ a args) → post () s' ⦄
    checkParameters F S G π
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hb, hp⟩
  rw [checkParameters, MonadicWP.wp_bind_eq]
  refine (checkBinders_spec (lps := S.levelParams) Γ ρ G used _ P _
    (checkParameter_spec (k := 0) h hg hΓ ρ G used π) _).le_wp s ⟨hv, hb, ?_⟩
  intro s₁ hv₁ he₁ hps
  refine (checkBinders_spec (lps := S.levelParams) Γ ρ G used _ P _
    (checkInput_spec (k := 0) h hg hΓ ρ G used π) post).le_wp s₁
    ⟨hv₁, hb.mono he₁, ?_⟩
  intro s₂ hv₂ _ has
  have pre : E.Prefix (E.snoc (.inductive I)) := .step .refl
  refine hp _ hv₂ (by arena_mono) ⟨rfl, rfl, ?_, ?_⟩
  · intro i
    simpa [FInductive.args, Frontend.splitPermuted, paramVar, Function.comp_def] using!
      (hps i).map pre
  intro i
  simpa [FInductive.args, Frontend.splitPermuted, paramVar, Function.comp_def] using!
    (has i).map pre

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {n m k : Nat} {S : Declaration m} {J : Inductive ζ S.sig}
  {Γ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}

def permutation (order : Frontend.FieldOrder) (n m : Nat) :
    Option (Equiv.Perm (Fin (n + m))) := do
  let π ← order.perm (n + m)
  if n = 0 ∨ m = 0 → ∀ i, π i = i then some π else none

theorem permutation_spec {order : Frontend.FieldOrder} {π : Equiv.Perm (Fin (n + m))}
    (he : permutation order n m = some π) :
    order.perm (n + m) = some π ∧ (n = 0 ∨ m = 0 → π = Equiv.refl _) := by
  have ⟨τ, hτ, hv⟩ := Option.bind_eq_some_iff.mp he
  change (if n = 0 ∨ m = 0 → ∀ i, τ i = i then some τ else none) = some π at hv
  split at hv
  · next h =>
      cases hv
      exact ⟨hτ, fun hn => Equiv.ext (h hn)⟩
  contradiction

def binders (xs : List EExpr) (n : Nat) : Option (Fin n → EExpr) :=
  let ys := xs.toArray
  if h : n = ys.size then some fun i => ys[i.val]'(i.isLt.trans_eq h) else none

structure Parameters (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (S : Declaration m) (J : Inductive ζ S.sig)
    (Γ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) : Prop where
  generates : ∀ f, binders S.params (S.sig.nparams + S.sig.nnestables) = some f →
    ∀ i, F.Generates D S.levelParams (f i) (Γ.entry (Nat.zero_le i.val) i.isLt)
  typed :
    let a := FInductive.args (ι := S.sig) (ζ := ζ.snoc (.inductive S.sig)) .here π
      Metalean.Subst.id
    (E.snoc (.inductive J))[Γ.map (.step .refl)] ⊢ a ≡ a args

theorem Parameters.wkN (h : Parameters F D E S J Γ π)
    (Θ : Ctx (ζ.snoc (.inductive S.sig)) S.sig.nlevels (S.sig.nparams + S.sig.nnestables)
      (S.sig.nparams + S.sig.nnestables + k)) :
    let a := FInductive.args (ι := S.sig) (ζ := ζ.snoc (.inductive S.sig)) .here π
      (Metalean.Subst.wkN k)
    (E.snoc (.inductive J))[Γ.map (.step .refl : ζ ≤ ζ.snoc (.inductive S.sig)) ++ Θ] ⊢
      a ≡ a args := by
  simpa using h.typed.wkN Θ

def checkIndex (F : FEnv) (S : Declaration m) (G : FCtx)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (s : Fin m)
    (i : Fin (S.sig.nindices s)) : CheckM Unit :=
  let np := S.sig.nparams + S.sig.nnestables
  checkVariable F S.levelParams G (i.natAdd np)
    (Fin.append (paramVar π (S.sig.nindices s))
      fun j : Fin i.val => (j.castLE i.isLt.le).natAdd np) (index S s i)

theorem checkIndex_spec (h : Inference F D E P) (hg : F.GeneratesHeader D S J)
    (s : Fin m)
    {Δ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables + S.sig.nindices s)}
    (hΔ : E[Δ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (i : Fin (S.sig.nindices s)) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Δ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
        let np := S.sig.nparams + S.sig.nnestables
        E[Δ] ⊢ .var (i.natAdd np) : J.indexType Level.param s
          (fun j => .var (paramVar π (S.sig.nindices s) j)) (fun j => .var (j.natAdd np)) i →
        post () t' ⦄
    checkIndex F S G π s i
    ⦃ post; fun _ _ => True ⦄ := by
  let np := S.sig.nparams + S.sig.nnestables
  simpa [Inductive.indexType, Fin.append_comp] using!
    checkVariable_spec h hΔ ρ G used (i.natAdd np)
      (Fin.append (paramVar π (S.sig.nindices s))
        fun j : Fin i.val => (j.castLE i.isLt.le).natAdd np)
      (.refl (hg.indices s i)) post

theorem close {ℓ : Nat} {Γ : Ctx ζ ℓ 0 n} {Ξ : Ctx ζ ℓ n k}
    {e t : Expr ζ ℓ k} (hw : E[Γ ++ Ξ] ⊢ ok) (he : E[Γ ++ Ξ] ⊢ e : t) :
    E[.nil] ⊢ (Γ ++ Ξ).lam e : Γ.pi (Ξ.pi t) := by
  rw [← Tele.nil_append (Γ ++ Ξ)] at he
  simpa [Ctx.pi, Tele.foldr_append] using Ctx.lam_congr hw.teleWF he

theorem Parameters.ind (h : Parameters F D E S J Γ π) (s : Fin S.sig.nsorts)
    {Θ : Ctx ζ S.sig.nlevels (S.sig.nparams + S.sig.nnestables)
      (S.sig.nparams + S.sig.nnestables + S.sig.nindices s)}
    (hw : E[Γ ++ Θ] ⊢ ok)
    (hi : ∀ i : Fin (S.sig.nindices s),
      let np := S.sig.nparams + S.sig.nnestables
      E[Γ ++ Θ] ⊢ .var (i.natAdd np) : J.indexType Level.param s
        (fun j => .var (paramVar π (S.sig.nindices s) j)) (fun j => .var (j.natAdd np)) i)
    {t : Expr ζ S.sig.nlevels 0} (ht : E[.nil] ⊢ t ≡ Γ.pi (Θ.pi (.sort J.level)) typ) :
    (E.snoc (.inductive J))[.nil] ⊢ ((Γ ++ Θ).map (.step .refl)).lam
      (FInductive.ind .here s π) : t.map (.step .refl) := by
  let E' := E.snoc (.inductive J)
  have pre : E.Prefix E' := .step .refl
  have ha := h.wkN (Θ.map pre.sigs)
  have hd : E'[Γ.map pre.sigs ++ Θ.map pre.sigs] ⊢ FInductive.ind .here s π :
      .sort J.level := by
    let a := FInductive.args (ι := S.sig) (ζ := ζ.snoc (.inductive S.sig)) .here π
      (Metalean.Subst.wkN (S.sig.nindices s))
    let xs := fun i : Fin (S.sig.nindices s) =>
      Expr.var (ζ := ζ.snoc (.inductive S.sig)) (ℓ := S.sig.nlevels)
        (i.natAdd (S.sig.nparams + S.sig.nnestables))
    have he : ∀ i, E'[Γ.map pre.sigs ++ Θ.map pre.sigs] ⊢ xs i :
        (E'.get a.head).block.indexType a.levels s a.params xs i := by
      intro i
      simpa [a, xs, E', FInductive.args, Frontend.splitPermuted, paramVar,
        Function.comp_def] using! (hi i).map pre
    have hh := Defeq.indDF (a₁ := a) (a₂ := a) (s := s) (is₁ := xs) (is₂ := xs)
      rfl rfl ha.params ha.inputs he
    simpa [a, E', FInductive.args] using! hh
  have he : E'[.nil] ⊢ t.map pre.sigs ≡ (Γ.pi (Θ.pi (.sort J.level))).map pre.sigs typ :=
    Relation.TransGen.lift (Expr.map pre.sigs) (fun _ _ ⟨u, h⟩ => ⟨u, h.map pre⟩) _ _ ht
  apply he.symm.conv
  simpa using close (by simpa using hw.map pre) hd

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n k : Nat}
  {I : EInductive ExprRef} {S : Declaration I.types.length} {J : Inductive ζ S.sig}
  {Γ : Ctx ζ S.levelParams.length 0 (S.sig.nparams + S.sig.nnestables)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}

def extend (F : FEnv) (lps : List Lean.Name) (G : FCtx) (xs : List EExpr) (k : Nat) :
    CheckM (FCtx × (Fin k → EExpr)) := do
  let f ← binders xs k
  let ys ← telescope F lps G (fun i => some (f i)) fun _ => true
  return (ys, f)

theorem extend_spec {Γ : Ctx ζ lps.length 0 n} (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (xs : List EExpr) (k : Nat)
    (post : FCtx × (Fin k → EExpr) → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ ys f s', P s' → s'.arena.Extends s.arena →
        ∀ Δ : Ctx ζ lps.length n (n + k), E[Γ ++ Δ] ⊢ ok →
        (∀ i, F.Generates D lps (f i) (Δ.proj i)) →
        ∀ ρ' used', FCtx.Binders s'.arena D (Γ ++ Δ) ρ' ys used' → post (ys, f) s' ⦄
    extend F lps G xs k
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hb, hp⟩
  vcgen [extend, telescope_spec h hΓ ρ G used _ _ (fun _ => True) (fun _ _ => trivial)]
  all_goals try assumption
  next hv' he Δ hw hg ρ' used' hys =>
    exact hp _ _ _ hv' he Δ (hw.appendCtxWF hΓ) (by simpa using hg) ρ' used' hys

def checkSort (F : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length)
    (G : FCtx) (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (f : Fin (S.sig.nparams + S.sig.nnestables) → EExpr) (s : Fin I.types.length) :
    CheckM Unit := do
  let (xs, g) ← extend F S.levelParams G (S.sorts s).indicesRev.reverse (S.sig.nindices s)
  checkAll (checkIndex F S xs π s)
  checkType F S.levelParams I.types[s.val].type (pi f (pi g (.sort (S.sorts s).level)))

def TypedSort (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (I : EInductive ExprRef) (S : Declaration I.types.length) (J : Inductive ζ S.sig)
    (Γ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (s : Fin I.types.length) : Prop :=
  ∃ (Θ : Ctx ζ S.sig.nlevels (S.sig.nparams + S.sig.nnestables)
    (S.sig.nparams + S.sig.nnestables + S.sig.nindices s)) (t : Expr ζ S.sig.nlevels 0),
  F.Reads D S.levelParams I.types[s.val].type t ∧
    (E.snoc (.inductive J))[.nil] ⊢ ((Γ ++ Θ).map (.step .refl)).lam
      (FInductive.ind .here s π) : t.map (.step .refl)

theorem checkSort_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hg : F.GeneratesHeader D S J) (hΓ : E[Γ] ⊢ ok)
    (hp : Parameters F D E S J Γ π) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    {f : Fin (S.sig.nparams + S.sig.nnestables) → EExpr}
    (hf : binders S.params (S.sig.nparams + S.sig.nnestables) = some f)
    (s : Fin I.types.length) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena → TypedSort F D E I S J Γ π s → post () t' ⦄
    checkSort F I S G π f s
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hv, hb, hk⟩
  rw [checkSort, MonadicWP.wp_bind_eq]
  refine (extend_spec (lps := S.levelParams) h hΓ ρ G used (S.sorts s).indicesRev.reverse
    (S.sig.nindices s) _).le_wp t ⟨hv, hb, ?_⟩
  intro xs g t₁ hv₁ _ Θ hw hΘ ρ₁ used₁ hx
  dsimp only
  rw [MonadicWP.wp_bind_eq]
  let np := S.sig.nparams + S.sig.nnestables
  refine (checkBinders_spec (lps := S.levelParams) (Γ ++ Θ) ρ₁ xs used₁ _ P _
    (checkIndex_spec h hg s hw ρ₁ xs used₁ π) _).le_wp t₁ ⟨hv₁, hx, ?_⟩
  intro t₂ hv₂ _ hi
  have hl := FEnv.GeneratesUniform.sort (F := F) (D := D) (E := E)
    (m := np + S.sig.nindices s) (hg.level s)
  have ht := (hl.step.pi (Δ := Θ) hΘ).piClosed (Γ := Γ) (hp.generates f hf)
  refine (checkType_spec h hc ht I.types[s.val].type post).le_wp t₂ ⟨hv₂, ?_⟩
  intro t₃ hv₃ _ u hu he
  exact hk _ hv₃ (by arena_mono) ⟨Θ, u, hu, hp.ind s hw hi he⟩

end Template

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n k : Nat}
  {I : EInductive ExprRef} {S : Declaration I.types.length} {J : Inductive ζ S.sig}
  {Γ : Ctx ζ S.levelParams.length 0 (S.sig.nparams + S.sig.nnestables)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}

def checkSorts (F : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length) :
    CheckM FCtx := do
  let π ← Template.permutation S.order S.sig.nparams S.sig.nnestables
  let f ← Template.binders S.params (S.sig.nparams + S.sig.nnestables)
  let G ← Template.context F S.levelParams (some ∘ f)
  Template.checkParameters F S G π
  Template.checkAll (Template.checkSort F I S G π f)
  return G

theorem checkSorts_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hg : F.GeneratesHeader D S J) (post : FCtx → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ G t', P t' → t'.arena.Extends t.arena →
      ∀ π, S.order.perm (S.sig.nparams + S.sig.nnestables) = some π →
        (S.sig.nparams = 0 ∨ S.sig.nnestables = 0 → π = Equiv.refl _) →
      ∀ Γ : Ctx ζ S.levelParams.length 0 (S.sig.nparams + S.sig.nnestables),
        E[Γ] ⊢ ok → Template.Parameters F D E S J Γ π →
        ∀ ρ used, FCtx.Binders t'.arena D Γ ρ G used →
        (∀ s, Template.TypedSort F D E I S J Γ π s) → post G t' ⦄
    checkSorts F I S
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hv, hp⟩
  vcgen [checkSorts, Template.context_spec h] until Template.checkParameters _ _ _ _
  all_goals try assumption
  next he hf t₁ hv₁ _ Γ hw hΓ ρ used hb =>
    have ⟨hπ, hπ'⟩ := Template.permutation_spec he
    refine (Template.checkParameters_spec h hg hw ρ G used π _).le_wp t₁ ⟨hv₁, hb, ?_⟩
    intro t₂ hv₂ he₂ _ ha
    have hs : Template.Parameters F D E S J Γ π := by
      refine ⟨?_, ha⟩
      intro g hg i
      obtain rfl := Option.some.inj (hg.symm.trans hf)
      have ⟨_, he, hd⟩ := hΓ i
      exact Option.some.inj he ▸ hd
    simp only [binderNameHint, MonadicWP.wp_bind_eq, MonadicWP.wp_pure_eq]
    refine (Template.checkBinders_spec (lps := S.levelParams) Γ ρ G used
      (Template.checkSort F I S G π f) P (Template.TypedSort F D E I S J Γ π)
      (Template.checkSort_spec h hc hg hw hs ρ G used hf) _).le_wp t₂ ⟨hv₂, hb.mono he₂, ?_⟩
    intro t₃ hv₃ _ hi
    arena_mono t₃ at hb
    exact hp G t₃ hv₃ (by arena_mono) π hπ hπ' Γ hw hs ρ used hb hi

end Metalean.Checker.Fast

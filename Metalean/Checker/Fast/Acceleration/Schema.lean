/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Meta.Tactic.Simp
public import Lean.Meta.Tactic.Simp
public import Metalean.Checker.Fast.Acceleration.Check
public import Metalean.Checker.Acceleration.Rule
import Metalean.Typing.InstLevel
import Metalean.Typing.Telescope

public meta section

/-- FExpr builders unfolded by `fexpr_simp` -/
register_simp_attr fexpr_unfold

end

@[expose] public section

namespace Metalean.Checker.Fast

theorem FExpr.NoProj.instFVars {args : Array FExpr} (hargs : ∀ a ∈ args, a.NoProj)
    {fe : FExpr} :
    fe.NoProj →
    (fe.instFVars args).NoProj := by
  intro h
  apply h.rewrite (under := id) (level := id) (d := ())
  rintro d fe r h hp
  cases fe with simp only [FExpr.instFVarsStep] at hp
  | bvar i => cases hp; exact h
  | fvar i =>
    cases hp
    cases hi : args[i]? with
    | none => simpa [hi] using h
    | some a => simpa [hi] using hargs a (Array.mem_of_getElem? hi)
  | _ => contradiction

theorem FExpr.Denotes.levelFree {ζ : Sigs} {E : Env ζ} {n k : Nat} {fe : FExpr}
    {e : Expr ζ 0 n} (ℓ : Nat) (hl : fe.data.hasLevelParam = false) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k fe (e{fun p : Param 0 => (p.elim0 : Level ℓ)} : Expr ζ ℓ n) := by
  intro h
  convert h.instL_skip hl (fun p : Param 0 => (p.elim0 : RawLevel ℓ)) using 2

theorem FExpr.Denotes.sort_inv {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {l : FLevel}
    {es : Expr ζ ℓ n} :
    FExpr.Denotes E k (.sort l) es →
    ∃ l' : RawLevel ℓ, FLevel.Denotes l l' ∧ es = .sort ⟦l'⟧
  | .sort hl => ⟨_, hl, rfl⟩

section

variable {ζ : Sigs} {E : Env ζ}

theorem FEq.trans {a b c t : FExpr} :
    FEq E a b t →
    FEq E b c t →
    FEq E a c t := by
  intro h₁ h₂
  refine ⟨h₁.noProjLeft, h₂.noProjRight, h₁.noProjType, fun ℓ n Γ => ?_⟩
  have ⟨ea, eb, et, hda, hdb, hdt, d₁⟩ := h₁.defeq Γ
  have ⟨eb', ec, et', hdb', hdc, hdt', d₂⟩ := h₂.defeq Γ
  obtain rfl := hdb'.unique hdb h₁.noProjRight
  obtain rfl := hdt'.unique hdt h₁.noProjType
  exact ⟨ea, ec, _, hda, hdc, hdt', d₁.trans d₂⟩

theorem FEq.conv {a b t t' : FExpr} {l : FLevel} :
    FEq E a b t →
    FEq E t t' (.sort l) →
    FEq E a b t' := by
  intro h ht
  refine ⟨h.noProjLeft, h.noProjRight, ht.noProjRight, fun ℓ n Γ => ?_⟩
  have ⟨ea, eb, et, hda, hdb, hdt, d⟩ := h.defeq Γ
  have ⟨et₁, et', es, hdt₁, hdt', hds, dt⟩ := ht.defeq Γ
  obtain rfl := hdt₁.unique hdt h.noProjType
  have ⟨_, _, hes⟩ := hds.sort_inv
  subst hes
  exact ⟨ea, eb, et', hda, hdb, hdt', .defeqDF dt d⟩

theorem FEq.symm {a b t : FExpr} :
    FEq E a b t →
    FEq E b a t := by
  intro h
  refine ⟨h.noProjRight, h.noProjLeft, h.noProjType, fun ℓ n Γ => ?_⟩
  have ⟨ea, eb, et, hda, hdb, hdt, d⟩ := h.defeq Γ
  exact ⟨eb, ea, et, hdb, hda, hdt, d.symm⟩

theorem FEq.instFVars {e e' t : FExpr}
    (h : FEq E e e' t) (args : Array FExpr) : e.instFVars args = e := by
  have ⟨_, _, _, hd, _⟩ := h.defeq (ℓ := 0) .nil
  have hr : e.fvarRange ≤ 0 := hd.fvarRange_le
  have hp := h.noProjLeft
  clear h hd
  have hcore {a : FExpr} (ha : FExpr.instFVarsStep args () a = none) :
      a.instFVars args = FExpr.rewriteCore id (FExpr.instFVarsStep args) id () a := by
    simp [FExpr.instFVars, FExpr.rewrite, ha]
  have hfold : FExpr.rewrite id (FExpr.instFVarsStep args) id () = FExpr.instFVars args := rfl
  have hiter (k : Nat) : (id : Unit → Unit)^[k] () = () := Subsingleton.elim _ _
  have hargs {xs : Array FExpr}
      (ih : ∀ x ∈ xs, x.fvarRange ≤ 0 → x.instFVars args = x)
      (hx : ∀ x ∈ xs, x.fvarRange ≤ 0) : xs.map (FExpr.instFVars args) = xs :=
    (Array.map_congr_left (g := id) (fun x h => ih x h (hx x h))).trans (Array.map_id _)
  have hscopes {xs : Array (Nat × FExpr)}
      (ih : ∀ x ∈ xs, x.2.fvarRange ≤ 0 → x.2.instFVars args = x.2)
      (hx : ∀ x ∈ xs, x.2.fvarRange ≤ 0) :
      xs.map (fun x => (x.1, x.2.instFVars args)) = xs :=
    (Array.map_congr_left (f := fun x => (x.1, x.2.instFVars args)) (g := id)
      (fun x h => Prod.ext rfl (ih x h (hx x h)))).trans
      (Array.map_id _)
  induction hp with
  | @ind _ _ _ ps as is _ _ _ ihps ihas ihis =>
    simp only [FExpr.fvarRange, FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Nat.zero_le,
      true_and, and_assoc] at hr
    have ⟨hp, ha, hi⟩ := hr
    rw [hcore rfl]
    simp [FExpr.rewriteCore, hiter, hfold, hargs ihps hp, hscopes ihas ha, hargs ihis hi]
  | @ctor _ _ _ _ ps as fs rs _ _ _ _ ihps ihas ihfs ihrs =>
    simp only [FExpr.fvarRange, FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Nat.zero_le,
      true_and, and_assoc] at hr
    have ⟨hp, ha, hf, hrec⟩ := hr
    rw [hcore rfl]
    simp [FExpr.rewriteCore, hiter, hfold, hargs ihps hp, hscopes ihas ha,
      hargs ihfs hf, hargs ihrs hrec]
  | @recr _ _ _ ps as _ preds secs _ ms mins _ is maj _ _ _ _ _ _ _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    simp only [FExpr.fvarRange, FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Nat.zero_le,
      true_and, max_le_iff, and_assoc] at hr
    have ⟨hp, ha, hpred, hsec, hm, hc, hi, hmaj⟩ := hr
    rw [hcore rfl]
    simp [FExpr.rewriteCore, hiter, hfold, hargs ihps hp, hscopes ihas ha,
      hscopes ihpreds hpred, hscopes ihsecs hsec, hargs ihms hm, hargs ihmins hc,
      hargs ihis hi, ihmaj hmaj]
  | _ =>
    rw [FExpr.instFVars, FExpr.rewrite]
    simp only [FExpr.fvarRange, max_le_iff] at hr
    simp_all [FExpr.instFVarsStep, FExpr.rewriteCore]

end

section

variable (F : FEnv)

def CtxSpec (Δ : FCtx) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  EnvWF E →
  ∃ (n : Nat) (Γ₀ : Ctx ζ 0 0 n), Sem F Δ E Γ₀

variable (hints : PArray Export.Hints)

def checkCtx (Δ : FCtx) : EIO Failure (PLift (CtxSpec F Δ)) :=
  if h : Δ.size = 0 then
    pure ⟨fun _ _ hF hE => ⟨0, .nil, by
      rw [Array.eq_empty_of_size_eq_zero h]
      exact Sem.nil hF hE⟩⟩
  else do
    let ⟨hpre⟩ ← checkCtx Δ.pop
    let ⟨hwf⟩ ← FExpr.wf F 0 Δ.pop.size 0 Δ.back!
    let ⟨_, hsort⟩ ← (inferSortedLevel F 0 hints {} Δ.pop Δ.back!).eval
    pure ⟨fun _ E hF hE => by
      have ⟨n, Γ₀, hS⟩ := hpre hF hE
      obtain rfl := hS.size
      have ⟨t₀, ht₀⟩ := hwf hF
      have ⟨_, _, ht, .sort _, hty⟩ := hsort hS ht₀
      have hS' := hS.snoc ht hty
      rw [← Array.eq_push_pop_back!_of_size_ne_zero h] at hS'
      exact ⟨_, _, hS'⟩⟩
termination_by Δ.size
decreasing_by simp; omega

structure Schema where
  ctx : FCtx
  ty : FExpr
  lhs : FExpr
  rhs : FExpr

declare_syntax_cat schemaBinder

syntax "(" ident " : " term ")" : schemaBinder
syntax "schema% " schemaBinder* " ⊢ " term:51 " ≡ " term:51 " : " term : term
syntax "schema% " schemaBinder* " ⊢ " term:51 " : " term : term

macro_rules
  | `(schema% $bs:schemaBinder* ⊢ $lhs ≡ $rhs : $ty) => do
    let mut names : Array (Lean.TSyntax `ident) := #[]
    let mut tys : Array Lean.Term := #[]
    for b in bs do
      match b with
      | `(schemaBinder| ($x:ident : $t)) =>
        names := names.push x
        tys := tys.push t
      | _ => Lean.Macro.throwUnsupported
    let mut ctx ← `((#[] : FCtx))
    for t in tys do
      ctx ← `(($ctx).push $t)
    let mut body ← `(({ ctx := $ctx, ty := $ty, lhs := $lhs, rhs := $rhs } : Schema))
    for i in (List.range names.size).reverse do
      body ← `(let $(names[i]!) : FExpr := .fvar $(Lean.quote i); $body)
    return body
  | `(schema% $bs:schemaBinder* ⊢ $e : $ty) => `(schema% $bs:schemaBinder* ⊢ $e ≡ $e : $ty)

structure Schema.TermSpec (n : Nat) (e : FExpr) : Prop where
  noProj : e.NoProj
  levelFree : e.data.hasLevelParam = false
  wf : WFSpec F 0 n 0 e

def Schema.checkTerm (n : Nat) (e : FExpr) : Except Failure (PLift (TermSpec F n e)) := do
  let ⟨hn⟩ ← guardProofOr e.NoProj Failure.internal
  let ⟨hl⟩ ← guardProofOr (e.data.hasLevelParam = false) Failure.internal
  let ⟨hw⟩ ← FExpr.wf F 0 n 0 e
  pure ⟨hn, hl, hw⟩

structure Schema.Spec (s : Schema) : Prop where
  ctx : CtxSpec F s.ctx
  noProjCtx : ∀ t ∈ s.ctx, t.NoProj
  levelFreeCtx : ∀ t ∈ s.ctx, t.data.hasLevelParam = false
  ty : Schema.TermSpec F s.ctx.size s.ty
  lhs : Schema.TermSpec F s.ctx.size s.lhs
  rhs : Schema.TermSpec F s.ctx.size s.rhs
  defeq : DefEqAtSpec F 0 s.ctx s.ty s.lhs s.rhs

def Schema.check (s : Schema) : EIO Failure (PLift (s.Spec F)) := do
  let ⟨hctx⟩ ← checkCtx F hints s.ctx
  let ⟨hn⟩ ← guardProofOr (∀ t ∈ s.ctx, t.NoProj) Failure.internal
  let ⟨hf⟩ ← guardProofOr (∀ t ∈ s.ctx, t.data.hasLevelParam = false) Failure.internal
  let ⟨ht⟩ ← Schema.checkTerm F s.ctx.size s.ty
  let ⟨hl⟩ ← Schema.checkTerm F s.ctx.size s.lhs
  let ⟨hr⟩ ← Schema.checkTerm F s.ctx.size s.rhs
  let ⟨hdefeq⟩ ← (isDefEqAt F 0 hints {} s.ctx s.ty s.lhs s.rhs
    ht.noProj hl.noProj hr.noProj).eval
  pure ⟨hctx, hn, hf, ht, hl, hr, hdefeq⟩

end

variable {F}

theorem Schema.Spec.inst {s : Schema} (h : s.Spec F) {ζ : Sigs} {E : Env ζ}
    (hF : FEnv.Denotes F E) (hE : EnvWF E)
    {as bs : Array FExpr} (has : as.size = s.ctx.size) (hbs : bs.size = s.ctx.size)
    (hargs' : ∀ i, i < s.ctx.size → FEq E as[i]! bs[i]! (s.ctx[i]!.instFVars as)) :
    FEq E (s.lhs.instFVars as) (s.rhs.instFVars bs) (s.ty.instFVars as) := by
  have hargs : ∀ i (hi : i < s.ctx.size),
      FEq E (as[i]'(has ▸ hi)) (bs[i]'(hbs ▸ hi)) ((s.ctx[i]'hi).instFVars as) := fun i hi => by
    have := hargs' i hi
    rwa [getElem!_pos as i (by omega), getElem!_pos bs i (by omega),
      getElem!_pos s.ctx i hi] at this
  have hnpAs : ∀ a ∈ as, a.NoProj := fun a ha => by
    have ⟨i, hi, hai⟩ := Array.mem_iff_getElem.mp ha
    exact hai ▸ (hargs i (has ▸ hi)).noProjLeft
  have hnpBs : ∀ b ∈ bs, b.NoProj := fun b hb => by
    have ⟨i, hi, hbi⟩ := Array.mem_iff_getElem.mp hb
    exact hbi ▸ (hargs i (hbs ▸ hi)).noProjRight
  refine ⟨h.lhs.noProj.instFVars hnpAs, h.rhs.noProj.instFVars hnpBs,
    h.ty.noProj.instFVars hnpAs, fun ℓ n Γ => ?_⟩
  have ⟨k, Γ₀, hS⟩ := h.ctx hF hE
  obtain rfl := hS.size
  have ⟨t₀, ht₀⟩ := h.ty.wf hF
  have ⟨e₁, he₁⟩ := h.lhs.wf hF
  have ⟨e₂, he₂⟩ := h.rhs.wf hF
  have d₀ := h.defeq hS ht₀ he₁ he₂
  let ls : Param 0 → Level ℓ := fun p => (p.elim0 : Level ℓ)
  have d₁ := d₀.instLevel ls
  have hΓ₀ := hS.ctxWF.instLevel ls
  have hch : ∀ v : Fin s.ctx.size, ∃ ea eb et : Expr ζ ℓ n,
      FExpr.Denotes E 0 (as[v.val]'(by omega)) ea ∧
      FExpr.Denotes E 0 (bs[v.val]'(by omega)) eb ∧
      FExpr.Denotes E 0 ((s.ctx[v.val]'v.isLt).instFVars as) et ∧
      E[Γ] ⊢ ea ≡ eb : et :=
    fun v => (hargs v.val v.isLt).defeq Γ
  choose σ₁ σ₂ τ hσ₁ hσ₂ hτ hd using hch
  have hA : ArgsDenote E as σ₁ := ⟨has, hσ₁⟩
  have hB : ArgsDenote E bs σ₂ := ⟨hbs, hσ₂⟩
  have hσ : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀{ls} := fun v => by
    have hget := ((hS.ctx.get v.val v.isLt).levelFree ℓ
      (h.levelFreeCtx _ (Array.getElem_mem _))).instFVars hA
    rw [Ctx.get_instL] at hget
    rw [← hτ v |>.unique hget (hargs v.val v.isLt).noProjType]
    exact hd v
  have d₂ := Defeq.substitution_congr hΓ₀ hσ d₁
  exact ⟨_, _, _, (he₁.levelFree ℓ h.lhs.levelFree).instFVars hA,
    (he₂.levelFree ℓ h.rhs.levelFree).instFVars hB,
    (ht₀.levelFree ℓ h.ty.levelFree).instFVars hA, d₂⟩

theorem Schema.Spec.closed {ty lhs rhs : FExpr} (h : Schema.Spec F ⟨#[], ty, lhs, rhs⟩)
    {ζ : Sigs} {E : Env ζ} (hF : FEnv.Denotes F E) (hE : EnvWF E) :
    FEq E lhs rhs ty := by
  refine ⟨h.lhs.noProj, h.rhs.noProj, h.ty.noProj, fun ℓ n Γ => ?_⟩
  have ⟨k, Γ₀, hS⟩ := h.ctx hF hE
  obtain rfl : 0 = k := hS.size
  cases Γ₀
  have ⟨t₀, ht₀⟩ := h.ty.wf hF
  have ⟨e₁, he₁⟩ := h.lhs.wf hF
  have ⟨e₂, he₂⟩ := h.rhs.wf hF
  have d := (h.defeq hS ht₀ he₁ he₂).instLevel (fun p : Param 0 => (p.elim0 : Level ℓ))
  exact ⟨_, _, _, (he₁.levelFree ℓ h.lhs.levelFree).wkClosed n,
    (he₂.levelFree ℓ h.rhs.levelFree).wkClosed n, (ht₀.levelFree ℓ h.ty.levelFree).wkClosed n,
    d.wkClosed⟩

end Metalean.Checker.Fast

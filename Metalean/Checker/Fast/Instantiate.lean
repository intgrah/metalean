/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Operations
public import Metalean.Syntax.Structure.Projection
import Mathlib.Tactic.MkIffOfInductiveProp
meta import Lean.Elab.Command
meta import Metalean.Checker.Fast.Operations

@[expose] public section

namespace Metalean.Checker.Fast

variable {ℓ ℓ' : Nat} {δ : Type*}

section Rewrite

variable {E : Σ ζ, Env ζ}
  {under : δ → δ} {pre : δ → FExpr → Option FExpr} {level : FLevel → FLevel}
  {υ : Param ℓ → RawLevel ℓ'}
  {P : {m n : Nat} → Nat → Nat → δ → Subst E.1 ℓ' m n → Prop}

private theorem FExpr.rewrite_cases {d : δ} {fe : FExpr} (R : FExpr → Prop)
    (hsome : ∀ {r}, pre d fe = some r → R r)
    (hnone : pre d fe = none → R (FExpr.rewriteCore under pre level d fe)) :
    R (FExpr.rewrite under pre level d fe) := by
  rw [FExpr.rewrite]
  split
  · exact hsome ‹_›
  · exact hnone ‹_›

theorem FExpr.Denotes.rewrite
    (hlift : ∀ {m n k k₂ : Nat} {d : δ} {σ : Subst E.1 ℓ' m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (under d) σ.lift)
    (hlevel : ∀ {fl : FLevel} {l : RawLevel ℓ}, FLevel.Denotes fl l →
      FLevel.Denotes (level fl) l{υ})
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m n k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr E.1 ℓ m}
      (σ : Subst E.1 ℓ' m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      pre d fe = some r → FExpr.Denotes E k₂ r (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ))
    {m k : Nat} {fe : FExpr} {e : Expr E.1 ℓ m} (h : FExpr.Denotes E k fe e)
    {n k₂ : Nat} {d : δ} (σ : Subst E.1 ℓ' m n) (hP : P k k₂ d σ) :
    FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe)
      (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) := by
  have hd := h
  induction h generalizing n k₂ d <;>
    refine FExpr.rewrite_cases (fun r => FExpr.Denotes E k₂ r _) (hpre σ hP hd) ?_ <;>
    intro hp <;>
    simp! [(hvars d _).1, (hvars d _).2, FExpr.rewriteCore, ← Level.mk_inst,
      InstLevel.inst_tuple, Fin.fun_vecEmpty] at hp ⊢ <;>
    clear hpre <;> constructor <;> intros <;>
    simp -failIfUnchanged only [Array.size_map, Array.getElem_map] <;>
    solve_by_elim

theorem FExpr.Denotes.rewrite_sameScope
    {Q : Nat → Nat → Nat → δ → Prop}
    (hlift : ∀ {m k k₂ : Nat} {d : δ}, Q m k k₂ d → Q (m + 1) (k + 1) (k₂ + 1) (under d))
    (hlevel : ∀ {fl : FLevel} {l : RawLevel ℓ}, FLevel.Denotes fl l →
      FLevel.Denotes (level fl) l{υ})
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr E.1 ℓ m}, Q m k k₂ d →
      FExpr.Denotes E k fe e → pre d fe = some r →
      FExpr.Denotes E k₂ r e{fun p => (⟦υ p⟧ : Level ℓ')})
    {m k : Nat} {fe : FExpr} {e : Expr E.1 ℓ m} (h : FExpr.Denotes E k fe e)
    {k₂ : Nat} {d : δ} (hQ : Q m k k₂ d) :
    FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe) e{fun p => (⟦υ p⟧ : Level ℓ')} := by
  let P : {m n : Nat} → Nat → Nat → δ → Subst E.1 ℓ' m n → Prop :=
    fun {m n} k k₂ d σ => ∃ h : n = m, h ▸ σ = Subst.id ∧ Q m k k₂ d
  have hlift' : ∀ {m n k k₂ : Nat} {d : δ} {σ : Subst E.1 ℓ' m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (under d) σ.lift := by
    rintro m n k k₂ d σ ⟨rfl, rfl, hQ⟩
    exact ⟨rfl, Subst.lift_id, hlift hQ⟩
  have hpre' : ∀ {m n k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr E.1 ℓ m}
      (σ : Subst E.1 ℓ' m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      pre d fe = some r →
      FExpr.Denotes E k₂ r (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) := by
    rintro m n k k₂ d fe r e σ ⟨rfl, rfl, hQ⟩ h hp
    simpa using hpre hQ h hp
  simpa using h.rewrite hlift' hlevel hvars hpre' Subst.id ⟨rfl, rfl, hQ⟩

end Rewrite

open Lean Meta Elab Tactic in
elab "align_denotations" : tactic => do
  let mut changed := true
  while changed do
    changed ← withMainContext do
      let mut seen := #[]
      for decl in ← getLCtx do
        let t ← instantiateMVars decl.type
        let h ← Term.exprToSyntax decl.toExpr
        for (u, g) in seen do
          let some proof ← (do
            if let some (_, l, r) := t.eq? then
              let some (_, a, b) := u.eq? | return none
              if l.isAppOf ``Sigs.lookup && l == a && r != b then
                return some (← `(Eq.trans (Eq.symm $g) $h))
              if l.isAppOf ``Fin.val && a.isAppOf ``Fin.val && l != a && r == b &&
                  (← isDefEq (← inferType l.appArg!) (← inferType a.appArg!)) then
                return some (← `(Fin.ext (Eq.trans $g (Eq.symm $h))))
            if t.isAppOf ``FLevel.Denotes && u.isAppOf ``FLevel.Denotes &&
                t.appFn! == u.appFn! && t.appArg! != u.appArg! then
              return some (← `(FLevel.Denotes.unique $g $h))
            if t.isForall && u.isForall && t.bindingBody!.isAppOf ``FLevel.Denotes &&
                u.bindingBody!.isAppOf ``FLevel.Denotes && t.bindingDomain! == u.bindingDomain! &&
                t.bindingBody!.appArg! != u.bindingBody!.appArg! then
              let same ← withLocalDeclD `i t.bindingDomain! fun i =>
                isDefEq (t.bindingBody!.appFn!.instantiate1 i) (u.bindingBody!.appFn!.instantiate1 i)
              if same then return some (← `(funext fun i => FLevel.Denotes.unique ($g i) ($h i)))
            return none : TacticM (Option Term)) | continue
          evalTactic (← `(tactic| cases ($proof)))
          return true
        seen := seen.push (t, h)
      return false

section RewriteInv

variable {E : Σ ζ, Env ζ} {under : δ → δ} {pre : δ → FExpr → Option FExpr}
  {Q : Nat → Nat → Nat → δ → Prop}

theorem FExpr.Denotes.rewriteInv
    (hlift : ∀ {m k k₂ : Nat} {d : δ}, Q m k k₂ d → Q (m + 1) (k + 1) (k₂ + 1) (under d))
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m k k₂ : Nat} {d : δ} {fe r : FExpr} {e₀ e' : Expr E.1 ℓ m}, Q m k k₂ d →
      FExpr.Denotes E k fe e₀ → pre d fe = some r →
      FExpr.Denotes E k₂ r e' → FExpr.Denotes E k fe e')
    {m k : Nat} {fe : FExpr} {e₀ : Expr E.1 ℓ m} (h₀ : FExpr.Denotes E k fe e₀)
    {k₂ : Nat} {d : δ} {e' : Expr E.1 ℓ m} (hQ : Q m k k₂ d)
    (h' : FExpr.Denotes E k₂ (FExpr.rewrite under pre id d fe) e') :
    FExpr.Denotes E k fe e' := by
  have hd := h₀
  induction h₀ generalizing k₂ d <;>
    refine FExpr.rewrite_cases (fun r => FExpr.Denotes E k₂ r e' → _) (hpre hQ hd) ?_ h' <;>
    clear h' hpre <;> intro hp h' <;>
    simp only [(hvars d _).1, (hvars d _).2, FExpr.rewriteCore, id_eq, Array.map_id] at hp h' <;>
    cases h' <;> align_denotations <;> simp -failIfUnchanged only [Array.getElem_map] at * <;>
    constructor <;> intros <;> solve_by_elim

end RewriteInv

structure Ren.Shifts {m n : Nat} (k : Nat) (ρ : Ren m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → (ρ v).val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → (ρ v).val + m = v.val + n

variable {E : Σ ζ, Env ζ}

theorem FExpr.Denotes.fvarRange_le {m k : Nat} {fe : FExpr} {e : Expr E.1 ℓ m} :
    FExpr.Denotes E k fe e →
    fe.fvarRange ≤ m - k := by
  intro h
  induction h with
  | fvar hi =>
    simp only [FExpr.fvarRange]
    omega
  | ind hls hps his hη hs hls' _ _ ihps ihis =>
    simp [FExpr.fold_fvarRange, Array.forall_mem_iff_forall_getElem]
    exact ⟨fun i hi => ihps ⟨i, by omega⟩, fun i hi => ihis ⟨i, by omega⟩⟩
  | ctor hls hps hfds hrecFds hη hs hc hls' _ _ _ ihps ihfds ihrecFds =>
    simp [FExpr.fold_fvarRange, Array.forall_mem_iff_forall_getElem]
    exact ⟨⟨fun i hi => ihps ⟨i, by omega⟩, fun i hi => ihfds ⟨i, by omega⟩⟩,
      fun i hi => ihrecFds ⟨i, by omega⟩⟩
  | @recr n k pos s ι η s' ls ls' l l' ps ms mins is maj ps' ms' mins' is' maj' hls hps hms
      hmins his hη hs hls' hl _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    simp [FExpr.fold_fvarRange, Array.forall_mem_iff_forall_getElem]
    refine ⟨⟨⟨⟨fun i hi => ihps ⟨i, by omega⟩, fun i hi => ihms ⟨i, by omega⟩⟩, ?_⟩,
      fun i hi => ihis ⟨i, by omega⟩⟩, ihmaj⟩
    intro i hi
    have := ihmins (Fin.decodeSigma ι.nctors ⟨i, by omega⟩).1
      (Fin.decodeSigma ι.nctors ⟨i, by omega⟩).2
    simpa using this
  | _ => simp_all

structure Subst.Shifts {ζ : Sigs} {m n : Nat} (k d : Nat) (σ : Subst ζ ℓ m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → m ≤ v.val + d →
    ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Shifts.lift {ζ : Sigs} {m n k d : Nat} {σ : Subst ζ ℓ m n}
    (h : Subst.Shifts k d σ) :
    Subst.Shifts (k + 1) (d + 1) σ.lift where
  free v hv := by
    have ⟨w, hw, hwv⟩ := h.free ⟨v.val, by omega⟩ (by simp; omega)
    refine ⟨w.castSucc, ?_, by simpa using hwv⟩
    simp [Subst.lift, show v.val < m by omega, hw, Expr.wk, Expr.wkFrom]
  bound v hk hd := by
    by_cases hvm : v.val < m
    · have ⟨w, hw, hwv⟩ := h.bound ⟨v.val, hvm⟩ (by simp; omega) (by simp; omega)
      refine ⟨w.castSucc, ?_, by simp at hwv ⊢; omega⟩
      simp [Subst.lift, hvm, hw, Expr.wk, Expr.wkFrom]
    · refine ⟨Fin.last n, by simp [Subst.lift, hvm], ?_⟩
      simp
      omega

theorem FExpr.Denotes.substShifts {m n k d : Nat} {fe : FExpr} {e : Expr E.1 ℓ m}
    {σ : Subst E.1 ℓ m n} (hσ : Subst.Shifts k d σ)
    (hs : fe.fvarRange ≤ n - d ∧ (d < k →
      fe.data.looseBVarRange.toNat ≤ d ∧ fe.data.looseBVarRange.toNat < Data.maxRange)) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E d fe (e.subst σ) := by
  intro h
  induction h generalizing n d with
    simp only [FExpr.fvarRange, FExpr.data, Data.toNat_looseBVarRange_mkApp,
      FExpr.fold_fvarRange, FExpr.fold_looseBVarRange, FExpr.fold_looseBVarRange_lt,
      max_le_iff, max_lt_iff, Array.forall_mem_iff_forall_getElem] at hs
  | @bvar m k i j hi hj =>
    have hc := hs.2
    simp only [Data.toNat_looseBVarRange_mk] at hc
    have hjd : j < d := by
      by_cases hd : d < k
      · have := hc hd
        omega
      · omega
    have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega) (by simp; omega)
    simpa [hw] using .bvar (i := w.val) (by simp at hwv; omega) hjd
  | @fvar m k i hi =>
    have ⟨w, hw, hwv⟩ := hσ.free ⟨i, by omega⟩ hi
    simpa [hw, show w = ⟨i, by omega⟩ by ext; simpa using hwv] using .fvar (by omega)
  | lam _ _ iht ihb =>
    have hc hd := Data.closed_of_mkBinder (hs.2 hd).1 (hs.2 hd).2
    exact .lam (iht hσ ⟨by omega, fun hd => (hc hd).1⟩)
      (ihb hσ.lift ⟨by omega, fun hd => (hc (Nat.lt_of_succ_lt_succ hd)).2⟩)
  | forallE _ _ iht ihb =>
    have hc hd := Data.closed_of_mkBinder (hs.2 hd).1 (hs.2 hd).2
    exact .forallE (iht hσ ⟨by omega, fun hd => (hc hd).1⟩)
      (ihb hσ.lift ⟨by omega, fun hd => (hc (Nat.lt_of_succ_lt_succ hd)).2⟩)
  | letE _ _ _ iht ihv ihb =>
    have hc hd := Data.closed_of_mkLet (hs.2 hd).1 (hs.2 hd).2
    exact .letE (iht hσ ⟨by omega, fun hd => (hc hd).1⟩) (ihv hσ ⟨by omega, fun hd => (hc hd).2.1⟩)
      (ihb hσ.lift ⟨by omega, fun hd => (hc (Nat.lt_of_succ_lt_succ hd)).2.2⟩)
  | _ =>
    simp [Expr.subst]
    constructor <;> intros <;> apply_rules only [*] <;> grind only

theorem FExpr.Denotes.rename {m k : Nat} {fe : FExpr} {e : Expr E.1 ℓ m} {n k' : Nat}
    (ρ : Ren m n) (hk : k ≤ k') (hr : fe.fvarRange ≤ n - k') (hρ : Ren.Shifts k ρ) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k' fe (e.rename ρ) := by
  intro h
  rw [← Expr.subst_vars]
  exact h.substShifts
    ⟨fun v hv => ⟨_, rfl, hρ.free v hv⟩, fun v hv _ => ⟨_, rfl, hρ.bound v hv⟩⟩
    ⟨hr, fun hd => absurd hd (Nat.not_lt.mpr hk)⟩

theorem FExpr.Denotes.wkOpen {n : Nat} {fe : FExpr} {e : Expr E.1 ℓ n} :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 1 fe e.wk := fun h =>
  h.rename _ (Nat.zero_le 1) (by have := h.fvarRange_le; omega) ⟨fun v _ => by simp, fun v hv => by omega⟩

theorem FExpr.Denotes.wk {n : Nat} {fe : FExpr} {e : Expr E.1 ℓ n} :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 0 fe e.wk := fun h =>
  h.rename _ le_rfl (by have := h.fvarRange_le; omega) ⟨fun v hv => by simp, fun v hv => by omega⟩

theorem FExpr.Denotes.wkClosed {fe : FExpr} {e : Expr E.1 ℓ 0}
    (h : FExpr.Denotes E 0 fe e) :
    (n : Nat) →
    FExpr.Denotes E 0 fe (e.wkClosed (n := n))
  | 0 => h
  | n + 1 => (h.wkClosed n).wk

section

variable {n : Nat} {ft : FExpr} {e : Expr E.1 ℓ n}

theorem FExpr.Denotes.wkN (h : FExpr.Denotes E 0 ft e) :
    (k : Nat) →
    FExpr.Denotes E 0 ft (e.wkN k)
  | 0 => h
  | k + 1 => (h.wkN k).wk

theorem FExpr.Denotes.wkNOpen (k : Nat) :
    FExpr.Denotes E 0 ft e →
    FExpr.Denotes E k ft (e.wkN k) := by
  intro h
  rw [Expr.wkN_eq_rename]
  exact h.rename _ (Nat.zero_le k) (by have := h.fvarRange_le; omega)
    ⟨fun v _ => rfl, fun v hv => absurd v.isLt (by omega)⟩

end

theorem FExpr.Denotes.bindUnused {m d : Nat} {fe : FExpr} {e : Expr E.1 ℓ m}
    (hr : fe.fvarRange ≤ m - (d + 1)) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + 1) fe e := by
  intro h
  simpa using h.rename Ren.id (Nat.le_succ d) hr ⟨fun _ _ => rfl, fun _ _ => by simp [Ren.id]⟩

structure Subst.Instantiates {m n q : Nat} (p d : Nat) (a' : Expr E.1 ℓ q) (σ : Subst E.1 ℓ m n) :
    Prop where
  size : p + d + 1 = m
  le : q + d ≤ n
  scope : m ≤ n + 1
  free : ∀ v : Var m, v.val < p → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  here : ∀ v : Var m, v.val = p → σ v = a'.rename (Fin.castLE (Nat.le_of_add_right_le le))
  bound : ∀ v : Var m, p < v.val → ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Instantiates.shifts {m n q p d : Nat} {a : Expr E.1 ℓ q} {σ : Subst E.1 ℓ m n}
    (h : Subst.Instantiates p d a σ) :
    Subst.Shifts (d + 1) d σ := by
  have := h.size
  exact ⟨fun v hv => h.free v (by omega), fun v _ hv => h.bound v (by omega)⟩

theorem Subst.Instantiates.lift {m n q p d : Nat} {a' : Expr E.1 ℓ q} {σ : Subst E.1 ℓ m n}
    (h : Subst.Instantiates p d a' σ) :
    Subst.Instantiates p (d + 1) a' σ.lift where
  size := by have := h.size; omega
  le := by have := h.le; omega
  scope := by have := h.scope; omega
  free v hv := by
    have := h.size
    exact h.shifts.lift.free v (by omega)
  here v hv := by
    have := h.size
    have := h.le
    simp [Subst.lift, show v.val < m by omega, h.here ⟨v.val, by omega⟩ hv,
      Expr.wk, Expr.wkFrom]
    congr 1
    funext w
    simp [Ren.comp, show w.val < n by omega]
  bound v hv := by
    have := h.size
    exact h.shifts.lift.bound v (by omega) (by omega)

theorem FExpr.Denotes.drop {m k : Nat} {fb : FExpr} {b : Expr E.1 ℓ m}
    {n q p d : Nat} {a : Expr E.1 ℓ q} {σ : Subst E.1 ℓ m n} (hk : k = d + 1)
    (hσ : Subst.Instantiates p d a σ)
    (hc : fb.data.looseBVarRange.toNat ≤ d ∧ fb.data.looseBVarRange.toNat < Data.maxRange) :
    FExpr.Denotes E k fb b →
    FExpr.Denotes E d fb (b.subst σ) := by
  intro hb
  subst k
  have := hσ.scope
  exact hb.substShifts hσ.shifts ⟨by have := hb.fvarRange_le; omega, fun _ => hc⟩

theorem FExpr.Denotes.instAt {q m k : Nat} {fa fb : FExpr} {a : Expr E.1 ℓ q}
    {b : Expr E.1 ℓ m} :
    FExpr.Denotes E 0 fa a →
    FExpr.Denotes E k fb b →
    ∀ {n p d : Nat} (σ : Subst E.1 ℓ m n),
    k = d + 1 →
    Subst.Instantiates p d a σ →
    FExpr.Denotes E d (FExpr.instAt fa d fb) (b.subst σ) := by
  intro ha hb n p d σ hk hσ
  let P : {m n : Nat} → Nat → Nat → Nat → Subst E.1 ℓ m n → Prop :=
    fun k k₂ d σ => k = d + 1 ∧ k₂ = d ∧ ∃ p, Subst.Instantiates p d a σ
  have hlift : ∀ {m n k k₂ d} {σ : Subst E.1 ℓ m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (d + 1) σ.lift := by
    rintro m n k k₂ d σ ⟨rfl, rfl, p, hσ⟩
    exact ⟨rfl, rfl, p, hσ.lift⟩
  have hpre : ∀ {m n k k₂ d} {fe r : FExpr} {e : Expr E.1 ℓ m}
      (σ : Subst E.1 ℓ m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      FExpr.instAtStep fa d fe = some r → FExpr.Denotes E k₂ r (e.subst σ) := by
    rintro m n k k₂ d fe r e σ ⟨hk, hk₂, p, hσ⟩ h hp
    subst k k₂
    unfold FExpr.instAtStep at hp
    split at hp
    · cases hp
      exact h.drop rfl hσ (by assumption)
    · cases h with
      | @bvar m k i j hi hj =>
        cases hp
        have := hσ.size
        by_cases hjd : j < d
        · have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega)
          simpa [hjd, hw] using .bvar (i := w.val) (by simp at hwv; omega) hjd
        · have hjd' : j = d := by omega
          simp [hjd', hσ.here ⟨i, by omega⟩ (by simp; omega)]
          have := hσ.le
          exact ha.rename (Fin.castLE (by omega)) (Nat.zero_le d) (by have := ha.fvarRange_le; omega)
            ⟨fun v _ => rfl, fun v hv => absurd v.isLt (by omega)⟩
      | @fvar m k i hi =>
        cases hp
        have := hσ.size
        have := hσ.scope
        have ⟨w, hw, hwv⟩ := hσ.free ⟨i, by omega⟩ (by simp; omega)
        simpa [hw, show w = ⟨i, by omega⟩ by ext; simpa using hwv] using .fvar (by omega)
      | _ => simp at hp
  simpa only [FExpr.instAt, FExpr.replace,
    show (fun p : Param ℓ => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl,
    Expr.instL_param] using hb.rewrite (under := Nat.succ) (pre := FExpr.instAtStep fa)
    (level := id)
    (P := P) (υ := RawLevel.param) hlift
    (fun h => by simpa using h)
    (by intro d i; constructor <;> unfold FExpr.instAtStep <;> split <;> simp)
    (fun σ hP h hp => by
      simpa only [show (fun p : Param ℓ => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl,
        Expr.instL_param] using hpre σ hP h hp) σ ⟨hk, rfl, p, hσ⟩

theorem FExpr.Denotes.inst {n : Nat} {fb fa : FExpr} {b : Expr E.1 ℓ (n + 1)} {a : Expr E.1 ℓ n} :
    FExpr.Denotes E 1 fb b →
    FExpr.Denotes E 0 fa a →
    FExpr.Denotes E 0 (FExpr.instAt fa 0 fb) (b.inst a) := fun hb ha =>
  ha.instAt hb _ rfl
    { size := rfl
      le := le_rfl
      scope := by omega
      free v hv := ⟨⟨v.val, hv⟩, by simp [Subst.extend, Fin.snoc, hv]; rfl, rfl⟩
      here v hv := by
        obtain rfl : v = Fin.last n := Fin.ext hv
        simp
        exact (Expr.rename_id a).symm
      bound v hv := absurd v.isLt (by omega) }

theorem FExpr.Denotes.instFVarAt {m p d : Nat} {fb : FExpr} {b : Expr E.1 ℓ m}
    (hm : p + d + 1 = m) :
    FExpr.Denotes E (d + 1) fb b →
    FExpr.Denotes E d (FExpr.instAt (.fvar p) d fb) b := by
  intro hb
  simpa using (FExpr.Denotes.fvar (Nat.lt_succ_self p)).instAt hb
    Subst.id rfl
    { size := hm
      le := by omega
      scope := by omega
      free v _ := ⟨v, rfl, rfl⟩
      here v hv := by
        exact congrArg Expr.var (Fin.ext hv)
      bound v _ := ⟨v, rfl, rfl⟩ }

theorem FExpr.Denotes.openBVars {m k base : Nat} {fe : FExpr} {e : Expr E.1 ℓ m}
    (hm : base + k = m) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E 0 (FExpr.openBVars base fe k) e := by
  intro h
  induction k generalizing base fe with
  | zero => exact h
  | succ k ih => exact ih (by omega) (h.instFVarAt (by omega))

theorem FExpr.Denotes.abstractAt {m d x : Nat} {fe : FExpr} {e : Expr E.1 ℓ m}
    (hx : x + d + 1 = m) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + 1) (FExpr.abstractAt x d fe) e := by
  intro h
  have hpre : ∀ {m k k₂ d} {fe r : FExpr} {e : Expr E.1 ℓ m},
      x + d + 1 = m ∧ k = d ∧ k₂ = d + 1 → FExpr.Denotes E k fe e →
      FExpr.abstractAtStep x d fe = some r → FExpr.Denotes E k₂ r e := by
    rintro m k k₂ d fe r e ⟨hx, hk, hk₂⟩ h hp
    subst k k₂
    unfold FExpr.abstractAtStep at hp
    split at hp
    · cases hp
      exact h.bindUnused (by omega)
    · cases h with
      | @fvar m d i hi =>
        cases hp
        by_cases hix : i = x
        · simp [hix]
          exact .bvar (by omega) (Nat.lt_succ_self d)
        · simp [hix]
          exact .fvar (by omega)
      | _ => simp at hp
  simpa only [FExpr.abstractAt, FExpr.replace,
    show (fun p : Param ℓ => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl,
    Expr.instL_param] using h.rewrite_sameScope (under := Nat.succ)
    (pre := FExpr.abstractAtStep x) (level := id)
    (υ := RawLevel.param)
    (Q := fun m k k₂ d => x + d + 1 = m ∧ k = d ∧ k₂ = d + 1)
    (by rintro m k k₂ d ⟨hx, rfl, rfl⟩; exact ⟨by omega, rfl, rfl⟩)
    (fun h => by simpa using h)
    (by intro d i; constructor <;> simp [FExpr.abstractAtStep]; split <;> simp)
    (fun hQ h hp => by
      change FExpr.Denotes E _ _ ((_ : Expr E.1 ℓ _){Level.param})
      simpa using hpre hQ h hp) ⟨hx, rfl, rfl⟩

theorem FExpr.Denotes.instL {n k : Nat} {fe : FExpr} {e : Expr E.1 ℓ n} {us : Array FLevel}
    {σ : Param ℓ → RawLevel ℓ'} (hus : us.size = ℓ) :
    FExpr.Denotes E k fe e →
    (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (σ i)) →
    FExpr.Denotes E k fe{us} e{fun p : Param ℓ => (⟦σ p⟧ : Level ℓ')} := by
  intro h hus'
  exact h.rewrite_sameScope (under := id) (d := ())
    (Q := fun _ k k₂ (_ : Unit) => k = k₂)
    (fun h => congrArg (· + 1) h)
    (fun h => h.inst hus hus')
    (by intro d i; simp [FExpr.instLStep])
    (by
      rintro m k k₂ d fe r e hk h hp
      subst k₂
      cases h with simp only [FExpr.instLStep] at hp
      | bvar hi hj => cases hp; exact .bvar hi hj
      | fvar hi => cases hp; exact .fvar hi
      | _ => contradiction)
    rfl

theorem FExpr.Denotes.instL_skip {n k : Nat} {fe : FExpr} {e : Expr E.1 ℓ n}
    (hp : fe.data.hasLevelParam = false) (σ : Param ℓ → RawLevel ℓ') :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k fe e{fun p : Param ℓ => (⟦σ p⟧ : Level ℓ')} := by
  intro h
  choose fl hfl using fun p => FLevel.denotes_exists (σ p)
  have hi := h.instL (us := Array.ofFn fl) (by simp) (fun p => by simpa using hfl p)
  change FExpr.Denotes E k (FExpr.instL (Array.ofFn fl) fe) _ at hi
  simpa [FExpr.instL_of_not_hasLevelParam _ hp] using hi

structure Subst.InstFVars {m n : Nat} (k : Nat) (args : Array FExpr)
    (σ : Subst E.1 ℓ m n) : Prop where
  size : args.size + k = m
  free : ∀ v : Var m, (hv : v.val < args.size) →
    FExpr.Denotes E 0 args[v.val] (σ v) ∧ args[v.val].fvarRange ≤ n - k
  bound : ∀ v : Var m, args.size ≤ v.val →
    ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.InstFVars.lift {m n k : Nat} {args : Array FExpr} {σ : Subst E.1 ℓ m n}
    (h : Subst.InstFVars (E := E) k args σ) :
    Subst.InstFVars (E := E) (k + 1) args σ.lift where
  size := by have := h.size; omega
  free v hv := by
    have := h.size
    have ⟨ha, hr⟩ := h.free ⟨v.val, by omega⟩ hv
    exact ⟨by simpa [Subst.lift, show v.val < m by omega] using ha.wk, by simpa using hr⟩
  bound v hv := by
    have := h.size
    by_cases hvm : v.val < m
    · have ⟨w, hw, hwv⟩ := h.bound ⟨v.val, hvm⟩ hv
      refine ⟨w.castSucc, ?_, by simp at hwv ⊢; omega⟩
      simp [Subst.lift, hvm, hw, Expr.wk]
    · refine ⟨Fin.last n, by simp [Subst.lift, hvm], ?_⟩
      simp
      omega

structure ArgsDenote (E : Σ ζ, Env ζ) (args : Array FExpr) {m n : Nat} (σ : Subst E.1 ℓ m n) :
    Prop where
  size : args.size = m
  denotes : ∀ v : Fin m, FExpr.Denotes E 0 (args[v.val]'(size.symm ▸ v.isLt)) (σ v)

namespace ArgsDenote

variable {n m : Nat} {args : Array FExpr} {σ : Subst E.1 ℓ m n}

theorem wkN (k : Nat) :
    ArgsDenote E args σ →
    ArgsDenote E args fun v => (σ v).wkN k :=
  fun h => ⟨h.size, fun v => (h.denotes v).wkN k⟩

theorem append {m₂ : Nat} {args₂ : Array FExpr} {σ₂ : Subst E.1 ℓ m₂ n}
    (h : ArgsDenote E args σ) (h₂ : ArgsDenote E args₂ σ₂) :
    ArgsDenote E (args ++ args₂) (Fin.append σ σ₂) where
  size := by simp [h.size, h₂.size]
  denotes v := by
    have hs := h.size
    cases v using Fin.addCases with
    | left v =>
      simp only [Fin.append_left, Fin.val_castAdd]
      rw [Array.getElem_append_left (by omega)]
      exact h.denotes v
    | right v =>
      simp only [Fin.append_right, Fin.val_natAdd]
      rw [Array.getElem_append_right (by omega)]
      rw! [show m + v.val - args.size = v.val by omega]
      exact h₂.denotes v

theorem fvars (n k : Nat) :
    ArgsDenote (ℓ := ℓ) E (FExpr.fvars n k) (Expr.boundVars n k 0) where
  size := by simp
  denotes v := by simpa using .fvar (by omega)

theorem params {nparams n : Nat} (h : nparams ≤ n) :
    ArgsDenote (ℓ := ℓ) E (FExpr.fvars 0 nparams)
      (fun p : Fin nparams => (.var ⟨p.val, by omega⟩ : Expr E.1 ℓ n)) where
  size := by simp
  denotes v := by simpa using .fvar (by omega)

theorem liftN (k : Nat) :
    ArgsDenote E args σ →
    ArgsDenote E (args ++ FExpr.fvars n k) (σ.liftN k) := by
  intro h
  rw [Subst.liftN_eq_append]
  exact (h.wkN k).append (fvars n k)

theorem extract (h : ArgsDenote E args σ) (j : Nat) (hj : j ≤ m) :
    ArgsDenote E (args.extract 0 j) fun v : Fin j => σ (v.castLE hj) where
  size := by simp [h.size]; omega
  denotes v := by simpa using h.denotes (v.castLE hj)

end ArgsDenote

namespace FExpr.Denotes

theorem instFVars {m n : Nat} {ft : FExpr} {e : Expr E.1 ℓ m} {args : Array FExpr}
    {σ : Subst E.1 ℓ m n} :
    FExpr.Denotes E 0 ft e →
    ArgsDenote E args σ →
    FExpr.Denotes E 0 (ft.instFVars args) (e.subst σ) := by
  intro h hargs
  let P : {m n : Nat} → Nat → Nat → Unit → Subst E.1 ℓ m n → Prop :=
    fun k k₂ _ σ => k₂ = k ∧ Subst.InstFVars (E := E) k args σ
  have hpre : ∀ {m n k k₂ : Nat} {d : Unit} {fe r : FExpr} {e : Expr E.1 ℓ m}
      (σ : Subst E.1 ℓ m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      FExpr.instFVarsStep args d fe = some r → FExpr.Denotes E k₂ r (e.subst σ) := by
    rintro m n k k₂ d fe r e σ ⟨hk, hσ⟩ h hp
    subst k₂
    cases h with
    | @bvar m k i j hi hj =>
      simp only [FExpr.instFVarsStep, Option.some.injEq] at hp
      cases hp
      have := hσ.size
      have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega)
      simpa! [hw] using .bvar (i := w.val) (by simp at hwv; omega) hj
    | @fvar m k i hi =>
      simp only [FExpr.instFVarsStep, Option.some.injEq] at hp
      cases hp
      have := hσ.size
      have ⟨ha, hr⟩ := hσ.free ⟨i, by omega⟩ (by simp; omega)
      simpa! [show i < args.size by omega] using
        ha.rename Ren.id (Nat.zero_le k) hr ⟨fun _ _ => rfl, fun _ _ => by simp [Ren.id]⟩
    | _ => simp [FExpr.instFVarsStep] at hp
  simpa only [FExpr.instFVars,
    show (fun p : Param ℓ => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl,
    Expr.instL_param] using h.rewrite (under := id) (pre := FExpr.instFVarsStep args)
    (level := id) (P := P) (υ := RawLevel.param) (d := ())
    (fun ⟨hk, hσ⟩ => ⟨congrArg (· + 1) hk, hσ.lift⟩) (fun h => by simpa using h)
    (by intro d i; simp [FExpr.instFVarsStep])
    (fun {m n k k₂ d fe r e} σ hP h hp => by
      simpa only [show (fun p : Param ℓ => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl,
        Expr.instL_param] using hpre (d := d) σ hP h hp) σ
    ⟨rfl, by simpa using hargs.size, fun v _ => ⟨hargs.denotes v, (hargs.denotes v).fvarRange_le⟩,
      fun v hv => absurd v.isLt (by have := hargs.size; omega)⟩

theorem appsFin {n : Nat} {ff : FExpr} {f : Expr E.1 ℓ n} (hf : FExpr.Denotes E 0 ff f)
    (k : Nat) (fg : Fin k → FExpr) (g : Fin k → Expr E.1 ℓ n)
    (hg : ∀ i, FExpr.Denotes E 0 (fg i) (g i)) :
    FExpr.Denotes E 0 (Fin.foldl k (fun e i => .app e (fg i)) ff) (f.apps g) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Fin.foldl_succ_last, Expr.apps_last]
    exact .app (ih _ _ fun i => hg i.castSucc) (hg (Fin.last k))

theorem apps {n k : Nat} {ff : FExpr} {f : Expr E.1 ℓ n} {args : Array FExpr}
    (hargs : args.size = k) {args' : Fin k → Expr E.1 ℓ n} :
    FExpr.Denotes E 0 ff f →
    (∀ i : Fin k, FExpr.Denotes E 0 (args[i.val]'(hargs.symm ▸ i.isLt)) (args' i)) →
    FExpr.Denotes E 0 (ff.apps args) (f.apps args') := by
  intro hf hargs'
  subst hargs
  exact hf.appsFin _ _ _ hargs'

end FExpr.Denotes

open Lean Elab Command Parser in
set_option hygiene false in
run_cmd do
  let mut ctors := #[]
  for name in (← getConstInfoInduct ``FExpr).ctors do
    if name == ``FExpr.proj then continue
    let fields ← liftCoreM (FExpr.fields name)
    let args : Array Ident := fields.map fun (n, _, _) => mkIdent n
    let mut conclusion ← `(FExpr.NoProj ($(mkIdent name) $args*))
    let mut leaf := true
    for (n, ty, _) in fields.reverse do
      let x := mkIdent n
      if ty.isConstOf ``FExpr then
        leaf := false
        conclusion ← `(FExpr.NoProj $x → $conclusion)
      else if ty.isAppOf ``Array && ty.appArg!.isConstOf ``FExpr then
        leaf := false
        conclusion ← `((∀ e ∈ $x, FExpr.NoProj e) → $conclusion)
    let id := mkIdent (.mkSimple name.getString!)
    let tys ← fields.mapM fun (_, ty, _) => liftTermElabM (PrettyPrinter.delab ty)
    ctors := ctors.push (← if leaf then
      `(Command.ctor| | $id:ident $[($args:ident : $tys)]* : $conclusion)
    else
      `(Command.ctor| | $id:ident $[{$args:ident : $tys}]* : $conclusion))
  elabCommand (← `(inductive FExpr.NoProj : FExpr → Prop where $ctors*))

mk_iff_of_inductive_prop Metalean.Checker.Fast.FExpr.NoProj
  Metalean.Checker.Fast.FExpr.noProj_iff

@[instance] partial def FExpr.instDecidableNoProj (fe : FExpr) : Decidable fe.NoProj := by
  letI (e : FExpr) : Decidable e.NoProj := FExpr.instDecidableNoProj e
  cases fe <;> rw [FExpr.noProj_iff] <;> simp <;> infer_instance

theorem FExpr.NoProj.rewrite {under : δ → δ} {pre : δ → FExpr → Option FExpr}
    {level : FLevel → FLevel} {d : δ} {fe : FExpr} (h : fe.NoProj)
    (hpre : ∀ {d fe r}, fe.NoProj → pre d fe = some r → r.NoProj) :
    (FExpr.rewrite under pre level d fe).NoProj := by
  induction h generalizing d <;>
    refine FExpr.rewrite_cases FExpr.NoProj (hpre (by constructor <;> assumption)) ?_ <;>
    intro hp <;> simp only [FExpr.rewriteCore] <;> constructor <;>
    simp -failIfUnchanged only [Array.forall_mem_map] <;> intros <;> solve_by_elim

theorem FExpr.Denotes.unique {n k : Nat} {fe : FExpr} {e₁ e₂ : Expr E.1 ℓ n} :
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    fe.NoProj →
    e₁ = e₂ := by
  intro h₁ h₂ hn
  induction h₁ with
  | bvar => cases h₂; exact congrArg Expr.var (Fin.ext (by simp; omega))
  | proj => cases hn
  | _ =>
    cases hn
    cases h₂
    align_denotations
    congr 1 <;> funext <;> solve_by_elim only [*, Array.getElem_mem]

theorem FExpr.Denotes.strengthen {n : Nat} {fe : FExpr} {e : Expr E.1 ℓ (n + 1)}
    (hr : fe.fvarRange ≤ n) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E 0 fe e →
    ∃ e₀ : Expr E.1 ℓ n, FExpr.Denotes E 0 fe e₀ := by
  intro h
  have h₁ := (h.bindUnused (by omega)).inst
    (.sort FLevel.Denotes.zero : FExpr.Denotes E 0 (.sort .zero) (.sort ⟦.zero⟧ : Expr E.1 ℓ n))
  rw [FExpr.instAt_of_closed _ 0 ⟨by omega, by rw [hc]; decide⟩] at h₁
  exact ⟨_, h₁⟩

theorem FExpr.Denotes.unopen {m d p : Nat} {fb : FExpr} {b₀ b' : Expr E.1 ℓ m}
    (hm : p + d + 1 = m) :
    FExpr.Denotes E (d + 1) fb b₀ →
    FExpr.Denotes E d (FExpr.instAt (.fvar p) d fb) b' →
    FExpr.Denotes E (d + 1) fb b' := by
  intro h₀ h'
  apply h₀.rewriteInv (under := Nat.succ) (Q := fun m k k₂ d => k = d + 1 ∧ k₂ = d ∧ p + d + 1 = m)
    (by rintro m k k₂ d ⟨hk, hk₂, hm⟩; exact ⟨by omega, by omega, by omega⟩)
    (by intro d i; constructor <;> unfold FExpr.instAtStep <;> split <;> simp)
    (hQ := ⟨rfl, rfl, hm⟩) (h' := h')
  rintro m k k₂ d fe r e₀ e' ⟨hk, hk₂, hm⟩ h hp h'
  subst k k₂
  unfold FExpr.instAtStep at hp
  split at hp
  · cases hp
    have := h.fvarRange_le
    exact h'.bindUnused (by omega)
  · cases h with
    | @bvar m k i j hi hj =>
      cases hp
      by_cases hjd : j < d
      · simp only [hjd, ite_true] at h'
        cases h' with
        | bvar hi₂ hj₂ => exact .bvar hi₂ (by omega)
      · have hjd' : j = d := by omega
        simp only [hjd', Nat.lt_irrefl, ite_false, ite_true] at h'
        cases h' with
        | fvar hi₂ => exact .bvar (i := p) (by omega) (by omega)
    | fvar hi =>
      cases hp
      cases h' with
      | fvar hi₂ => exact .fvar hi
    | _ => simp at hp

theorem FExpr.Denotes.unopenBVars {m k base : Nat} {fe : FExpr} {e₀ e' : Expr E.1 ℓ m}
    (hm : base + k = m) :
    FExpr.Denotes E k fe e₀ →
    FExpr.Denotes E 0 (FExpr.openBVars base fe k) e' →
    FExpr.Denotes E k fe e' := by
  intro h₀ h'
  induction k generalizing base fe with
  | zero => exact h'
  | succ k ih =>
    have h₁ := ih (base := base + 1) (by omega) (h₀.instFVarAt (p := base) (by omega)) h'
    exact h₀.unopen (by omega) h₁

theorem FExpr.Denotes.unbind {m k : Nat} {fe : FExpr} {e : Expr E.1 ℓ m}
    (hk : k ≤ m) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E 0 fe e := by
  intro h
  induction k with
  | zero => exact h
  | succ k ih =>
    have h₁ := h.instFVarAt (p := m - k - 1) (by omega)
    rw [FExpr.instAt_of_closed _ k ⟨by omega, by rw [hc]; decide⟩] at h₁
    exact ih (by omega) h₁

theorem FExpr.Denotes.strengthenN {n k : Nat} {fe : FExpr} {e : Expr E.1 ℓ (n + k)}
    (hr : fe.fvarRange ≤ n) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E 0 fe e →
    ∃ e₀ : Expr E.1 ℓ n, FExpr.Denotes E 0 fe e₀ := by
  intro h
  induction k with
  | zero => exact ⟨_, h⟩
  | succ k ih =>
    have ⟨_, h₀⟩ := h.strengthen (n := n + k) (by omega) hc
    exact ih h₀

end Metalean.Checker.Fast

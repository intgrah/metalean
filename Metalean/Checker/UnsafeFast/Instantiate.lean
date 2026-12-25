/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Operations
public import Metalean.Syntax.Structure.Projection

meta import Lean.Elab.Tactic.Basic
import Mathlib.Order.SuccPred.Nat

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable {ℓ ℓ' : Nat} {δ : Type*}

section

variable {ζ : Sigs} {m n a b : Nat} {u : Level ℓ} {ms : Fin a → Expr ζ ℓ m}
  {cs : Fin b → Expr ζ ℓ m} {q : FBlockElim} {ι : IndSig} {ms' : Fin ι.nsorts → Expr ζ ℓ m}
  {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ m}
  {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
    FieldElim ζ ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)}

theorem FBlockElim.Denotes.cast {a' b' : Nat} (ha : a = a') (hb : b = b') :
    FBlockElim.Denotes u ms cs q ms' cs' qs →
    FBlockElim.Denotes u (fun i => ms (i.cast ha.symm)) (fun i =>
      cs (i.cast hb.symm)) q ms' cs' qs := by
  subst a' b'
  exact id

theorem FBlockElim.Denotes.instL (ls : Param ℓ → Level ℓ')
    (h : FBlockElim.Denotes u ms cs q ms' cs' qs) :
    FBlockElim.Denotes u{ls} (fun i => (ms i){ls}) (fun i => (cs i){ls}) q
      (fun s => (ms' s){ls}) (fun s c => (cs' s c){ls})
      (fun s c j => (qs s c j).instL ls) := by
  induction h using FBlockElim.Denotes.rec
    (motive_2 := fun {_} ms cs q {_ _} q' _ =>
      FFieldElim.Denotes u{ls} (fun i => (ms i){ls}) (fun i => (cs i){ls}) q (q'.instL ls)) with
  | intro h hm hc _ ih =>
    exact ⟨h, fun s => by rw [hm s], fun s c => by rw [hc s c],
      fun s c j => by simpa using ih s c j⟩
  | skip => exact .skip
  | pi _ ih => exact .pi (by simpa using ih)
  | leaf => exact .leaf
  | input => exact .input
  | nested hs _ _ ihq ihe =>
    exact .nested hs ihq (fun i => by simpa using ihe i)

theorem FBlockElim.Denotes.subst (σ : Subst ζ ℓ m n)
    (h : FBlockElim.Denotes u ms cs q ms' cs' qs) :
    FBlockElim.Denotes u (fun i => (ms i).subst σ) (fun i => (cs i).subst σ) q
      (fun s => (ms' s).subst σ) (fun s c => (cs' s c).subst σ)
      (fun s c j => (qs s c j).subst (σ.liftN (ι.ctors s c).nfields)) := by
  induction h using FBlockElim.Denotes.rec
    (motive_2 := fun {m} ms cs q {_ _} q' _ =>
      ∀ {n} (σ : Subst ζ ℓ m n),
      FFieldElim.Denotes u (fun i => (ms i).subst σ) (fun i => (cs i).subst σ) q (q'.subst σ))
      generalizing n with
  | @intro _ _ _ _ ι _ _ _ h hm hc _ ih =>
    exact ⟨h, fun s => by rw [hm s], fun s c => by rw [hc s c],
      fun s c j => by simpa using ih s c j (σ.liftN (ι.ctors s c).nfields)⟩
  | skip => exact .skip
  | @pi _ _ _ _ _ _ _ _ ih _ σ => exact .pi (by simpa using ih σ.lift)
  | leaf => exact .leaf
  | input => exact .input
  | @nested _ _ _ _ κ _ _ _ _ _ _ _ _ _ _ _ hs _ _ ihq ihe _ σ =>
    exact .nested hs (ihq σ) (fun i => by simpa using ihe i (σ.liftN (κ.arity i)))

theorem FBlockElim.Denotes.unique {ms₂ : Fin ι.nsorts → Expr ζ ℓ m}
    {cs₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ m}
    {qs₂ : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
      FieldElim ζ ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)}
    (h₁ : FBlockElim.Denotes u ms cs q ms' cs' qs)
    (h₂ : FBlockElim.Denotes u ms cs q ms₂ cs₂ qs₂) :
    ms' = ms₂ ∧ cs' = cs₂ ∧ qs = qs₂ := by
  revert ms₂ cs₂ qs₂
  induction h₁ using FBlockElim.Denotes.rec
    (motive_2 := fun {_} ms cs q {_ _} q₁ _ =>
      ∀ {q₂}, FFieldElim.Denotes u ms cs q q₂ → q₁ = q₂) with
  | intro _ hm₁ hc₁ _ ih =>
    intro _ _ _ ⟨_, hm₂, hc₂, hq₂⟩
    exact ⟨funext fun s => (hm₁ s).symm.trans (hm₂ s),
      funext₂ fun s c => (hc₁ s c).symm.trans (hc₂ s c),
      funext₃ fun s c j => ih s c j (hq₂ s c j)⟩
  | @skip _ _ _ _ _ _ h₂ => cases h₂; rfl
  | @pi _ _ _ _ _ _ _ _ ih _ h₂ =>
    cases h₂ with
    | pi h₂ => exact congrArg FieldElim.pi (ih h₂)
  | @leaf _ _ _ _ _ _ h₂ => cases h₂; rfl
  | @input _ _ _ _ _ _ h₂ => cases h₂; rfl
  | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihq ihe _ h₂ =>
    cases h₂ with
    | nested _ hq₂ he₂ =>
      have ⟨hm, hc, hq⟩ := ihq hq₂
      have he := funext fun i => ihe i (he₂ i)
      rw [hm, hc, hq, he]

end

section Rewrite

variable {ζ : Sigs} {E : Env ζ}
  {under : δ → δ} {pre : δ → FExpr → Option FExpr} {level : FLevel → FLevel}
  {υ : Param ℓ → RawLevel ℓ'}
  {P : {m n : Nat} → Nat → Nat → δ → Subst ζ ℓ' m n → Prop}

theorem FExpr.Denotes.rewrite
    (hlift : ∀ {m n k k₂ : Nat} {d : δ} {σ : Subst ζ ℓ' m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (under d) σ.lift)
    (hlevel : ∀ {fl : FLevel} {l : RawLevel ℓ}, FLevel.Denotes fl l →
      FLevel.Denotes (level fl) l{υ})
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m n k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr ζ ℓ m}
      (σ : Subst ζ ℓ' m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      pre d fe = some r → FExpr.Denotes E k₂ r (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ))
    {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} (h : FExpr.Denotes E k fe e)
    {n k₂ : Nat} {d : δ} (σ : Subst ζ ℓ' m n) (hP : P k k₂ d σ) :
    FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe)
      (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) := by
  have hliftN {m n k k₂ : Nat} {d : δ} {σ : Subst ζ ℓ' m n} (r : Nat) :
      P k k₂ d σ → P (k + r) (k₂ + r) (under^[r] d) (σ.liftN r) := by
    intro hp
    induction r with
    | zero => exact hp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hlift ih
  have hd := h
  induction h generalizing n k₂ d with
    (rw [FExpr.rewrite]; split; case h_1 _ hp => exact hpre σ hP hd hp)
  | bvar => exact ((hvars d _).1 ‹_›).elim
  | fvar => exact ((hvars d _).2 ‹_›).elim
  | const | ind | ctor =>
    simp [FExpr.rewriteCore, ← Level.mk_inst, InstLevel.inst_tuple]
    constructor <;> simp [*]
  | @recr _ _ _ _ ι _ _ _ _ _ _ _ ms mins _ _ _ _ _ _ _ _ _ _ _ ms' mins' _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hpd hs hsd hm hc hq _ _
      _ _ ihp ihs ihm ihc =>
    simp only [rewriteCore, Expr.inst_recr, InstLevel.inst_tuple, ← Level.mk_inst,
      BlockElim.instL, Expr.subst.eq_7, BlockElim.subst]
    have hm' : (ms.map (FExpr.rewrite under pre level d)).size = ms.size := Array.size_map
    have hc' : (mins.map (FExpr.rewrite under pre level d)).size = mins.size := Array.size_map
    have hq' := ((hq.instL (fun p => ⟦υ p⟧)).subst σ).cast hm'.symm hc'.symm
    simp only [← Level.mk_inst] at hq'
    apply FExpr.Denotes.recr
      (ms' := fun i => ((ms' (i.cast hm')).instL (fun p => ⟦υ p⟧)).subst σ)
      (mins' := fun i => ((mins' (i.cast hc')).instL (fun p => ⟦υ p⟧)).subst σ) <;>
      simp -failIfUnchanged only [Fin.getElem_fin, Array.getElem_map, Array.size_map,
        Function.iterate_succ, Function.comp_apply, implies_true, *]
    · exact fun i => by
        simpa [Nat.add_assoc, Subst.liftN] using ihp i _ (hliftN (ι.arity i + 1) hP) (hpd i)
    · exact fun i => by
        simpa [Nat.add_assoc, Subst.liftN] using ihs i _ (hliftN (ι.arity i + 1) hP) (hsd i)
    · exact fun i => ihm (i.cast hm') σ hP (hm _)
    · exact fun i => ihc (i.cast hc') σ hP (hc _)
    · exact hq'
  | _ =>
    simp only [rewriteCore, Expr.byteArrayMk_instL, Expr.byteList_instL, Expr.byteArrayMk_subst,
      Expr.byteList_subst, Expr.instL_app, Expr.inst_const, InstLevel.inst_vecEmpty,
      Expr.charList_instL, Expr.subst.eq_12, Expr.subst, Expr.charList_subst, Expr.inst_forallE,
      Expr.subst.eq_14, Expr.inst_lam, Expr.subst.eq_13, Expr.inst_letE, Expr.subst.eq_15,
      Expr.inst_quot, ← Level.mk_inst, Expr.subst.eq_8, Expr.inst_quotInd, Expr.subst.eq_11,
      Expr.inst_quotLift, Expr.subst.eq_10, Expr.inst_quotMk, Expr.subst.eq_9,
      Expr.inst_sort, Expr.subst.eq_2, Expr.natLit_instL, Expr.natLit_subst]
    constructor <;> denote

private inductive FExpr.Lifted (under : δ → δ) {m n : Nat} (σ : Subst ζ ℓ m n)
    (k k₂ : Nat) (d : δ) :
    {a b : Nat} → Nat → Nat → δ → Subst ζ ℓ a b → Prop where
  | liftN (j : Nat) : Lifted under σ k k₂ d (k + j) (k₂ + j) (under^[j] d) (σ.liftN j)

theorem FExpr.Denotes.rewriteLiftN {m n k k₂ : Nat} {d : δ} {fe : FExpr} {e : Expr ζ ℓ m}
    (h : FExpr.Denotes E k fe e) (σ : Subst ζ ℓ' m n)
    (hlevel : ∀ {fl : FLevel} {l : RawLevel ℓ}, FLevel.Denotes fl l →
      FLevel.Denotes (level fl) l{υ})
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ j {fe r : FExpr} {e : Expr ζ ℓ (m + j)}, FExpr.Denotes E (k + j) fe e →
      pre (under^[j] d) fe = some r →
      FExpr.Denotes E (k₂ + j) r (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst (σ.liftN j))) :
    FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe)
      (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) := by
  apply h.rewrite (P := FExpr.Lifted under σ k k₂ d) _ hlevel hvars _ σ (.liftN 0)
  · rintro _ _ _ _ _ _ ⟨j⟩
    rw [← Function.iterate_succ_apply' under]
    exact .liftN (j + 1)
  · rintro _ _ _ _ _ _ _ _ _ ⟨j⟩
    exact hpre j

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
                isDefEq (t.bindingBody!.appFn!.instantiate1 i)
                  (u.bindingBody!.appFn!.instantiate1 i)
              if same then return some (← `(funext fun i => FLevel.Denotes.unique ($g i) ($h i)))
            return none : TacticM (Option Term)) | continue
          evalTactic (← `(tactic| cases ($proof)))
          return true
        seen := seen.push (t, h)
      return false

structure Ren.Shifts {m n : Nat} (k : Nat) (ρ : Ren m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → (ρ v).val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → (ρ v).val + m = v.val + n

variable {ζ : Sigs} {E : Env ζ}

theorem FExpr.Denotes.fvarRange_le {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} :
    FExpr.Denotes E k fe e →
    fe.fvarRange ≤ m - k := by
  intro h
  induction h with
  | fvar hi =>
    simp only [FExpr.fvarRange]
    omega
  | ind _ hp ha hi _ _ _ _ _ _ _ ihp iha ihi =>
    simp [FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Array.forall_mem_iff_forall_getElem]
    simpa [hp, ha, hi, Fin.forall_iff, Nat.add_sub_add_right] using
      show (_ ∧ _) ∧ _ from ⟨⟨ihp, iha⟩, ihi⟩
  | ctor _ hp ha hf hr _ _ _ _ _ _ _ _ _ ihp iha ihf ihr =>
    simp [FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Array.forall_mem_iff_forall_getElem,
      and_assoc]
    simpa [hp, ha, hf, hr, Fin.forall_iff, Nat.add_sub_add_right] using
      show _ ∧ _ ∧ _ ∧ _ from ⟨ihp, iha, ihf, ihr⟩
  | recr _ hp ha _ hpred hsec hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ihp iha ihpred ihsec ihm ihc ihi ihmaj =>
    simp only [fvarRange, sup_le_iff, fold_fvarRange, fold_scoped_fvarRange,
      zero_le, Array.forall_mem_iff_forall_getElem, true_and, and_assoc, ihmaj, and_true]
    simp only [hp, ha, hpred, hsec, hi]
    exact ⟨Fin.forall_iff.mp ihp, by simpa [Fin.forall_iff, Nat.add_sub_add_right] using iha,
      by simpa [Fin.forall_iff, Nat.add_assoc, Nat.add_sub_add_right] using ihpred,
      by simpa [Fin.forall_iff, Nat.add_assoc, Nat.add_sub_add_right] using ihsec,
      Fin.forall_iff.mp ihm, Fin.forall_iff.mp ihc, Fin.forall_iff.mp ihi⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb => simpa [iht] using ihb
  | letE _ _ _ iht ihv ihb => simpa [iht, ihv] using ihb
  | _ => simp [*]

structure Subst.Shifts {ζ : Sigs} {m n : Nat} (k d : Nat) (σ : Subst ζ ℓ m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → m ≤ v.val + d →
    ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Shifts.lift {ζ : Sigs} {m n k d : Nat} {σ : Subst ζ ℓ m n}
    (h : Subst.Shifts k d σ) :
    Subst.Shifts (k + 1) (d + 1) σ.lift where
  free v hv := by
    cases v using Fin.lastCases with
    | last => simp at hv
    | cast v =>
      have ⟨w, hw, hwv⟩ := h.free v (Nat.lt_of_succ_lt_succ hv)
      exact ⟨w.castSucc, by simp [hw], hwv⟩
  bound v hk hd := by
    cases v using Fin.lastCases with
    | last => exact ⟨Fin.last n, by simp, congrArg Nat.succ (Nat.add_comm n m)⟩
    | cast v =>
      have ⟨w, hw, hwv⟩ := h.bound v (Nat.le_of_succ_le_succ hk) (Nat.le_of_succ_le_succ hd)
      exact ⟨w.castSucc, by simp [hw], congrArg Nat.succ hwv⟩

theorem Subst.Shifts.liftN {m n k d : Nat} {σ : Subst ζ ℓ m n} (r : Nat) (h : Subst.Shifts k d σ) :
    Subst.Shifts (k + r) (d + r) (σ.liftN r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.lift

theorem FExpr.Denotes.substShifts {m n k d : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    {σ : Subst ζ ℓ m n} (hσ : Subst.Shifts k d σ)
    (hs : fe.fvarRange ≤ n - d ∧ (d < k →
      fe.data.looseBVarRange.toNat ≤ d ∧ fe.data.looseBVarRange.toNat < Data.maxRange)) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E d fe (e.subst σ) := by
  have hscope {r d : Nat} {u : Data}
      (hle : (Data.mkScope r u).looseBVarRange.toNat ≤ d)
      (hlt : (Data.mkScope r u).looseBVarRange.toNat < Data.maxRange) :
      u.looseBVarRange.toNat ≤ d + r ∧ u.looseBVarRange.toNat < Data.maxRange := by
    have hu : u.looseBVarRange.toNat ≤ Data.maxRange := by
      have h := u.toNat_lt_size
      simp [Data.looseBVarRange, Nat.shiftRight_eq_div_pow, Data.maxRange, UInt64.size] at h ⊢
      omega
    simp only [Data.mkScope, Data.toNat_looseBVarRange_mk] at hle hlt
    by_cases h : u.looseBVarRange.toNat = Data.maxRange
    · simp [h] at hlt
    · rw [ite_eq_right h, min_eq_left (by omega)] at hle
      exact ⟨by omega, by omega⟩
  have hsplit {p f₁ f₂ l₁ l₂ u₁ u₂ : Prop} :
      (f₁ ∧ f₂) ∧ (p → (l₁ ∧ l₂) ∧ u₁ ∧ u₂) ↔
        (f₁ ∧ (p → l₁ ∧ u₁)) ∧ f₂ ∧ (p → l₂ ∧ u₂) := by grind
  have hforall {α : Type} {es : Array α} {f l u : α → Prop} {p : Prop} :
      (∀ e ∈ es, f e) ∧ (p → (∀ e ∈ es, l e) ∧ ∀ e ∈ es, u e) ↔
        ∀ e ∈ es, f e ∧ (p → l e ∧ u e) := by grind
  have hscoped {n k d r : Nat} {es : Array (Nat × FExpr)}
      (hs : ∀ e ∈ es, e.2.fvarRange ≤ n - d ∧ (d < k →
        (Data.mkScope e.1 e.2.data).looseBVarRange.toNat ≤ d ∧
        (Data.mkScope e.1 e.2.data).looseBVarRange.toNat < Data.maxRange))
      {i : Nat} {hi : i < es.size} (hr : es[i].1 = r) :
      es[i].2.fvarRange ≤ n + r - (d + r) ∧
        (d + r < k + r → es[i].2.data.looseBVarRange.toNat ≤ d + r ∧
          es[i].2.data.looseBVarRange.toNat < Data.maxRange) := by
    have ⟨hf, hb⟩ := hs _ (Array.getElem_mem hi)
    exact ⟨by simpa [Nat.add_sub_add_right] using hf, fun hd => by
      have ⟨hle, hlt⟩ := hb (Nat.lt_of_add_lt_add_right hd)
      exact hr ▸ hscope hle hlt⟩
  intro h
  induction h generalizing n d with
    simp only [FExpr.fvarRange, FExpr.data, Data.toNat_looseBVarRange_mkApp,
      FExpr.fold_fvarRange, FExpr.fold_looseBVarRange, FExpr.fold_looseBVarRange_lt,
      FExpr.fold_scoped_fvarRange, FExpr.fold_scoped_looseBVarRange,
        FExpr.fold_scoped_looseBVarRange_lt,
      max_le_iff, max_lt_iff, hsplit, hforall] at hs
  | @bvar m k i j hi hj =>
    have hc := hs.2
    simp only [Data.toNat_looseBVarRange_mk] at hc
    have hjd : j < d := by
      by_cases hd : d < k
      · have := hc hd
        omega
      · omega
    have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega) (by simp; omega)
    rw [Expr.subst, hw]
    exact .bvar (by simp at hwv; omega) hjd
  | @fvar m k i hi =>
    have ⟨w, hw, hwv⟩ := hσ.free ⟨i, by omega⟩ hi
    simpa [hw, show w = ⟨i, by omega⟩ by ext; simpa using hwv] using .fvar (by omega)
  | ind hls hps has his hη hs' hl _ har _ _ ihp iha ihi =>
    simp only [and_assoc] at hs
    have ⟨_, _, hp, ha, hi⟩ := hs
    simp only [Expr.subst]
    exact .ind hls hps has his hη hs' hl (fun i => ihp i hσ (hp _ (by simp))) har
      (fun i => iha i (hσ.liftN _) (hscoped ha (har i))) (fun i => ihi i hσ (hi _ (by simp)))
  | ctor hls hps has hfs hrs hη hs' hc hl _ har _ _ _ ihp iha ihf ihr =>
    simp only [and_assoc] at hs
    have ⟨_, _, hp, ha, hf, hr⟩ := hs
    simp only [Expr.subst]
    exact .ctor hls hps has hfs hrs hη hs' hc hl (fun i => ihp i hσ (hp _ (by simp))) har
      (fun i => iha i (hσ.liftN _) (hscoped ha (har i)))
      (fun i => ihf i hσ (hf _ (by simp))) (fun i => ihr i hσ (hr _ (by simp)))
  | recr hls hps has hvs hpreds hsecs his hη hs' hl hu _ har _ hv hpr _ hsr _ _ _ hq _ _
      ihp iha ihpred ihsec ihm ihc ihi ihmaj =>
    simp only [and_assoc] at hs
    have ⟨_, _, hp, ha, hpred, hsec, hm, hc, hi, hmaj⟩ := hs
    simp only [Expr.subst]
    exact .recr hls hps has hvs hpreds hsecs his hη hs' hl hu (fun i => ihp i hσ (hp _ (by simp)))
      har (fun i => iha i (hσ.liftN _) (hscoped ha (har i))) hv
      hpr (fun i => ihpred i (hσ.liftN _).lift (hscoped hpred (hpr i)))
      hsr (fun i => ihsec i (hσ.liftN _).lift (hscoped hsec (hsr i)))
      (fun i => ihm i hσ (hm _ (by simp))) (fun i => ihc i hσ (hc _ (by simp))) (hq.subst σ)
      (fun i => ihi i hσ (hi _ (by simp))) (ihmaj hσ hmaj)
  | proj _ ih => exact .proj (ih hσ hs.2)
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
  | natLit hη => simpa using! FExpr.Denotes.natLit hη
  | strLit hn hl hc ho hlist => simpa using! FExpr.Denotes.strLit hn hl hc ho hlist
  | byteArrayLit hn hl hu ho ha hb => simpa using! FExpr.Denotes.byteArrayLit hn hl hu ho ha hb
  | _ =>
    simp only [Expr.subst]
    constructor <;> intros <;> apply_rules only [*] <;> simp +contextual [hs]

theorem FExpr.Denotes.rename {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} {n k' : Nat}
    (ρ : Ren m n) (hk : k ≤ k') (hr : fe.fvarRange ≤ n - k') (hρ : Ren.Shifts k ρ) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k' fe (e.rename ρ) := by
  intro h
  rw [← Expr.subst_vars]
  exact h.substShifts
    ⟨fun v hv => ⟨_, rfl, hρ.free v hv⟩, fun v hv _ => ⟨_, rfl, hρ.bound v hv⟩⟩
    ⟨hr, fun hd => absurd hd (Nat.not_lt.mpr hk)⟩

theorem FExpr.Denotes.wkOpen {n : Nat} {fe : FExpr} {e : Expr ζ ℓ n} :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 1 fe e.wk := fun h =>
  h.rename _ (Nat.zero_le 1) (by have := h.fvarRange_le; omega) ⟨fun v _ => by
    simp, fun v hv => by omega⟩

theorem FExpr.Denotes.wk {n : Nat} {fe : FExpr} {e : Expr ζ ℓ n} :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 0 fe e.wk := fun h =>
  h.rename _ le_rfl (by have := h.fvarRange_le; omega) ⟨fun v hv => by simp, fun v hv => by omega⟩

theorem FExpr.Denotes.wkClosed {fe : FExpr} {e : Expr ζ ℓ 0}
    (h : FExpr.Denotes E 0 fe e) :
    (n : Nat) →
    FExpr.Denotes E 0 fe (e.wkClosed (n := n))
  | 0 => h
  | n + 1 => (h.wkClosed n).wk

section

variable {n : Nat} {ft : FExpr} {e : Expr ζ ℓ n}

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

theorem FExpr.Denotes.bindUnused {m d : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hr : fe.fvarRange ≤ m - (d + 1) := by omega) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + 1) fe e := by
  intro h
  simpa using h.rename Ren.id (Nat.le_succ d) hr ⟨fun _ _ => rfl, fun _ _ => by simp [Ren.id]⟩

structure Subst.Instantiates {m n q : Nat} (p d : Nat) (a' : Expr ζ ℓ q) (σ : Subst ζ ℓ m n) :
    Prop where
  size : p + d + 1 = m
  le : q + d ≤ n
  scope : m ≤ n + 1
  free : ∀ v : Var m, v.val < p → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  here : ∀ v : Var m, v.val = p → σ v = a'.rename (Fin.castLE (Nat.le_of_add_right_le le))
  bound : ∀ v : Var m, p < v.val → ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Instantiates.shifts {m n q p d : Nat} {a : Expr ζ ℓ q} {σ : Subst ζ ℓ m n}
    (h : Subst.Instantiates p d a σ) :
    Subst.Shifts (d + 1) d σ := by
  have := h.size
  exact ⟨fun v hv => h.free v (by omega), fun v _ hv => h.bound v (by omega)⟩

theorem FExpr.Denotes.instAt {q m k : Nat} {fa fb : FExpr} {a : Expr ζ ℓ q}
    {b : Expr ζ ℓ m} :
    FExpr.Denotes E 0 fa a →
    FExpr.Denotes E k fb b →
    ∀ {n p d : Nat} (σ : Subst ζ ℓ m n),
    k = d + 1 →
    Subst.Instantiates p d a σ →
    FExpr.Denotes E d (FExpr.instAt fa d fb) (b.subst σ) := by
  intro ha hb n p d σ hk hσ
  subst k
  have hpre (j : Nat) {fe r : FExpr} {e : Expr ζ ℓ (m + j)}
      (h : FExpr.Denotes E (d + 1 + j) fe e) (hp : FExpr.instAtStep fa (d + j) fe = some r) :
      FExpr.Denotes E (d + j) r (e.subst (σ.liftN j)) := by
    have hs := hσ.shifts.liftN j
    have := hσ.scope
    rw [FExpr.instAtStep.eq_def] at hp
    split at hp
    · cases hp
      exact h.substShifts hs ⟨by have := h.fvarRange_le; omega, fun _ => by assumption⟩
    · cases h with
      | @bvar _ _ i b hi hb =>
        cases hp
        by_cases hbd : b < d + j
        · have ⟨w, hw, hwv⟩ := hs.bound ⟨i, by omega⟩ (by simp; omega) (by simp; omega)
          rw [ite_eq_left hbd, Expr.subst, hw]
          exact .bvar (by simp at hwv; omega) hbd
        · have := hσ.size
          have := hσ.le
          let v : Fin m := ⟨i, by omega⟩
          rw [ite_eq_right hbd, ite_eq_left (by omega), Expr.subst,
            show (⟨i, by omega⟩ : Fin (m + j)) = v.castAdd j from rfl, Subst.liftN_castAdd,
            hσ.here v (by simp [v]; omega), Expr.wkN_eq_rename, Expr.rename_rename]
          exact ha.rename _ (Nat.zero_le _) (by have := ha.fvarRange_le; omega)
            ⟨fun _ _ => rfl, fun v hv => absurd v.isLt (by omega)⟩
      | @fvar _ _ i hi =>
        cases hp
        have ⟨w, hw, hwv⟩ := hs.free ⟨i, by omega⟩ hi
        simpa [hw, show w = ⟨i, by omega⟩ by ext; simpa using hwv] using .fvar (by omega)
      | _ => simp at hp
  simpa [FExpr.instAt, FExpr.replace, ← Level.param.eq_def] using
    hb.rewriteLiftN (under := Nat.succ) (pre := FExpr.instAtStep fa) (d := d) (k₂ := d)
      (level := id) (υ := RawLevel.param) σ (fun h => by simpa using h)
      (by intro d i; constructor <;> rw [FExpr.instAtStep] <;> split <;> simp)
      (by simpa [Nat.succ_iterate, ← Level.param.eq_def] using @hpre)

theorem FExpr.Denotes.inst {n : Nat} {fb fa : FExpr} {b : Expr ζ ℓ (n + 1)} {a : Expr ζ ℓ n} :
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
        simp only [Subst.extend_last, Fin.castLE_rfl]
        exact (Expr.rename_id a).symm
      bound v hv := absurd v.isLt (by omega) }

theorem FExpr.Denotes.instFVarAt {m p d : Nat} {fb : FExpr} {b : Expr ζ ℓ m}
    (hm : p + d + 1 = m := by omega) :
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
        apply congrArg Expr.var
        exact Fin.ext hv
      bound v _ := ⟨v, rfl, rfl⟩ }

theorem FExpr.Denotes.openBVars {m k base : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hm : base + k = m := by omega) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E 0 (FExpr.openBVars base fe k) e := by
  intro h
  induction k generalizing base fe with
  | zero => exact h
  | succ k ih => exact ih (by omega) h.instFVarAt

private theorem FExpr.Denotes.closeAt {m d k base : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hm : base + k + d = m := by omega) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + k) (FExpr.replace (FExpr.closeStep base k) d fe) e := by
  intro h
  have hpre (j : Nat) {fe r : FExpr} {e : Expr ζ ℓ (m + j)}
      (hden : FExpr.Denotes E (d + j) fe e) (hp : FExpr.closeStep base k (d + j) fe = some r) :
      FExpr.Denotes E (d + k + j) r e := by
    by_cases hfree : fe.fvarRange ≤ base
    · simp [FExpr.closeStep, hfree] at hp
      subst r
      simpa using hden.rename Ren.id (show d + j ≤ d + k + j by omega) (by omega)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [FExpr.closeStep, ite_eq_right hfree] at hp
    cases hden with
    | @fvar _ _ i hi =>
      have hlo : base ≤ i := by simp at hfree; omega
      have hhi : i < base + k := by omega
      simp only [hlo, hhi, and_self, ↓reduceIte, Option.some.injEq] at hp
      subst r
      exact .bvar (by omega) (by omega)
    | _ => simp at hp
  simpa [FExpr.replace, ← Level.param.eq_def] using h.rewriteLiftN
    (under := Nat.succ) (pre := FExpr.closeStep base k) (level := id) (υ := RawLevel.param)
    (d := d) (k₂ := d + k) Subst.id (fun h => by simpa using h)
    (by intro d i; simp [FExpr.closeStep]; split <;> simp)
    (by simpa [Nat.succ_iterate, ← Level.param.eq_def] using @hpre)

@[denotation_rule] theorem FExpr.Denotes.abstractAt {m d x : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hx : x + d + 1 = m := by omega) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + 1) (FExpr.abstractAt x d fe) e := by
  intro h
  have he : FExpr.abstractAtStep x = FExpr.closeStep x 1 := by
    funext d fe
    simp [FExpr.abstractAtStep, FExpr.closeStep, le_antisymm_iff, and_comm]
  rw [FExpr.abstractAt, he]
  exact h.closeAt

theorem FExpr.Denotes.closeFVars {m k base : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hm : base + k = m) :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E k (fe.closeFVars base k) e := by
  intro h
  by_cases hk : k = 0
  · simpa [FExpr.closeFVars, hk] using h
  · simpa [FExpr.closeFVars, hk] using h.closeAt hm

theorem FExpr.Denotes.instL {n k : Nat} {fe : FExpr} {e : Expr ζ ℓ n} {us : Array FLevel}
    {σ : Param ℓ → RawLevel ℓ'} (hus : us.size = ℓ) :
    FExpr.Denotes E k fe e →
    (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (σ i)) →
    FExpr.Denotes E k fe{us} e{fun p : Param ℓ => (⟦σ p⟧ : Level ℓ')} := by
  intro h hus'
  simpa using! h.rewriteLiftN (under := id) (d := ()) (k₂ := k)
    (pre := FExpr.instLStep) (level := (·{us})) (υ := σ) Subst.id (fun h => h.inst hus hus')
    (by intro d i; simp [FExpr.instLStep])
    (by
      intro j fe r e h hp
      rw [Subst.liftN_id, Expr.subst_id]
      cases h with simp [FExpr.instLStep] at hp
      | bvar hi hj => cases hp; exact .bvar hi hj
      | fvar hi => cases hp; exact .fvar hi)

theorem FExpr.Denotes.levelFree {n k : Nat} {fe : FExpr} {e : Expr ζ 0 n} (ℓ : Nat) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k fe (e{fun p : Param 0 => (p.elim0 : Level ℓ)} : Expr ζ ℓ n) := by
  intro h
  let υ : Param 0 → RawLevel ℓ := Fin.elim0
  have hυ : (fun p => (⟦υ p⟧ : Level ℓ)) = Fin.elim0 := funext fun p => p.elim0
  simpa [hυ] using h.instL (us := #[]) (σ := υ) rfl (fun p => p.elim0)

structure ArgsDenote {ζ : Sigs} (E : Env ζ) (args : Array FExpr) {m n : Nat} (σ : Subst ζ ℓ m n) :
    Prop where
  size : args.size = m
  denotes : ∀ v : Fin m, FExpr.Denotes E 0 (args[v.val]'(size.symm ▸ v.isLt)) (σ v)

namespace ArgsDenote

variable {n m : Nat} {args : Array FExpr} {σ : Subst ζ ℓ m n}

theorem ofFn {xs : Fin m → FExpr} :
    (∀ i, FExpr.Denotes E 0 (xs i) (σ i)) →
    ArgsDenote E (Array.ofFn xs) σ :=
  fun h => ⟨Array.size_ofFn, fun i => by simpa using h i⟩

theorem map {ζ' : Sigs} {E' : Env ζ'} (pre : Env.Prefix E E') :
    ArgsDenote E args σ →
    ArgsDenote E' args (σ.map pre.sigs) :=
  fun h => ⟨h.size, fun i => (h.denotes i).map pre⟩

theorem wk :
    ArgsDenote E args σ →
    ArgsDenote E args fun v => (σ v).wk :=
  fun h => ⟨h.size, fun v => (h.denotes v).wk⟩

theorem wkN (k : Nat) :
    ArgsDenote E args σ →
    ArgsDenote E args (σ.comp (Subst.wkN k)) :=
  fun h => ⟨h.size, fun v => by
    have hv := (h.denotes v).wkN k
    rw [Expr.wkN_eq_subst] at hv
    exact hv⟩

theorem append {m₂ : Nat} {args₂ : Array FExpr} {σ₂ : Subst ζ ℓ m₂ n}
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
  denotes v := by simpa using .fvar (k := 0) (v.natAdd n).isLt

theorem params {nparams n : Nat} (h : nparams ≤ n := by omega) :
    ArgsDenote (ℓ := ℓ) E (FExpr.fvars 0 nparams)
      (fun p : Fin nparams => .var (p.castLE h)) where
  size := by simp
  denotes v := by simpa using .fvar (v.castLE h).isLt

theorem liftN (k : Nat) :
    ArgsDenote E args σ →
    ArgsDenote E (args ++ FExpr.fvars n k) (σ.liftN k) := by
  intro h
  rw [Subst.liftN_eq_append]
  exact (h.wkN k).append (fvars n k)

theorem push {fx : FExpr} {x : Expr ζ ℓ n} :
    ArgsDenote E args σ →
    FExpr.Denotes E 0 fx x →
    ArgsDenote E (args.push fx) (σ.extend x) := by
  intro hσ hx
  have hs := hσ.size
  exact ⟨by simp [hs], fun i => by
    cases i using Fin.lastCases with
    | last => simpa [← hs] using hx
    | cast i =>
      rw [Subst.extend_castSucc, Array.getElem_push_lt (by simp [hs])]
      exact hσ.denotes i⟩

theorem lift :
    ArgsDenote E args σ →
    ArgsDenote E (args.push (.fvar n)) σ.lift :=
  fun h => h.wk.push (.fvar (by simp))

theorem extract (h : ArgsDenote E args σ) (j : Nat) (hj : j ≤ m := by omega) :
    ArgsDenote E (args.extract 0 j) fun v : Fin j => σ (v.castLE hj) where
  size := by simp [h.size]; omega
  denotes v := by simpa using h.denotes (v.castLE hj)

end ArgsDenote

namespace FExpr.Denotes

@[denotation_rule] theorem instMany {n k : Nat} {ft : FExpr} {e : Expr ζ ℓ (n + k)}
    {args : Array FExpr} {σ : Subst ζ ℓ k n} (hargs : ArgsDenote E args σ) :
    FExpr.Denotes E k ft e →
    FExpr.Denotes E 0 (ft.instMany args.toList) (e.subst (Fin.append Subst.id σ)) := by
  have hinst (as : List FExpr) {ft : FExpr} {e : Expr ζ ℓ (n + as.length)}
      {σ : Subst ζ ℓ as.length n}
      (ha : ∀ i : Fin as.length, FExpr.Denotes E 0 as[i.val] (σ i))
      (hb : FExpr.Denotes E as.length ft e) :
      FExpr.Denotes E 0 (FExpr.instManyAt 0 ft as) (e.subst (Fin.append Subst.id σ)) := by
    induction as generalizing ft with
    | nil => simpa [FExpr.instManyAt] using hb
    | cons a as ih =>
      let τ : Subst ζ ℓ (n + (as.length + 1)) (n + as.length) :=
        Fin.append (Subst.wkN as.length)
          (Fin.cons ((σ 0).wkN as.length) fun i => .var (i.natAdd n))
      have hτ : Subst.Instantiates n as.length (σ 0) τ := {
        size := rfl
        le := le_rfl
        scope := by omega
        free v hv := by
          cases v using Fin.addCases with
          | left i => exact ⟨i.castAdd _, by simp [τ, Subst.wkN], rfl⟩
          | right i => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_right _ _))
        here v hv := by
          cases v using Fin.addCases with
          | left i =>
            have := i.isLt
            simp at hv
            omega
          | right i =>
            have hi : i = 0 := Fin.ext (by simp at hv; omega)
            subst i
            simp [τ, Expr.wkN_eq_rename, Ren.wkN, Fin.castAdd]
        bound v hv := by
          cases v using Fin.addCases with
          | left i =>
            have := i.isLt
            simp at hv
            omega
          | right i =>
            cases i using Fin.cases with
            | zero => simp at hv
            | succ i => exact ⟨i.natAdd n, by simp [τ], by simp; omega⟩
      }
      have hc : τ.comp (Fin.append Subst.id (fun i => σ i.succ)) = Fin.append Subst.id σ := by
        funext v
        cases v using Fin.addCases with
        | left i => simp [τ, Subst.wkN, Subst.id, Expr.subst]
        | right i =>
          cases i using Fin.cases with
          | zero =>
            have hpre : Subst.precomp (Fin.append Subst.id (fun i => σ i.succ))
              (Fin.castAdd as.length) =
                (Subst.id : Subst ζ ℓ n n) := by
              funext j
              exact Fin.append_left _ _ j
            simp [τ, Expr.wkN_eq_rename, Ren.wkN, hpre]
          | succ i => simp [τ, Expr.subst]
      have hd : FExpr.Denotes E 0 a (σ 0) := by simpa using ha 0
      have hp := ih (fun i => by simpa using ha i.succ) (hd.instAt hb τ rfl hτ)
      rw [Expr.subst_subst, hc] at hp
      exact hp
  have hlen : args.toList.length = k := hargs.size
  intro h
  cases hlen
  exact hinst _ (fun i => hargs.denotes i) h

@[denotation_rule] theorem instFVars {m n : Nat} {ft : FExpr} {e : Expr ζ ℓ m} {args : Array FExpr}
    {σ : Subst ζ ℓ m n} :
    FExpr.Denotes E 0 ft e →
    ArgsDenote E args σ →
    FExpr.Denotes E 0 (ft.instFVars args) (e.subst σ) := by
  intro h hargs
  have hpre (k : Nat) {fe r : FExpr} {e : Expr ζ ℓ (m + k)}
      (hd : FExpr.Denotes E k fe e) (hp : FExpr.instFVarsStep args () fe = some r) :
      FExpr.Denotes E k r (e.subst (σ.liftN k)) := by
    cases hd with simp [FExpr.instFVarsStep] at hp
    | @bvar _ _ i j hi hj =>
      subst r
      let v : Fin k := ⟨i - m, by omega⟩
      have hv : (⟨i, by omega⟩ : Fin (m + k)) = v.natAdd m := Fin.ext (by simp [v]; omega)
      rw [Expr.subst, hv, Subst.liftN_var]
      exact .bvar (by simp [v]; omega) hj
    | @fvar _ _ i hi =>
      subst r
      let v : Fin m := ⟨i, by omega⟩
      rw [Expr.subst, show (⟨i, by omega⟩ : Fin (m + k)) = v.castAdd k from rfl,
        Subst.liftN_castAdd]
      simpa [getElem?_pos args i (hargs.size.symm ▸ v.isLt)] using (hargs.denotes v).wkNOpen k
  simpa [FExpr.instFVars, ← Level.param.eq_def] using h.rewriteLiftN (under := id) (d := ())
    (pre := FExpr.instFVarsStep args) (level := id) (υ := RawLevel.param) (k₂ := 0) σ
    (fun h => by simpa using h) (by intro d i; simp [FExpr.instFVarsStep])
    (by simpa [← Level.param.eq_def] using @hpre)

theorem appsFin {n : Nat} {ff : FExpr} {f : Expr ζ ℓ n} (hf : FExpr.Denotes E 0 ff f)
    (k : Nat) (fg : Fin k → FExpr) (g : Fin k → Expr ζ ℓ n)
    (hg : ∀ i, FExpr.Denotes E 0 (fg i) (g i)) :
    FExpr.Denotes E 0 (Fin.foldl k (fun e i => .app e (fg i)) ff) (f.apps g) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Fin.foldl_succ_last, Expr.apps_last]
    exact .app (ih _ _ fun i => hg i.castSucc) (hg (Fin.last k))

theorem apps {n k : Nat} {ff : FExpr} {f : Expr ζ ℓ n} {args : Array FExpr}
    (hargs : args.size = k) {args' : Fin k → Expr ζ ℓ n} :
    FExpr.Denotes E 0 ff f →
    (∀ i : Fin k, FExpr.Denotes E 0 (args[i.val]'(hargs.symm ▸ i.isLt)) (args' i)) →
    FExpr.Denotes E 0 (ff.apps args) (f.apps args') := by
  intro hf hargs'
  subst hargs
  exact hf.appsFin _ _ _ hargs'

end FExpr.Denotes

theorem FExpr.Denotes.unique {n k : Nat} {fe : FExpr} {e₁ e₂ : Expr ζ ℓ n} :
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    e₁ = e₂ := by
  intro h₁ h₂
  induction h₁ with
  | bvar => cases h₂; exact congrArg Expr.var (Fin.ext (by simp; omega))
  | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    cases h₂ with
    | recr _ _ _ _ _ _ _ _ _ _ _ hps _ has _ _ hpreds _ hsecs hms hmins hq₂ his hmaj =>
      align_denotations
      cases funext fun i => ihms i (hms i)
      cases funext fun i => ihmins i (hmins i)
      obtain ⟨rfl, rfl, rfl⟩ := hq.unique hq₂
      congr 1 <;> funext <;> solve_by_elim only [*]
  | _ =>
    cases h₂
    align_denotations
    congr 1 <;> funext <;> solve_by_elim only [*]

theorem ArgsDenote.unique {m n : Nat} {args : Array FExpr} {σ₁ σ₂ : Subst ζ ℓ m n} :
    ArgsDenote E args σ₁ →
    ArgsDenote E args σ₂ →
    σ₁ = σ₂ :=
  fun h₁ h₂ => funext fun i => (h₁.denotes i).unique (h₂.denotes i)

theorem FExpr.Denotes.strengthen {n : Nat} {fe : FExpr} {e : Expr ζ ℓ (n + 1)}
    (hr : fe.fvarRange ≤ n) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E 0 fe e →
    ∃ e₀ : Expr ζ ℓ n, FExpr.Denotes E 0 fe e₀ := by
  intro h
  have h₁ := h.bindUnused.inst
    (.sort FLevel.Denotes.zero : FExpr.Denotes E 0 (.sort .zero) (.sort ⟦.zero⟧ : Expr ζ ℓ n))
  rw [FExpr.instAt_of_closed _ 0 ⟨by omega, by rw [hc]; decide⟩] at h₁
  exact ⟨_, h₁⟩

theorem FExpr.Denotes.unbind {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hk : k ≤ m) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E 0 fe e := by
  intro h
  induction k with
  | zero => exact h
  | succ k ih =>
    have h₁ := h.instFVarAt (p := m - k - 1)
    rw [FExpr.instAt_of_closed _ k ⟨by omega, by rw [hc]; decide⟩] at h₁
    exact ih (by omega) h₁

theorem FExpr.Denotes.strengthenN {n k : Nat} {fe : FExpr} {e : Expr ζ ℓ (n + k)}
    (hr : fe.fvarRange ≤ n) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E 0 fe e →
    ∃ e₀ : Expr ζ ℓ n, FExpr.Denotes E 0 fe e₀ := by
  intro h
  induction k with
  | zero => exact ⟨_, h⟩
  | succ k ih =>
    have ⟨_, h₀⟩ := h.strengthen (n := n + k) (by omega) hc
    exact ih h₀

end Metalean.Checker.UnsafeFast

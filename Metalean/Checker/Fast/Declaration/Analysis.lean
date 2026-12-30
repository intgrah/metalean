/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.FEnv
public import Std.WP

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Export (Source ExprRef)
open Std.WP

set_option experimental.vcgen true

def FRule.forwards (s : Source) (common : Nat) (xs : Array ExprRef) (r : FRule) :
    Option Bool := do
  let x ← xs[r.minor]?
  let index := common - 1 - r.minor
  if r.hypotheses.isEmpty then
    if let .bvar i := (← s.view x).val then return i == index
  let (n, b) ← s.lambdas x
  unless n == r.nfields + r.hypotheses.size do return false
  let (.bvar i, args) ← s.spine b | return false
  unless i == index + n && args.size == r.nfields do return false
  for hj : j in [:args.size] do
    let .bvar k := (← s.view args[j]).val | return false
    if k != n - 1 - j then return false
  return true

def FDefinition.analyze (F : FEnv) (v : ExprRef) : Option FDefinition := do
  let (n, b) ← F.source.lambdas v
  let d : FDefinition := ⟨v, n, b, .unknown, .none⟩
  let (.const name _, xs) ← F.source.spine b | return d
  let p ← F.lookup name
  let c ← F.get? p
  let mut direct := FDefinition.Direct.none
  match c.entry with
  | .ctor q nf =>
    let np := (← F.inductive? q).numParams
    if xs.size == nf + np then direct := .ctor q (xs.extract np xs.size)
  | .def h _ =>
    if let .recr i k := h.direct then
      if xs.size == h.lambdas then direct := .cases i (← xs[k]?) xs
    if h.scrutiny == .constant then return { d with direct, scrutiny := .constant }
  | .recr i =>
    let r ← F.recursors[i]?
    if xs.size == r.common + r.numIndices + 1 then
      if let .bvar j := (← F.source.view (← xs.back?)).val then
        if j < n then
          let k := n - 1 - j
          if !r.k && n ≥ r.common then
            if ← r.rules.allM (FRule.forwards F.source r.common xs) then direct := .recr i k
          return { d with direct, scrutiny := .argument k }
  | _ => pure ()
  if n > 0 then
    if ← xs.allM fun x => do
        return (← F.source.view x).val matches
          .const .. | .sort _ | .natLit _ | .stringLit _ | .byteArrayLit _ then
      return { d with direct, scrutiny := .constant }
  return { d with direct }

@[local spec low] theorem option_spec {α : Type} (x : Option α) (post : α → Prop) :
    ⦃ ∀ a, x = some a → post a ⦄ x ⦃ post; fun _ => True ⦄ := by
  constructor
  rw [Option.wp_apply_eq]
  cases x with
  | some a => exact fun h => h a rfl
  | none => exact fun _ => trivial

judgement FRule.Forward (s : Source) (common : Nat) (xs : Array ExprRef) : FRule → Prop where

  xs[r.minor]? = some x
  r.hypotheses.isEmpty
  s.view x = some ⟨.bvar (common - 1 - r.minor), trivial⟩
  ──────────────────── var {r : FRule} {x}
  FRule.Forward s common xs r

  xs[r.minor]? = some x
  s.lambdas x = some (n, b)
  n = r.nfields + r.hypotheses.size
  s.spine b = some (.bvar (common - 1 - r.minor + n), args)
  args.size = r.nfields
  ∀ j : Fin args.size, s.view args[j] = some ⟨.bvar (n - 1 - j.val), trivial⟩
  ──────────────────── lam {r : FRule} {x n b} {args : Array ExprRef}
  FRule.Forward s common xs r

theorem FRule.forwards_spec (s : Source) (common : Nat) (xs : Array ExprRef) (r : FRule) :
    ⦃ True ⦄ forwards s common xs r ⦃ fun b => b = true → Forward s common xs r;
      fun _ => True ⦄ := by
  let inv (n : Nat) (args : Array ExprRef) := fun (pref _ : List Nat) (_ : Unit) =>
    ∀ j ∈ pref, ∀ hj : j < args.size, s.view args[j] = some ⟨.bvar (n - 1 - j), trivial⟩
  unfold forwards
  vcgen
  case inv1 ys _ _ | inv2 ys _ _ => exact inv n ys
  case vc1 hx he _ hv _ hi hk =>
    refine .var hx he (hv.trans (congrArg some (Subtype.ext ?_)))
    exact hi.trans (congrArg Export.ExprNode.bvar (eq_of_beq hk))
  case vc2 | vc5 => simp [inv]
  case vc3 h _ hv _ hi he | vc6 h _ hv _ hi he =>
    intro j hj hl
    rcases List.mem_append.mp hj with hj | hj
    · exact h _ hj hl
    cases List.mem_singleton.mp hj
    exact hv.trans (congrArg some (Subtype.ext (hi.trans (by simp_all))))
  case vc4 hx _ _ _ _ _ _ hl hn hs _ _ he hm _ h | vc7 hx _ hl hn hs _ _ he hm _ h =>
    have ⟨hh, ha⟩ := Bool.and_eq_true _ _ |>.mp hm
    refine .lam hx hl (eq_of_beq hn) (hs.trans (congrArg some he) |>.trans ?_) (eq_of_beq ha) ?_
    · rw [eq_of_beq hh]
    intro j
    exact h j.val (by simp) j.isLt

theorem FRule.Forward.mono {s₁ s₂ : Source} {common : Nat} {xs : Array ExprRef} {r : FRule}
    (h : Forward s₁ common xs r) (hs : s₂.Extends s₁) : Forward s₂ common xs r := by
  cases h with
  | var hx he hv => exact .var hx he (hs.view hv)
  | lam hx hl hn hf ha hv =>
    exact .lam hx (hs.lambdas hl) hn (hs.spine hf) ha fun j => hs.view (hv j)

theorem FRule.forward_of_all {s : Source} {common : Nat} {xs : Array ExprRef} {rs : Array FRule}
    (h : rs.allM (forwards s common xs) = some true) : ∀ r ∈ rs, Forward s common xs r := by
  rw [← Array.allM_toList] at h
  simp only [Array.mem_def]
  generalize rs.toList = ys at h ⊢
  induction ys with
  | nil => simp
  | cons r ys ih =>
    have ⟨hr, hs⟩ : forwards s common xs r = some true ∧
        ys.allM (forwards s common xs) = some true := by
      simpa [Option.bind_eq_some_iff] using h
    have hv := (forwards_spec s common xs r).le_wp trivial
    rw [Option.wp_apply_eq, hr] at hv
    exact List.forall_mem_cons.mpr ⟨hv rfl, ih hs⟩

judgement FDefinition.Direct.Valid (F : FEnv) (n : Nat) (b : ExprRef) :
    FDefinition.Direct → Prop where

  ──────────────────── none
  FDefinition.Direct.Valid F n b .none

  F.source.spine b = some (.const name ls, xs)
  F.lookup name = some p
  F.get? p = some c
  c.entry = .ctor q nf
  F.inductive? q = some I
  xs.size = nf + I.numParams
  ──────────────────── ctor {name ls} {xs : Array ExprRef} {p c q nf I}
  FDefinition.Direct.Valid F n b (.ctor q (xs.extract I.numParams xs.size))

  F.source.spine b = some (.const name ls, xs)
  F.lookup name = some p
  F.get? p = some c
  c.entry = .recr i
  F.recursors[i]? = some r
  xs.size = r.common + r.numIndices + 1
  xs.back? = some x
  F.source.view x = some ⟨.bvar j, trivial⟩
  j < n
  r.k = false
  r.common ≤ n
  ∀ rule ∈ r.rules, FRule.Forward F.source r.common xs rule
  ──────────────────── recr {name ls} {xs : Array ExprRef} {p c i r x j}
  FDefinition.Direct.Valid F n b (.recr i (n - 1 - j))

  F.source.spine b = some (.const name ls, xs)
  F.lookup name = some p
  F.get? p = some c
  c.entry = .def d hints
  d.direct = .recr i k
  xs.size = d.lambdas
  xs[k]? = some x
  ──────────────────── cases {name ls} {xs : Array ExprRef} {p c d hints i k x}
  FDefinition.Direct.Valid F n b (.cases i x xs)

structure FDefinition.Valid (F : FEnv) (d : FDefinition) : Prop where
  lambdas : F.source.lambdas d.value = some (d.lambdas, d.body)
  direct : d.direct.Valid F d.lambdas d.body

theorem FDefinition.Valid.mono {F G : FEnv} {d : FDefinition} (h : d.Valid F) (he : G.Extends F) :
    d.Valid G := by
  refine ⟨he.source.lambdas h.lambdas, ?_⟩
  have hv := h.direct
  generalize d.direct = v at hv ⊢
  cases hv with
  | none => exact .none
  | ctor hf hp hc hen hi hs =>
    exact .ctor (he.source.spine hf) (he.lookup _ _ hp) (he.get _ _ hc) hen
      (he.inductive? hi) hs
  | recr hf hp hc hen hr hs hx hj hl hk hn ha =>
    exact .recr (he.source.spine hf) (he.lookup _ _ hp) (he.get _ _ hc) hen
      (he.recursors _ _ hr) hs hx (he.source.view hj) hl hk hn fun r h => (ha r h).mono he.source
  | cases hf hp hc hen hd hs hx =>
    exact .cases (he.source.spine hf) (he.lookup _ _ hp) (he.get _ _ hc) hen hd hs hx

theorem FDefinition.analyze_spec (F : FEnv) (v : ExprRef) :
    ⦃ True ⦄ analyze F v ⦃ fun d => d.value = v ∧ Valid F d; fun _ => True ⦄ := by
  unfold analyze
  vcgen
  all_goals refine ⟨by assumption, ?_⟩
  all_goals try exact .none
  case vc1 hf _ _ _ he hp hc _ _ h _ hi hs _ _ _ _ |
      vc2 hf _ _ _ he hp hc _ _ h _ hi hs _ _ _ _ | vc3 hf _ _ _ he hp hc _ _ h _ hi hs _ =>
    exact .ctor (hf.trans (congrArg some he)) hp hc h hi (eq_of_beq hs)
  case vc7 hf _ _ _ he hp hc _ _ h _ _ hd hs _ hx _ |
      vc8 hf _ _ _ he hp hc _ _ h _ _ hd hs _ hx _ _ _ _ _ |
      vc9 hf _ _ _ he hp hc _ _ h _ _ hd hs _ hx _ _ _ _ _ |
      vc10 hf _ _ _ he hp hc _ _ h _ _ hd hs _ hx _ _ =>
    exact .cases (hf.trans (congrArg some he)) hp hc h hd (eq_of_beq hs) hx
  case vc19 hf _ _ _ he hp hc _ h hr hs _ hx _ hv _ hj hl hk _ ha hb =>
    have ⟨hk, hn⟩ := Bool.and_eq_true _ _ |>.mp hk
    exact .recr (hf.trans (congrArg some he)) hp hc h hr (eq_of_beq hs) hx
      (hv.trans (congrArg some (Subtype.ext hj))) hl (by simpa using hk) (of_decide_eq_true hn)
      (FRule.forward_of_all (ha.trans (congrArg some hb)))

theorem FDefinition.analyze_valid {F : FEnv} {v : ExprRef} {d : FDefinition}
    (h : analyze F v = some d) : d.value = v ∧ d.Valid F := by
  have hv := (analyze_spec F v).le_wp trivial
  rwa [Option.wp_apply_eq, h] at hv

theorem FDefinition.analyze_value {F : FEnv} {v : ExprRef} {d : FDefinition}
    (h : analyze F v = some d) : d.value = v :=
  (analyze_valid h).1

end Metalean.Checker.Fast

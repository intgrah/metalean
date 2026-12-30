/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Algorithm
public import Metalean.Checker.Fast.Declaration.Inductive.Family

import Metalean.Checker.Fast.Arena.Preservation
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP
open Export (ExprRef)

set_option experimental.vcgen true

section

variable (F : FEnv)

def checkRule (common ctor nfields : Nat) (rhs : ExprRef) : Option FRule := do
  let (n, b) ← F.source.lambdas rhs
  guard (n == common + nfields)
  let (.bvar j, xs) ← F.source.spine b | none
  guard (j < n && nfields ≤ xs.size)
  let minor := n - 1 - j
  guard (minor < common)
  for i in [:nfields] do
    let .bvar k := (← F.source.view (← xs[i]?)).val | none
    guard (k == nfields - 1 - i)
  return ⟨ctor, nfields, rhs, minor, xs.extract nfields xs.size⟩

def FEnv.addRecursor (r : ERecursor ExprRef) : Option FEnv := do
  let common := r.numParams + r.numMotives + r.numMinors
  let rules ← r.rules.toArray.mapM fun q => do
    checkRule F common (← F.lookup q.ctor) q.nfields q.rhs
  let recursor : FRecursor :=
    ⟨r.levelParams, r.numParams, r.numMotives, r.numMinors, r.numIndices, rules, r.k⟩
  let H ← F.push ⟨r.name, r.levelParams, r.type, .recr F.recursors.size⟩
  return { H with recursors := F.recursors.push recursor false }

def checkRecursor (r₁ : ERecursor) (r₂ : ERecursor ExprRef) : CheckM Unit := do
  guard (r₁.name == r₂.name && r₁.levelParams == r₂.levelParams && !r₂.isUnsafe &&
    r₁.all == r₂.all && r₁.k == r₂.k && r₁.numParams == r₂.numParams &&
    r₁.numMotives == r₂.numMotives && r₁.numMinors == r₂.numMinors &&
    r₁.numIndices == r₂.numIndices && r₁.rules.length == r₂.rules.length)
  let tr := translateClosed F r₂.levelParams #[] #[]
  let t ← translateGenerated F r₁.levelParams r₁.type
  guard (t == (← tr r₂.type))
  let common := r₁.numParams + r₁.numMotives + r₁.numMinors
  for x in r₁.rules, y in r₂.rules do
    guard (x.ctor == y.ctor && x.nfields == y.nfields)
    let rhs ← translateGenerated F r₁.levelParams x.rhs
    guard (rhs == (← tr y.rhs))
    let (n, _) ← lambdas rhs
    guard (n == common + x.nfields)

def checkRecursors (rs : List (ERecursor ExprRef)) (generated : Array ERecursor) :
    CheckM Unit := do
  let mut supplied := Std.HashMap.ofList (rs.map fun r => (r.name, r))
  for e in generated do
    checkRecursor F e (← supplied[e.name]?)
    supplied := supplied.erase e.name
  guard supplied.isEmpty

end

section

attribute [local spec low] option_spec

theorem checkRule_spec (F : FEnv) (common ctor nfields : Nat) (rhs : ExprRef) :
    ⦃ True ⦄ checkRule F common ctor nfields rhs
    ⦃ fun r => r.ctor = ctor ∧ r.nfields = nfields ∧ r.rhs = rhs ∧
      r.Valid F.source common; fun _ => True ⦄ := by
  let inv (xs : Array ExprRef) := fun (pref _ : List Nat) (_ : Unit) =>
    ∀ j ∈ pref, ∃ x, xs[j]? = some x ∧
      F.source.view x = some ⟨.bvar (nfields - 1 - j), trivial⟩
  unfold checkRule
  vcgen
  case inv1 ys _ _ _ _ _ => exact inv ys
  all_goals try contradiction
  case vc1 => simp [inv]
  case vc2 hl _ hn hs j xs he _ hg _ hm _ ha =>
    have hg : j < n ∧ nfields ≤ xs.size := by simpa [guard] using hg
    have hn : n = common + nfields := by simpa [guard] using hn
    have hm : minor < common := by simpa [guard] using hm
    have ht : n - 1 - (n - 1 - j) = j := by omega
    refine ⟨hm, b, xs, ?_, ?_, hg.2, rfl, ?_⟩
    · rwa [← hn]
    · rw [← hn, ht]
      exact hs.trans (congrArg some he)
    intro k hk
    exact ha k (by simpa using hk)
  case vc3 cur _ _ _ h x hx _ hv k he _ hg =>
    have hg : k = nfields - 1 - cur := by simpa [guard] using hg
    refine List.forall_mem_append.mpr ⟨h, List.forall_mem_singleton.mpr ?_⟩
    exact ⟨x, hx, hv.trans (congrArg some (Subtype.ext (he.trans (congrArg _ hg))))⟩

structure FRule.Checked (F : FEnv) (common : Nat) (e : ERecursorRule ExprRef) (r : FRule) :
    Prop where
  ctor : F.lookup e.ctor = some r.ctor
  nfields : r.nfields = e.nfields
  rhs : r.rhs = e.rhs
  valid : r.Valid F.source common

structure FRecursor.Checked (F : FEnv) (e : ERecursor ExprRef) (r : FRecursor) : Prop where
  levelParams : r.levelParams = e.levelParams
  numParams : r.numParams = e.numParams
  numMotives : r.numMotives = e.numMotives
  numMinors : r.numMinors = e.numMinors
  numIndices : r.numIndices = e.numIndices
  k : r.k = e.k
  rules : List.Forall₂ (FRule.Checked F r.common) e.rules r.rules.toList

theorem FEnv.addRecursor_eq_some {F H : FEnv} {e : ERecursor ExprRef}
    (h : F.addRecursor e = some H) :
    ∃ r G, FRecursor.Checked F e r ∧
      F.push ⟨e.name, e.levelParams, e.type, .recr F.recursors.size⟩ = some G ∧
      H = { G with recursors := F.recursors.push r false } := by
  simp only [addRecursor, Array.mapM_eq_mapM_toList, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff, pure, Option.some.injEq]
    at h
  have ⟨_, ⟨rs, hr, rfl⟩, G, hg, he⟩ := h
  refine ⟨_, G, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, hg, he.symm⟩
  simp only [FRecursor.common] at hr ⊢
  refine (List.mapM_eq_some_iff_forall₂.mp hr).imp ?_
  intro x r hx
  have ⟨p, hp, hx⟩ := Option.bind_eq_some_iff.mp hx
  have hv := (checkRule_spec F (e.numParams + e.numMotives + e.numMinors) p x.nfields x.rhs).le_wp
    trivial
  rw [Option.wp_apply_eq, hx] at hv
  have ⟨hc, hn, hb, hv⟩ := hv
  exact ⟨hc.symm ▸ hp, hn, hb, hv⟩

def FEnv.SameExpr (F : FEnv) (lps : List Lean.Name) (e : EExpr) (i : ExprRef) : Prop :=
  ∀ {ζ : Sigs} {D : Interpretation ζ} {n : Nat} {t : Expr ζ lps.length n},
    F.Generates D lps e t → ∃ v : Expr ζ lps.length 0, F.Reads D lps i v ∧ t = v.wkClosed

def FEnv.SameRule (F : FEnv) (lps : List Lean.Name) (x : ERecursorRule)
    (y : ERecursorRule ExprRef) : Prop :=
  x.ctor = y.ctor ∧ x.nfields = y.nfields ∧ F.SameExpr lps x.rhs y.rhs

structure FEnv.SameRecursor (F : FEnv) (r₁ : ERecursor) (r₂ : ERecursor ExprRef) : Prop where
  name : r₁.name = r₂.name
  levels : r₁.levelParams = r₂.levelParams
  safe : r₂.isUnsafe = false
  family : r₁.all = r₂.all
  k : r₁.k = r₂.k
  numParams : r₁.numParams = r₂.numParams
  numMotives : r₁.numMotives = r₂.numMotives
  numMinors : r₁.numMinors = r₂.numMinors
  numIndices : r₁.numIndices = r₂.numIndices
  type : F.SameExpr r₁.levelParams r₁.type r₂.type
  rules : List.Forall₂ (F.SameRule r₁.levelParams) r₁.rules r₂.rules

private theorem Translation.Valid.sameExpr {F : FEnv} {s : Caches} {a : LocalArena}
    {lps₁ lps₂ : List Lean.Name} {e : EExpr} {i : ExprRef} {x y : ExprId} {m : UInt64} {p : Bool}
    (h : Translation.Valid F s.arena lps₂ #[] #[] 0 i ⟨y, m, p⟩) (hl : lps₁ = lps₂)
    (ha : s.arena.Extends a) (ht : x == y)
    {d : Info} (hi : s.arena.info y = some d) (hz : d.loose = 0)
    (hd : ∀ {ζ : Sigs} {D : Interpretation ζ} {n : Nat} {t : Expr ζ lps₁.length n},
      F.Generates D lps₁ e t → ExprId.Denotes a D (fun _ => none) n x t) :
    F.SameExpr lps₁ e i := by
  subst lps₂
  cases eq_of_beq ht
  intro ζ D n t hg
  have ht := (hd hg).mono ha
  have ⟨v, hv, he⟩ := h.read (ρ := fun _ => none) s.arenaWF .id hi hz ht.linked
  refine ⟨v, hv, ht.unique ?_⟩
  have hw := he.wkN n
  rw [Expr.subst_id, Expr.wkN_eq_subst, Expr.subst_closed] at hw
  rwa [Nat.zero_add] at hw

theorem checkRecursor_spec (F : FEnv) (r₁ : ERecursor) (r₂ : ERecursor ExprRef)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      ∀ s', Translation.Extends F s' s → F.SameRecursor r₁ r₂ → post () s' ⦄
    checkRecursor F r₁ r₂
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  rw [checkRecursor, MonadicWP.wp_bind_eq]
  apply (guard_spec _ _).le_wp s
  intro hg
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hg
  have ⟨hname, hl, hsafe, hall, hk, hp', hm, hc, hi, hlen⟩ := hg
  let inv (pref suff : List ERecursorRule) (rest : List (ERecursorRule ExprRef)) (t : Caches) :=
    Translation.Extends F t s ∧ suff.length = rest.length ∧
    ∃ ys, r₂.rules = ys ++ rest ∧ List.Forall₂ (F.SameRule r₁.levelParams) pref ys
  vcgen invariants
  | inv1 => inv
  case vc1 he _ => exact (Translation.Extends.of_caches he hv).valid
  case vc2 he _ _ _ ht _ _ _ _ _ _ _ =>
    exact ⟨ht.trans (.of_caches he hv), hlen, [], rfl, .nil⟩
  case vc3 hd _ _ he _ _ ht _ hu hz ht' rest _ h =>
    have ⟨ha, hn, ys, hr, hs⟩ := h
    refine hp _ ha ⟨hname, hl, hsafe, hall, hk, hp', hm, hc, hi,
      ht.sameExpr hl he.caches.arena ht' hu hz hd, ?_⟩
    cases rest with
    | nil => simpa [hr] using hs
    | cons => simp at hn
  case vc4 rest _ ha hn =>
    cases rest with
    | nil => simp [inv] at ha
    | cons => cases hn
  case vc5 ha _ _ _ _ _ he _ => exact (Translation.Extends.of_caches he ha.1.valid).valid
  case vc6 rest _ ha y _ hn hg _ he hd _ _ he' _ _ ht _ hi hz ht' _ _ _ =>
    have ⟨h, hs, ys, hr, hy⟩ := ha
    cases rest with
    | nil => cases hn
    | cons x xs =>
      change some (x, xs) = _ at hn
      cases hn
      have ⟨hctor, hnf⟩ := (Bool.and_eq_true _ _).mp hg
      exact ⟨he'.trans (.of_caches he h.valid) |>.trans h, Nat.succ.inj hs, ys ++ [y],
        by simp [hr], List.rel_append hy (.cons ⟨eq_of_beq hctor, eq_of_beq hnf,
          ht.sameExpr hl he'.caches.arena ht' hi hz hd⟩ .nil)⟩

end

namespace FRecursor

section

variable {ζ : Sigs}

def Verified (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (generated : Array ERecursor) : Prop :=
  ∀ e ∈ generated, ∀ (x : ERecursor Export.ExprRef) (r : FRecursor) p,
    F.SameRecursor e x → r.Checked F x → F.lookup x.name = some p →
    (∀ rule ∈ r.rules, ∃ v : Expr ζ r.levelParams.length 0, F.Reads D r.levelParams rule.rhs v) ∧
    r.Denotes F D E p

abbrev Certificate (ζ : Sigs) :=
  ∀ e : ERecursor, ∀ ι : IndSig, Fin ι.nsorts →
    Eliminator ζ e.levelParams.length (e.numParams + e.numMotives + e.numMinors) ι → Prop

def Certificate.Valid (C : Certificate ζ) (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (e : ERecursor) (ι : IndSig) (s : Fin ι.nsorts) : Prop :=
  ∃ (R : Eliminator ζ e.levelParams.length (e.numParams + e.numMotives + e.numMinors) ι)
    (Δ : Ctx ζ e.levelParams.length 0
      (e.numParams + e.numMotives + e.numMinors + ι.nindices s + 1))
    (ty : Expr ζ e.levelParams.length 0),
      e.numIndices = ι.nindices s ∧ (e.k → ι.isK) ∧
      F.Generates D e.levelParams e.type ty ∧ E[.nil] ⊢ Δ.lam (term R s) : ty ∧ C e ι s R

def Certificate.Bound (C : Certificate ζ) (F : FEnv) (D : Interpretation ζ)
    (e : ERecursor) : Prop :=
  ∃ ι s R, C e ι s R ∧ ∃ p, F.lookup e.name = some p ∧ D.Declares p (term R s)

def Checks (G : FEnv) (D : Interpretation ζ) (E : Env ζ) (generated : Array ERecursor)
    (action : FEnv → CheckM Unit) : Prop :=
  ∀ {P : Caches → Prop}, Inference G D E P → Conversion G D E P →
  ∀ post : Unit → Caches → Prop,
    ⦃ fun a => P a ∧ ∀ b, P b → b.arena.Extends a.arena → Verified G D E generated → post () b ⦄
    action G
    ⦃ post; fun _ _ => True ⦄

def Ready (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (generated : Array ERecursor)
    (action : FEnv → CheckM Unit) : Prop :=
  ∃ C : Certificate ζ, (∀ e ∈ generated, ∃ ι s, C.Valid F D E e ι s) ∧
    ∀ (G : FEnv) (D' : Interpretation ζ), G.Extends F → D'.Extends le_rfl D → G.Valid D' E →
    (∀ e ∈ generated, C.Bound G D' e) → Checks G D' E generated action

end

section

variable {F G H G' H' : FEnv} {rs : List (ERecursor ExprRef)} {e : ERecursor ExprRef}
  {r : FRecursor} {i p : Nat}

def provisional (e : ERecursor ExprRef) : FRecursor :=
  ⟨e.levelParams, e.numParams, e.numMotives, e.numMinors, e.numIndices, #[], e.k⟩

def install (state : FEnv × FEnv) (e : ERecursor ExprRef) : Option (FEnv × FEnv) := do
  let (G, H) := state
  let H ← H.addRecursor e
  return ({ H with recursors := G.recursors.push (provisional e) false }, H)

def declaration (e : ERecursor ExprRef) (i : Nat) : FConst :=
  ⟨e.name, e.levelParams, e.type, .recr i⟩

structure Installed (F G H : FEnv) (rs : List (ERecursor ExprRef)) : Prop where
  pending : G.Extends F
  final : H.Extends F
  env : G = { F with decls := G.decls, recursors := G.recursors }
  complete : H = { G with recursors := H.recursors }
  size : G.recursors.size = H.recursors.size
  start : F.decls.size ≤ G.decls.size
  distinct : rs.Pairwise fun x y => x.name ≠ y.name
  records : ∀ e ∈ rs, ∃ p i, F.decls.size ≤ p ∧ G.lookup e.name = some p ∧
    G.get? p = some (declaration e i) ∧ G.recursors[i]? = some (provisional e) ∧
    ∃ r, H.recursors[i]? = some r ∧ r.Checked G e
  entries : ∀ p c, G.get? p = some c → F.get? p = some c ∨ ∃ e ∈ rs, G.lookup e.name = some p

theorem Checked.mono (h : r.Checked F e) (hs : G.source.Extends F.source)
    (hl : ∀ n p, F.lookup n = some p → G.lookup n = some p) : r.Checked G e :=
  ⟨h.levelParams, h.numParams, h.numMotives, h.numMinors, h.numIndices, h.k,
    h.rules.imp fun _ _ hv => ⟨hl _ _ hv.ctor, hv.nfields, hv.rhs, hv.valid.mono hs⟩⟩

theorem Installed.get? (h : Installed F G H rs) :
    H.get? p = G.get? p := by
  rw [h.complete]
  rfl

theorem Installed.lookup {n : Lean.Name} (h : Installed F G H rs) :
    H.lookup n = G.lookup n := by
  rw [h.complete]
  rfl

theorem Installed.source (h : Installed F G H rs) : H.source = G.source := by
  rw [h.complete]

private theorem push {c : FConst} (h : F.push c = some G) (r : FRecursor) :
    FEnv.Extends { G with recursors := F.recursors.push r false } F := by
  have he := FEnv.Extends.push h
  refine ⟨he.source, he.names, he.get, he.families, ?_⟩
  intro i x hx
  simp [PArray.getElem?_push, Nat.ne_of_lt (PArray.lt_size_of_getElem? hx), hx]

theorem Installed.install (h : Installed F G H rs)
    (hi : install (G, H) e = some (G', H')) : Installed F G' H' (rs ++ [e]) := by
  simp only [FRecursor.install, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at hi
  have ⟨K, hk, he⟩ := hi
  cases he
  have ⟨r, L, hc, hp, hL⟩ := FEnv.addRecursor_eq_some hk
  have he := push hp r
  obtain ⟨hn, rfl⟩ := FEnv.push_eq_some_iff.mp hp
  subst H'
  have hd : H.decls = G.decls := by rw [h.complete]
  rw [h.complete] at hn
  have hs : FEnv.Extends { H with
      decls := H.decls.push (declaration e H.recursors.size) false
      recursors := G.recursors.push (provisional e) false } G := by
    rw [h.complete]
    exact push (F := G) (c := declaration e H.recursors.size)
      (FEnv.push_eq_some_iff.mpr ⟨hn, rfl⟩) (provisional e)
  refine ⟨hs.trans h.pending, he.trans h.final, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.complete, h.env]
  · simp [h.size]
  · simp [hd, Nat.le_succ_of_le h.start]
  · refine List.pairwise_append.mpr ⟨h.distinct, by simp, fun x hx =>
      List.forall_mem_singleton.mpr ?_⟩
    intro heq
    have ⟨_, _, _, hl, _⟩ := h.records x hx
    rw [heq] at hl
    have ⟨hn', _, ha, _⟩ := FEnv.lookup_eq_some_iff.mp hl
    exact Nat.ne_of_lt (PArray.lt_size_of_getElem? ha) (Option.some.inj (hn'.symm.trans hn))
  · rw [List.forall_mem_append, List.forall_mem_singleton]
    constructor
    · intro x hx
      have ⟨p, i, hlt, hl, hd, hi, r, hr, hc⟩ := h.records x hx
      exact ⟨p, i, hlt, hs.lookup _ _ hl, hs.get _ _ hd, hs.recursors _ _ hi,
        r, he.recursors _ _ hr, hc.mono hs.source hs.lookup⟩
    refine ⟨H.decls.size, H.recursors.size, by rw [hd]; exact h.start,
      FEnv.lookup_push hp, (FEnv.get?_push hp).mpr (.inr ⟨rfl, rfl⟩), ?_, r, ?_,
      hc.mono he.source he.lookup⟩
    · change (G.recursors.push (provisional e) false)[H.recursors.size]? = _
      rw [← h.size]
      simp
    simp
  intro p c hget
  rcases (FEnv.get?_push hp).mp hget with ho | ⟨rfl, rfl⟩
  · rw [h.get?] at ho
    exact (h.entries p c ho).imp_right fun ⟨x, hx, hl⟩ =>
      ⟨x, List.mem_append_left _ hx, hs.lookup _ _ hl⟩
  exact .inr ⟨e, by simp, FEnv.lookup_push hp⟩

theorem installed (h : rs.foldlM install (F, F) = some (G, H)) : Installed F G H rs := by
  induction rs using List.reverseRecOn generalizing G H with
  | nil =>
    cases h
    exact ⟨.refl _, .refl _, rfl, rfl, rfl, le_rfl, .nil, fun _ hx => (List.not_mem_nil hx).elim,
      fun _ _ h => .inl h⟩
  | append_singleton rs e ih =>
    rw [List.foldlM_append] at h
    have ⟨⟨G, H⟩, hr, he⟩ := Option.bind_eq_some_iff.mp h
    exact (ih hr).install (by simpa [List.foldlM] using he)

variable {es : List ERecursor}
  {m : Std.HashMap Lean.Name (ERecursor ExprRef)} {generated : Array ERecursor}

structure Matched (G : FEnv) (rs : List (ERecursor ExprRef)) (generated : Array ERecursor) :
    Prop where
  supplied : ∀ x ∈ rs, ∃ e ∈ generated, G.SameRecursor e x
  unique : ∀ e ∈ generated, ∀ d ∈ generated, e.name = d.name → e = d
  generated : ∀ e ∈ generated, ∃ x ∈ rs, G.SameRecursor e x

private structure Matching (G : FEnv) (rs : List (ERecursor ExprRef)) (es : List ERecursor)
    (m : Std.HashMap Lean.Name (ERecursor ExprRef)) : Prop where
  supplied : ∀ x ∈ rs, m[x.name]? = some x ∨ ∃ e ∈ es, G.SameRecursor e x
  remaining : ∀ (n : Lean.Name) x, m[n]? = some x → x ∈ rs
  generated : ∀ e ∈ es, ∃ x ∈ rs, G.SameRecursor e x
  unique : (es.map (·.name)).Nodup
  absent : ∀ e ∈ es, m[e.name]? = none

private theorem Matching.empty (hd : rs.Pairwise fun x y => x.name ≠ y.name) :
    Matching G rs [] (Std.HashMap.ofList (rs.map fun r => (r.name, r))) := by
  let pairs := rs.map fun r => (r.name, r)
  have get (x : ERecursor ExprRef) (hx : x ∈ rs) :
      (Std.HashMap.ofList pairs)[x.name]? = some x := by
    refine Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true x.name) ?_ (List.mem_map_of_mem hx)
    simpa [pairs, List.pairwise_map] using hd
  refine ⟨fun x hx => .inl (get x hx), ?_, by simp, by simp, by simp⟩
  intro n x hx
  have ⟨hm, _⟩ := Std.HashMap.getElem?_eq_some_iff.mp hx
  have hp : n ∈ rs.map (·.name) := by
    simpa [Function.comp_def] using Std.HashMap.mem_ofList.mp hm
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
  cases Option.some.inj ((get y hy).symm.trans hx)
  exact hy

private theorem Matching.step (h : Matching G rs es m) {e : ERecursor} {x : ERecursor ExprRef}
    (hx : m[e.name]? = some x) (he : G.SameRecursor e x) :
    Matching G rs (es ++ [e]) (m.erase e.name) := by
  have hn (d) (hd : d ∈ es) : d.name ≠ e.name := by
    intro hde
    simpa [hde, hx] using h.absent d hd
  constructor
  · intro y hy
    rw [Std.HashMap.getElem?_erase]
    rcases h.supplied y hy with h₀ | ⟨d, hd, hy⟩
    · split
      · next hb =>
        rw [eq_of_beq hb, h₀] at hx
        cases hx
        exact .inr ⟨_, by simp, he⟩
      exact .inl h₀
    exact .inr ⟨_, List.mem_append_left _ hd, hy⟩
  · intro n y hy
    rw [Std.HashMap.getElem?_erase] at hy
    split at hy
    · contradiction
    exact h.remaining _ _ hy
  · rw [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨h.generated, x, h.remaining _ _ hx, he⟩
  · simpa [List.nodup_append, h.unique] using hn
  rw [List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨fun d hd => by simp [Std.HashMap.getElem?_erase, h.absent d hd], by simp⟩

theorem checkRecursors_spec (hd : rs.Pairwise fun x y => x.name ≠ y.name)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations G ∧
      ∀ s', Translation.Extends G s' s → Matched G rs generated → post () s' ⦄
    checkRecursors G rs generated
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hp⟩
  vcgen [checkRecursors, checkRecursor_spec] invariants
  | inv1 => fun pref _ m t' => Translation.Extends G t' t ∧ Matching G rs pref m
  case vc1 => exact .refl ht
  case vc2 => exact Matching.empty hd
  case vc3 he h hm =>
    refine hp _ he ⟨?_, ?_, ?_⟩
    · simpa [Std.HashMap.getElem?_of_isEmpty hm] using h.supplied
    · intro e he d hd
      exact List.inj_on_of_nodup_map h.unique (by simpa using he) (by simpa using hd)
    simpa using h.generated
  case vc4 he _ _ _ => exact he.valid
  case vc5 he _ _ _ _ he' _ => exact he'.trans he
  case vc6 h _ hx _ _ hr => exact h.step hx hr

end

section

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ}
  {F G H : FEnv} {rs : List (ERecursor ExprRef)} {generated : Array ERecursor}

def Prepared (G : FEnv) (D : Interpretation ζ) (E : Env ζ) (x : ERecursor ExprRef)
    (p : Nat) : Prop :=
  D.head x.name = ζ.lookup (D.position p) ∧
    ∃ (ι : IndSig) (s : Fin ι.nsorts)
      (R : Eliminator ζ x.levelParams.length (provisional x).common ι)
      (Δ : Ctx ζ x.levelParams.length 0 ((provisional x).common + ι.nindices s + 1))
      (ty : Expr ζ x.levelParams.length 0),
      x.numIndices = ι.nindices s ∧ (x.k → ι.isK) ∧ D.position p = R.args.head.position ∧
      D.code p x.levelParams.length = some (Δ.lam (term R s)) ∧
      G.Reads D x.levelParams x.type ty ∧ E[.nil] ⊢ Δ.lam (term R s) : ty

private theorem Prepared.of_type {lps : List Lean.Name} {n p : Nat} {x : ERecursor ExprRef}
    {ι : IndSig} {s : Fin ι.nsorts} {R : Eliminator ζ lps.length n ι}
    {Δ : Ctx ζ lps.length 0 (n + ι.nindices s + 1)} {ty : Expr ζ lps.length 0}
    (hl : lps = x.levelParams) (hn : n = (provisional x).common)
    (hi : x.numIndices = ι.nindices s) (hk : x.k → ι.isK)
    (hpos : D.position p = R.args.head.position)
    (hh : D.head x.name = some ⟨_, R.args.head⟩)
    (hcode : D.code p lps.length = some (Δ.lam (term R s)))
    (hr : G.Reads D lps x.type ty) (ht : E[.nil] ⊢ Δ.lam (term R s) : ty) :
    Prepared G D E x p := by
  subst lps n
  refine ⟨?_, ι, s, R, Δ, ty, hi, hk, hpos, hcode, hr, ht⟩
  rw [hpos, Sigs.lookup_position]
  exact hh

theorem Installed.prepare {action : FEnv → CheckM Unit}
    (h : Installed F G H rs) (hv : D.Supported F) (hm : Matched G rs generated)
    (hr : Ready F D E generated action) :
    ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧ D'.Supported G ∧
      (∀ x ∈ rs, ∀ p, G.lookup x.name = some p → Prepared G D' E x p) ∧
      (G.Valid D' E → Checks G D' E generated action) := by
  have ⟨C, ha, hd⟩ := hr
  let κ := {e // e ∈ generated}
  unfold Certificate.Valid at ha
  choose ι s R Δ ty hn hk hg ht hc using fun e : κ => ha e.val e.property
  have candidates (e : κ) : ∃ p, G.lookup e.val.name = some p ∧ F.decls.size ≤ p ∧
      ∃ c, G.get? p = some c ∧ c.nlevels = e.val.levelParams.length := by
    have ⟨x, hx, he⟩ := hm.generated e.val e.property
    have ⟨p, _, hp, hl, hc, _⟩ := h.records x hx
    rw [he.name, he.levels]
    exact ⟨p, hl, hp, _, hc, rfl⟩
  choose key hl hp hget using candidates
  have hi : Function.Injective key := by
    intro e d he
    have ⟨_, _, he₁, hn₁⟩ := FEnv.lookup_eq_some_iff.mp (hl e)
    have ⟨_, _, he₂, hn₂⟩ := FEnv.lookup_eq_some_iff.mp (hl d)
    rw [he] at he₁
    cases Option.some.inj (he₁.symm.trans he₂)
    exact Subtype.ext (hm.unique _ e.property _ d.property (hn₁.symm.trans hn₂))
  have ⟨D', hd', hs, _, hcode⟩ := hv.bindMany h.pending le_rfl key
    (fun e => ⟨_, (R e).args.head⟩) (fun e => e.val.levelParams.length)
    (fun e => (Δ e).lam (term (R e) (s e))) hi hp hget
  refine ⟨D', hd', hs, ?_, ?_⟩
  · intro x hx p hq
    have ⟨e, he, hm⟩ := hm.supplied x hx
    let i : κ := ⟨e, he⟩
    have hki := hl i
    change G.lookup e.name = some (key i) at hki
    rw [hm.name] at hki
    cases Option.some.inj (hq.symm.trans hki)
    have ⟨hco, hpos, hh⟩ := hcode i
    have hg' := (hg i).map hd' h.pending
    rw [Expr.map_refl] at hg'
    have ⟨_, hr, ht'⟩ := hm.type hg'
    rw [Expr.wkClosed] at ht'
    rw [← ht'] at hr
    refine Prepared.of_type (R := R i) (s := s i) hm.levels ?_ ?_ ?_
      hpos (hh _ hki) hco hr (ht i)
    · change e.numParams + e.numMotives + e.numMinors = _
      rw [hm.numParams, hm.numMotives, hm.numMinors]
      rfl
    · exact hm.numIndices.symm.trans (hn i)
    exact fun h => hk i (hm.k.symm ▸ h)
  intro hw
  refine hd G D' h.pending hd' hw ?_
  intro e he
  let i : κ := ⟨e, he⟩
  exact ⟨ι i, s i, R i, hc i, key i, hl i, _, (hcode i).1⟩

end

section

variable {ζ : Sigs} {D D' : Interpretation ζ} {E : Env ζ}
  {F G H K : FEnv} {rs : List (ERecursor ExprRef)} {generated : Array ERecursor}

theorem Installed.classify {p : Nat} {c : FConst}
    (h : Installed F G H rs) (hc : G.get? p = some c) :
    F.get? p = some c ∨ ∃ x ∈ rs, ∃ i r, G.lookup x.name = some p ∧
      c = declaration x i ∧ G.recursors[i]? = some (provisional x) ∧
      H.recursors[i]? = some r ∧ r.Checked G x := by
  rcases h.entries p c hc with ho | ⟨x, hx, hl⟩
  · exact .inl ho
  have ⟨q, i, _, hq, hg, hp, r, hr, hv⟩ := h.records x hx
  cases Option.some.inj (hq.symm.trans hl)
  exact .inr ⟨x, hx, i, r, hl, Option.some.inj (hc.symm.trans hg), hp, hr, hv⟩

theorem Installed.table (h : Installed F G H rs) : H.table = F.table := by
  rw [h.complete, h.env]

theorem Installed.valid (h : Installed F G H rs) (hv : F.Valid D E)
    (hm : Matched G rs generated) (hd : D'.Extends le_rfl D) (hs : D'.Supported G)
    (hp : ∀ x ∈ rs, ∀ p, G.lookup x.name = some p → Prepared G D' E x p)
    (hk : K = G ∨ K = H ∧ Verified G D' E generated) : K.Valid D' E := by
  have ⟨he, hf⟩ : K = { G with recursors := K.recursors } ∧ K.Extends F := by
    rcases hk with rfl | ⟨rfl, _⟩
    · exact ⟨rfl, h.pending⟩
    exact ⟨h.complete, h.final⟩
  have hg (p) : K.get? p = G.get? p := by rw [he]; rfl
  have hl (n p) (hx : G.lookup n = some p) : K.lookup n = some p := by rw [he]; exact hx
  have hi (p) : K.inductive? p = G.inductive? p := by rw [he]; rfl
  have hx : K.source.Extends G.source := by rw [he]; exact .refl _
  have hs' : D'.Supported K := by
    rw [he]
    exact ⟨hs.code, hs.head, hs.field⟩
  refine hv.extend .refl hd hf ⟨hv.wf.env, ⟨?_, hv.wf.valid.map_covers hf hd⟩, hs'⟩
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try solve | rw [he, h.env]
  · intro p c hc
    rcases h.classify ((hg p).symm.trans hc) with ho | ⟨x, hx', i, r, hq, rfl, hpr, hr, hr'⟩
    · exact hv.wf.valid.map_entry .refl hf hd ho
    have ⟨hh, _, _, R, _, _, _, _, hpos, hco, ht, hy⟩ := hp x hx' p hq
    refine ⟨hl _ _ hq, hh, _, _, hco, ht.mono hx hl, hy, ?_⟩
    rcases hk with rfl | ⟨rfl, hv'⟩
    · exact .recr (η := R.args.head) hpr rfl hpos (by simp [provisional])
    have ⟨e, he', hm'⟩ := hm.supplied x hx'
    have ⟨hs, _⟩ := hv' e he' x r p hm' hr' hq
    refine .recr (η := R.args.head) hr hr'.levelParams hpos ?_
    intro rule hmem
    have ⟨_, ht⟩ := hs rule hmem
    change ∃ v : Expr ζ x.levelParams.length 0, K.Reads D' x.levelParams rule.rhs v
    rw [← hr'.levelParams]
    exact ⟨_, ht.mono hx hl⟩
  intro p c hc
  rcases h.classify ((hg p).symm.trans hc) with ho | ⟨x, hx', j, r', hq, rfl, hpr, hr', hr''⟩
  · exact .inl ho
  refine .inr ⟨fun _ => nofun, fun _ _ => nofun, fun _ => nofun, ?_⟩
  intro i he' r hr
  cases FEntry.recr.inj he'
  rcases hk with rfl | ⟨rfl, hv'⟩
  · cases Option.some.inj (hr.symm.trans hpr)
    have ⟨_, ι, s, R, _, _, hn, hk, _, hcode, _⟩ := hp x hx' p hq
    exact ⟨ι, s, R, hn, hk, ⟨_, hcode⟩, by simp [provisional]⟩
  cases Option.some.inj (hr.symm.trans hr')
  have ⟨e, he', hm'⟩ := hm.supplied x hx'
  have ⟨ι, s, R, hn, hk, hterm, hrules⟩ := (hv' e he' x _ p hm' hr'' hq).2
  refine ⟨ι, s, R, hn, hk, hterm, ?_⟩
  intro rule hmem
  have ⟨hv, q, I, decl, k, π, τ, hi', hq, hg', he, hn, hc, hm, ys, hy, hr⟩ :=
    hrules rule hmem
  exact ⟨hv.mono hx, q, I, decl, k, π, τ, (hi q).trans hi', hq, (hg _).trans hg',
    he, hn, hc, hm, ys, fun j => (hy j).mono hx hl, hr⟩

end

structure Candidate (generated : Array ERecursor) where
  index : Fin generated.size
  action : FEnv → CheckM Unit

def Candidates {ζ : Sigs} (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (generated : Array ERecursor) (entries : Array (Candidate generated)) : Prop :=
  ∃ C : Candidate generated → Certificate ζ,
    (∀ c ∈ entries, ∃ ι s, (C c).Valid F D E generated[c.index] ι s) ∧
    ∀ (G : FEnv) (D' : Interpretation ζ), G.Extends F → D'.Extends le_rfl D → G.Valid D' E →
    (∀ c ∈ entries, (C c).Bound G D' generated[c.index]) →
    ∀ c ∈ entries, Checks G D' E #[generated[c.index]] c.action

variable {generated : Array ERecursor} {entries : Array (Candidate generated)}

structure Covered (generated : Array ERecursor) (entries : Array (Candidate generated)) : Prop where
  covers : ∀ e ∈ generated, ∃ c ∈ entries, generated[c.index] = e
  unique : ∀ c ∈ entries, ∀ d ∈ entries, generated[c.index] = generated[d.index] → c = d

private theorem covered (hs : entries.size = generated.size)
    (hp : entries.toList.Pairwise (fun c d => generated[c.index] ≠ generated[d.index])) :
    Covered generated entries := by
  have hd : (entries.toList.map (fun c => generated[c.index])).Nodup := by
    simpa [List.Nodup, List.pairwise_map] using hp
  constructor
  · have sub : entries.toList.map (fun c => generated[c.index]) ⊆ generated.toList := by
      intro v hv
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
      exact Array.mem_toList_iff.mpr (Array.getElem_mem c.index.isLt)
    have perm := (List.subperm_of_subset hd sub).perm_of_length_le (by simp [hs])
    intro e he
    simpa using List.mem_map.mp (perm.mem_iff.mpr (Array.mem_toList_iff.mpr he))
  intro c hc d hm he
  exact List.inj_on_of_nodup_map hd (by simpa using hc) (by simpa using hm) he

def checkCoverage (generated : Array ERecursor) (entries : Array (Candidate generated)) :
    CheckM Unit := do
  guard (entries.size == generated.size)
  let mut seen : Std.HashSet Lean.Name := ∅
  for c in entries do
    let e := generated[c.index]
    guard (!seen.contains e.name)
    seen := seen.insert e.name

theorem checkCoverage_spec (generated : Array ERecursor) (entries : Array (Candidate generated))
    (post : Unit → Caches → Prop) :
    ⦃ fun t => Covered generated entries → post () t ⦄
    checkCoverage generated entries
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ht
  vcgen [checkCoverage] invariants
  | inv1 => fun pref _ seen t' =>
    t' = t ∧ pref.Pairwise (fun c d => generated[c.index] ≠ generated[d.index]) ∧
      ∀ c ∈ pref, generated[c.index].name ∈ seen
  case vc1 => exact .nil
  case vc2 hx => cases hx
  case vc3 h _ _ _ hp _ => exact ht (covered (eq_of_beq h) (by simpa using hp))
  case vc4 hp hb hs =>
    refine List.pairwise_append.mpr ⟨hp, by simp, fun c hc =>
      List.forall_mem_singleton.mpr ?_⟩
    intro hcd
    have hmem := hb c hc
    rw [hcd] at hmem
    exact Std.HashSet.contains_eq_false_iff_not_mem.mp ((Bool.not_eq_true' _).mp hs) hmem
  case vc5 hb _ c hc =>
    revert c
    rw [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨fun c hc => Std.HashSet.mem_insert.mpr (.inr (hb c hc)), Std.HashSet.mem_insert_self⟩

def execute (entries : Array (Candidate generated)) (G : FEnv) : CheckM Unit := do
  for c in entries do
    c.action G

variable {ζ : Sigs} {D D' : Interpretation ζ} {E : Env ζ} {F G : FEnv}

private theorem execute_spec (hc : Covered generated entries)
    (ha : ∀ c ∈ entries, Checks G D' E #[generated[c.index]] c.action) :
    Checks G D' E generated (execute entries) := by
  intro P hi he post
  have step (c : Candidate generated) post :=
    CheckM.spec_of_imp (c ∈ entries) (fun hm => ha c hm hi he post)
  constructor
  intro t ⟨ht, hp⟩
  vcgen [execute, step] invariants
  | inv1 => fun pref _ _ t' =>
    P t' ∧ t'.arena.Extends t.arena ∧ ∀ c ∈ pref, Verified G D' E #[generated[c.index]]
  case vc1 => exact ht
  case vc2 => exact .refl _
  case vc3 hx => cases hx
  case vc4 hs he hv =>
    refine hp _ hs he ?_
    intro e hm
    obtain ⟨c, hmem, rfl⟩ := hc.covers e hm
    exact hv c (by simpa using hmem) _ (by simp)
  case vc5 c _ he _ _ _ _ _ =>
    have hm : c ∈ ForIn.toList entries := by rw [he]; simp
    simpa using hm
  case vc6 | vc7 => assumption
  case vc8 => arena_mono
  case vc9 hv _ _ _ hv' c hmem =>
    revert c
    rw [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨hv, hv'⟩

theorem Candidates.ready (h : Candidates F D E generated entries) (hc : Covered generated entries) :
    Ready F D E generated (execute entries) := by
  have ⟨C, hs, hr⟩ := h
  let C' : Certificate ζ := fun e ι s R =>
    ∃ c ∈ entries, generated[c.index] = e ∧ C c e ι s R
  refine ⟨C', ?_, ?_⟩
  · intro e he
    obtain ⟨c, hmem, rfl⟩ := hc.covers e he
    have ⟨ι, s, R, Δ, ty, hn, hk, hg, ht, hcert⟩ := hs c hmem
    exact ⟨ι, s, R, Δ, ty, hn, hk, hg, ht, c, hmem, rfl, hcert⟩
  intro G D' hf hd hv hdecl
  refine execute_spec hc (hr G D' hf hd hv ?_)
  intro c hmem
  have ⟨ι, s, R, ⟨d, hd, he, hcert⟩, h⟩ := hdecl _ (Array.getElem_mem c.index.isLt)
  cases hc.unique d hd c hmem he
  exact ⟨ι, s, R, hcert, h⟩

end FRecursor

end Metalean.Checker.Fast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Conversion.Comparison
public import Metalean.Checker.Acceleration.Nat.Addition

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration
open Acceleration.Nat
open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a b : LocalArena}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat} {i f r : ExprId}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)} {p : Nat}
  {args : Array ExprId} {ls : Array LevelId}

theorem Caches.Realized.typable_mono (h : Realized a D E i.Typable) (he : b.Extends a) :
    Realized b D E i.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩ := h
  exact ⟨_, _, _, _, hρ.mono he, hΓ, _, _, hd.mono he, ht⟩

theorem Caches.Realized.arguments (h : Realized a D E i.Typable)
    (hs : ExprId.Spine a i f args) : ∀ x ∈ args, Realized a D E x.Typable := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact hs.arg (Array.getElem?_eq_getElem hj) h

def ExprId.Numeral (i : ExprId) (k : Nat) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {e t}, Denotes a D ρ 0 i e → E[Γ] ⊢ e : t →
    ∃ η, D.head ``Nat = some ⟨.inductive Nat.sig, η⟩ ∧ E[Γ] ⊢ e ≡ .natLit η k : t

def ReadsNumber (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (f : Number) : Prop :=
  ∀ i, CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable)
    (fun r a => ∀ k, r = some k → Caches.Stable a D E (i.Numeral k)) (f i)

def ExprId.Numerals (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) :
    List ExprId → List Nat → Prop :=
  List.Forall₂ fun x k => Caches.Stable a D E (x.Numeral k)

theorem ExprId.Numerals.mono {xs : List ExprId} {ys : List Nat}
    (h : Numerals a D E xs ys) (he : b.Extends a) : Numerals b D E xs ys :=
  h.imp fun _ _ h => h.mono he

theorem calculate_spec {read : Number} (hr : ReadsNumber F D E read)
    (op : Array Nat → Option (Nat ⊕ Bool)) (args : Array ExprId) :
    CheckM.Spec F D E (fun a => ∀ x ∈ args, Caches.Realized a D E x.Typable)
      (fun r a => ∀ v, r = some v → ∃ xs, op xs = some v ∧
        ExprId.Numerals a D E args.toList xs.toList) (calculate read op args) := by
  intro post
  constructor
  intro s ⟨hv, hx, hp⟩
  unfold ReadsNumber CheckM.Spec at hr
  vcgen [calculate, hr] invariants
  | inv1 => fun pref _ xs s' =>
    Caches.Valid F D E s' ∧ s'.arena.Extends s.arena ∧
    ExprId.Numerals s'.arena D E pref xs.toList
  all_goals try assumption
  case vc2 => exact .refl _
  case vc3 => exact .nil
  case vc5 x _ he _ _ _ hs _ =>
    have hm : x ∈ ForIn.toList args := by rw [he]; simp
    exact (hx x (by simpa using hm)).typable_mono hs
  case vc7 => arena_mono
  case vc8 hs _ _ he h _ hn =>
    rw [Array.toList_push]
    exact List.rel_append (hs.mono he) (.cons (h _ hn) .nil)
  case vc9 hv _ _ _ _ _ => exact hp _ _ hv (by arena_mono) fun _ h => nomatch h
  case vc10 ys _ hv he hn =>
    exact hp _ _ hv he fun _ h => ⟨ys, h, by simpa using hn⟩

theorem ExprId.Numeral.eq {k : Nat} {e t : Expr ζ ℓ n}
    (h : i.Numeral k a D E Γ ρ) (hη : D.head ``Nat = some ⟨_, η⟩)
    (hd : Denotes a D ρ 0 i e) (ht : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ e ≡ .natLit η k : t := by
  have ⟨_, hm, he⟩ := h hd ht
  cases Option.some.inj (hη.symm.trans hm)
  exact he

theorem ExprId.Numerals.congr {xs : List ExprId} {ks : List Nat} {ys : List (Expr ζ ℓ n)}
    {g g' t : Expr ζ ℓ n}
    (hn : Numerals a D E xs ks) (ha : a.WF) (hE : E ⊢ ok)
    (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (hη : D.head ``Nat = some ⟨_, η⟩)
    (hx : List.Forall₂ (Denotes a D ρ 0) xs ys)
    (hg : ∀ {u}, E[Γ] ⊢ g : u → E[Γ] ⊢ g ≡ g' : u) :
    E[Γ] ⊢ g.appList ys : t →
    E[Γ] ⊢ g.appList ys ≡ g'.appList (ks.map (Expr.natLit η)) : t := by
  intro ht
  induction hn generalizing ys g g' with
  | nil =>
    cases hx
    exact hg ht
  | cons h _ ih =>
    cases hx with
    | cons hd hx =>
      simp only [List.map_cons, Expr.appList_cons] at ht ⊢
      refine ih hx ?_ ht
      intro u hu
      have ⟨_, _, hf, ha', hu⟩ := hu.app_inv
      exact hu.symm.conv (.app (hg hf) (Numeral.eq (h.apply ha hE hρ hΓ) hη hd ha'))

theorem ExprId.Numerals.map {ζ' : Sigs} {E' : Env ζ'} {D' : Interpretation ζ'}
    {xs : List ExprId} {ks : List Nat} (h : Numerals a D E xs ks)
    (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) :
    Numerals a D' E' xs ks :=
  h.imp fun _ _ h => h.map pre hd

theorem ExprId.Numerals.inst {ζ' : Sigs} {m k : Nat} (pre : ζ ≤ ζ')
    (g : Expr ζ 0 0) (η : Head ζ (.inductive Nat.sig)) (ks : List Nat) :
    ((g.appList (ks.map (Expr.natLit η))).map pre){(![] : Param 0 → Level m)}.wkClosed (n := k) =
      (g.map pre){(![] : Param 0 → Level m)}.wkClosed.appList
        (ks.map (Expr.natLit (η.map pre))) := by
  induction ks generalizing g with
  | nil => rfl
  | cons k ks ih => simp [ih]

theorem ExprId.Spine.def_const {e : Expr ζ ℓ n} (hs : Spine a i f args)
    (hf : a.node? f = some (.const p #[])) (hd : Denotes a D ρ 0 i e)
    (hc : D.code p 0 = some (.const q ![])) :
    ∃ xs, List.Forall₂ (Denotes a D ρ 0) args.toList xs ∧ e = Expr.appList (.const q ![]) xs := by
  obtain ⟨_, xs, hg, hx, rfl⟩ := hs.denotes hd
  have he := hg.unique (.const_nil hf hc)
  exact ⟨xs, hx, by simp [he]⟩

theorem ExprId.Spine.def_levels (hs : Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hw : D.WF F E) (hp : F.DefAt p)
    (hi : Caches.Realized a D E i.Typable) : ls = #[] := by
  have ⟨_, _, _, _, _, _, _, _, hd, _⟩ := hi
  have ⟨_, _, _, _, hc⟩ := hp
  exact Array.eq_empty_of_size_eq_zero (hs.levels_eq hf hd hw hc)

theorem ExprId.Numerals.evaluate {ζ' : Sigs} {E' : Env ζ'} {D' : Interpretation ζ'}
    {m k : Nat} {Γ' : Ctx ζ' m 0 k} {e t : Expr ζ' m k}
    {ks : List Nat} {v u : Expr ζ 0 0}
    (h : Numerals a D E args.toList ks)
    (hs : Spine a i f args) (hf : a.node? f = some (.const p #[]))
    (hc : D.code p 0 = some (.const q ![])) (hη : D.head ``Nat = some ⟨_, η⟩)
    (hv : E[#t[]] ⊢ Expr.appList (.const q ![]) (ks.map (Expr.natLit η)) ≡ v : u)
    (pre : E.Prefix E') (he : b.Extends a) (hb : b.WF) (hD : D'.Extends pre.sigs D)
    (hE : E' ⊢ ok) (hρ : Locals b D' Γ' ρ) (hΓ : E'[Γ'] ⊢ ok)
    (hd : Denotes b D' ρ 0 i e) (ht : E'[Γ'] ⊢ e : t) :
    E'[Γ'] ⊢ e ≡ (v.map pre.sigs){(![] : Param 0 → Level m)}.wkClosed : t := by
  arena_mono b at hs hf h
  obtain ⟨_, hx, rfl⟩ := hs.def_const hf hd (by simpa using hD.code _ _ _ hc)
  have hn := (h.map pre hD).congr hb hE hρ hΓ (hD.head _ hη) hx (fun hu => hu) ht
  have hv' := ((hv.map pre).instLevel (![] : Param 0 → Level m)).wkClosed (Γ := Γ')
  exact hn.trans (Defeq.retype hE hΓ (by simpa [inst] using hv') hn.right)

theorem ExprId.Numeral.of_calculate {op : Array Nat → Option (Nat ⊕ Bool)} {k : Nat}
    {ks : Array Nat} (hw : D.WF F E) (ha : F.Accelerates D E) (hop : F.accel[p]? = some op)
    (hs : Spine a i f args) (hf : a.node? f = some (.const p #[]))
    (hv : op ks = some (.inl k)) (h : Numerals a D E args.toList ks.toList) :
    Caches.Stable a D E (i.Numeral k) := by
  have ⟨η, _, _, hp, hη, _, hq, hr⟩ := ha.run hop hv
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  refine ⟨_, hD.head _ hη, ?_⟩
  simp only [Result] at hr
  simpa using h.evaluate hs hf (hp.code hw.valid hq) hη hr pre he hb hD hE hρ hΓ hd ht

theorem ExprId.Reduces.of_bool {op : Array Nat → Option (Nat ⊕ Bool)} {v : Bool}
    {ks : Array Nat} {pos : Nat} (hw : D.WF F E) (hi : F.Inductives D)
    (ha : F.Accelerates D E) (hop : F.accel[p]? = some op)
    (hs : Spine a i f args) (hf : a.node? f = some (.const p #[]))
    (hv : op ks = some (.inr v)) (h : Numerals a D E args.toList ks.toList)
    (hpos : F.lookup (if v then ``Bool.true else ``Bool.false) = some pos)
    (hn : a.node? r = some (.const pos #[])) :
    Caches.Stable a D E (i.Reduces r) := by
  have ⟨η, _, _, hp, hη, hβ, hq, hr⟩ := ha.run hop hv
  simp only [Result] at hr
  have ⟨β, hb, hv'⟩ := hr
  have ⟨hb, hh⟩ := hβ β hb
  have ⟨_, _, _, _, h₀, h₁, _, hc₀, hc₁⟩ := hi.boolCode hw.valid hb hh
  have hc : D.code pos 0 = some (.boolLit β v) := by
    cases v
    · cases Option.some.inj (hpos.symm.trans h₀)
      exact hc₀
    cases Option.some.inj (hpos.symm.trans h₁)
    exact hc₁
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  exact ⟨_, .const_nil (he.node hn) (hD.code _ _ _ hc),
    h.evaluate hs hf (hp.code hw.valid hq) hη hv' pre he hb hD hE hρ hΓ hd ht⟩

theorem ExprId.Numeral.reduces {k : Nat} (h : Caches.Stable a D E (i.Numeral k))
    (hr : a.node? r = some (.natLit k)) : Caches.Stable a D E (i.Reduces r) := by
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  have ⟨_, hη, h⟩ := h pre he hb hD hE hρ hΓ hd ht
  exact ⟨_, .natLit (he.node hr) hη, h⟩

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a b : LocalArena}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat} {i f r : ExprId}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)} {p : Nat}
  {args : Array ExprId} {ls : Array LevelId}

theorem ExprId.Numeral.natLit {k : Nat} (hn : a.node? i = some (.natLit k)) :
    Caches.Stable a D E (i.Numeral k) := by
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  have h := he.node hn
  cases hd with
  | natLit hn' hη =>
    cases Option.some.inj (hn'.symm.trans h)
    exact ⟨_, hη, ht⟩
  | _ => grind

theorem ExprId.Numeral.of_reduces {k : Nat} (hr : Caches.Stable a D E (i.Reduces r))
    (hn : Caches.Stable a D E (r.Numeral k)) :
    Caches.Stable a D E (i.Numeral k) := by
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  have ⟨_, hd, heq⟩ := hr pre he hb hD hE hρ hΓ hd ht
  have ⟨_, hη, hn⟩ := hn pre he hb hD hE hρ hΓ hd heq.right
  exact ⟨_, hη, heq.trans hn⟩

theorem ExprId.Denotes.zero {ζ' : Sigs} {D' : Interpretation ζ'} {pre : ζ ≤ ζ'}
    (hw : D.Valid F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hη : D.head ``Nat = some ⟨_, η⟩) (h : F.nat.isSome) (hp : F.lookup ``Nat.zero = some p)
    (hD : D'.Extends pre D) (hf : a.node? i = some (.const p #[])) :
    Denotes a D' ρ 0 i (.natLit (η.map pre) 0 : Expr ζ' ℓ n) := by
  have ⟨_, _, _, _, hp', _, _, hc, _⟩ := hi.natCode hw hn h hη
  cases Option.some.inj (hp.symm.trans hp')
  change D.code _ 0 = some (.natLit η 0) at hc
  have he := const_nil (n := n) (ℓ := ℓ) (ρ := ρ) (k := 0) hf (hD.code _ _ _ hc)
  rw [Expr.natLit_map, Expr.natLit_instL, Expr.natLit_wkClosed] at he
  exact he

theorem ExprId.Numeral.zero (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hf : a.node? i = some (.const p #[])) (h : F.nat.isSome)
    (hp : F.lookup ``Nat.zero = some p) :
    Caches.Stable a D E (i.Numeral 0) := by
  have ⟨η, hη⟩ := hw.valid.nat hn h
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  have heq := hd.unique (.zero hw.valid hi hn hη h hp hD (he.node hf))
  subst e
  exact ⟨_, hD.head _ hη, ht⟩

theorem FEnv.Inductives.succCode (hi : F.Inductives D) (hw : D.Valid F E) (hn : F.Naturals)
    (hp : F.succ = some p) (hη : D.head ``Nat = some ⟨_, η⟩) :
    D.Declares p (.succ η (.var 0) : Expr ζ 0 1) := by
  rw [hn.succ] at hp
  have ⟨_, h, hp⟩ := Option.bind_eq_some_iff.mp hp
  have ⟨_, _, _, _, _, hp', _, _, hc⟩ :=
    hi.natCode hw hn (Option.isSome_iff_exists.mpr ⟨_, h⟩) hη
  cases Option.some.inj (hp.symm.trans hp')
  exact hc

theorem ExprId.Spine.succ {e t : Expr ζ ℓ n} {x : ExprId} (hs : Spine a i f #[x])
    (hf : a.node? f = some (.const p #[])) (hd : Denotes a D ρ 0 i e)
    (hc : D.Declares p (.succ η (.var 0) : Expr ζ 0 1))
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ e : t) :
    ∃ y, Denotes a D ρ 0 x y ∧ E[Γ] ⊢ e ≡ .succ η y : t := by
  obtain ⟨g, xs, hg, hx, rfl⟩ := hs.denotes hd
  change List.Forall₂ (Denotes a D ρ 0) [x] xs at hx
  obtain ⟨y, _, hy, hnil, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  cases hnil
  have ⟨u, hu, hr⟩ := hc.application hE ![] ![y]
  have he := hg.unique (.const_nil hf hu)
  subst g
  rw [succ_inst, succ_subst] at hr
  exact ⟨_, hy, hr.eq hΓ ht⟩

theorem ExprId.Numeral.succ {x : ExprId} {k : Nat}
    (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hs : Spine a i f #[x]) (hf : a.node? f = some (.const p #[]))
    (hp : F.succ = some p) (hx : Caches.Stable a D E (x.Numeral k)) :
    Caches.Stable a D E (i.Numeral (k + 1)) := by
  have h : F.nat.isSome := by
    rw [hn.succ] at hp
    have ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp hp
    exact Option.isSome_iff_exists.mpr ⟨_, h⟩
  have ⟨η, hη⟩ := hw.valid.nat hn h
  have hc := hi.succCode hw.valid hn hp hη
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  have hη' := hD.head _ hη
  have hc' : D'.Declares p (.succ (η.map pre.sigs) (.var 0) : Expr ζ' 0 1) := by
    convert hc.map hD using 1
    simp [Expr.succ, funext_iff]
  arena_mono b at hs hf
  have ⟨y, hy, heq⟩ := hs.succ hf hd hc' hE hΓ ht
  have hv := Numeral.eq (hx pre he hb hD hE hρ hΓ) hη' hy (succ_inv hE hΓ heq.right)
  exact ⟨_, hη', heq.trans (Defeq.retype hE hΓ (succ_congr hv) heq.right)⟩

theorem natValue_spec {whnf : ExprId → CheckM ExprId} {number : Number}
    (hwf : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals) (ha : F.Accelerates D E)
    (hw : Normalizes F D E whnf) (hr : ReadsNumber F D E number) :
    ReadsNumber F D E (natValue F whnf number) := by
  intro i
  apply CheckM.Spec.withMemo
  intro post s hv hx hp store
  have hc := calculate_spec hr
  unfold Normalizes CheckM.Spec at hw
  unfold ReadsNumber CheckM.Spec at hr
  unfold CheckM.Spec at hc
  unfold natValue
  rw [MonadicWP.wp_bind_eq]
  apply (node_spec i _).le_wp s
  intro t ht
  extract_lets normalize evaluate
  have hnone := hp none s hv (.refl _) fun _ h => nomatch h
  have hnorm : wp (normalize ()) post (fun _ _ => True) s := by
    unfold normalize
    vcgen [hw, hr]
    all_goals try assumption
    case vc3 hv he _ _ => exact hp _ _ hv he fun _ h => nomatch h
    case vc5 s' _ he h _ => exact hx.reduced he s'.arenaWF hwf.env h
    case vc6 hr _ _ _ hv he₂ h =>
      exact hp _ _ hv (by arena_mono) fun k hk =>
        ExprId.Numeral.of_reduces (hr.mono he₂) (h k hk)
  clear_value normalize
  have heval : wp (evaluate ()) post (fun _ _ => True) s := by
    unfold evaluate
    cases t with
    | const =>
      vcgen -errorOnMissingSpec
      · next h =>
          simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
          obtain ⟨⟨rfl, h⟩, h₀⟩ := h
          apply hp _ _ hv (.refl _)
          rintro _ ⟨⟩
          exact ExprId.Numeral.zero hwf hi hn ht h h₀
      exact hnorm
    | app f args =>
      have hs : ExprId.Spine s.arena i f args := .app ht
      vcgen -errorOnMissingSpec [-modifyMemo_spec, hr, hc]
      all_goals try assumption
      case vc2 h => exact hs.arg h hx
      case vc3 hf _ _ hc hl h x hget _ s' hv he hr =>
        cases Array.isEmpty_iff.mp hl
        have ⟨hp', hsize⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨_, rfl⟩ := Array.size_eq_one_iff.mp (eq_of_beq hsize)
        cases Option.some.inj hget
        apply hp _ _ hv he
        intro k hk
        obtain ⟨_, hm, rfl⟩ := Option.map_eq_some_iff.mp hk
        have hf := hf.trans (congrArg some hc)
        arena_mono s' at hs hf
        exact ExprId.Numeral.succ hwf hi hn hs hf (eq_of_beq hp') (hr _ hm)
      case vc5 x h => exact hx.arguments hs x h
      case vc6 hf _ _ hc hl _ _ hop _ _ hv _ h _ hn _ hn' _ _ s' _ hr =>
        cases Array.isEmpty_iff.mp hl
        have ⟨_, hv', hx⟩ := h _ (hn.trans (congrArg some hn'))
        have hf := hf.trans (congrArg some hc)
        arena_mono s' at hv hs hf hx
        have h := ExprId.Numeral.of_calculate hwf ha hop hs hf hv' hx
        refine store hv (by arena_mono) ?_ ?_
        · rintro _ ⟨⟩
          exact h
        exact fun _ hm => ⟨hm.setNormal (ExprId.Numeral.reduces h hr), rfl⟩
      case vc7 hv he _ _ _ _ _ _ | vc8 hv he _ _ _ _ =>
        exact hp _ _ hv he fun _ h => nomatch h
    | fvar => vcgen; exact hnone
    | _ => exact hnorm
  clear_value evaluate
  vcgen -errorOnMissingSpec
  all_goals try assumption
  case vc1 h =>
    apply hp _ _ hv (.refl _)
    rintro _ ⟨⟩
    exact ExprId.Numeral.natLit (ht.trans (congrArg some h))
  case vc2 hm _ hw ht _ he =>
    apply hp _ _ hv (.refl _)
    rintro _ ⟨⟩
    exact ExprId.Numeral.of_reduces ((hv.memo _ _ hm).normal _ hw)
      (ExprId.Numeral.natLit (ht.trans (congrArg some he)))

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a b : LocalArena}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat} {i f r : ExprId}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)} {p : Nat}
  {args : Array ExprId} {ls : Array LevelId}
  {x y j : ExprId} {k : Nat} {e t : Expr ζ ℓ n}

theorem ExprId.array_pair (hs : args.size = 2) (hx : args[0]? = some x)
    (hy : args[1]? = some y) : args = #[x, y] := by
  apply Array.ext_getElem?
  rintro (_ | (_ | k))
  · exact hx
  · exact hy
  rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by simp)]

judgement ExprId.Offset (a : LocalArena) (F : FEnv) (p : Nat) (f : ExprId) :
    Array ExprId → ExprId → ExprId → Prop where

  a.node? f = some (.const p #[])
  ──────────────────── add {x y : ExprId}
  ExprId.Offset a F p f #[x, y] x y

  F.succ = some q
  a.node? f = some (.const q #[])
  a.node? y = some (.natLit 1)
  ──────────────────── succ {q : Nat} {x y : ExprId}
  ExprId.Offset a F p f #[x] x y

theorem ExprId.Offset.mono (h : Offset a F p f args x y) (he : b.Extends a) :
    Offset b F p f args x y := by
  cases h with
  | add hf => exact .add (he.node hf)
  | succ hp hf hy => exact .succ hp (he.node hf) (he.node hy)

judgement ExprId.Added (a : LocalArena) (p : Nat) (x : ExprId) : Nat → ExprId → Prop where

  ──────────────────── zero
  ExprId.Added a p x 0 x

  a.node? f = some (.const p #[])
  a.node? y = some (.natLit k)
  a.node? r = some (.app f #[x, y])
  ──────────────────── add {f y : ExprId} {k : Nat} {r : ExprId}
  ExprId.Added a p x k r

theorem ExprId.Added.mono (h : Added a p x k r) (he : b.Extends a) : Added b p x k r := by
  cases h with
  | zero => exact .zero
  | add hf hy hr => exact .add (he.node hf) (he.node hy) (he.node hr)

@[spec] theorem offset_spec (F : FEnv) (p : Nat) (f : ExprId) (args : Array ExprId)
    (post : Option (ExprId × ExprId) → Caches → Prop) :
    ⦃ fun s => ∀ v s', Caches.Extends s' s → (∀ x y, v = some (x, y) →
      ExprId.Offset s'.arena F p f args x y) → post v s' ⦄
    offset F p f args
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s hp
  unfold offset
  rw [MonadicWP.wp_bind_eq]
  apply (node_spec f _).le_wp s
  intro n hf
  have hnone := hp none s (.refl _) fun _ _ hv => nomatch hv
  have hpure : wp (pure none : CheckM _) post (fun _ _ => True) s := by
    rwa [MonadicWP.wp_pure_eq]
  cases n with
  | const pos ls =>
    cases ls with | mk xs =>
    cases xs with
    | cons => exact hpure
    | nil =>
      change wp (if pos == p && args.size == 2 then _ else _ : CheckM _) post _ s
      vcgen
      case vc1 h x hx y hy =>
        have ⟨hpos, hs⟩ := Bool.and_eq_true_iff.mp h
        cases eq_of_beq hpos
        cases ExprId.array_pair (eq_of_beq hs) (x := x) (y := y) hx hy
        apply hp _ _ (.refl _)
        rintro _ _ ⟨⟩
        exact .add hf
      case vc2 _ h x hx _ _ he hy =>
        have ⟨hs, hl⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨u, rfl⟩ := Array.size_eq_one_iff.mp (eq_of_beq hl)
        cases Option.some.inj hx
        apply hp _ _ he
        rintro _ _ ⟨⟩
        exact .succ (eq_of_beq hs) (he.arena.node hf) hy
      case vc3 => exact hnone
  | _ => exact hpure

@[spec] theorem addOffset_spec (p : Nat) (x : ExprId) (k : Nat)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s → ExprId.Added s'.arena p x k r → post r s' ⦄
    addOffset p x k
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [addOffset]
  case vc1 hs h =>
    cases eq_of_beq h
    exact hs _ _ (.refl _) .zero
  case vc2 h => cases h
  case vc3 hs _ _ _ _ hf _ _ he₂ hy _ _ hu _ s₃ _ hr =>
    cases Option.some.inj (hu.symm.trans (he₂.arena.node hf))
    arena_mono s₃ at hu hy
    exact hs _ _ (by arena_mono) (.add hu hy hr)

theorem ExprId.Spine.add (hs : Spine a i f #[x, y])
    (hf : a.node? f = some (.const p #[])) (hd : Denotes a D ρ 0 i e)
    (hc : D.code p 0 = some (.const q ![])) :
    ∃ u v, Denotes a D ρ 0 x u ∧ Denotes a D ρ 0 y v ∧ e = Expr.op₂ q u v := by
  obtain ⟨xs, hx, rfl⟩ := hs.def_const hf hd hc
  change List.Forall₂ (Denotes a D ρ 0) [x, y] xs at hx
  obtain ⟨_, _, hu, hy, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨_, _, hv, hnil, rfl⟩ := List.forall₂_cons_left_iff.mp hy
  cases hnil
  exact ⟨_, _, hu, hv, rfl⟩

theorem ExprId.Offset.denotes (h : Offset a F p f args x y)
    (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hη : D.head ``Nat = some ⟨_, η⟩) (hc : D.code p 0 = some (.const q ![]))
    (ha : Addition E η q) (hΓ : E[Γ] ⊢ ok) (hs : Spine a i f args)
    (hd : Denotes a D ρ 0 i e) (ht : E[Γ] ⊢ e : t) :
    ∃ u v, Denotes a D ρ 0 x u ∧ Denotes a D ρ 0 y v ∧
      E[Γ] ⊢ e ≡ Expr.op₂ q u v : .nat η := by
  cases h with
  | add hf =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hs.add hf hd hc
    have ⟨hx, hy⟩ := ha.inv hw.env hΓ ht
    exact ⟨_, _, hu, hv, ha.typed hw.env hΓ hx hy⟩
  | succ hp hf hy =>
    have ⟨u, hu, he⟩ := hs.succ hf hd (hi.succCode hw.valid hn hp hη) hw.env hΓ ht
    have hx := succ_inv hw.env hΓ he.right
    have h₁ := (ha.succ_eq hx (Expr.natLit_typed η 0)).trans (succ_congr (ha.zero_eq hx))
    exact ⟨_, _, hu, .natLit hy hη, (Defeq.retype hw.env hΓ he.symm h₁.right).symm.trans h₁.symm⟩

theorem ExprId.Added.denotes {u : Expr ζ ℓ n} (h : Added a p x k r)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hη : D.head ``Nat = some ⟨_, η⟩) (hc : D.code p 0 = some (.const q ![]))
    (ha : Addition E η q) (hd : Denotes a D ρ 0 x u) (ht : E[Γ] ⊢ u : .nat η) :
    ∃ v, Denotes a D ρ 0 r v ∧ E[Γ] ⊢ v ≡ Expr.op₂ q u (.natLit η k) : .nat η := by
  cases h with
  | zero => exact ⟨_, hd, (ha.zero_eq ht).symm⟩
  | @add f y k r hf hy hr =>
    refine ⟨_, ?_, ha.typed hE hΓ ht (Expr.natLit_typed η k)⟩
    have hf : Denotes a D ρ 0 f (.const q ![] : Expr ζ ℓ n) := by
      simpa using Denotes.const_nil (n := n) (ℓ := ℓ) (ρ := ρ) (k := 0) hf hc
    exact .app (xs := #[x, y]) (args := ![u, .natLit η k]) hr hf
      (Fin.forall_fin_two.mpr ⟨hd, .natLit hy hη⟩)

end

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a b : LocalArena}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat} {i f r : ExprId}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)} {p : Nat}
  {args : Array ExprId} {ls : Array LevelId}
  {x y j : ExprId} {k : Nat} {e t : Expr ζ ℓ n}
  {g : ExprId} {xs ys : Array ExprId} {mode : Mode} {x₁ x₂ y₁ y₂ : ExprId}

theorem ExprId.Offset.typable (h : Offset a F p f args x y)
    (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals) (ho : F.Offsets D E)
    (hp : F.add = some p) (hs : Spine a i f args) (ht : Caches.Realized a D E i.Typable) :
    Caches.Realized a D E y.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩ := ht
  have ⟨_, _, hd', _, hη, hq, ha⟩ := ho p hp
  have ⟨_, _, _, hy, he⟩ := h.denotes hw hi hn hη (hd'.code hw.valid hq) ha hΓ hs hd ht
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hy, (ha.inv hw.env hΓ he.right).2⟩

judgement ExprId.Cancellation (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (p : Nat)
    (x₁ y₁ x₂ y₂ : ExprId) : ExprId → ExprId → Prop where

  y₁ = y₂
  ──────────────────── right
  ExprId.Cancellation a D E p x₁ y₁ x₂ y₂ x₁ x₂

  x₁ = x₂
  ──────────────────── left
  ExprId.Cancellation a D E p x₁ y₁ x₂ y₂ y₁ y₂

  Caches.Stable a D E (y₁.Numeral (d₁ + k))
  Caches.Stable a D E (y₂.Numeral (d₂ + k))
  ExprId.Added a p x₁ d₁ r₁
  ExprId.Added a p x₂ d₂ r₂
  ──────────────────── subtract {d₁ d₂ k : Nat} {r₁ r₂}
  ExprId.Cancellation a D E p x₁ y₁ x₂ y₂ r₁ r₂

theorem ExprId.Cancellation.sound {r₁ r₂ : ExprId}
    (h : Cancellation a D E p x₁ y₁ x₂ y₂ r₁ r₂)
    (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals) (ho : F.Offsets D E)
    (hp : F.add = some p) (ha : a.WF) (hc : Caches.Realized a D E (i.Comparable j mode))
    (hs₁ : Spine a i f xs) (hs₂ : Spine a j g ys) (h₁ : Offset a F p f xs x₁ y₁)
    (h₂ : Offset a F p g ys x₂ y₂) :
    Caches.Realized a D E (r₁.Comparable r₂ .terms) ∧
    ∀ {b : LocalArena}, b.Extends a → b.WF →
      r₁.Equivalent b D E r₂ → i.Equivalent b D E j := by
  have ⟨ℓ, n, Γ, ρ, hρ, hΓ, e₁, e₂, hd₁, hd₂, ht⟩ := hc
  have ⟨η, q, hp, _, hη, hq, hadd⟩ := ho p hp
  have hcode := hp.code hw.valid hq
  have ⟨_, ht₁⟩ := ht.left
  have ⟨_, ht₂⟩ := ht.symm.left
  have ⟨u₁, v₁, hu₁, hv₁, he₁⟩ := h₁.denotes hw hi hn hη hcode hadd hΓ hs₁ hd₁ ht₁
  have ⟨u₂, v₂, hu₂, hv₂, he₂⟩ := h₂.denotes hw hi hn hη hcode hadd hΓ hs₂ hd₂ ht₂
  have ⟨hx₁, hy₁⟩ := hadd.inv hw.env hΓ he₁.right
  have ⟨hx₂, hy₂⟩ := hadd.inv hw.env hΓ he₂.right
  suffices ∃ w₁ w₂, Denotes a D ρ 0 r₁ w₁ ∧ Denotes a D ρ 0 r₂ w₂ ∧
      E[Γ] ⊢ w₁ : .nat η ∧ E[Γ] ⊢ w₂ : .nat η ∧
      (E[Γ] ⊢ w₁ ≡ w₂ : .nat η →
        E[Γ] ⊢ Expr.op₂ q u₁ v₁ ≡ Expr.op₂ q u₂ v₂ : .nat η) by
    have ⟨_, _, hr₁, hr₂, hw₁, hw₂, he⟩ := this
    refine ⟨⟨_, _, _, _, hρ, hΓ, _, _, hr₁, hr₂, .terms hw₁ hw₂⟩, ?_⟩
    intro b _ _ hr
    arena_mono b at hρ hr₁ hr₂ hd₁ hd₂
    have heq := hr.defeq hρ hr₁ hr₂ hw.env hΓ hw₁
    exact .of_defeq hρ hΓ hd₁ hd₂ (he₁.trans (he heq) |>.trans he₂.symm)
  cases h with
  | right h =>
    subst y₂
    have he := hv₁.unique hv₂
    subst v₂
    exact ⟨_, _, hu₁, hu₂, hx₁, hx₂, fun h => hadd.congr hw.env hΓ h hy₁⟩
  | left h =>
    subst x₂
    have he := hu₁.unique hu₂
    subst u₂
    exact ⟨_, _, hv₁, hv₂, hy₁, hy₂, fun h => hadd.congr hw.env hΓ hx₁ h⟩
  | @subtract d₁ d₂ k _ _ hn₁ hn₂ ha₁ ha₂ =>
    have ⟨_, hr₁, hw₁⟩ := ha₁.denotes hw.env hΓ hη hcode hadd hu₁ hx₁
    have ⟨_, hr₂, hw₂⟩ := ha₂.denotes hw.env hΓ hη hcode hadd hu₂ hx₂
    have h₁ := Numeral.eq (hn₁.apply ha hw.env hρ hΓ) hη hv₁ hy₁
    have h₂ := Numeral.eq (hn₂.apply ha hw.env hρ hΓ) hη hv₂ hy₂
    refine ⟨_, _, hr₁, hr₂, hw₁.left, hw₂.left, ?_⟩
    intro he
    exact hadd.congr hw.env hΓ hx₁ h₁
      |>.trans (hadd.cancel hw₁.left hx₁ hw₁ k).symm
      |>.trans (hadd.cancel hw₁.left hx₂ (he.trans hw₂) k)
      |>.trans (hadd.congr hw.env hΓ hx₂ h₂.symm)

theorem cancel_spec {read : Number} (hw : D.WF F E) (hi : F.Inductives D)
    (hn : F.Naturals) (ho : F.Offsets D E) (hr : ReadsNumber F D E read)
    (i j : ExprId) (mode : Mode) (f : ExprId) (xs : Array ExprId) (g : ExprId)
    (ys : Array ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E (i.Comparable j mode) ∧
      a.node? i = some (.app f xs) ∧ a.node? j = some (.app g ys))
      (fun v a => ∀ x y, v = some (x, y) →
        Caches.Realized a D E (x.Comparable y .terms) ∧
        ∀ {b : LocalArena}, b.Extends a → b.WF →
          x.Equivalent b D E y → i.Equivalent b D E j)
      (cancel F read f xs g ys) := by
  intro post
  constructor
  intro s ⟨hv, ⟨hc, hi', hj'⟩, hp⟩
  have decline {b : Caches} (hv : b.Valid F D E) (he : b.arena.Extends s.arena) :
      post none b := hp _ _ hv he fun _ _ h => nomatch h
  vcgen -errorOnMissingSpec [cancel, -offset_spec]
  case vc2 => exact decline hv (.refl _)
  case vc1 p hp' =>
    apply (offset_spec F p f xs _).le_wp s
    rintro (_ | ⟨x₁, y₁⟩) s₁ he₁ h₁ <;> dsimp only [binderNameHint]
    · vcgen; exact decline (hv.mono he₁) he₁.arena
    vcgen -errorOnMissingSpec [-offset_spec]
    apply (offset_spec F p g ys _).le_wp s₁
    rintro (_ | ⟨x₂, y₂⟩) s₂ _ h₂ <;> dsimp only [binderNameHint]
    · arena_mono s₂ at hv
      vcgen
      exact decline hv (by arena_mono)
    have h₁ := h₁ _ _ rfl
    have h₂ := h₂ _ _ rfl
    arena_mono s₂ at hv hc hi' hj' h₁
    have finish {u v : ExprId} {b : Caches} (hv : b.Valid F D E) (hb : b.arena.Extends s₂.arena)
        (h : ExprId.Cancellation b.arena D E p x₁ y₁ x₂ y₂ u v) : post (some (u, v)) b := by
      apply hp _ _ hv (by arena_mono)
      rintro _ _ ⟨⟩
      arena_mono b at hc hi' hj' h₁ h₂
      exact h.sound hw hi hn ho hp' b.arenaWF hc (.app hi') (.app hj') h₁ h₂
    unfold ReadsNumber CheckM.Spec at hr
    vcgen [hr]
    case vc1 h => exact finish hv (.refl _) (.right (eq_of_beq h))
    case vc2 h => exact finish hv (.refl _) (.left (eq_of_beq h))
    case vc3 | vc5 => assumption
    case vc4 => exact h₁.typable hw hi hn ho hp' (.app hi') (ExprId.Comparable.left hc)
    case vc6 he₃ _ _ _ =>
      exact (h₂.typable hw hi hn ho hp' (.app hj')
        (ExprId.Comparable.left (ExprId.Comparable.symm hc))).typable_mono he₃
    case' vc7 | vc8 =>
      rename_i hr₁ n₁ hn₁ _ hv _ hr₂ n₂ hn₂ h _ s₅ _ h₅
      have hn₁ := hr₁ n₁ hn₁
      have hn₂ := hr₂ n₂ hn₂
      arena_mono s₅ at hv hn₁ hn₂
      apply finish hv (by arena_mono)
    case vc7 =>
      refine .subtract (k := n₁) ?_ ?_ .zero h₅
      · simpa using hn₁
      simpa [Nat.sub_add_cancel h.le] using hn₂
    case vc8 =>
      refine .subtract (k := n₂) ?_ ?_ h₅ .zero
      · simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using hn₁
      simpa using hn₂
    case vc9 hv _ _ _ _ _ | vc10 hv _ _ _ _ _ => exact decline hv (by arena_mono)

end Metalean.Checker.Fast

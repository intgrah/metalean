/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Change
public import Metalean.Checker.Fast.Declaration.Registration
public import Metalean.Checker.Fast.Declaration.Telescope
public import Metalean.Checker.Fast.Cache.Validity

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Std.WP

set_option experimental.vcgen true

variable (F : FEnv)

def checkEq : CheckM Unit := do
  let .ind _ 0 B ← F.table.find? ``Eq | failure
  guard (decide (B.sig = Eq.sig) && checkEqShape B)
  let p ← F.lookup ``Eq
  let I ← F.inductive? p
  let q ← F.lookup ``Eq.refl
  guard (I.ctors == #[q])
  let α := EExpr.sort (.param `u)
  let t ← translateGenerated F [`u] (.forallE α (.forallE (.bvar 0)
    (.forallE (.bvar 1) (.sort .zero))))
  let e := EExpr.app (.app (.app (.const ``Eq [.param `u]) (.bvar 1)) (.bvar 0)) (.bvar 0)
  let r ← translateGenerated F [`u] (.forallE α (.forallE (.bvar 0) e))
  let eq ← F.get? p
  let refl ← F.get? q
  guard ((← translateClosed F eq.levelParams #[] #[] eq.type) == t)
  guard ((← translateClosed F refl.levelParams #[] #[] refl.type) == r)

def stepQuot (c : EConst ExprRef) (kind : Export.QuotKind) : Option Change := do
  guard (c.name == kind.name)
  Frontend.checkDistinctNames c.levelParams
  let pos ← if kind == .type then pure F.decls.size else F.table.quotPrerequisite kind
  let e ← Export.Tables.quotType kind c.levelParams
  let next ← F.push ⟨c.name, c.levelParams, c.type, .quot kind⟩
  return ⟨{ next with table := F.table.insert c.name (.quot pos kind) }, do
    if kind == .type then checkEq F
    let t ← translateClosed F c.levelParams #[] #[] c.type
    guard (t == (← translateGenerated F c.levelParams e))
    discard (inferSortedLevel F c.levelParams.length t)⟩

section

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F : FEnv} {P : Caches → Prop}

def FEnv.EqTypes (F : FEnv) (D : Interpretation ζ) : Prop :=
  ∃ pos B p q I eq refl,
    F.table.find? ``Eq = some (.ind pos 0 B) ∧ B.sig = Eq.sig ∧ checkEqShape B ∧
    F.lookup ``Eq = some p ∧ F.inductive? p = some I ∧
    F.lookup ``Eq.refl = some q ∧ I.ctors = #[q] ∧
    F.get? p = some eq ∧ F.get? q = some refl ∧
    (∀ u, eq.levelParams = [u] → F.Reads D [u] (n := 0) eq.type
      (.forallE (.sort (.param 0)) (.forallE (.var 0) (.forallE (.var 0) .prop)))) ∧
    ∀ u, refl.levelParams = [u] → ∀ e, D.code p 1 = some e →
      F.Reads D [u] (n := 0) refl.type (.forallE (.sort (.param 0)) (.forallE (.var 0)
        (e.wkClosed.appList [.var 0, .var 1, .var 1])))

theorem checkEq_spec (F : FEnv) (D : Interpretation ζ) (post : Unit → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      ∀ s', Translation.Extends F s' s → F.EqTypes D → post () s' ⦄
    checkEq F
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  vcgen [checkEq]
  case vc1 => exact (Translation.Extends.of_caches (by arena_mono) hv).valid
  case vc2 he _ _ _ _ _ _ _ => exact he.valid
  case vc3 _ htable _ _ hind hsig h₁ h₂ h₃ h₄
      _ _ htype _ _ hreflType hget hget'
      _ s₁ heq _ _ htr _ _ _ hte _ s₂ hrefl _ _ hrr _ _ _ hre =>
    refine hp _ ((hrefl.trans heq).trans (.of_caches (by arena_mono) hv)) ?_
    have ⟨hsig, hshape⟩ := Bool.and_eq_true _ _ |>.mp hsig
    have hl : readLevelExpr [`u] (.param `u) = some (.param 0) := by
      simp [readLevelExpr, List.finIdxOf?]
    refine ⟨_, _, p, q, I, eq, refl, htable.trans (congrArg some hind), of_decide_eq_true hsig,
      hshape, h₁, h₂, h₃, eq_of_beq h₄, hget, hget', ?_, ?_⟩
    · intro u hu
      rw [hu, eq_of_beq hte] at htr
      have hd := htype (D := D) (n := 0) (.forallE (.sort hl)
        (.forallE (.bvar 0 rfl) (.forallE (.bvar 0 rfl) (.sort (u := .zero) rfl))))
      arena_mono s₁ at hd
      have ⟨_, ht, he⟩ := htr.of_denotes s₁.arenaWF .id hd
      rw [Expr.subst_id] at he
      exact he.symm ▸ ht
    intro u hu g hg
    rw [hu, eq_of_beq hre] at hrr
    have hc : F.Generates D [`u] (.const ``Eq [.param `u]) (g.wkClosed : Expr ζ 1 2) := by
      rw [← Expr.instL_param g]
      refine .const (lps := [`u]) (ls := [.param `u]) (us := RawLevel.param) h₁ hg ?_
      exact Fin.forall_fin_one.mpr hl
    have hd := hreflType (D := D) (n := 0) (.forallE (.sort hl)
      (.forallE (.bvar 0 rfl) (.app (.app (.app hc (.bvar 0 rfl)) (.bvar 1 rfl)) (.bvar 1 rfl))))
    arena_mono s₂ at hd
    have ⟨_, ht, he⟩ := hrr.of_denotes s₂.arenaWF .id hd
    rw [Expr.subst_id] at he
    exact he.symm ▸ ht

variable (h : Inference F D E P)
include h

theorem stepQuot_spec (c : EConst ExprRef) (kind : Export.QuotKind) {δ : Change}
    (ha : stepQuot F c kind = some δ) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ s', P s' → s'.arena.Extends s.arena →
      c.name = kind.name →
      ∀ pos, (if kind == .type then some F.decls.size else F.table.quotPrerequisite kind) =
        some pos →
      ∀ e, Export.Tables.quotType kind c.levelParams = some e →
      ∀ G, F.push ⟨c.name, c.levelParams, c.type, .quot kind⟩ = some G →
        δ.next = { G with table := F.table.insert c.name (.quot pos kind) } →
        (kind = .type → F.EqTypes D) →
        ∀ t : Expr ζ c.levelParams.length 0, F.Reads D c.levelParams c.type t →
          E[.nil] ⊢ t typ → (∀ u, F.Generates D c.levelParams e u → t = u) →
          post () s' ⦄
    δ.verify
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨_, hn, h₁⟩ := Option.bind_eq_some_iff.mp ha
  have ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
  dsimp only at h₂
  rw [← apply_ite_left Bind.bind] at h₂
  have ⟨pos, hpos, h₃⟩ := Option.bind_eq_some_iff.mp h₂
  have ⟨e, he, h₄⟩ := Option.bind_eq_some_iff.mp h₃
  have ⟨G, hg, hδ⟩ := Option.bind_eq_some_iff.mp h₄
  cases hδ
  have hs := h.sorted (Γ := .nil (ℓ := c.levelParams.length)) (ρ := fun _ => none) .nil
  constructor
  intro s ⟨hv, hp⟩
  have hc (f : Unit → CheckM Unit) (hk : ∀ t, P t → t.arena.Extends s.arena →
      (kind = .type → F.EqTypes D) → wp (f ()) post (fun _ _ => True) t) :
      wp (if kind == .type then checkEq F >>= f else f ()) post (fun _ _ => True) s := by
    split
    · rw [MonadicWP.wp_bind_eq]
      exact (checkEq_spec F D _).le_wp s ⟨h.valid hv, fun t ht hq =>
        hk t (h.extend hv ht) ht.caches.arena (fun _ => hq)⟩
    next hn => exact hk s hv (.refl _) fun he => (hn (by simp [he])).elim
  dsimp only
  refine hc _ ?_
  intro t ht _ hq
  have htr := h.closed (lps := c.levelParams) (n := 0) (fun _ => none) Metalean.Subst.id #[]
  vcgen [htr, hs]
  all_goals try assumption
  case vc2 => exact .id
  case vc3 hv' _ _ _ _ _ he₂ _ _ => exact h.mono hv' he₂
  case vc4 => exact .nil
  case vc5 hf _ _ _ he₂ _ _ => exact hf.mono he₂.arena
  case vc6 ht _ _ _ hd hbeq _ s' hv' he₃ hl hi =>
    have ⟨t, hr, ht⟩ := ht (by arena_mono) s'.arenaWF hl
    rw [Expr.subst_id] at ht
    have ⟨l, _, hs⟩ := hi ht
    have hname : c.name = kind.name := by simpa [guard] using hn
    refine hp _ hv' (by arena_mono) hname pos hpos e he G hg rfl hq t hr ⟨_, hs⟩ ?_
    intro u hu
    rw [← eq_of_beq hbeq] at hd
    exact ht.unique ((hd hu).mono he₃)

end

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ}
  {F : FEnv} {s₁ s₂ : Caches} {δ : Change}

theorem FEnv.Registrations.eq (hr : F.Registrations D E) (h : F.EqTypes D) :
    ∃ η, F.DeclaresEq D η ∧ (E.get η).block = Eq.block := by
  have ⟨_, _, _, _, _, _, _, ht, hι, hs, _⟩ := h
  have .ind _ he := hr _ _ ht
  exact he rfl rfl hι hs

theorem stepQuot_valid (h : F.Valid D E) (hr : F.Registrations D E) (hs : s₁.Valid F D E)
    (hi : Inference F D E (Caches.Valid F D E))
    (c : EConst ExprRef) (k : Export.QuotKind) (hc : stepQuot F c k = some δ)
    (hv : δ.verify.run s₁ = .ok () s₂) :
    ∃ (ζ' : Sigs) (E' : Env ζ') (D' : Interpretation ζ'),
      δ.next.Valid D' E' ∧ δ.next.Registrations D' E' ∧ s₂.Valid δ.next D' E' := by
  refine checkedTask (stepQuot_spec hi c k hc) hv ⟨hs, ?_⟩
  rintro s hs _ hn p hp b hb G hg he heq t ht hu hgen rfl
  have ⟨ζ', E', D', pre, hd, hv, hr'⟩ :=
    h.quot hr hn hp hb hg (fun hk => hr.eq (heq hk)) ht hu hgen
  rw [he]
  exact ⟨ζ', E', D', hv, hr', hs.map pre hd (FEnv.Extends.push hg).table⟩

end Metalean.Checker.Fast

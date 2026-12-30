/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Literal.Verify
public import Metalean.Checker.Fast.Cache.Validity
public import Metalean.Checker.Fast.Declaration.Change
public import Metalean.Checker.Fast.Declaration.Registration
public import Metalean.Checker.Fast.Declaration.Telescope

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Std.WP

set_option experimental.vcgen true

variable (F : FEnv)

@[inline] def checkType (lps : List Lean.Name) (G : FCtx) (t : ExprRef)
    (requireProp : Bool := false) : CheckM ExprId := do
  let i ← translateClosed F lps #[] G t
  let l ← inferSortedLevel F lps.length i
  if requireProp then guard (← readLevel l).alwaysZero
  return i

def checkAxiom (c : EConst ExprRef) : CheckM Unit :=
  discard (checkType F c.levelParams #[] c.type)

def checkDef (c : EConst ExprRef) (v : ExprRef) (requireProp : Bool := false) : CheckM Unit :=
  binders #[] 0 c.type v
where
  lets (G : FCtx) (expected : ExprId) (v : ExprRef) : CheckM Unit := do
    let tr := translateClosed F c.levelParams #[] G
    let ⟨n, _hn⟩ ← F.source.view v
    match _h : n with
    | .letE u a e =>
      let u ← checkType F c.levelParams G u
      let a ← tr a
      checkAgainst F c.levelParams.length #[] a u
      lets (G.push a) expected e
    | _ => checkAgainst F c.levelParams.length #[] (← tr v) expected
  termination_by v.idx
  decreasing_by
    rw [_h, Export.ExprNode.Below] at _hn
    have ⟨_, _, he⟩ := _hn
    exact he
  result (G : FCtx) (t v : ExprRef) : CheckM Unit := do
    let expected ← checkType F c.levelParams G t requireProp
    lets G expected v
  binders (G : FCtx) (used : UInt64) (t v : ExprRef) : CheckM Unit := do
    let ⟨n, _hn⟩ ← F.source.view t
    match _h : n with
    | .forallE u b =>
      let .lam u' e := (← F.source.view v).val | return ← result G t v
      if u != u' then return ← result G t v
      let a ← checkType F c.levelParams G u
      let x ← mkFVar a used
      binders (G.push x) (used ||| (← info x).localMask) b e
    | _ => result G t v
  termination_by t.idx
  decreasing_by
    rw [_h] at _hn
    exact _hn.2

def addConst (c : EConst ExprRef) (entry : FEntry) (verify : CheckM Unit) : Option Change := do
  Frontend.checkDistinctNames c.levelParams
  let next ← F.push ⟨c.name, c.levelParams, c.type, entry⟩
  return ⟨next, verify⟩

def checkOpaque (c : EConst ExprRef) (v : ExprRef) (requireProp : Bool) : Option Change :=
  addConst F c .opaque (checkDef F c v requireProp)

def stepDef (c : EConst ExprRef) (v : ExprRef) (hints : Export.Hints) : Option Change := do
  let fn ← FDefinition.analyze F v
  let ⟨next, verify⟩ ← addConst F c (.def fn hints) (checkDef F c v)
  return ⟨(verifyOp next F.decls.size c.name).getD next, verify⟩

section

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F : FEnv} {P : Caches → Prop}

def FEnv.Body (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    {n : Nat} (Γ : Ctx ζ lps.length 0 n) (requireProp : Bool) (t v : ExprRef) : Prop :=
  ∃ u e l, F.Reads D lps t u ∧ F.Reads D lps v e ∧ E[Γ] ⊢ u : .sort l ∧
    E[Γ] ⊢ e : u ∧ (requireProp → l = .zero)

variable (h : Inference F D E P)
include h

theorem checkType_spec {lps : List Lean.Name} {n m : Nat} {Γ : Ctx ζ lps.length 0 n}
    {ρ : Nat → Option Nat} (hΓ : E[Γ] ⊢ ok) (τ : Metalean.Subst ζ lps.length m n)
    (G : FCtx) (t : ExprRef) (requireProp : Bool) (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧ FCtx.Denotes s.arena D ρ G τ ∧
      ∀ i s', P s' → s'.arena.Extends s.arena →
        ∀ u l, F.Reads D lps t u → ExprId.Denotes s'.arena D ρ 0 i (u.subst τ) →
          E[Γ] ⊢ u.subst τ : .sort l → (requireProp → l = .zero) → post i s' ⦄
    checkType F lps G t requireProp
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hρ, hg, hp⟩
  have hs := h.sorted (ρ := ρ) hΓ
  vcgen [checkType, h.closed ρ τ, hs]
  all_goals try assumption
  case vc4 he _ _ => exact hρ.mono he
  case' vc6 ht s₂ hv₂ he₂ hl hs _ _ hm hz | vc7 ht s₂ hv₂ he₂ hl hs hn =>
    have ⟨u, hu, hd⟩ := ht he₂ s₂.arenaWF hl
    have ⟨l, hl, hty⟩ := hs hd
    refine hp _ _ hv₂ (by arena_mono) u _ hu hd hty ?_
  case vc6 =>
    intro _
    exact (Level.eval_eq_zero_iff (fun _ => Nat.one_ne_zero) _).mp
      ((hl.flags s₂.arenaWF hm).1.mp hz)
  case vc7 => exact fun h => (hn h).elim

theorem checkAxiom_spec (c : EConst ExprRef) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ s', P s' → s'.arena.Extends s.arena →
      ∀ (t : Expr ζ c.levelParams.length 0) l, F.Reads D c.levelParams c.type t →
        E[.nil] ⊢ t : .sort l → post () s' ⦄
    checkAxiom F c
    ⦃ post; fun _ _ => True ⦄ := by
  have ht := checkType_spec h (Γ := .nil (ℓ := c.levelParams.length)) (ρ := fun _ => none)
    .nil Metalean.Subst.id
  vcgen [checkAxiom, ht]
  case vc1 => assumption
  case vc2 => exact .nil
  case vc3 => exact .id
  case vc4 hp _ _ hv he t _ hr _ hty =>
    rw [Expr.subst_id] at hty
    exact hp _ hv he t _ hr hty

theorem checkDef.lets_spec (c : EConst ExprRef) {n : Nat} {Γ : Ctx ζ c.levelParams.length 0 n}
    {ρ : Nat → Option Nat} (hΓ : E[Γ] ⊢ ok) (G : FCtx) (t : ExprId) (v : ExprRef)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧
      ∃ (m : Nat) (τ : Metalean.Subst ζ c.levelParams.length m n), ∃ u,
        FCtx.Denotes s.arena D ρ G τ ∧ ExprId.Denotes s.arena D ρ 0 t u ∧ E[Γ] ⊢ u typ ∧
        ∀ s', P s' → s'.arena.Extends s.arena →
          (∃ e, F.Reads D c.levelParams v e ∧ E[Γ] ⊢ e.subst τ : u) → post () s' ⦄
    checkDef.lets F c G t v
    ⦃ post; fun _ _ => True ⦄ := by
  have hc := h.against (ρ := ρ) hΓ
  induction v using (measure ExprRef.idx).wf.induction generalizing G post with
  | h v ih =>
    constructor
    intro s ⟨hv, hρ, m, τ, t', hg, ht, ⟨l, hty⟩, hp⟩
    have hs := checkType_spec h (ρ := ρ) hΓ τ
    rw [checkDef.lets]
    have hl (e : ExprRef) G post :=
      CheckM.spec_of_imp (e.idx < v.idx) (fun he => ih e he G post)
    vcgen [hs, hc, hl, h.closed ρ τ]
    all_goals try assumption
    case vc5 he _ _ _ _ _ => exact hg.mono he
    case vc7 | vc12 => exact hρ.mono (by arena_mono)
    case vc9 hd hty _ _ he _ _ => exact ⟨_, hd.mono he, _, hty⟩
    case vc10 => grind [Export.ExprNode.Below]
    case vc13 hv _ _ _ hn _ _ _ d _ hd hd' hd₁ _ _ _ _ ha s₄ _ he₄ hl₂ hs₂ =>
      arena_mono s₄ at hg ht hd'
      have ⟨r, hr₁, hr₂⟩ := ha he₄ s₄.arenaWF hl₂
      refine ⟨m + 1, Fin.snoc τ (r.subst τ), t', .push hg hr₂, ht, ⟨l, hty⟩, ?_⟩
      intro s₅ hv₅ _ ⟨e, he, he'⟩
      apply hp _ hv₅ (by arena_mono)
      refine ⟨.letE d r e, ?_, ?_⟩
      · exact .of_view hv hn fun _ hj => .letE hj hd hr₁ he
      apply Defeq.left
      apply Defeq.zeta hd₁ (hs₂ hd' hr₂) hty
      rw [Expr.inst, Expr.subst_subst, Metalean.Subst.lift_comp_extend, Metalean.Subst.comp_id]
      exact he'
    case vc17 he _ _ => exact hρ.mono he
    case vc19 he _ _ => exact ⟨_, ht.mono he, _, hty⟩
    case vc20 ha s' hv he₂ hl hs =>
      arena_mono s' at ht
      have ⟨e, hr, hd⟩ := ha he₂ s'.arenaWF hl
      exact hp _ hv (by arena_mono) ⟨e, hr, hs ht hd⟩

theorem checkDef.result_spec (c : EConst ExprRef) (requireProp : Bool) (G : FCtx)
    (t v : ExprRef) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∃ (n : Nat) (Γ : Ctx ζ c.levelParams.length 0 n), ∃ ρ used,
      E[Γ] ⊢ ok ∧ FCtx.Binders s.arena D Γ ρ G used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        F.Body D E c.levelParams Γ requireProp t v → post () s' ⦄
    checkDef.result F c requireProp G t v
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, n, Γ, ρ, used, hΓ, hg, hp⟩
  have hs := checkType_spec h (ρ := ρ) hΓ Metalean.Subst.id
  have hl := checkDef.lets_spec h c (ρ := ρ) hΓ
  vcgen [checkDef.result, hs, hl]
  case vc1 | vc4 => assumption
  case vc2 => exact hg.locals
  case vc3 => exact hg.denotes
  case vc5 he _ _ _ _ _ _ => exact hg.locals.mono he
  case vc6 he u _ hu hd hty hz =>
    rw [Expr.subst_id] at hd hty
    refine ⟨n, Metalean.Subst.id, u, hg.denotes.mono he, hd, ⟨_, hty⟩, ?_⟩
    intro s₃ hv₃ _ ⟨e, hr, hr'⟩
    rw [Expr.subst_id] at hr'
    exact hp _ hv₃ (by arena_mono) ⟨u, e, _, hu, hr, hty, hr', hz⟩

theorem checkDef.binders_spec (c : EConst ExprRef) (requireProp : Bool) (G : FCtx)
    (used : UInt64) (t v : ExprRef) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∃ (n : Nat) (Γ : Ctx ζ c.levelParams.length 0 n), ∃ ρ,
      E[Γ] ⊢ ok ∧ FCtx.Binders s.arena D Γ ρ G used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        F.Body D E c.levelParams Γ requireProp t v → post () s' ⦄
    checkDef.binders F c requireProp G used t v
    ⦃ post; fun _ _ => True ⦄ := by
  induction t using (measure ExprRef.idx).wf.induction generalizing G used v post with
  | h t ih =>
    constructor
    intro s ⟨hv, n, Γ, ρ, hΓ, hg, hp⟩
    have hs := checkType_spec h (ρ := ρ) hΓ Metalean.Subst.id
    rw [checkDef.binders]
    have hb (b : ExprRef) G used e post :=
      CheckM.spec_of_imp (b.idx < t.idx) (fun he => ih b he G used e post)
    vcgen [hs, hb, checkDef.result_spec h]
    case vc1 | vc3 | vc9 | vc11 => exact hv
    case vc2 | vc10 | vc12 => exact ⟨n, Γ, ρ, used, hΓ, hg, hp⟩
    case vc4 => exact hg.locals
    case vc5 => exact hg.denotes
    case vc6 => grind [Export.ExprNode.Below]
    case vc7 hv₂ _ _ _ _ _ _ _ _ _ he _ _ _ _ _ =>
      exact h.mono hv₂ he
    case vc8 ht u b hn _ hv u' e hm hne _ _ ha d _ hd₁ hd₂ hty _ _
        s₃ he₃ _ hx hf _ hd =>
      rw [Expr.subst_id] at hd₂ hty
      have hg₃ := (hg.mono ha).push he₃.arena s₃.arenaWF hd₂ hx hf hd
      refine ⟨n + 1, Γ.snoc d, _, hΓ.snoc ⟨_, hty⟩, hg₃, ?_⟩
      intro s₄ h₄ _ ⟨w, a, k, hw, ha', hw₁, ha₁, hk⟩
      apply hp _ h₄ (by arena_mono)
      refine ⟨.forallE d w, .lam d a, .imax _ k, ?_, ?_, .forallEDF hty hw₁ hw₁,
        .lamDF hty hw₁ hw₁ ha₁ ha₁, ?_⟩
      · exact .of_view ht hn fun _ hj => .forallE hj hd₁ hw
      · refine .of_view hv hm fun _ hj => ?_
        rw [← (show u = u' by simpa using hne)] at hj
        exact .lam hj hd₁ ha'
      exact fun h => (Level.imax_eq_zero_iff _ _).mpr (hk h)

theorem checkDef_spec (c : EConst ExprRef) (v : ExprRef) (requireProp : Bool)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ s', P s' → s'.arena.Extends s.arena →
      F.Body D E c.levelParams .nil requireProp c.type v → post () s' ⦄
    checkDef F c v requireProp
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [checkDef, checkDef.binders_spec h]
  · assumption
  rename_i hp
  exact ⟨0, .nil, fun _ => none, .nil, .nil, hp⟩

variable {s₁ s₂ : Caches} {δ : Change} (hw : D.WF F E)

omit h in
theorem addConst_eq {c : EConst ExprRef} {entry : FEntry} {verify : CheckM Unit}
    (ha : addConst F c entry verify = some δ) :
    F.push ⟨c.name, c.levelParams, c.type, entry⟩ = some δ.next ∧ δ.verify = verify := by
  have ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ha
  have ⟨_, hp, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  exact ⟨hp, rfl⟩

include hw

theorem addAxiom_sound (c : EConst ExprRef) (hs : P s₁)
    (ha : addConst F c .axiom (checkAxiom F c) = some δ) (hr : δ.verify.run s₁ = .ok () s₂) :
    P s₂ ∧ s₂.arena.Extends s₁.arena ∧ D.Adds F E δ.next .axiom c.levelParams.length := by
  have ⟨hp, hv⟩ := addConst_eq ha
  rw [hv] at hr
  refine checkedTask (checkAxiom_spec h c) hr ⟨hs, ?_⟩
  rintro s hs he t l ht hu rfl
  refine ⟨hs, he, hw.push_const hp (.axiom t) ht ⟨_, hu⟩ (.axiom ⟨_, hu⟩) ?_⟩
  exact .axiom (η := .here) (by simp [Interpretation.push, Head.here]) rfl (Env.get_here _ _)

theorem checkOpaque_sound (c : EConst ExprRef) (v : ExprRef) (requireProp : Bool) (hs : P s₁)
    (ha : checkOpaque F c v requireProp = some δ) (hr : δ.verify.run s₁ = .ok () s₂) :
    P s₂ ∧ s₂.arena.Extends s₁.arena ∧ D.Adds F E δ.next .opaque c.levelParams.length := by
  have ⟨hp, hv⟩ := addConst_eq ha
  rw [hv] at hr
  refine checkedTask (checkDef_spec h c v requireProp) hr ⟨hs, ?_⟩
  rintro s hs he ⟨t, e, l, ht, _, hu, hv, _⟩ rfl
  refine ⟨hs, he, hw.push_const hp (.opaque t) ht ⟨_, hu⟩ (.opaque hv ⟨_, hu⟩) ?_⟩
  exact .opaque (η := .here) (by simp [Interpretation.push, Head.here]) rfl (Env.get_here _ _)

private theorem stepDef_checked (c : EConst ExprRef) (v : ExprRef) (hints : Export.Hints)
    (hs : P s₁) (ha : stepDef F c v hints = some δ) (hr : δ.verify.run s₁ = .ok () s₂) :
    ∃ d G, F.push ⟨c.name, c.levelParams, c.type, .def d hints⟩ = some G ∧ d.Valid F ∧
      δ.next = (verifyOp G F.decls.size c.name).getD G ∧
      P s₂ ∧ s₂.arena.Extends s₁.arena ∧ D.Adds F E G .def c.levelParams.length := by
  simp only [stepDef, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
  have ⟨d, hd, δ', hg, he⟩ := ha
  cases he
  have ⟨hp, hv⟩ := addConst_eq hg
  have ⟨hvalue, hd⟩ := FDefinition.analyze_valid hd
  change δ'.verify.run s₁ = _ at hr
  rw [hv] at hr
  refine ⟨d, δ'.next, hp, hd, rfl, ?_⟩
  refine checkedTask (checkDef_spec h c v false) hr ⟨hs, ?_⟩
  rintro s hs he ⟨t, e, l, ht, hv, hu, hty, _⟩ rfl
  refine ⟨hs, he, hw.push_const hp (.def t e) ht ⟨_, hu⟩ (.def ⟨_, hu⟩ hty) ?_⟩
  refine .def (η := .here) (by simp [Interpretation.push, Head.here]) rfl ?_ (Env.get_here _ _)
  rw [hvalue]
  have hf := FEnv.Extends.push hp
  exact hv.map_mono (.push hw.supported hp) hf.source hf.lookup

theorem stepDef_sound (c : EConst ExprRef) (v : ExprRef) (hints : Export.Hints) (hs : P s₁)
    (ha : stepDef F c v hints = some δ) (hr : δ.verify.run s₁ = .ok () s₂) :
    P s₂ ∧ s₂.arena.Extends s₁.arena ∧ D.Adds F E δ.next .def c.levelParams.length := by
  have ⟨_, G, _, _, hn, hs, he, hf, a, D', hext, hok, hval, hsup⟩ :=
    stepDef_checked h hw c v hints hs ha hr
  rw [hn]
  have ⟨hm, _, hm', _⟩ := verifyOp_extends G F.decls.size c.name
  exact ⟨hs, he, hm.trans hf, a, D', hext, hok, hval.mono hm hm'.get, hsup.mono hm⟩

end

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F G : FEnv} {s₁ s₂ : Caches}

theorem FEnv.Valid.pushConst {c : FConst} {kind : ConstKind}
    (h : F.Valid D E) (hr : F.Registrations D E) (hp : F.push c = some G)
    (ha : s₂.Valid F D E ∧ s₂.arena.Extends s₁.arena ∧ D.Adds F E G kind c.nlevels)
    (he : (∀ i, c.entry ≠ .inductive i) ∧ (∀ i, c.entry ≠ .recr i) ∧
      (∀ d hints, c.entry = .def d hints → d.Valid F) ∧ (∀ k, c.entry ≠ .quot k)) :
    ∃ (ζ' : Sigs) (E' : Env ζ') (D' : Interpretation ζ'),
      G.Valid D' E' ∧ G.Registrations D' E' ∧ s₂.Valid G D' E' := by
  have ⟨hs, _, hf, a, D', hd, hw⟩ := ha
  have ht : G.table = F.table := (congrArg FEnv.table (FEnv.push_eq_some_iff.mp hp).2).symm
  have ⟨hi, hr', ha, hq⟩ := he
  exact ⟨_, _, D', h.push hp (.step .refl) hd hw hi hr' ha (fun _ h => (hq _ h).elim),
    hr.map (.step .refl) hd hf ht, hs.map (.step .refl) hd hf⟩

theorem stepDef_valid {δ : Change} (h : F.Valid D E) (hr : F.Registrations D E)
    (hs : s₁.Valid F D E) (hi : Inference F D E (Caches.Valid F D E))
    (c : EConst ExprRef) (v : ExprRef) (hints : Export.Hints)
    (hc : stepDef F c v hints = some δ) (hv : δ.verify.run s₁ = .ok () s₂) :
    ∃ (ζ' : Sigs) (E' : Env ζ') (D' : Interpretation ζ'),
      δ.next.Valid D' E' ∧ δ.next.Registrations D' E' ∧ s₂.Valid δ.next D' E' := by
  have ⟨d, G, hp, hd, hn, ha⟩ := stepDef_checked hi h.wf c v hints hs hc hv
  have ⟨_, _, D', hg, hr', hs'⟩ := h.pushConst hr hp ha (by simp [hd])
  rw [hn]
  have ⟨hf, _, _, ht⟩ := verifyOp_extends G F.decls.size c.name
  exact ⟨_, _, D', hg.verifyOp (FEnv.lookup_push hp), hr'.map .refl (.refl D') hf ht,
    hs'.map .refl (.refl D') hf⟩

end Metalean.Checker.Fast

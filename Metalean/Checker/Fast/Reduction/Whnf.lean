/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Fast.Acceleration.Reduce
public import Metalean.Checker.Fast.Translation.Import
public import Metalean.Checker.Fast.Arena.Spine

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP Acceleration

set_option experimental.vcgen true

section

def betaSpine (f : ExprId) (args : Array ExprId) (ls : Array LevelId := #[]) : CheckM ExprId :=
  go f #[] 0
where
  go (e : ExprId) (G : FCtx) (i : Nat) : CheckM ExprId := do
    let s ← get
    let ⟨c, _hc⟩ ← (s.arena.get? e).attach
    match _h : c.node with
    | .lam _ b =>
      if let some x := args[i]? then return ← go b (G.push x) (i + 1)
    | .letE _ v b => return ← go b (G.push (← instMany G v ls)) i
    | .app g xs => if xs.size == 1 then
      let ⟨d, _hd⟩ ← (s.arena.get? g).attach
      match _hg : d.node with
      | .lam _ b => return ← go b (G.push (← instMany G (← xs[0]?) ls)) i
      | _ => pure ()
    | _ => pure ()
    let v ← instMany G e ls
    if i == args.size then return v
    apps v (if i == 0 then args else args.extract i args.size)
  termination_by e.idx
  decreasing_by
    all_goals
      have hb := s.arenaWF.below _hc
      rw [_h] at hb
      simp only [ExprNode.Below] at hb
    · exact hb.2
    · have ⟨_, _, h⟩ := hb
      exact h
    have hd := s.arenaWF.below _hd
    rw [_hg, ExprNode.Below] at hd
    exact Nat.lt_trans hd.2 hb.1

variable {a : LocalArena} {ls : Array LevelId} {G : FCtx} {i v r : ExprId}
  {args : List ExprId}

def betaSpine.Applies (a : LocalArena) (ls : Array LevelId) (G : FCtx) (i : ExprId)
    (args : List ExprId) (r : ExprId) : Prop :=
  ∀ {b : LocalArena}, b.Extends a → b.WF →
    ∀ {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {ρ : Nat → Option Nat} {ℓ₁ ℓ₂ m n : Nat}
      {σ : Param ℓ₁ → RawLevel ℓ₂} {τ : Metalean.Subst ζ ℓ₂ m n}
      {e : Expr ζ ℓ₁ (n + m)} {xs : List (Expr ζ ℓ₂ n)},
    E ⊢ ok → LevelId.Arguments b ls σ → FCtx.Denotes b D ρ G τ →
    ExprId.Denotes b D ρ m i e → List.Forall₂ (ExprId.Denotes b D ρ 0) args xs →
    ∃ d, ExprId.Denotes b D ρ 0 r d ∧
      Step E ((e{fun p => (⟦σ p⟧ : Level ℓ₂)}.subst (Fin.append Metalean.Subst.id τ)).appList xs) d

namespace betaSpine.Applies

theorem inst {ys : Array ExprId} (hi : Subst.Applies a (.inst G ls) 0 i v)
    (he : ys.toList = args) (hr : ExprId.Apps a v ys r) :
    Applies a ls G i args r := by
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ _ hl hg hd hx
  arena_mono b at hi hr
  have hd := Subst.Applies.inst ha hi hl hg hd
  subst args
  exact ⟨_, hd.apps_list (xs := ys) hr hx, .refl⟩

theorem lam {t j x : ExprId} (hn : a.node? i = some (.lam t j))
    (h : Applies a ls (G.push x) j args r) : Applies a ls G i (x :: args) r := by
  intro b hb ha _ _ E _ _ _ _ _ _ _ _ _ hw hl hg hd hx
  obtain ⟨_, _, rfl, _, hd⟩ := hd.of_lam (hb.node hn)
  cases hx with
  | cons hx hxs =>
    have ⟨d, hr, hs⟩ := h hb ha hw hl (hg.push hx) hd hxs
    refine ⟨d, hr, ?_⟩
    rw [Expr.appList_cons]
    apply Step.trans (Step.appList hw _ ⟨fun hΓ => WHRed.beta_defeq hw hΓ⟩)
    rw [Expr.inst_subst_lift]
    rwa [Fin.append_snoc] at hs

theorem letE {t j x : ExprId} (hn : a.node? i = some (.letE t v j))
    (hi : Subst.Applies a (.inst G ls) 0 v x)
    (h : Applies a ls (G.push x) j args r) : Applies a ls G i args r := by
  intro b hb ha _ _ E _ _ _ _ _ _ _ _ _ hw hl hg hd hx
  arena_mono b at hn hi
  obtain ⟨_, _, _, rfl, _, hv, hd⟩ := hd.of_letE hn
  have hv := Subst.Applies.inst ha hi hl hg hv
  have ⟨d, hr, hs⟩ := h hb ha hw hl (hg.push hv) hd hx
  refine ⟨d, hr, ?_⟩
  apply Step.trans (Step.appList hw _ ⟨fun _ => WHRed.zeta_defeq⟩)
  rw [Expr.inst_subst_lift]
  rwa [Fin.append_snoc] at hs

theorem app {f t j x : ExprId} {ys : Array ExprId} (hn : a.node? i = some (.app f ys))
    (hf : a.node? f = some (.lam t j)) (hs : ys.size = 1) (hy : ys[0]? = some v)
    (hi : Subst.Applies a (.inst G ls) 0 v x)
    (h : Applies a ls (G.push x) j args r) : Applies a ls G i args r := by
  obtain ⟨y, rfl⟩ := Array.size_eq_one_iff.mp hs
  obtain rfl : y = v := Option.some.inj hy
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ hw hl hg hd hx
  arena_mono b at hn hi
  obtain ⟨g, _, rfl, hd, hv⟩ := hd.of_app_fin hn
  have hv := Subst.Applies.inst ha hi hl hg (hv 0)
  exact h.lam hf hb ha (xs := _ :: _) hw hl hg hd (.cons hv hx)

end betaSpine.Applies

theorem ExprId.drop_args (args : Array ExprId) (i : Nat) :
    (if i == 0 then args else args.extract i args.size).toList = args.toList.drop i := by
  split
  · next h => simp [eq_of_beq h]
  rw [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

theorem ExprId.drop_args_cons {args : Array ExprId} {i : Nat} {x : ExprId}
    (h : args[i]? = some x) : args.toList.drop i = x :: args.toList.drop (i + 1) := by
  simpa [h] using List.drop_eq_getElem?_toList_append (l := args.toList) (i := i)

theorem betaSpine.go_spec (args : Array ExprId) (ls : Array LevelId) (e : ExprId) (G : FCtx)
    (i : Nat) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidReplacements ∧ ∀ r s', Subst.Extends s' s →
      betaSpine.Applies s'.arena ls G e (args.toList.drop i) r → post r s' ⦄
    betaSpine.go args ls e G i
    ⦃ post; fun _ _ => True ⦄ := by
  induction e using (measure ExprId.idx).wf.induction generalizing G i post with
  | h e ih =>
    constructor
    intro s ⟨hv, hp⟩
    have hn {j : ExprId} (c : {x // s.arena.get? j = some x}) {n : ExprNode} (h : c.val.node = n) :
        s.arena.node? j = some n := by simp [LocalArena.node?, c.property, h]
    rw [betaSpine.go]
    have hs (b : ExprId) G i post :=
      CheckM.spec_of_imp (b.idx < e.idx) (fun hb => ih b hb G i post)
    extract_lets finish
    have hfinish : wp (finish ()) post (fun _ _ => True) s := by
      unfold finish
      vcgen [apps_result_spec]
      case vc1 => exact hv
      case vc2 he hi h =>
        exact hp _ _ he (Applies.inst (ys := #[]) hi (by simp [eq_of_beq h]) rfl)
      case vc3 he hi _ _ _ he' hr =>
        exact hp _ _ ((Subst.Extends.of_caches he' he.valid).trans he)
          (Applies.inst (hi.mono he'.arena) (ExprId.drop_args _ _) hr)
    clear_value finish
    vcgen -errorOnMissingSpec [hs]
    all_goals try assumption
    case vc7 he _ | vc11 he _ => exact he.valid
    case vc1 c _ _ _ h _ _ => exact (s.arenaWF.nodeBelow (hn c h)).2
    case vc3 c _ _ _ h _ hx _ _ he hr =>
      apply hp _ _ he
      rw [ExprId.drop_args_cons hx]
      exact hr.lam (he.caches.arena.node (hn c h))
    case vc6 c _ _ _ _ h _ _ _ _ =>
      have ⟨_, _, hb⟩ := s.arenaWF.nodeBelow (hn c h)
      exact hb
    case vc8 c _ _ _ _ h _ _ he hi _ s' he' hr =>
      have hn := hn c h
      arena_mono s' at hn hi
      exact hp _ _ (he'.trans he) (hr.letE hn hi)
    case vc10 c _ _ _ h _ d _ _ _ hg _ _ _ _ _ _ =>
      exact Nat.lt_trans (s.arenaWF.nodeBelow (hn d hg)).2 (s.arenaWF.nodeBelow (hn c h)).1
    case vc12 c _ _ _ h hy d _ _ _ hg _ hx _ _ he hi _ s' he' hr =>
      have hf := hn d hg
      have hn := hn c h
      arena_mono s' at hn hf hi
      exact hp _ _ (he'.trans he) (hr.app hn hf (eq_of_beq hy) hx hi)

@[spec] theorem betaSpine_spec (f : ExprId) (args : Array ExprId) (ls : Array LevelId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidReplacements ∧ ∀ r s', Subst.Extends s' s →
      betaSpine.Applies s'.arena ls #[] f args.toList r → post r s' ⦄
    betaSpine f args ls
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [betaSpine, betaSpine.go_spec]
  · assumption
  rename_i hp _ _ he h
  exact hp _ _ he h

theorem betaSpine.Applies.closed {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ}
    {ρ : Nat → Option Nat} {ℓ n : Nat} {e : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)}
    {b : LocalArena} (h : Applies a #[] #[] i args r) (hb : b.Extends a) (ha : b.WF)
    (hE : E ⊢ ok) (hd : ExprId.Denotes b D ρ 0 i e)
    (hx : List.Forall₂ (ExprId.Denotes b D ρ 0) args xs) :
    ∃ d, ExprId.Denotes b D ρ 0 r d ∧ Step E (e.appList xs) d := by
  have hr := h hb ha hE .nil .nil hd hx
  rw [Fin.append_zero_right, show (fun p => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl,
    Expr.instL_param, Expr.subst_id] at hr
  exact hr

variable (F : @& FEnv)

@[inline] def isDelta (e : ExprId) : CheckM (Option Export.Hints) := do
  let some (p, _, _) ← constApp e | return none
  let .def _ h := (← F.get? p).entry | return none
  return some h

@[spec] theorem isDelta_spec (i : ExprId) (post : Option Export.Hints → Caches → Prop) :
    ⦃ fun s => ∀ h, post h s ⦄
    isDelta F i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [isDelta] <;> solve_by_elim

end

variable (F : @& FEnv)

def applySource (lps : @& List Lean.Name) (ls : @& Array LevelId) (args : @& Array ExprId)
    (G : FCtx) (i : Nat) (e : Export.ExprRef) : CheckM ExprId := do
  let ⟨n, _hn⟩ ← F.source.view e
  match _h : n with
  | .lam _ b =>
    if let some x := args[i]? then return ← applySource lps ls args (G.push x) (i + 1) b
  | .letE _ v b =>
    let x ← translateClosed F lps ls G v
    return ← applySource lps ls args (G.push x) i b
  | _ => pure ()
  let x ← translateClosed F lps ls G e
  if i == args.size then return x
  betaSpine x (if i == 0 then args else args.extract i args.size)
termination_by e.idx
decreasing_by
  all_goals rw [_h, Export.ExprNode.Below] at _hn
  · exact _hn.2
  have ⟨_, _, h⟩ := _hn
  exact h

@[inline] def normalizeMajor (normalize : ExprId → CheckM ExprId) (x : ExprId)
    (expandNat : Bool) : CheckM ExprId := do
  let maj ← normalize x
  match ← node maj with
  | .natLit n => if expandNat then natCtor F n else pure maj
  | .strLit s => do normalize (← strLitExpand F s)
  | .byteArrayLit bs => byteArrayLitExpand F bs
  | _ => pure maj

@[inline] def FRecursor.withRule (r : @& FRecursor) (maj : ExprId)
    (k : FRule → Array ExprId → CheckM ExprId) : CheckM (Option ExprId) := do
  let some (ctor, _, xs) ← constApp maj | return none
  let some rule := r.rules.find? (·.ctor == ctor) | return none
  guard (rule.nfields ≤ xs.size)
  return some (← k rule (xs.extract (xs.size - rule.nfields) xs.size))

@[inline] def eliminate (normalize : ExprId → CheckM ExprId)
    (lps : @& List Lean.Name) (d : @& FDefinition)
    (ls : @& Array LevelId) (args : @& Array ExprId) : CheckM (Option ExprId) := do
  match d.direct with
  | .recr i j =>
    let x ← args[j]?
    let r ← F.recursors[i]?
    run r x none
  | .cases i e xs =>
    let bindings := if args.size == d.lambdas then args else args.extract 0 d.lambdas
    let x ← translateClosed F lps ls bindings e
    let r ← F.recursors[i]?
    run r x (some (xs, bindings))
  | .none | .ctor .. => return none
where
  @[inline] run (r : FRecursor) (x : ExprId)
      (refs : Option (Array Export.ExprRef × FCtx)) : CheckM (Option ExprId) := do
    let maj ← normalizeMajor F normalize x true
    r.withRule maj fun rule fields => do
      let rest := if args.size == d.lambdas then fields else fields ++ args.extract d.lambdas
      match refs with
      | none => betaSpine (← args[d.lambdas - r.common + rule.minor]?) rest
      | some (xs, bindings) =>
        let minor ← xs[xs.size - r.common + rule.minor]?
        applySource F lps ls rest bindings 0 minor

@[specialize] def unfoldDefinition (normalize : ExprId → CheckM ExprId) (read : Number)
    (e : ExprId) :
    CheckM ExprId := do
  if let some w := (← memo e).delta.get? then return w
  let some (p, ls, args) ← constApp e | failure
  let c ← F.get? p
  let .def v _ := c.entry | failure
  let w ← if let some a ← reduceLiteral F read p args then pure a
  else if args.size < v.lambdas then applySource F c.levelParams ls args #[] 0 v.value
  else do
    if let some w ← eliminate F normalize c.levelParams v ls args then pure w
    else
      let G := if args.size == v.lambdas then args else args.extract 0 v.lambdas
      applySource F c.levelParams ls args G v.lambdas v.body
  modifyMemo e w fun m => { m with delta := .some w }

def projections (p : Nat) (e : ExprId) (n : Nat) : CheckM (Array ExprId) :=
  (Array.range n).mapM fun i => intern (.proj p i e)

def projType (p idx : Nat) (e t : ExprId) : CheckM ExprId := do
  let some (q, ls, ps) ← constApp t | failure
  guard (q == p)
  let I ← F.inductive? p
  guard (I.hasProjections && ps.size == I.numParams)
  let ctor ← F.get? (← I.ctors[0]?)
  let .ctor _ n := ctor.entry | failure
  guard (idx < n)
  let mut b := ctor.type
  for _ in [:ps.size + idx] do
    let .forallE _ u := (← F.source.view b).val | failure
    b := u
  let .forallE t _ := (← F.source.view b).val | failure
  translateClosed F ctor.levelParams ls (ps ++ (← projections p e idx)) t

def reduceProj (p idx : Nat) (e : ExprId) (args : Array ExprId) : CheckM (Option ExprId) := do
  let some (c, ls, xs) ← constApp e | return none
  let entry ← F.get? c
  match entry.entry with
  | .ctor q n =>
    if p != q || idx ≥ n || xs.size < n then return none
    return some (← betaSpine (← xs[xs.size - n + idx]?) args)
  | .def d _ =>
    let .ctor r fields := d.direct | return none
    unless p == r && idx < fields.size && xs.size == d.lambdas do return none
    let field ← fields[idx]?
    return some (← applySource F entry.levelParams ls args xs 0 field)
  | _ => return none

def etaStruct (t e : ExprId) : CheckM (Option ExprId) := do
  let some (p, ls, ps) ← constApp t | return none
  let some I := F.inductive? p | return none
  unless I.hasEta && ps.size == I.numParams do return none
  let c ← I.ctors[0]?
  let .ctor _ n := (← F.get? c).entry | failure
  return some (← apps (← intern (.const c ls)) (ps ++ (← projections p e n)))

def iotaStep (r : FRecursor) (ls : Array LevelId) (args : Array ExprId) (maj : ExprId) :
    CheckM (Option ExprId) :=
  r.withRule maj fun rule fields => do
    let extra := args.extract (r.common + r.numIndices + 1) args.size
    let minor ← args[rule.minor]?
    if rule.hypotheses.isEmpty then return ← betaSpine minor (fields ++ extra)
    let bindings := args.extract 0 r.common ++ fields
    let hs ← rule.hypotheses.mapM (translateClosed F r.levelParams ls bindings)
    betaSpine minor (fields ++ hs ++ extra)

@[specialize] def quotIota (normalize : ExprId → CheckM ExprId) (args : Array ExprId) (i : Nat) :
    CheckM (Option ExprId) := do
  let some a := args[i]? | return none
  let some (p, _, xs) ← constApp (← normalize a) | return none
  if h : xs.size = 3 then
    let .quot .ctor := (← F.get? p).entry | return none
    return some (← betaSpine (← args[3]?) (#[xs[2]] ++ args.extract (i + 1) args.size))
  return none

@[specialize] def reduceRec (normalize infer : ExprId → CheckM ExprId)
    (equal : ExprId → ExprId → CheckM Bool) (r : FRecursor) (ls : Array LevelId)
    (args : Array ExprId) : CheckM (Option ExprId) := do
  let some a := args[r.common + r.numIndices]? | return none
  if r.rules.isEmpty then return none
  if r.k then
    let some (pos, us, ps) ← constApp (← normalize (← infer a)) | return none
    let I ← F.inductive? pos
    let ctor ← intern (.const (← I.ctors[0]?) us)
    let x ← apps ctor (ps.extract 0 I.numParams)
    if ← equal (← infer x) (← infer a) then return ← iotaStep F r ls args x
    return none
  let maj ← normalizeMajor F normalize a true
  if let some b ← iotaStep F r ls args maj then return some b
  let rule ← r.rules[0]?
  let .ctor p _ := (← F.get? rule.ctor).entry | failure
  let I ← F.inductive? p
  unless I.hasEta do return none
  let t ← normalize (← infer maj)
  let some x ← etaStruct F t maj | return none
  iotaStep F r ls args x

section

open Lean.Order

variable {γ : Type} [Lean.Order.PartialOrder γ] (normalize : γ → ExprId → CheckM ExprId)

@[partial_fixpoint_monotone] theorem monotone_eliminate (lps : List Lean.Name) (d : FDefinition)
    (ls : Array LevelId) (args : Array ExprId) (h : monotone normalize) :
    monotone (fun x => eliminate F (normalize x) lps d ls args) := by
  apply monotone_compose (g := fun f => eliminate F f lps d ls args) h
  unfold eliminate eliminate.run normalizeMajor
  repeat' monotonicity

@[partial_fixpoint_monotone] theorem monotone_unfoldDefinition (read : γ → Number) (e : ExprId)
    (h : monotone normalize) (hr : monotone read) :
    monotone (fun x => unfoldDefinition F (normalize x) (read x) e) := by
  unfold unfoldDefinition
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

@[partial_fixpoint_monotone] theorem monotone_quotIota (args : Array ExprId) (i : Nat)
    (h : monotone normalize) : monotone (fun x => quotIota F (normalize x) args i) := by
  apply monotone_compose (g := fun f => quotIota F f args i) h
  unfold quotIota
  repeat' monotonicity

@[partial_fixpoint_monotone] theorem monotone_reduceRec (infer : γ → ExprId → CheckM ExprId)
    (equal : γ → ExprId → ExprId → CheckM Bool) (r : FRecursor) (ls : Array LevelId)
    (args : Array ExprId) (hn : monotone normalize) (hi : monotone infer) (he : monotone equal) :
    monotone (fun x => reduceRec F (normalize x) (infer x) (equal x) r ls args) := by
  unfold reduceRec normalizeMajor
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

end

open Export (ExprRef)

def applySource.Applies (F : FEnv) (a : LocalArena) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (i : ExprRef) (args : List ExprId) (r : ExprId) : Prop :=
  ∀ {b : LocalArena}, b.Extends a → b.WF →
    ∀ {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {ρ : Nat → Option Nat} {ℓ m n : Nat}
      {σ : Param lps.length → RawLevel ℓ} {τ : Metalean.Subst ζ ℓ m n}
      {e : Expr ζ lps.length m} {xs : List (Expr ζ ℓ n)},
    E ⊢ ok → LevelId.Arguments b ls σ → FCtx.Denotes b D ρ G τ →
    F.Reads D lps i e → List.Forall₂ (ExprId.Denotes b D ρ 0) args xs →
    ∃ d, ExprId.Denotes b D ρ 0 r d ∧ Step E ((e{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ).appList xs) d

namespace applySource.Applies

variable {F : FEnv} {a : LocalArena} {lps : List Lean.Name} {ls : Array LevelId} {G : FCtx}
  {i j t v : ExprRef} {c : {u : Export.ExprNode // u.Below i.idx}} {args : List ExprId}
  {r x : ExprId} {u : Translation}

theorem closed (ht : Translation.Valid F a lps ls G 0 i u) :
    Applies F a lps ls G i [] u.value := by
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ hl hg hd hx
  cases hx
  exact ⟨_, (ht.arena hb).closed ha hl hg hd, .refl⟩

theorem beta (ht : Translation.Valid F a lps ls G 0 i u)
    (h : betaSpine.Applies a #[] #[] u.value args r) :
    Applies F a lps ls G i args r := by
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ hw hl hg hd hx
  have he := (ht.arena hb).closed ha hl hg hd
  exact h.closed hb ha hw he hx

theorem lam (hc : F.source.view i = some c) (hn : c.val = .lam t j)
    (h : Applies F a lps ls (G.push x) j args r) :
    Applies F a lps ls G i (x :: args) r := by
  intro b hb ha _ D _ _ _ _ _ _ _ e _ hw hl hg hd hx
  have ⟨_, hi, he⟩ := FEnv.Reads.view (F := F) (D := D) (e := e) hc
  rw [hn] at hi
  obtain ⟨_, _, rfl, _, hd⟩ := (he.mp hd).of_lam hi
  cases hx with
  | cons hx hxs =>
    have ⟨d, hr, hs⟩ := h hb ha hw hl (hg.push hx) hd hxs
    refine ⟨d, hr, ?_⟩
    rw [Expr.appList_cons]
    apply Step.trans (Step.appList hw _ ⟨fun hΓ => WHRed.beta_defeq hw hΓ⟩)
    rwa [Expr.inst_subst_lift]

theorem letE (hc : F.source.view i = some c) (hn : c.val = .letE t v j)
    (ht : Translation.Valid F a lps ls G 0 v u)
    (h : Applies F a lps ls (G.push u.value) j args r) :
    Applies F a lps ls G i args r := by
  intro b hb ha _ D _ _ _ _ _ _ _ e _ hw hl hg hd hx
  have ⟨_, hi, he⟩ := FEnv.Reads.view (F := F) (D := D) (e := e) hc
  rw [hn] at hi
  cases he.mp hd with
  | letE hi' _ hv hd =>
    cases Option.some.inj (hi.symm.trans hi')
    have hv := (ht.arena hb).closed ha hl hg hv
    have ⟨d, hr, hs⟩ := h hb ha hw hl (hg.push hv) hd hx
    refine ⟨d, hr, ?_⟩
    apply Step.trans (Step.appList hw _ ⟨fun _ => WHRed.zeta_defeq⟩)
    rwa [Expr.inst_subst_lift]
  | _ => grind

end applySource.Applies

@[spec] theorem applySource_spec (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (args : Array ExprId) (G : FCtx) (i : Nat) (e : ExprRef) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧ ∀ r s', Translation.Extends F s' s →
      applySource.Applies F s'.arena lps ls G e (args.toList.drop i) r → post r s' ⦄
    applySource F lps ls args G i e
    ⦃ post; fun _ _ => True ⦄ := by
  induction e using (measure ExprRef.idx).wf.induction generalizing G i post with
  | h e ih =>
    constructor
    intro s ⟨hv, hp⟩
    rw [applySource]
    have hs G i (b : ExprRef) post :=
      CheckM.spec_of_imp (b.idx < e.idx) (fun hb => ih b hb G i post)
    extract_lets finish
    have hfinish : wp (finish ()) post (fun _ _ => True) s := by
      unfold finish
      vcgen
      case vc1 => exact hv
      case vc2 he _ _ ht _ _ _ hi =>
        apply hp _ _ he
        rw [eq_of_beq hi, List.drop_eq_nil_of_le (by simp)]
        exact applySource.Applies.closed ht
      case vc3 he _ _ _ _ _ _ _ => exact he.valid.replacements
      case vc4 he _ _ ht _ _ _ _ _ _ he' hr =>
        apply hp _ _ ((Translation.Extends.of_subst he' he.valid).trans he)
        rw [ExprId.drop_args] at hr
        exact applySource.Applies.beta (ht.arena he'.caches.arena) hr
    clear_value finish
    vcgen -errorOnMissingSpec [hs]
    all_goals try assumption
    case vc1 | vc6 => grind [Export.ExprNode.Below]
    case vc3 hc _ _ hn _ hx _ _ he hr =>
      apply hp _ _ he
      rw [ExprId.drop_args_cons hx]
      exact applySource.Applies.lam hc hn hr
    case vc7 he _ _ _ _ _ _ => exact he.valid
    case vc8 hc _ _ _ hn _ he _ _ ht _ _ _ _ _ he' hr =>
      exact hp _ _ (he'.trans he) (applySource.Applies.letE hc hn (ht.arena he'.caches.arena) hr)

end Metalean.Checker.Fast

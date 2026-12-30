/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.FCtx
public import Std.Data.HashSet
public import Std.WP

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

inductive Inferred where
  | empty
  | entry (G : FCtx) (type : ExprId) (checked : Bool)
  | against (G : FCtx) (type : ExprId)

structure CachedId where
  code : Nat

def CachedId.none : CachedId := ⟨0⟩

@[inline] def CachedId.some (e : ExprId) : CachedId := ⟨e.idx + 1⟩

@[inline] def CachedId.get? (c : CachedId) : Option ExprId :=
  if c.code == 0 then .none else .some ⟨c.code - 1⟩

@[simp] theorem CachedId.get?_none : CachedId.none.get? = .none := rfl

@[simp] theorem CachedId.get?_some (e : ExprId) : (CachedId.some e).get? = .some e := by
  simp [get?, some]

structure Memo where
  type : Inferred := .empty
  core : CachedId := .none
  normal : CachedId := .none
  delta : CachedId := .none
  repr : CachedId := .none
  prop : Option Bool := none
  unit : Option Bool := none

def Memo.Parent (m : Memo) (i : Nat) : Prop :=
  ∀ p, m.repr.get? = some p → p.idx < i

inductive Subst where
  | inst (args : Array ExprId) (levels : Array LevelId)
  | close (vars : Array ExprId) (min : Nat)

inductive Replacement where
  | empty
  | entry (e : ExprId) (depth : Nat) (s : Subst) (value : ExprId)

structure Translation where
  value : ExprId
  mask : UInt64
  param : Bool

inductive Import where
  | empty
  | entry (e : Export.ExprRef) (params : List Lean.Name) (levels : Array LevelId)
    (depth : Nat) (inputs : FCtx) (value : ExprId) (mask : UInt64) (param : Bool)

@[inline] def Import.result : {r : Import // r ≠ .empty} → Translation
  | ⟨.entry _ _ _ _ _ v mask param, _⟩ => ⟨v, mask, param⟩
  | ⟨.empty, h⟩ => (h rfl).elim

structure Caches where
  arena : LocalArena
  arenaWF : arena.WF
  imports : Array Import := Array.replicate 16384 .empty
  localMemo : Array Memo := #[]
  parents : ∀ (i : Nat) (m : Memo), localMemo[i]? = some m → m.Parent i
  replacements : Array Replacement := Array.replicate 4096 .empty
  failed : Std.HashSet (ExprId × ExprId) := ∅

abbrev CheckM := EStateM Unit Caches

scoped instance : Alternative CheckM where
  failure := fun s => .error () s
  orElse := EStateM.orElse

scoped instance : MonadLift Option CheckM where
  monadLift x s :=
    match x with
    | some a => .ok a s
    | none => .error () s

def Caches.empty : Caches :=
  { arena := {}, arenaWF := .empty, parents := by simp }

section

open Lean.Order

scoped instance {α : Type} : CCPO (CheckM α) := inferInstanceAs
  (CCPO (Caches → FlatOrder (EStateM.Result.error (α := α) () Caches.empty)))

scoped instance : MonoBind CheckM where
  bind_mono_left := by
    intro α β a₁ a₂ f h s
    specialize h s
    change FlatOrder.rel (b := EStateM.Result.error () Caches.empty) (a₁.bind f s) (a₂.bind f s)
    unfold EStateM.bind
    generalize a₁ s = x at *
    generalize a₂ s = y at *
    cases h
    · exact .bot
    · exact .refl
  bind_mono_right := by
    intro α β x f₁ f₂ h s
    change FlatOrder.rel (b := EStateM.Result.error () Caches.empty) (x.bind f₁ s) (x.bind f₂ s)
    unfold EStateM.bind
    cases x s with
    | error => exact .refl
    | «ok» a t => exact h a t

scoped instance : MonadTail CheckM where
  instCCPO _ := inferInstance
  bind_mono_right h := MonoBind.bind_mono_right h

@[partial_fixpoint_monotone] theorem CheckM.monotone_discard {γ : Type} [Lean.Order.PartialOrder γ]
    {α : Type} (f : γ → CheckM α) (h : monotone f) :
    monotone (fun x => discard (f x)) := by
  intro x y hxy
  exact MonoBind.bind_mono_left (m := CheckM) (f := fun _ => pure ()) (h x y hxy)

@[partial_fixpoint_monotone] theorem CheckM.monotone_forIn {γ : Type} [Lean.Order.PartialOrder γ]
    {α : Type} (r : Std.Legacy.Range) (init : α) (f : γ → Nat → α → CheckM (ForInStep α))
    (h : monotone f) : monotone (fun x => forIn r init (f x)) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact List.monotone_forIn _ init f h

end

def CheckM.eval {α : Type} (a : CheckM α) : Option α :=
  let s : Caches := {
    arena := { index := Array.replicate 512 0 }
    arenaWF := .empty
    imports := Array.replicate 256 .empty
    replacements := Array.replicate 128 .empty
    parents := by simp }
  match a.run s with
  | .ok x _ => some x
  | .error .. => none

@[inline] def memo (e : ExprId) : CheckM Memo := do
  (← get).localMemo[e.idx]?

@[specialize, noinline] def Memo.write (ms : Array Memo) (i : Fin ms.size) (m : Memo)
    (f : Memo → Memo) : Array Memo :=
  ms.set i (f m)

@[specialize] def modifyMemo {α : Type} (e : ExprId) (r : α) (f : Memo → Memo)
    (h : ∀ m, m.Parent e.idx → (f m).Parent e.idx := by intro m hm; exact hm) :
    CheckM α := fun s =>
  if he : e.idx < s.localMemo.size then
    let p := s.localMemo.swapAt e.idx {}
    let i : Fin p.2.size := ⟨e.idx, by simpa [p] using he⟩
    .ok r { s with
      localMemo := Memo.write p.2 i p.1 f
      parents := by
        intro j m hj
        simp only [Memo.write, p, i, Array.swapAt_def, Array.set_set, Array.getElem?_set] at hj
        split at hj
        · next heq =>
          subst j
          cases hj
          exact h _ (s.parents _ _ (Array.getElem?_eq_getElem he))
        exact s.parents _ _ hj }
  else .error () .empty

@[inline] def node (e : ExprId) : CheckM ExprNode := do
  let some c := (← get).arena.get? e | failure
  return c.node

theorem CheckM.spec_iff {α : Type} {x : CheckM α} {P : Caches → Prop}
    {Q : α → Caches → Prop} :
    (⦃ P ⦄ x ⦃ Q; fun _ _ => True ⦄) ↔
      ∀ s, P s → ∀ a s', x.run s = .ok a s' → Q a s' := by
  constructor
  · intro h s hs a s' hr
    have ht := h.le_wp s hs
    unfold EStateM.run at hr
    rwa [EStateM.wp_apply_eq, hr] at ht
  · intro h
    constructor
    intro s hs
    rw [EStateM.wp_apply_eq]
    cases hr : x s with
    | error _ _ => trivial
    | «ok» a s' => exact h s hs a s' hr

@[spec] theorem discard_spec {α : Type} (x : CheckM α) (post : Unit → Caches → Prop) :
    ⦃ wp x (fun _ => post ()) (fun _ _ => True) ⦄
    discard x
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s hs a s' hr
  rw [EStateM.wp_apply_eq] at hs
  change EStateM.bind x (fun _ => pure ()) s = .ok a s' at hr
  unfold EStateM.bind at hr
  cases he : x s <;> rw [he] at hs hr <;> cases hr
  exact hs

theorem CheckM.spec_of_imp {α : Type} {x : CheckM α} {pre : Caches → Prop}
    {post : α → Caches → Prop} (p : Prop)
    (h : p → ⦃ pre ⦄ x ⦃ post; fun _ _ => True ⦄) :
    ⦃ fun s => p ∧ pre s ⦄ x ⦃ post; fun _ _ => True ⦄ :=
  ⟨fun s ⟨hp, hs⟩ => (h hp).le_wp s hs⟩

@[spec] theorem failure_spec {α : Type} (post : α → Caches → Prop) :
    ⦃ fun _ => True ⦄ (failure : CheckM α) ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s _ a s' h
  change EStateM.Result.error () s = .ok a s' at h
  cases h

@[spec] theorem guard_spec (p : Prop) [Decidable p] (post : Unit → Caches → Prop) :
    ⦃ fun s => p → post () s ⦄
    (guard p : CheckM Unit)
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [guard]
  exact ‹p → _› (by assumption)

@[spec] theorem node_spec (e : ExprId) (post : ExprNode → Caches → Prop) :
    ⦃ fun s => ∀ n, s.arena.node? e = some n → post n s ⦄
    node e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [node]
  rename_i h c hc
  exact h c.node (by simp [LocalArena.node?, hc])

@[inline] def info (e : ExprId) : CheckM Info := do
  let some d := (← get).arena.info e | failure
  return d

@[inline] def internWith {α : Type} (n : ExprNode) (k : ExprId → CheckM α) : CheckM α := fun s =>
  match h : s.arena.intern n with
  | none => .error () .empty
  | some (e, arena) =>
    have arenaWF := (s.arenaWF.intern h).2.1
    if arena.nodes.size > s.localMemo.size then
      k e { s with
        arena
        arenaWF
        localMemo := s.localMemo.push {}
        parents := by
          intro i m hi
          rw [Array.getElem?_push] at hi
          split at hi
          · cases hi
            simp [Memo.Parent]
          exact s.parents _ _ hi }
    else k e { s with arena, arenaWF }

def intern (n : ExprNode) : CheckM ExprId :=
  internWith n pure

theorem internWith_eq {α : Type} (n : ExprNode) (k : ExprId → CheckM α) :
    internWith n k = intern n >>= k := by
  funext s
  change internWith n k s = EStateM.bind (internWith n pure) k s
  unfold EStateM.bind internWith
  split
  · rfl
  split <;> rfl

def level (l : LevelNode) : CheckM LevelId := fun s =>
  match h : s.arena.level l with
  | none => .error () .empty
  | some (i, arena) => .ok i { s with arena, arenaWF := (s.arenaWF.level h).2.1 }

@[inline] def readLevel (i : LevelId) : CheckM LevelCell := do
  let some l := (← get).arena.level? i | failure
  return l

def fresh (t : ExprId) : CheckM ExprId := do
  let n := (← get).arena.nodes.size
  let x ← intern (.fvar (63 + n) t)
  guard (n ≤ x.idx)
  return x

def mkFVar (t : ExprId) (used : UInt64) : CheckM ExprId := do
  let used := used ||| (← info t).localMask ||| ((1 : UInt64) <<< 63)
  let free := ~~~used
  if free == 0 then return ← fresh t
  let offset := t.idx.toUInt64 &&& 63
  let m := free &&& (~~~(0 : UInt64) <<< offset)
  let m := if m == 0 then free else m
  intern (.fvar m.trailingZeros t)

def enter (G : FCtx) (e t : ExprId) (expected : Option ExprId := none) : CheckM ExprId := do
  let d ← info e
  let used ← active (← get).arena d
  mkFVar t used
where
  active (a : LocalArena) (d : Info) : Option UInt64 := do
    let used ← expected.elim (some d.localMask) fun x => do
      return d.localMask ||| (← a.info x).localMask
    if d.looseMask >>> 63 != 0 then
      G.foldlM (fun acc x => do pure (acc ||| (← a.info x).localMask)) used
    else collect a used d.looseMask
  collect (a : LocalArena) (used m : UInt64) : Option UInt64 := do
    if _hm : m = 0 then return used
    let x ← G.bound m.trailingZeros
    collect a (used ||| (← a.info x).localMask) (m &&& (m - 1))
  termination_by m.toNat
  decreasing_by exact and_sub_one_lt _hm

@[inline] def spine (e : ExprId) : CheckM (ExprId × Array ExprId) := do
  let .app f args ← node e | return (e, #[])
  return (f, args)

def apps (f : ExprId) (args : Array ExprId) : CheckM ExprId := do
  if args.isEmpty then return f
  intern ((← node f).apps f args)

def mkConst (F : FEnv) (name : Lean.Name) (ls : Array LevelId := #[]) : CheckM ExprId := do
  let pos ← F.lookup name
  let c ← F.get? pos
  guard (ls.size == c.nlevels)
  intern (.const pos ls)

structure Caches.Extends (s₂ s₁ : Caches) : Prop where
  arena : s₂.arena.Extends s₁.arena
  imports : s₂.imports = s₁.imports
  replacements : s₂.replacements = s₁.replacements
  failed : s₂.failed = s₁.failed
  memo : ∀ (i : Nat) (m : Memo), s₂.localMemo[i]? = some m → s₁.localMemo[i]? = some m ∨ m = {}

theorem Caches.Extends.refl (s : Caches) : s.Extends s :=
  ⟨.refl _, rfl, rfl, rfl, fun _ _ h => .inl h⟩

theorem Caches.Extends.trans {s₁ s₂ s₃ : Caches} (h₂ : s₃.Extends s₂) (h₁ : s₂.Extends s₁) :
    s₃.Extends s₁ :=
  ⟨h₂.arena.trans h₁.arena, h₂.imports.trans h₁.imports, h₂.replacements.trans h₁.replacements,
    h₂.failed.trans h₁.failed, fun i m h => (h₂.memo i m h).elim (h₁.memo i m) Or.inr⟩

instance : Preorder Caches where
  le s₁ s₂ := s₂.Extends s₁
  le_refl := Caches.Extends.refl
  le_trans _ _ _ h₁ h₂ := Caches.Extends.trans h₂ h₁

@[spec] theorem info_spec (e : ExprId) (post : Info → Caches → Prop) :
    ⦃ fun s => ∀ d, s.arena.info e = some d → post d s ⦄
    info e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [info]
  rename_i h d hd
  exact h d hd

@[spec] theorem intern_spec (n : ExprNode) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ e s', Caches.Extends s' s → s'.arena.node? e = some n → post e s' ⦄
    intern n
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s hs e s' h
  unfold EStateM.run intern internWith at h
  split at h
  · cases h
  next i a hi =>
    have ⟨he, _, hn⟩ := s.arenaWF.intern hi
    split at h
    · cases h
      refine hs _ _ ⟨he, rfl, rfl, rfl, ?_⟩ hn
      intro i m hm
      dsimp only at hm
      rw [Array.getElem?_push] at hm
      split at hm
      · exact .inr (Option.some.inj hm).symm
      exact .inl hm
    cases h
    exact hs _ _ ⟨he, rfl, rfl, rfl, fun _ _ h => .inl h⟩ hn

@[spec] theorem level_spec (u : LevelNode) (post : LevelId → Caches → Prop) :
    ⦃ fun s => ∀ i s' c, Caches.Extends s' s → s'.arena.level? i = some c →
      c.node = u → post i s' ⦄
    level u
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s hs i s' h
  unfold EStateM.run level at h
  split at h
  · cases h
  next j a hj =>
    have ⟨he, _, c, hc, hn⟩ := s.arenaWF.level hj
    cases h
    exact hs _ _ c ⟨he, rfl, rfl, rfl, fun _ _ h => .inl h⟩ hc hn

@[spec] theorem readLevel_spec (i : LevelId) (post : LevelCell → Caches → Prop) :
    ⦃ fun s => ∀ c, s.arena.level? i = some c → post c s ⦄
    readLevel i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [readLevel]
  rename_i h c hc
  exact h c hc

@[spec] theorem liftOption_spec {α : Type} (x : Option α) (post : α → Caches → Prop) :
    ⦃ fun s => ∀ a, x = some a → post a s ⦄
    (MonadLift.monadLift x : CheckM α)
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s hs a s' h
  cases x with
  | none => cases h
  | some v =>
    cases h
    exact hs _ rfl

@[spec] theorem memo_spec (e : ExprId) (post : Memo → Caches → Prop) :
    ⦃ fun s => ∀ m, s.localMemo[e.idx]? = some m → post m s ⦄
    memo e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [memo]
  rename_i h m hm
  exact h m hm

@[spec] theorem modifyMemo_spec {α : Type} (e : ExprId) (r : α) (f : Memo → Memo)
    (h : ∀ m, m.Parent e.idx → (f m).Parent e.idx) (post : α → Caches → Prop) :
    ⦃ fun s => ∀ m, s.localMemo[e.idx]? = some m →
      ∀ s', s'.arena = s.arena → s'.imports = s.imports →
        s'.replacements = s.replacements → s'.failed = s.failed →
        (∀ i, s'.localMemo[i]? = if i = e.idx then some (f m) else s.localMemo[i]?) →
        post r s' ⦄
    modifyMemo e r f h
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s hs x s' hr
  unfold EStateM.run modifyMemo at hr
  split at hr
  · next he =>
    cases hr
    apply hs _ (Array.getElem?_eq_getElem he) <;> try rfl
    intro i
    simp [Memo.write, Array.swapAt_def, Array.getElem?_set, eq_comm]
  cases hr

judgement ExprId.Spine (a : LocalArena) (i : ExprId) : ExprId → Array ExprId → Prop where

  ──────────────────── nil
  ExprId.Spine a i i #[]

  a.node? i = some (.app f xs)
  ──────────────────── app {f xs}
  ExprId.Spine a i f xs

@[spec] theorem spine_spec (i : ExprId) (post : ExprId × Array ExprId → Caches → Prop) :
    ⦃ fun s => ∀ f xs, ExprId.Spine s.arena i f xs → post (f, xs) s ⦄
    spine i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [spine]
  · rename_i hp _ hn _ _ he
    exact hp _ _ (.app (he ▸ hn))
  rename_i hp _ _ _ _ _
  exact hp _ _ .nil

@[spec] theorem apps_spec (f : ExprId) (args : Array ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => if args.isEmpty then post f s else
      ∀ n, s.arena.node? f = some n → ∀ e s', Caches.Extends s' s →
        s'.arena.node? e = some (n.apps f args) → post e s' ⦄
    apps f args
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [apps]
  all_goals grind

def ExprId.Apps (a : LocalArena) (f : ExprId) (xs : Array ExprId) (r : ExprId) : Prop :=
  if xs.isEmpty then r = f else
    ∃ u, a.node? f = some u ∧ a.node? r = some (u.apps f xs)

theorem ExprId.Apps.mono {a b : LocalArena} {f r : ExprId} {xs : Array ExprId}
    (h : Apps a f xs r) (he : b.Extends a) : Apps b f xs r := by
  unfold Apps at *
  split at h
  · next hx => rwa [ite_eq_left hx]
  next hx =>
    have ⟨_, hn, hr⟩ := h
    rw [ite_eq_right hx]
    exact ⟨_, he.node hn, he.node hr⟩

theorem ExprId.Apps.scoped {a : LocalArena} {f r : ExprId} {xs : Array ExprId} {n : Nat}
    (h : Apps a f xs r) (ha : a.WF) (hr : Scoped a n r) :
    Scoped a n f ∧ ∀ x ∈ xs, Scoped a n x := by
  unfold Apps at h
  split at h
  · next hx =>
    rw [← h, Array.isEmpty_iff.mp hx]
    exact ⟨hr, by simp⟩
  have ⟨_, hn, h⟩ := h
  exact hr.of_apps ha hn h

theorem apps_result_spec (f : ExprId) (xs : Array ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s → ExprId.Apps s'.arena f xs r → post r s' ⦄
    apps f xs
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  case vc1 hp h => exact hp _ _ (.refl _) (by simp [ExprId.Apps, h])
  case vc2 hp h _ hn _ _ he hr =>
    apply hp _ _ he
    rw [ExprId.Apps, ite_eq_right h]
    exact ⟨_, he.arena.node hn, hr⟩

@[spec] theorem fresh_spec (t : ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ x s', Caches.Extends s' s →
      s'.arena.node? x = some (.fvar (63 + s.arena.nodes.size) t) →
      s.arena.nodes.size ≤ x.idx → post x s' ⦄
    fresh t
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [fresh]
  rename_i hp _ he hn hx
  exact hp _ _ he hn hx

private theorem freeBit {m used : UInt64} (hm : m ≠ 0) (hu : m &&& used = 0) :
    used.toNat.testBit (min m.trailingZeros 63) = false := by
  have hn : m.toNat ≠ 0 := fun h => hm (UInt64.toNat_inj.mp h)
  have hl : m.toNat.trailingZeros < 64 :=
    Nat.trailingZeros_lt_of_lt_two_pow hn m.toNat_lt
  rw [UInt64.trailingZeros_eq, Nat.min_eq_left (by omega)]
  have h : (m &&& used).toNat.testBit m.toNat.trailingZeros = false := by simp [hu]
  simpa [Nat.testBit_trailingZeros hn] using h

@[spec] theorem mkFVar_spec (t : ExprId) (used : UInt64) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ u, s.arena.info t = some u → ∀ x s', Caches.Extends s' s →
      ∀ j, s'.arena.node? x = some (.fvar j t) →
      (s.arena.nodes.size ≤ x.idx ∨ (used ||| u.localMask).toNat.testBit (min j 63) = false) →
      post x s' ⦄
    mkFVar t used
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [mkFVar]
  case vc1 hp _ hu _ _ _ he hn hx =>
    exact hp _ hu _ _ he _ hn (.inl hx)
  case vc2 original _ hp u hu hf part _ _ he hn =>
    apply hp u hu _ _ he _ hn
    right
    have hm : m ≠ 0 := by simp [m]; grind
    have h : m &&& used = 0 := by
      dsimp only [m]
      split
      · simp [free, UInt64.and_comm]
      change (~~~used &&& _) &&& used = 0
      rw [UInt64.and_comm _ used, ← UInt64.and_assoc]
      simp
    have hv := freeBit hm h
    rw [show used = original ||| u.localMask ||| ((1 : UInt64) <<< 63) from rfl, UInt64.toNat_or,
      Nat.testBit_or, Bool.or_eq_false_iff] at hv
    exact hv.1

theorem enter.collect_spec {G : FCtx} {a : LocalArena} {used m r : UInt64}
    (h : enter.collect G a used m = some r) (j : Nat) (hj : r.toNat.testBit j = false) :
    used.toNat.testBit j = false ∧
      ∀ i x u, m.toNat.testBit i → G.bound i = some x → a.info x = some u →
        u.localMask.toNat.testBit j = false := by
  induction used, m using enter.collect.induct with
  | case1 used =>
    simp [enter.collect] at h
    exact ⟨h.symm ▸ hj, by simp⟩
  | case2 used m hm ih =>
    rw [enter.collect, dite_eq_right hm] at h
    have ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨ht, hi⟩ := ih u h
    rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_false_iff] at ht
    refine ⟨ht.1, ?_⟩
    intro i y v hb hy hv
    cases hr : (m &&& (m - 1)).toNat.testBit i with
    | true => exact hi _ _ _ hr hy hv
    | false =>
      rw [← UInt64.trailingZeros_eq_of_testBit hb hr, hx] at hy
      cases hy
      cases Option.some.inj (hu.symm.trans hv)
      exact ht.2

theorem enter.foldlM_spec {G : FCtx} {a : LocalArena} {used r : UInt64}
    (h : G.foldlM (fun acc x => do pure (acc ||| (← a.info x).localMask)) used = some r)
    (j : Nat) (hj : r.toNat.testBit j = false) :
    used.toNat.testBit j = false ∧
      ∀ x ∈ G, ∀ u, a.info x = some u → u.localMask.toNat.testBit j = false := by
  rw [← Array.foldlM_toList] at h
  simp only [← Array.mem_toList_iff]
  generalize G.toList = xs at h ⊢
  induction xs generalizing used with
  | nil =>
    cases h
    exact ⟨hj, by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at h
    have ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hv
    cases hv
    have ⟨ht, hs⟩ := ih h
    rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_false_iff] at ht
    refine ⟨ht.1, ?_⟩
    intro y hy w hw
    rcases List.mem_cons.mp hy with rfl | hy
    · cases Option.some.inj (hu.symm.trans hw)
      exact ht.2
    exact hs y hy w hw

theorem enter.active_spec {G : FCtx} {a : LocalArena} {expected : Option ExprId}
    {d : Info} {r : UInt64} (h : enter.active G expected a d = some r)
    (j : Nat) (hj : r.toNat.testBit j = false) :
    d.localMask.toNat.testBit j = false ∧
      (∀ x u, expected = some x → a.info x = some u → u.localMask.toNat.testBit j = false) ∧
      ∀ i x u, InMask i d.looseMask → G.bound i = some x → a.info x = some u →
        u.localMask.toNat.testBit j = false := by
  simp only [enter.active, Option.elim] at h
  have ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  have hh : m.toNat.testBit j = false ∧
      ∀ i x u, InMask i d.looseMask → G.bound i = some x → a.info x = some u →
        u.localMask.toNat.testBit j = false := by
    split at h
    · have ⟨ht, hs⟩ := foldlM_spec h j hj
      refine ⟨ht, ?_⟩
      intro i x u _ hx hu
      apply hs x _ u hu
      unfold FCtx.bound at hx
      split at hx
      · cases hx
        exact Array.getElem_mem _
      cases hx
    rename_i hn
    have ⟨ht, hs⟩ := collect_spec h j hj
    refine ⟨ht, ?_⟩
    intro i x u hi
    exact hs i x u (hi.resolve_right (fun hb => hn (bne_iff_ne.mpr (InMask.high hb)))).2
  have ⟨ht, hs⟩ := hh
  cases expected with
  | none =>
    cases hm
    exact ⟨ht, by simp, hs⟩
  | some y =>
    have ⟨v, hv, hm⟩ := Option.bind_eq_some_iff.mp hm
    cases hm
    rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_false_iff] at ht
    refine ⟨ht.1, ?_, hs⟩
    intro x u hx hu
    cases hx
    cases Option.some.inj (hv.symm.trans hu)
    exact ht.2

def ExprId.FreshFor (a : LocalArena) (x : ExprId) (j : Nat) (i : ExprId) : Prop :=
  ∀ u, a.info i = some u → i.idx < x.idx ∨ u.localMask.toNat.testBit (min j 63) = false

@[spec] theorem enter_spec (G : FCtx) (e t : ExprId) (expected : Option ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ d, s.arena.info e = some d →
      ∀ x s', Caches.Extends s' s → ∀ j, s'.arena.node? x = some (.fvar j t) →
      x.FreshFor s.arena j e → x.FreshFor s.arena j t →
      (∀ y, expected = some y → x.FreshFor s.arena j y) →
      (∀ i y, InMask i d.looseMask → G.bound i = some y → x.FreshFor s.arena j y) →
      post x s' ⦄
    enter G e t expected
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [enter]
  rename_i s hp hd r hr u hu x s' he j hn hx
  apply hp _ hd _ _ he j hn
  all_goals
    rcases hx with h | h
    · unfold ExprId.FreshFor
      intros
      left
      exact Nat.lt_of_lt_of_le (LocalArena.lt_of_info (by assumption)) h
    rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_false_iff] at h
    have ⟨hd', ha, hg⟩ := enter.active_spec (G := G) (expected := expected)
      (a := s.arena) (d := d) hr _ h.1
  · intro v hv
    cases Option.some.inj (hd.symm.trans hv)
    exact .inr hd'
  · intro v hv
    cases Option.some.inj (hu.symm.trans hv)
    exact .inr h.2
  · intro y hy v hv
    exact .inr (ha _ _ hy hv)
  · intro i y hi hy v hv
    exact .inr (hg _ _ _ hi hy hv)

end Metalean.Checker.Fast

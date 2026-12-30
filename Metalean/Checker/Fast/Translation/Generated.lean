/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Translation.Constant
public import Metalean.Checker.Acceleration.Nat.Limit

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Std.WP

set_option experimental.vcgen true

variable (F : @& FEnv) (lps : @& List Lean.Name) (ls : @& Array LevelId)

variable {ζ : Sigs} {D : Interpretation ζ}

def translateGenerated (e : EExpr) : CheckM ExprId :=
  go [] e
where
  apply (xs : List ExprId) (f : ExprId) : CheckM ExprId :=
    if xs.isEmpty then pure f else apps f xs.toArray
  go (xs : List ExprId) : EExpr → CheckM ExprId
    | .app f a => do go ((← go [] a) :: xs) f
    | .bvar i => do apply xs (← intern (.bvar i))
    | .sort l => do apply xs (← intern (.sort (← translateLevel lps #[] l)))
    | .const name us => do apply xs (← translateConst F lps #[] name us)
    | .lam t b => do apply xs (← intern (.lam (← go [] t) (← go [] b)))
    | .forallE t b => do apply xs (← intern (.forallE (← go [] t) (← go [] b)))
    | .letE t v b => do apply xs (← intern (.letE (← go [] t) (← go [] v) (← go [] b)))
    | .proj name i e => do apply xs (← intern (.proj (← F.lookup name) i (← go [] e)))
    | .natLit n => do
      Acceleration.Nat.Limit.check n
      apply xs (← intern (.natLit n))
    | .stringLit s => do apply xs (← intern (.strLit s))
    | .byteArrayLit bs => do apply xs (← intern (.byteArrayLit bs))

judgement FEnv.Generates (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name) :
    {n : Nat} → EExpr → Expr ζ lps.length n → Prop where

  ──────────────────── bvar {n j} (x : Fin n) (h : x.val + j + 1 = n)
  FEnv.Generates F D lps (.bvar j) (.var x)

  readLevelExpr lps l = some u
  ──────────────────── sort {n l u}
  FEnv.Generates F D lps (.sort l) (.sort ⟦u⟧ : Expr ζ lps.length n)

  F.lookup name = some p
  D.code p ls.length = some t
  ∀ j, readLevelExpr lps ls[j] = some (us j)
  ──────────────────── const {n name p} {ls : List ELevel} {t : Expr ζ ls.length 0}
    {us : Fin ls.length → RawLevel lps.length}
  FEnv.Generates F D lps (.const name ls)
    (t{(fun j => (⟦us j⟧ : Level lps.length))}.wkClosed : Expr ζ lps.length n)

  FEnv.Generates F D lps f e
  FEnv.Generates F D lps x a
  ──────────────────── app {n f x} {e a : Expr ζ lps.length n}
  FEnv.Generates F D lps (.app f x) (.app e a)

  FEnv.Generates F D lps t u
  FEnv.Generates F D lps b v
  ──────────────────── lam {n t b} {u : Expr ζ lps.length n} {v : Expr ζ lps.length (n + 1)}
  FEnv.Generates F D lps (.lam t b) (.lam u v)

  FEnv.Generates F D lps t u
  FEnv.Generates F D lps b v
  ──────────────────── forallE {n t b} {u : Expr ζ lps.length n} {v : Expr ζ lps.length (n + 1)}
  FEnv.Generates F D lps (.forallE t b) (.forallE u v)

  FEnv.Generates F D lps t u
  FEnv.Generates F D lps x e
  FEnv.Generates F D lps b v
  ──────────────────── letE {n t x b} {u e : Expr ζ lps.length n}
    {v : Expr ζ lps.length (n + 1)}
  FEnv.Generates F D lps (.letE t x b) (.letE u e v)

  F.lookup name = some p
  D.field p idx = some j
  FEnv.Generates F D lps x e
  ──────────────────── proj {n name p idx j x} {e : Expr ζ lps.length n}
  FEnv.Generates F D lps (.proj name idx x) (.proj j e)

  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  ──────────────────── natLit {n m} {η : Head ζ (.inductive Nat.sig)}
  FEnv.Generates F D lps (.natLit m) (.natLit η m : Expr ζ lps.length n)

  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``Char = some ⟨.inductive Char.sig, χ⟩
  D.head ``Char.ofNat = some ⟨.const .def 0, f⟩
  D.head ``String.ofList = some ⟨.const .def 0, g⟩
  ──────────────────── strLit {n str} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ : Head ζ (.inductive Char.sig)}
    {f g : Head ζ (.const .def 0)}
  FEnv.Generates F D lps (.stringLit str) (.strLit η μ χ f g str : Expr ζ lps.length n)

  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``UInt8 = some ⟨.inductive .singleField, χ⟩
  D.head ``UInt8.ofNat = some ⟨.const .def 0, f⟩
  D.head ``Array = some ⟨.inductive Array.sig, α⟩
  D.head ``ByteArray = some ⟨.inductive .singleField, β⟩
  ──────────────────── byteArrayLit {n bs} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ β : Head ζ (.inductive .singleField)}
    {f : Head ζ (.const .def 0)} {α : Head ζ (.inductive Array.sig)}
  FEnv.Generates F D lps (.byteArrayLit bs) (.byteArrayLit η μ χ f α β bs : Expr ζ lps.length n)

namespace translateGenerated

variable {a b : LocalArena} {F : FEnv} {lps : List Lean.Name}
  {e : EExpr} {i : ExprId} {xs : List ExprId}

structure Valid (F : FEnv) (D : Interpretation ζ) (a : LocalArena) (lps : List Lean.Name)
    (e : EExpr) (xs : List ExprId) (i : ExprId) : Prop where
  allFVars : ∀ {P : ExprId → Prop}, (∀ x ∈ xs, ExprId.AllFVars a P x) → ExprId.AllFVars a P i
  generates : ∀ {b : LocalArena} {n : Nat}, b.Extends a → b.WF →
    ExprId.Linked b D i → ExprId.Scoped b n i →
    (∃ t : Expr ζ lps.length n, F.Generates D lps e t) ∧
      ∀ x ∈ xs, ExprId.Linked b D x ∧ ExprId.Scoped b n x

theorem Valid.empty (h : Valid F D a lps e [] i) {P : ExprId → Prop} :
    ExprId.AllFVars a P i :=
  h.allFVars (by simp)

theorem Valid.single (hv : ∀ {P : ExprId → Prop}, ExprId.AllFVars a P i)
    (hg : ∀ {b : LocalArena} {n : Nat}, b.Extends a → b.WF →
      ExprId.Linked b D i → ExprId.Scoped b n i →
      ∃ t : Expr ζ lps.length n, F.Generates D lps e t) :
    Valid F D a lps e [] i :=
  ⟨fun _ => hv, fun h hw hl hs => ⟨hg h hw hl hs, by simp⟩⟩

theorem Valid.mono (h : Valid F D a lps e [] i) (he : b.Extends a) :
    Valid F D b lps e [] i :=
  .single (h.empty.mono he) fun hb hw hl hs => (h.generates (hb.trans he) hw hl hs).1

theorem Valid.app {x : ExprId} {f t : EExpr} (he : b.Extends a)
    (hf : Valid F D b lps f (x :: xs) i) (hx : Valid F D a lps t [] x) :
    Valid F D b lps (.app f t) xs i := by
  constructor
  · intro P hs
    apply hf.allFVars
    rw [List.forall_mem_cons]
    exact ⟨hx.empty.mono he, hs⟩
  intro c n hc hw hl hs
  have ⟨⟨u, hu⟩, his⟩ := hf.generates hc hw hl hs
  have ⟨⟨hl, hs⟩, his⟩ := List.forall_mem_cons.mp his
  have ⟨v, hv⟩ := (hx.generates (hc.trans he) hw hl hs).1
  exact ⟨⟨_, .app hu hv⟩, his⟩

private theorem apply_correct (xs : List ExprId) (i : ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (∀ {ζ : Sigs} {D : Interpretation ζ} {F lps e},
        Valid F D s.arena lps e [] i → Valid F D s'.arena lps e xs r) →
      (∀ {ζ : Sigs} {D : Interpretation ζ} {ℓ n : Nat} {t : Expr ζ ℓ n} {es},
        ExprId.Denotes s.arena D (fun _ => none) n i t →
        List.Forall₂ (ExprId.Denotes s'.arena D (fun _ => none) n) xs es →
        ExprId.Denotes s'.arena D (fun _ => none) n r (t.appList es)) → post r s' ⦄
    apply xs i
    ⦃ post; fun _ _ => True ⦄ := by
  rw [show apply xs i = apps i xs.toArray by cases xs <;> rfl]
  vcgen [apps_result_spec]
  rename_i hp _ _ he hr
  refine hp _ _ he ?_ ?_
  · intro ζ D F lps e hi
    constructor
    · intro P hs
      exact hr.allFVars (hi.empty.mono he.arena) (by simpa using hs)
    intro b n _ hw hl hs
    arena_mono b at hr
    have ⟨hl, h₁⟩ := hr.linked hl
    have ⟨hs, h₂⟩ := hr.scoped hw hs
    refine ⟨(hi.generates (by arena_mono) hw hl hs).1, ?_⟩
    intro y hy
    exact ⟨h₁ y (by simpa using hy), h₂ y (by simpa using hy)⟩
  intro ζ D ℓ n t es ht hx
  exact (ht.mono he.arena).apps_list hr hx

theorem apply_spec (xs : List ExprId) (i : ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (∀ {ζ : Sigs} {D : Interpretation ζ} {ℓ n : Nat} {t : Expr ζ ℓ n} {es},
        ExprId.Denotes s.arena D (fun _ => none) n i t →
        List.Forall₂ (ExprId.Denotes s'.arena D (fun _ => none) n) xs es →
        ExprId.Denotes s'.arena D (fun _ => none) n r (t.appList es)) → post r s' ⦄
    apply xs i
    ⦃ post; fun _ _ => True ⦄ :=
  ⟨fun s hp => (apply_correct xs i post).le_wp s fun _ _ he _ hd => hp _ _ he hd⟩

theorem apply_valid (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (e : EExpr) (xs : List ExprId) (i : ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (Valid F D s.arena lps e [] i → Valid F D s'.arena lps e xs r) → post r s' ⦄
    apply xs i
    ⦃ post; fun _ _ => True ⦄ :=
  ⟨fun s hp => (apply_correct xs i post).le_wp s fun _ _ he hv _ => hp _ _ he hv⟩

private theorem go_correct (F : FEnv) (lps : List Lean.Name)
    (xs : List ExprId) (e : EExpr) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (∀ {ζ : Sigs} (D : Interpretation ζ), Valid F D s'.arena lps e xs r) →
      (∀ {ζ : Sigs} {D : Interpretation ζ} {n : Nat} {t : Expr ζ lps.length n} {es},
        F.Generates D lps e t →
        List.Forall₂ (ExprId.Denotes s'.arena D (fun _ => none) n) xs es →
        ExprId.Denotes s'.arena D (fun _ => none) n r (t.appList es)) → post r s' ⦄
    go F lps xs e
    ⦃ post; fun _ _ => True ⦄ := by
  induction e generalizing xs post with
  | app f x ih₁ ih₂ =>
    rw [go]
    vcgen [ih₁, ih₂]
    rename_i hp _ _ _ vx hx _ _ he₂ vf hf
    refine hp _ _ (by arena_mono) (fun D => .app he₂.arena (vf D) (vx D)) ?_
    intro ζ D n t es ht hs
    cases ht with
    | @app _ _ _ e a hd ha =>
      exact hf (t := e) (es := a :: es) hd (.cons ((hx ha .nil).mono he₂.arena) hs)
  | bvar j =>
    rw [go]
    vcgen [apply_correct]
    rename_i hp _ _ _ hn _ _ _ hv ha
    refine hp _ _ (by arena_mono) (fun D => hv (.single (.bvar hn) ?_)) ?_
    · intro b n hb hw _ ⟨_, hu, hl⟩
      have ⟨he, _⟩ := hw.bvarInfo (hb.node hn) hu
      exact ⟨_, .bvar ⟨n - 1 - j, by omega⟩ (by simp; omega)⟩
    intro ζ D n t es ht hs
    cases ht with
    | bvar x h => exact ha (.bvar x h hn (by omega)) hs
  | sort l =>
    rw [go]
    vcgen [apply_correct]
    rename_i hp _ _ _ hl _ _ he₂ hn _ _ _ hv ha
    have ⟨u, hu, hd⟩ := hl he₂.arena (fun _ => ⟨rfl, rfl⟩)
    refine hp _ _ (by arena_mono)
      (fun _ => hv (.single (.sort hn) fun _ _ _ _ => ⟨_, .sort hu⟩)) ?_
    intro ζ D n t es ht hs
    cases ht with
    | sort h =>
      cases hu.symm.trans h
      exact ha (.sort hn (by simpa using hd _ .nil)) hs
  | const name ls =>
    rw [go]
    vcgen [apply_correct]
    rename_i hp p hn _ _ _ is _ _ hl _ hi _ _ _ hv ha
    refine hp _ _ (by arena_mono) (fun D => hv (.single (.const hi) ?_)) ?_
    · intro b n hb _ hd _
      have hr := hb.node hi
      have ⟨_, ht⟩ : ∃ e, D.code p ls.length = some e := by
        rw [hl.length_eq, ← List.size_toArray]
        exact hd.of_const hr
      have ⟨_, hv, _⟩ := LevelId.Translates.const hl hb (fun _ => ⟨rfl, rfl⟩) hr ht
      exact ⟨_, .const hn ht hv⟩
    intro ζ D n t es ht hs
    cases ht with
    | @const _ _ _ _ _ us h hc hu =>
      cases hn.symm.trans h
      have ⟨vs, hv, hd⟩ := LevelId.Translates.const hl (.refl _) (fun _ => ⟨rfl, rfl⟩) hi hc
      have hvs : vs = us := funext fun j => Option.some.inj ((hv j).symm.trans (hu j))
      subst vs
      apply ha _ hs
      simpa using hd (n := n) (k := n) _ (fun _ => none) .nil
  | lam t u ih₁ ih₂ | forallE t u ih₁ ih₂ =>
    rw [go]
    vcgen [ih₁, ih₂, apply_correct]
    rename_i hp i _ _ vt ht j _ _ vu hu k s _ hn _ _ _ hv ha
    arena_mono s at vt ht vu hu
    refine hp _ _ (by arena_mono) ?_ ?_
    · intro ζ D
      have h : s.arena.node? k = some (.lam i j) ∨ s.arena.node? k = some (.forallE i j) := by
        grind
      apply hv
      apply Valid.single
      · intro P
        rcases h with h | h
        · exact .lam h (vt D).empty (vu D).empty
        exact .forallE h (vt D).empty (vu D).empty
      intro b n hb hw hd hs
      arena_mono b at h
      have ⟨ht', hu'⟩ := hd.of_binder h
      have ⟨hs₁, hs₂⟩ := (ExprId.Scoped.binder_iff hw h).mp hs
      have ⟨_, ht⟩ := ((vt D).generates hb hw ht' hs₁).1
      have ⟨_, hu⟩ := ((vu D).generates hb hw hu' hs₂).1
      apply Exists.intro
      constructor <;> assumption
    intro ζ D n e es hd hs
    cases hd
    rename_i ht' hu'
    apply ha _ hs
    constructor
    · exact hn
    · exact ht ht' .nil
    exact hu hu' .nil
  | letE t x b ih₁ ih₂ ih₃ =>
    rw [go]
    vcgen [ih₁, ih₂, ih₃, apply_correct]
    rename_i hp _ _ _ vt ht _ _ _ vx hx _ _ _ vu hb _ s _ hn _ _ _ hv ha
    arena_mono s at vt ht vx hx vu hb
    refine hp _ _ (by arena_mono) ?_ ?_
    · intro ζ D
      apply hv
      apply Valid.single (.letE hn (vt D).empty (vx D).empty (vu D).empty)
      intro a n ha hw hd hs
      have hr := ha.node hn
      have ⟨ht', hx', hu'⟩ := hd.of_letE hr
      have ⟨hs₁, hs₂, hs₃⟩ := (ExprId.Scoped.letE_iff hw hr).mp hs
      have ⟨_, ht⟩ := ((vt D).generates ha hw ht' hs₁).1
      have ⟨_, hx⟩ := ((vx D).generates ha hw hx' hs₂).1
      have ⟨_, hu⟩ := ((vu D).generates ha hw hu' hs₃).1
      exact ⟨_, .letE ht hx hu⟩
    intro ζ D n e es hd hs
    cases hd with
    | letE hu hy hv => exact ha (.letE hn (ht hu .nil) (hx hy .nil) (hb hv .nil)) hs
  | proj name idx x ih =>
    rw [go]
    vcgen [ih, apply_correct]
    rename_i hp _ hn _ _ _ vx hx _ s _ hi _ _ _ hv ha
    arena_mono s at vx hx
    refine hp _ _ (by arena_mono) ?_ ?_
    · intro ζ D
      apply hv
      apply Valid.single (.proj hi (vx D).empty)
      intro b n hb hw hd hs
      have hr := hb.node hi
      have ⟨_, hf, hx'⟩ := hd.of_proj hr
      have ⟨_, he⟩ := ((vx D).generates hb hw hx' ((ExprId.Scoped.proj_iff hw hr).mp hs)).1
      exact ⟨_, .proj hn hf he⟩
    intro ζ D n e es hd hs
    cases hd with
    | proj h hf hy =>
      cases hn.symm.trans h
      exact ha (.proj hi hf (hx hy .nil)) hs
  | natLit _ | stringLit _ | byteArrayLit _ =>
    constructor
    intro s hp
    rw [go]
    vcgen [apply_correct]
    rename_i hn _ _ _ hv ha
    refine hp _ _ (by arena_mono) (fun D => hv (.single ?_ ?_)) ?_
    · intro P
      solve_by_elim only [ExprId.AllFVars.natLit, ExprId.AllFVars.strLit,
        ExprId.AllFVars.byteArrayLit, hn]
    · intro b n hb _ hd _
      have hr := hb.node hn
      cases hd <;> try grind
      apply Exists.intro
      constructor <;> assumption
    intro ζ D n e es hd hs
    cases hd
    apply ha _ hs
    constructor <;> assumption

theorem go_spec (F : FEnv) (lps : List Lean.Name)
    (xs : List ExprId) (e : EExpr) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (∀ {ζ : Sigs} {D : Interpretation ζ} {n : Nat} {t : Expr ζ lps.length n} {es},
        F.Generates D lps e t →
        List.Forall₂ (ExprId.Denotes s'.arena D (fun _ => none) n) xs es →
        ExprId.Denotes s'.arena D (fun _ => none) n r (t.appList es)) → post r s' ⦄
    go F lps xs e
    ⦃ post; fun _ _ => True ⦄ :=
  ⟨fun s hp => (go_correct F lps xs e post).le_wp s fun _ _ he _ hd => hp _ _ he hd⟩

theorem go_valid (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (xs : List ExprId) (e : EExpr) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      Valid F D s'.arena lps e xs r → post r s' ⦄
    go F lps xs e
    ⦃ post; fun _ _ => True ⦄ :=
  ⟨fun s hp => (go_correct F lps xs e post).le_wp s fun _ _ he hv _ => hp _ _ he (hv D)⟩

theorem valid (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (e : EExpr) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      Valid F D s'.arena lps e [] r →
      (∀ {n : Nat} {t : Expr ζ lps.length n},
        F.Generates D lps e t → ExprId.Denotes s'.arena D (fun _ => none) n r t) → post r s' ⦄
    translateGenerated F lps e
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s hp
  exact (go_correct F lps [] e post).le_wp s fun r s' he hv hd =>
    hp _ _ he (hv D) fun ht => hd ht .nil

end translateGenerated

@[spec] theorem translateGenerated_spec (F : FEnv) (lps : List Lean.Name)
    (e : EExpr) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (∀ {ζ : Sigs} {D : Interpretation ζ} {n : Nat} {t : Expr ζ lps.length n},
        F.Generates D lps e t → ExprId.Denotes s'.arena D (fun _ => none) n r t) → post r s' ⦄
    translateGenerated F lps e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [translateGenerated, translateGenerated.go_spec]
  rename_i hp _ _ he hd
  exact hp _ _ he fun h => hd h .nil

end Metalean.Checker.Fast

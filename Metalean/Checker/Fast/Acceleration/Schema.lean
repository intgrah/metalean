/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Decide.Branch
public import Metalean.Checker.Fast.Acceleration.Check
public import Metalean.Checker.Fast.Algorithm
public import Metalean.Checker.Fast.Declaration.Environment

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Checker.Fast.Correctness
import Metalean.Checker.Fast.Reduction
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration
open Acceleration.Nat
open Std.WP

set_option experimental.vcgen true

abbrev Schema := FCtx → CheckM ExprId

structure Model (F : FEnv) where
  {ζ : Sigs}
  env : Env ζ
  D : Interpretation ζ
  valid : F.Valid D env
  hasNat : F.nat.isSome
  nat : Head ζ (.inductive Nat.sig)
  natHead : D.head ``Nat = some ⟨_, nat⟩
  bool : F.bool.isSome → Head ζ (.inductive Bool.sig)
  boolHead : ∀ h, D.head ``Bool = some ⟨_, bool h⟩
  head (p : Nat) : F.DefAt p → Head ζ (.const .def 0)
  defHead : ∀ p h, (head p h).position = D.position p

variable {F : FEnv}

theorem Model.registered (w : Model F) (k : Key) (p : Nat) (h : F.DefAt p)
    (hk : F.lookup k.val = some p) (ha : F.accel.contains p) :
    Meaning w.env w.nat (w.head p h) k.decl :=
  w.valid.accelerates.registered w.natHead (w.defHead p h) hk ha

def Resolved.head {sig : Sig} (q : Resolved F sig) (w : Model F) : Head w.ζ sig :=
  ⟨w.D.position q.pos, q.atPosition w.valid.wf.valid⟩

noncomputable def Fragment.term {n : Nat} (x : Fragment F n) (w : Model F) : Expr w.ζ 0 n :=
  (x.valid w.valid.wf.valid).choose

theorem Resolved.code {k : ConstKind} {ℓ : Nat} (q : Resolved F (.const k ℓ)) (w : Model F) :
    w.D.code q.pos ℓ = some (.const (q.head w) Level.param) :=
  q.constCode w.valid.wf.valid rfl

theorem Resolved.family {ι : IndSig} (q : Resolved F (.inductive ι)) (w : Model F)
    (s : Fin ι.nsorts) (hs : s.val = 0) :
    ∃ c I B, F.get? q.pos = some c ∧ F.inductive? q.pos = some I ∧
      F.table.find? c.name = some (.ind I.block I.sort B) ∧
      w.D.Family q.pos I.ctors B (q.head w) s := by
  have ⟨⟨name, lps, t, entry⟩, hc, h⟩ := Option.bind_eq_some_iff.mp q.valid
  cases entry with
  | «inductive» i =>
    have ⟨I, hI, h₀, hι⟩ : ∃ I, F.families[i]? = some I ∧ I.sort = 0 ∧ I.sig = ι := by
      simpa [FConst.signature, Option.bind_eq_some_iff] using h
    have hi : F.inductive? q.pos = some I := by simp [FEnv.inductive?, hc, hI]
    have ⟨B, hb, hf⟩ := w.valid.inductives.family (η := q.head w) hc hi hι rfl (hs.trans h₀.symm)
    exact ⟨_, I, B, hc, hi, hb, hf⟩
  | _ => simp [FConst.signature] at h

theorem Fragment.reads {n : Nat} (x : Fragment F n) (w : Model F) :
    F.Reads w.D [] x.source (x.term w) :=
  (x.valid w.valid.wf.valid).choose_spec

namespace Schema

def snoc (F : FEnv) (G : CheckM FCtx) (a : Schema) : CheckM FCtx := do
  let xs ← G
  let t ← a xs
  discard (inferSortedLevel F 0 t)
  return xs.push (← fresh t)

def app (f x : Schema) : Schema := fun G => do apps (← f G) #[← x G]

def binder (mk : ExprId → ExprId → ExprNode) (t b : Schema) : Schema := fun G => do
  let t ← t G
  let x ← fresh t
  let b ← b (G.push x)
  intern (mk t (← closeFVars #[x] b))

def ctor (F : FEnv) (p i : Nat) (ls : Array LevelId := #[]) : Schema := fun _ => do
  let I ← F.inductive? p
  intern (.const (← I.ctors[i]?) ls)

def one : CheckM LevelId := do level (.succ (← level .zero))

@[spec] theorem one_spec (post : LevelId → Caches → Prop) :
    ⦃ fun s => ∀ u s', Caches.Extends s' s →
      LevelId.Denotes s'.arena.level? u (.succ .zero : RawLevel 0) → post u s' ⦄
    one
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [one]
  rename_i h _ _ _ _ hc₁ hn₁ _ s _ _ hc₂ hn₂
  arena_mono s at hc₁
  exact h _ s (by arena_mono) (.succ hc₂ hn₂ (.zero hc₁ hn₁))

inductive Closed (F : FEnv) where
  | ref (x : Fragment F 0)
  | inst (b : Fragment F 1) (x : Fragment F 0)
  | opTwo (q : Resolved F (.const .def 2))
  | app (f x : Closed F)

def Closed.run : Closed F → CheckM ExprId
  | .ref x => translateClosed F [] #[] #[] x.source
  | .inst b x => do
    let a ← translateClosed F [] #[] #[] x.source
    translateClosed F [] #[] #[a] b.source
  | .opTwo q => do
    let u ← one
    intern (.const q.pos #[u, u])
  | .app f x => do apps (← f.run) #[← x.run]

noncomputable def Closed.term (w : Model F) : Closed F → Expr w.ζ 0 0
  | .ref x => x.term w
  | .inst b x => (b.term w).subst ![x.term w]
  | .opTwo q => .const (q.head w) ![.succ .zero, .succ .zero]
  | .app f x => .app (f.term w) (x.term w)

private theorem const_two {w : Model F} {a : LocalArena} {ρ : Nat → Option Nat} {n k p : Nat}
    {i : ExprId} {u : LevelId} {f : Expr w.ζ 2 0}
    (hn : a.node? i = some (.const p #[u, u])) (h : w.D.code p 2 = some f)
    (hu : LevelId.Denotes (ℓ := 0) a.level? u (.succ .zero)) :
    ExprId.Denotes a w.D ρ k i (f{![Level.succ .zero, Level.succ .zero]}.wkClosed :
      Expr w.ζ 0 n) := by
  rw [Matrix.vec_single_eq_const, Matrix.vecCons_const]
  exact .const (ls := #[u, u]) (us := fun _ => .succ .zero) hn h
    (Fin.forall_fin_two.mpr ⟨hu, hu⟩)

theorem Closed.run_spec (w : Model F) (ρ : Nat → Option Nat) (x : Closed F)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧ ∀ r s', Translation.Extends F s' s →
      ExprId.Denotes s'.arena w.D ρ 0 r (x.term w) → post r s' ⦄
    x.run
    ⦃ post; fun _ _ => True ⦄ := by
  induction x generalizing post with
  | ref x =>
    vcgen [Closed.run]
    all_goals try assumption
    rename_i h _ s he _ _ hv _ _ _
    apply h _ _ he
    simpa [term] using hv.parameters s.arenaWF (.id (ρ := ρ)) (x.reads w)
  | inst b x =>
    vcgen [Closed.run]
    all_goals try assumption
    case vc2 he _ _ _ _ _ _ =>
      exact he.valid
    rename_i h s₁ h₁ _ _ hx _ _ _ _ s₂ h₂ _ _ hb _ _ _
    apply h _ _ (h₂.trans h₁)
    have ha : ExprId.Denotes s₁.arena w.D ρ 0 a (x.term w) := by
      simpa using hx.parameters s₁.arenaWF (.id (ρ := ρ)) (x.reads w)
    exact hb.parameters s₂.arenaWF (.singleton (ha.mono h₂.caches.arena)) (b.reads w)
  | opTwo q =>
    vcgen [Closed.run]
    rename_i hv h _ _ hu _ s h₂ hr
    apply h _ s (.of_caches (by arena_mono) hv)
    simpa [term] using const_two (ρ := ρ) (n := 0) (k := 0) hr (q.code w) (hu.mono h₂.arena)
  | app f x ih₁ ih₂ =>
    vcgen [Closed.run, ih₁, ih₂, apps_result_spec]
    all_goals try assumption
    case vc2 h _ => exact h.valid
    rename_i h _ _ h₁ hf _ _ h₂ hx _ s h₃ hr
    arena_mono s at hf hx
    apply h _ _ ((Translation.Extends.of_caches h₃ h₂.valid).trans h₂ |>.trans h₁)
    exact hf.apps_list (es := [x.term w]) hr (.cons hx .nil)

def pairArgs {α : Type} (π τ : Equiv.Perm (Fin 2)) (t u x y : α) : Fin 4 → α :=
  Fin.append (![t, u] ∘ π) (![x, y] ∘ τ)

def pair (F : FEnv) (p : Nat) (x y : Schema) : Schema := fun G => do
  let c ← F.get? p
  let .ind _ _ B ← F.table.find? c.name | failure
  let π ← B.order.perm 2
  let s ← B.sorts[0]?
  let d ← s.ctors[0]?
  let τ ← d.order.perm 2
  let u ← one
  let f ← ctor F p 0 #[u, u] G
  let t ← mkConst F ``Nat
  let b ← intern (.lam t t)
  apps f (Array.ofFn (pairArgs π τ t b (← x G) (← y G)))

judgement Denotes (w : Model F) : {n : Nat} → Schema → Expr w.ζ 0 n → Prop where

  ──────────────────── var {n} (i : Fin n)
  Denotes w (fun G => G[i.val]?) (.var i)

  Denotes w f e
  Denotes w x a
  ──────────────────── app {n f x} {e a : Expr w.ζ 0 n}
  Denotes w (app f x) (.app e a)

  Denotes w t u
  Denotes w b v
  ──────────────────── lam {n t b} {u : Expr w.ζ 0 n} {v : Expr w.ζ 0 (n + 1)}
  Denotes w (binder .lam t b) (.lam u v)

  Denotes w t u
  Denotes w b v
  ──────────────────── forallE {n t b} {u : Expr w.ζ 0 n} {v : Expr w.ζ 0 (n + 1)}
  Denotes w (binder .forallE t b) (.forallE u v)

  ──────────────────── prop {n}
  Denotes w (fun _ => do intern (.sort (← level .zero))) (.prop : Expr w.ζ 0 n)

  ──────────────────── type {n}
  Denotes w (fun _ => do intern (.sort (← one))) (.sort (.succ .zero) : Expr w.ζ 0 n)

  ──────────────────── const {n p : Nat} (h : F.DefAt p)
  Denotes w (n := n) (fun _ => intern (.const p #[])) (.const (w.head p h) ![])

  ──────────────────── op {n k} (q : Resolved F (.const k 0))
  Denotes w (n := n) (fun _ => intern (.const q.pos #[])) (.const (q.head w) ![])

  ──────────────────── opOne {n k} (q : Resolved F (.const k 1))
  Denotes w (n := n) (fun _ => do intern (.const q.pos #[← one])) (.const (q.head w) ![.succ .zero])

  ──────────────────── closed {n} (x : Closed F)
  Denotes w (n := n) (fun _ => x.run) (x.term w).wkClosed

  Denotes w t u
  Denotes w x e
  Denotes w y a
  ──────────────────── eq {n t x y} {u e a : Expr w.ζ 0 n} (q : Resolved F (.inductive Eq.sig))
  Denotes w (app (app (app (fun _ => do intern (.const q.pos #[← one])) t) x) y)
    (.eq (q.head w) (.succ .zero) u e a)

  Denotes w x e
  Denotes w y a
  ──────────────────── pair {n x y} {e a : Expr w.ζ 0 n} (q : Resolved F (.inductive PSigma.sig))
  Denotes w (pair F q.pos x y) (.ctor (q.head w) 0 0 ![.succ .zero, .succ .zero]
    ![.nat w.nat] (fun _ => .nat w.nat) ![e] ![a])

  Denotes w x e
  Denotes w y a
  ──────────────────── ite {n x y} {e a : Expr w.ζ 0 n} (b : Bool)
  Denotes w (if b then x else y) (if b then e else a)

  ──────────────────── empty {n} (q : Resolved F (.inductive False.sig))
  Denotes w (n := n) (fun _ => intern (.const q.pos #[])) (.false (q.head w))

  Denotes w x e
  Denotes w y a
  ──────────────────── le {n x y} {e a : Expr w.ζ 0 n} (q : Resolved F (.inductive Nat.le.sig))
  Denotes w (app (app (fun _ => intern (.const q.pos #[])) x) y)
    (Decide.Branch.rel (q.head w) e a)

  Denotes w p e
  Denotes w b a
  Denotes w r t
  ──────────────────── intro {n p b r} {e a t : Expr w.ζ 0 n}
    (q : Resolved F (.inductive Decide.decisionSig))
  Denotes w (app (app (app (ctor F q.pos 0 #[]) p) b) r)
    (.ctor (q.head w) 0 0 ![] ![e] nofun ![a, t] ![])

  ──────────────────── nat {n}
  Denotes w (n := n) (fun _ => mkConst F ``Nat) (.nat w.nat)

  ──────────────────── zero {n}
  Denotes w (n := n) (fun _ => mkConst F ``Nat.zero) (.zero w.nat)

  Denotes w x e
  ──────────────────── succ {n x} {e : Expr w.ζ 0 n}
  Denotes w (app (fun _ => mkConst F ``Nat.succ) x) (.succ w.nat e)

  ──────────────────── lit {n} (i : Nat)
  Denotes w (n := n) (fun _ => intern (.natLit i)) (.natLit w.nat i)

  ──────────────────── bool {n} (h : F.bool.isSome)
  Denotes w (n := n) (fun _ => mkConst F ``Bool) (.bool (w.bool h))

  ──────────────────── boolLit {n} (h : F.bool.isSome) (b : Bool)
  Denotes w (n := n) (fun _ => mkConst F (if b then ``Bool.true else ``Bool.false))
    (.boolLit (w.bool h) b)

section

variable {w : Model F} {n : Nat}

private theorem liftM_some {α : Type} (a : α) : (liftM (some a) : CheckM α) = pure a := rfl

private theorem ctor_eq {p i q : Nat} {I : FInductive} (hi : F.inductive? p = some I)
    (hq : I.ctors[i]? = some q) (ls : Array LevelId) :
    ctor F p i ls = fun _ => intern (.const q ls) := by
  funext G
  simp [ctor, hi, liftM_some, hq]

theorem mkConst_eq {name : Lean.Name} {p : Nat} {u : Expr w.ζ 0 0}
    (hp : F.lookup name = some p) (h : w.D.code p 0 = some u) :
    mkConst F name = intern (.const p #[]) := by
  have ⟨c, hc, hs⟩ := w.valid.wf.supported.code p _ _ h
  simp [mkConst, hp, liftM_some, hc, hs]

theorem pairArgs_denotes {a : LocalArena} {ρ : Nat → Option Nat}
    (π τ : Equiv.Perm (Fin 2)) {i j k l : ExprId} {t u x y : Expr w.ζ 0 n}
    (ht : ExprId.Denotes a w.D ρ 0 i t) (hu : ExprId.Denotes a w.D ρ 0 j u)
    (hx : ExprId.Denotes a w.D ρ 0 k x) (hy : ExprId.Denotes a w.D ρ 0 l y) (v : Fin 4) :
    ExprId.Denotes a w.D ρ 0 (pairArgs π τ i j k l v) (pairArgs π τ t u x y v) := by
  have hp : ∀ v : Fin 2, ExprId.Denotes a w.D ρ 0 (![i, j] v) (![t, u] v) :=
    Fin.forall_fin_two.mpr ⟨ht, hu⟩
  have hf : ∀ v : Fin 2, ExprId.Denotes a w.D ρ 0 (![k, l] v) (![x, y] v) :=
    Fin.forall_fin_two.mpr ⟨hx, hy⟩
  cases v using Fin.addCases (m := 2) (n := 2) with
  | left v =>
    rw [pairArgs, pairArgs, Fin.append_left, Fin.append_left]
    exact hp (π v)
  | right v =>
    rw [pairArgs, pairArgs, Fin.append_right, Fin.append_right]
    exact hf (τ v)

theorem pair_subst {ζ : Sigs} (η : Head ζ (.inductive PSigma.sig)) (π τ : Equiv.Perm (Fin 2))
    (t u x y : Expr ζ 0 n) :
    (FInductive.ctor η 0 0 π τ){![Level.succ .zero, Level.succ .zero]}.subst
      (pairArgs π τ t u x y) =
      .ctor η 0 0 ![.succ .zero, .succ .zero] ![t] (fun _ => u.applyBound 1) ![x] ![y] := by
  simpa [pairArgs, FInductive.ctor, FInductive.args, Frontend.ctorArgs, Frontend.splitPermuted,
    Fin.appendEquiv, IndArgs.ctor, Function.comp_def, Expr.subst, funext_iff, Fin.forall_fin_one,
    -Fin.natAdd_eq_addNat, -Expr.applyBound_subst] using!
    Expr.applyBound_subst (pairArgs π τ t u x y) (.var ((π.symm 1).castAdd 2)) 1

theorem pair_step {e₁ e₂ a₁ a₂ : Expr w.ζ 0 n} (η : Head w.ζ (.inductive PSigma.sig))
    (he : Step w.env e₁ e₂) (ha : Step w.env a₁ a₂) :
    Step w.env (.ctor η 0 0 ![.succ .zero, .succ .zero] ![.nat w.nat]
      (fun _ => (Expr.lam (.nat w.nat) (.nat w.nat)).applyBound 1) ![e₁] ![a₁])
      (.ctor η 0 0 ![.succ .zero, .succ .zero] ![.nat w.nat]
        (fun _ => .nat w.nat) ![e₂] ![a₂]) := by
  refine Step.ctor w.valid.wf.env ?_ (Fin.forall_fin_one.mpr he) (Fin.forall_fin_one.mpr ha)
  exact fun _ => FEnv.GeneratesUniform.applyBound_lam w.valid.wf.env
    (.snoc .nil (.nat w.nat)) (.nat w.nat)

def Computes (w : Model F) (x : Schema) (e : Expr w.ζ 0 n) : Prop :=
  ∀ (Γ : Ctx w.ζ 0 0 n) (ρ : Nat → Option Nat) (used : UInt64) (G : FCtx)
    (post : ExprId → Caches → Prop),
    ⦃ fun s => s.ValidTranslations F ∧ FCtx.Binders s.arena w.D Γ ρ G used ∧
      ∀ r s', Translation.Extends F s' s → ∀ e', ExprId.Denotes s'.arena w.D ρ 0 r e' →
        Step w.env e' e → post r s' ⦄
    x G
    ⦃ post; fun _ _ => True ⦄

namespace Computes

variable {f x : Schema} {e a : Expr w.ζ 0 n}

theorem step (h : Computes w x e) (he : Step w.env e a) : Computes w x a := by
  intro Γ ρ used G post
  vcgen [h Γ ρ used]
  all_goals try assumption
  rename_i hp _ _ hs _ hd hr
  exact hp _ _ hs _ hd (hr.trans he)

theorem app (hf : Computes w f e) (hx : Computes w x a) :
    Computes w (app f x) (.app e a) := by
  intro Γ ρ used G post
  unfold Schema.app
  vcgen [hf Γ ρ used, hx Γ ρ used, apps_result_spec]
  all_goals try assumption
  case vc3 hs _ _ _ => exact hs.valid
  case vc4 hG _ _ _ hs _ _ _ => exact hG.mono hs.caches.arena
  rename_i hp _ _ h₁ _ hf' he _ _ h₂ a' hx' ha _ s h₃ hr
  arena_mono s at hf' hx'
  apply hp _ _ ((Translation.Extends.of_caches h₃ h₂.valid).trans h₂ |>.trans h₁) _ _
    (he.app ha)
  exact hf'.apps_list (es := [a']) hr (.cons hx' .nil)

theorem run (h : Computes w x e) (G : FCtx) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∃ (Γ : Ctx w.ζ 0 0 n) (ρ : Nat → Option Nat) (used : UInt64),
      s.ValidTranslations F ∧ FCtx.Binders s.arena w.D Γ ρ G used ∧
      ∀ r s', Translation.Extends F s' s → ∀ e', ExprId.Denotes s'.arena w.D ρ 0 r e' →
        Step w.env e' e → post r s' ⦄
    x G
    ⦃ post; fun _ _ => True ⦄ :=
  ⟨fun s ⟨_, _, _, hv, hg, hp⟩ => (h _ _ _ G post).le_wp s ⟨hv, hg, hp⟩⟩

theorem binder {b : Schema} {v : Expr w.ζ 0 (n + 1)}
    (mk : ExprId → ExprId → ExprNode) (op : Expr w.ζ 0 n → Expr w.ζ 0 (n + 1) → Expr w.ζ 0 n)
    (ht : Computes w x e) (hb : Computes w b v)
    (hd : ∀ {a : LocalArena} {ρ : Nat → Option Nat} {i j r : ExprId} {u d},
      a.node? r = some (mk i j) → ExprId.Denotes a w.D ρ 0 i u →
      ExprId.Denotes a w.D ρ 1 j d → ExprId.Denotes a w.D ρ 0 r (op u d))
    (hs : ∀ {u d}, Step w.env u e → Step w.env d v → Step w.env (op u d) (op e v)) :
    Computes w (binder mk x b) (op e v) := by
  intro Γ ρ used G post
  unfold Schema.binder
  vcgen [ht Γ ρ used, hb.run]
  all_goals try assumption
  rename_i hg hp _ h₁ u hu su s h₂ hx hi
  have ⟨d, hd'⟩ := LocalArena.info_of_node hx
  have hg' := (hg.mono h₁.caches.arena).push (w := d) h₂.arena s.arenaWF hu hx (.inl hi) hd'
  refine ⟨_, _, _, (Translation.Extends.of_caches h₂ h₁.valid).valid, hg', ?_⟩
  intro j s₁ h₃ e' he se
  simp only [binderNameHint]
  vcgen
  · exact h₃.valid.replacements
  rename_i s₂ h₄ m hclose _ s₃ h₅ hr
  have hcl := FCtx.Closes.singleton x (ρ := ρ) (n := n) (by
    intro i v hv
    have ⟨z, _, _, hz, _⟩ := hg.locals.lookup _ _ hv
    exact hz ▸ z.isLt)
  have h₄' := Translation.Extends.of_subst h₄ h₃.valid
  have h₅' := Translation.Extends.of_caches h₅ h₄'.valid
  have ha := h₅'.trans h₄' |>.trans h₃ |>.trans (.of_caches h₂ h₁.valid)
  apply hp _ _ (ha.trans h₁) _ _ (hs su se)
  have hb := Subst.Applies.close s₂.arenaWF hclose hcl (he.mono h₄.caches.arena)
  arena_mono s₃ at hu hb
  exact hd hr hu hb

theorem const {p : Nat} {u : Expr w.ζ 0 0} (h : w.D.code p 0 = some u) :
    Computes w (n := n) (fun _ => intern (.const p #[])) u.wkClosed := by
  intro Γ ρ used G post
  vcgen
  rename_i hv _ hp _ s he hn
  apply hp _ _ (.of_caches he hv) _ _ .refl
  have h₀ : (![] : Param 0 → Level 0) = Level.param := Subsingleton.elim _ _
  simpa [h₀] using ExprId.Denotes.const_nil (ℓ := 0) (ρ := ρ) (k := 0) (n := n) hn h

theorem lookup {name : Lean.Name} {p : Nat} {u : Expr w.ζ 0 0}
    (hp : F.lookup name = some p) (h : w.D.code p 0 = some u) :
    Computes w (n := n) (fun _ => mkConst F name) u.wkClosed := by
  rw [mkConst_eq hp h]
  exact const h

theorem constOne {p : Nat} {u : Expr w.ζ 1 0} (h : w.D.code p 1 = some u) :
    Computes w (n := n) (fun _ => do intern (.const p #[← one]))
      u{![Level.succ .zero]}.wkClosed := by
  intro Γ ρ used G post
  vcgen
  rename_i hv _ hp v _ _ hu _ s h₂ hr
  apply hp _ s (.of_caches (by arena_mono) hv) _ _ .refl
  rw [Matrix.vec_single_eq_const]
  exact .const (ls := #[v]) (us := fun _ => .succ .zero) hr h
    (Fin.forall_fin_one.mpr (hu.mono h₂.arena))

theorem nat (w : Model F) :
    Computes w (n := n) (fun _ => mkConst F ``Nat) (.nat w.nat) := by
  have ⟨_, _, _, hp, _, _, h, _⟩ :=
    w.valid.inductives.natCode w.valid.wf.valid w.valid.naturals w.hasNat w.natHead
  simpa using lookup (w := w) (n := n) hp h

theorem succ (hx : Computes w x e) :
    Computes w (Schema.app (fun _ => mkConst F ``Nat.succ) x) (.succ w.nat e) := by
  have ⟨_, _, _, _, _, hp, _, _, h⟩ :=
    w.valid.inductives.natCode w.valid.wf.valid w.valid.naturals w.hasNat w.natHead
  have ⟨g, hg, hs⟩ := h.application w.valid.wf.env Level.param ![e]
  apply ((lookup hp hg).app hx).step
  rw [Expr.instL_param, Expr.instL_param, succ_subst] at hs
  exact hs

theorem le {y : Schema} (q : Resolved F (.inductive Nat.le.sig))
    (hx : Computes w x e) (hy : Computes w y a) :
    Computes w (Schema.app (Schema.app (fun _ => intern (.const q.pos #[])) x) y)
      (Decide.Branch.rel (q.head w) e a) := by
  have ⟨_, _, _, _, _, _, hf⟩ := q.family w 0 rfl
  have ⟨g, hg, hs⟩ := (hf.ind (.inr rfl)).application w.valid.wf.env Level.param ![e, a]
  apply (((const hg).app hx).app hy).step
  rw [Expr.instL_param, Expr.instL_param] at hs
  convert hs using 1
  · rfl
  dsimp [FInductive.ind, IndArgs.ind, Decide.Branch.rel, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  all_goals exact funext (Fin.forall_fin_one.mpr rfl)

theorem eq {t y : Schema} {u : Expr w.ζ 0 n} (q : Resolved F (.inductive Eq.sig))
    (ht : Computes w t u) (hx : Computes w x e) (hy : Computes w y a) :
    Computes w (Schema.app (Schema.app (Schema.app
      (fun _ => do intern (.const q.pos #[← one])) t) x) y)
      (.eq (q.head w) (.succ .zero) u e a) := by
  have ⟨_, _, _, _, _, _, hf⟩ := q.family w 0 rfl
  have ⟨g, hg, hs⟩ := (hf.ind (.inr rfl)).application w.valid.wf.env ![Level.succ .zero] ![u, e, a]
  apply ((((constOne hg).app ht).app hx).app hy).step
  convert hs using 1
  · rfl
  dsimp [FInductive.ind, IndArgs.ind, Expr.eq, Expr.subst, Expr.instL]
  congr 1 <;> try exact Subsingleton.elim ..
  all_goals try exact funext (Fin.forall_fin_one.mpr rfl)
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

theorem intro {b r : Schema} {t : Expr w.ζ 0 n} (q : Resolved F (.inductive Decide.decisionSig))
    (hp : Computes w x e) (hb : Computes w b a) (hr : Computes w r t) :
    Computes w (Schema.app (Schema.app (Schema.app (ctor F q.pos 0 #[]) x) b) r)
      (.ctor (q.head w) 0 0 ![] ![e] nofun ![a, t] ![]) := by
  have ⟨_, _, _, _, hi, _, hf⟩ := q.family w 0 rfl
  have ⟨_, hl, hc⟩ := hf.ctor 0 (.inr rfl) (.inr rfl)
  have ⟨g, hg, hs⟩ := hc.application w.valid.wf.env Level.param ![e, a, t]
  rw [ctor_eq (i := 0) hi hl]
  apply ((((const hg).app hp).app hb).app hr).step
  rw [Expr.instL_param, Expr.instL_param] at hs
  convert hs using 1
  · rfl
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  all_goals try exact funext (Fin.forall_fin_one.mpr rfl)
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

theorem pair {y : Schema} (q : Resolved F (.inductive PSigma.sig))
    (hx : Computes w x e) (hy : Computes w y a) :
    Computes w (pair F q.pos x y) (.ctor (q.head w) 0 0 ![.succ .zero, .succ .zero]
      ![.nat w.nat] (fun _ => .nat w.nat) ![e] ![a]) := by
  have ⟨_, _, B, hc, hi, hb, π, s, hπ, _, hs, _, hf⟩ := q.family w 0 rfl
  have ⟨p, d, τ, hp, hd, hτ, _, hc'⟩ := hf 0
  have ⟨r, _, _, hr, _, _, hn, _⟩ :=
    w.valid.inductives.natCode w.valid.wf.valid w.valid.naturals w.hasNat w.natHead
  have he : Schema.pair F q.pos x y = (fun G => do
      let u ← one
      let f ← intern (.const p #[u, u])
      let t ← intern (.const r #[])
      let b ← intern (.lam t t)
      apps f (Array.ofFn (pairArgs π τ t b (← x G) (← y G)))) := by
    change B.order.perm 2 = some π at hπ
    change d.order.perm 2 = some τ at hτ
    change B.sorts[0]? = some s at hs
    change s.ctors[0]? = some d at hd
    funext G
    simp [Schema.pair, hc, liftM_some, hb, hπ, hs, hd, hτ, ctor_eq (i := 0) hi hp, mkConst_eq hr hn]
  rw [he]
  intro Γ ρ used G post
  constructor
  intro s ⟨hv, hG, hp'⟩
  vcgen -errorOnMissingSpec
  rename_i hu _ _ hfn _ _ ht s₀ _ hl
  have h₀ := Translation.Extends.of_caches (s₂ := s₀) (by arena_mono) hv
  arena_mono s₀ at hG
  simp only [binderNameHint, MonadicWP.wp_bind_eq]
  refine (hx Γ ρ used G _).le_wp s₀ ⟨h₀.valid, hG, ?_⟩
  intro i s₁ h₅ e' he se
  refine (hy Γ ρ used G _).le_wp s₁ ⟨h₅.valid, hG.mono h₅.caches.arena, ?_⟩
  intro j s₂ h₆ a' ha sa
  apply (apps_result_spec _ _ _).le_wp s₂
  intro _ s' h₇ hr'
  have h₇' := Translation.Extends.of_caches h₇ h₆.valid
  have he' := h₇'.trans h₆ |>.trans h₅
  have ⟨g, hg, hstep⟩ := hc'.application w.valid.wf.env ![Level.succ .zero, Level.succ .zero]
    (pairArgs π τ (Expr.nat w.nat) (.lam (.nat w.nat) (.nat w.nat)) e' a')
  rw [pair_subst] at hstep
  apply hp' _ _ (he'.trans h₀) _ _ (hstep.trans (pair_step _ se sa))
  arena_mono s' at ht hl hfn hu he ha
  have ht' (n k : Nat) : ExprId.Denotes s'.arena w.D ρ k t (.nat w.nat : Expr w.ζ 0 n) := by
    have hd := ExprId.Denotes.const_nil (ℓ := 0) (ρ := ρ) (k := k) (n := n) (u := .nat w.nat) ht hn
    rw [nat_inst] at hd
    simpa using hd
  have hb' := ExprId.Denotes.lam hl (ht' n 0) (ht' (n + 1) 1)
  have hf := const_two (ρ := ρ) (n := n) (k := 0) hfn hg hu
  apply hr'.denotes_of_size hf Array.size_ofFn
  intro v
  rw [Array.getElem_ofFn]
  exact pairArgs_denotes π τ (ht' n 0) hb' he ha v

end Computes

theorem Denotes.computes {x : Schema} {e : Expr w.ζ 0 n} (h : Denotes w x e) :
    Computes w x e := by
  induction h with
  | var i =>
    intro Γ ρ used G post
    vcgen
    rename_i hv hG hp j hj
    have ⟨k, hk, hd⟩ := hG.denotes.get i
    cases Option.some.inj (hk.symm.trans hj)
    exact hp _ _ (.refl hv) _ hd .refl
  | app _ _ ih₁ ih₂ => exact ih₁.app ih₂
  | lam _ _ ih₁ ih₂ =>
    exact Computes.binder .lam .lam ih₁ ih₂ (fun h => ExprId.Denotes.lam h) Step.lam
  | forallE _ _ ih₁ ih₂ =>
    exact Computes.binder .forallE .forallE ih₁ ih₂ (fun h => ExprId.Denotes.forallE h) Step.forallE
  | prop =>
    intro Γ ρ used G post
    vcgen
    rename_i hv _ hp _ _ _ _ hu hz _ s h₂ hr
    exact hp _ s (.of_caches (by arena_mono) hv) _
      (.sort hr (.zero (h₂.arena.levels _ _ hu) hz)) .refl
  | type =>
    intro Γ ρ used G post
    vcgen
    rename_i hv _ hp _ _ _ hu _ s h₂ hr
    exact hp _ s (.of_caches (by arena_mono) hv) _ (.sort hr (hu.mono h₂.arena)) .refl
  | @const n p h =>
    simpa using Computes.const (w := w) (n := n) (h.code w.valid.wf.valid (w.defHead p h))
  | @op n _ q =>
    have hl : (Level.param : Param 0 → Level 0) = ![] := Subsingleton.elim _ _
    simpa [hl] using Computes.const (n := n) (q.code w)
  | @opOne n _ q => simpa using Computes.constOne (n := n) (q.code w)
  | @closed n x =>
    intro Γ ρ used G post
    vcgen [x.run_spec w ρ]
    · assumption
    rename_i _ hp _ _ he hd
    exact hp _ _ he _ (hd.wkClosed n) .refl
  | eq q _ _ _ ht hx hy => exact Computes.eq q ht hx hy
  | pair q _ _ hx hy => exact Computes.pair q hx hy
  | ite b _ _ hx hy => cases b <;> assumption
  | @empty n q =>
    have ⟨_, _, _, _, _, _, hf⟩ := q.family w 0 rfl
    have hc : w.D.code q.pos 0 = some (.false (q.head w)) := by
      apply (hf.ind (.inl rfl)).closed.trans
      dsimp [FInductive.ind, IndArgs.ind, Expr.false]
      congr 2 <;> exact Subsingleton.elim ..
    have he := Expr.wkClosed_of_rename (f := fun _ => Expr.false (q.head w) (ℓ := 0))
      (fun _ => by simp [Expr.false, funext_iff]) n
    simpa [he] using Computes.const (n := n) hc
  | le q _ _ hx hy => exact Computes.le q hx hy
  | intro q _ _ _ hp hb hr => exact Computes.intro q hp hb hr
  | nat => exact Computes.nat w
  | @zero n =>
    have ⟨_, _, _, _, hp, _, _, h, _⟩ :=
      w.valid.inductives.natCode w.valid.wf.valid w.valid.naturals w.hasNat w.natHead
    change Computes w _ (Expr.natLit w.nat 0 : Expr w.ζ 0 n)
    rw [← Expr.natLit_wkClosed (n := n)]
    exact Computes.lookup hp h
  | succ _ hx => exact hx.succ
  | lit i =>
    intro Γ ρ used G post
    vcgen
    rename_i hv _ hp _ _ he hn
    exact hp _ _ (.of_caches he hv) _ (.natLit hn w.natHead) .refl
  | @bool n h =>
    have ⟨_, _, _, hp, _, _, hc, _⟩ :=
      w.valid.inductives.boolCode w.valid.wf.valid h (w.boolHead h)
    simpa using Computes.lookup (w := w) (n := n) hp hc
  | @boolLit n h b =>
    have ⟨_, _, _, _, h₀, h₁, _, hc₀, hc₁⟩ :=
      w.valid.inductives.boolCode w.valid.wf.valid h (w.boolHead h)
    rw [← Expr.boolLit_wkClosed (n := n)]
    cases b
    · exact Computes.lookup h₀ hc₀
    exact Computes.lookup h₁ hc₁

end

judgement Interprets (w : Model F) : {n : Nat} → CheckM FCtx → Ctx w.ζ 0 0 n → Prop where

  ──────────────────── nil
  Interprets w (pure #[]) .nil

  Interprets w G Γ
  Denotes w t u
  ──────────────────── snoc {n} {G t} {Γ : Ctx w.ζ 0 0 n} {u}
  Interprets w (snoc F G t) (Γ.snoc u)

def check (F : FEnv) (G : CheckM FCtx) (x y t : Schema) : CheckM Unit := do
  let xs ← G
  let t ← t xs
  let a ← x xs
  let b ← y xs
  discard (inferSortedLevel F 0 t)
  checkAgainst F 0 #[] a t
  checkAgainst F 0 #[] b t
  guard (← isDefEq F 0 a b)

section

variable {w : Model F} {n : Nat} {P : Caches → Prop}

theorem Interprets.run_spec (h : Inference F w.D w.env P) {G : CheckM FCtx}
    {Γ : Ctx w.ζ 0 0 n} (hG : Interprets w G Γ) (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ xs s', P s' → ∀ (Δ : Ctx w.ζ 0 0 n) ρ used,
      FCtx.Binders s'.arena w.D Δ ρ xs used → w.env[Δ] ⊢ ok →
      w.env[Δ] ⊢ Metalean.Subst.id ⊣ Γ → w.env[Γ] ⊢ Metalean.Subst.id ⊣ Δ → post xs s' ⦄
    G
    ⦃ post; fun _ _ => True ⦄ := by
  induction hG generalizing post with
  | nil =>
    vcgen
    rename_i hv hp
    exact hp _ _ hv _ _ _ .nil .nil (.id .nil) (.id .nil)
  | snoc _ ht ih =>
    vcgen [Schema.snoc, ih, ht.computes.run]
    · assumption
    rename_i hp s₁ h₁ Δ ρ used hg hΔ hσ hτ
    refine ⟨_, _, _, h.valid h₁, hg, ?_⟩
    intro i s₂ h₂ u hu su
    have hs := h.sorted (ρ := ρ) hΔ
    simp only [binderNameHint]
    vcgen [hs]
    · exact h.extend h₁ h₂
    · exact hg.locals.mono h₂.caches.arena
    · exact hu.allFVars
    rename_i s₃ h₃ _ _ hi x s₄ h₄ hx hf
    arena_mono s₃ at hu hg
    have ⟨v, _, hv⟩ := hi hu
    have ⟨hσ', hτ'⟩ := SubstWF.snoc_congr_id hσ hτ (su.eq hΔ hv)
    have ⟨d, hd⟩ := LocalArena.info_of_node hx
    have hg' := hg.push (w := d) h₄.arena s₄.arenaWF hu hx (.inl hf) hd
    exact hp _ _ (h.mono h₃ h₄) _ _ _ hg'
      (hΔ.snoc ⟨_, hv⟩) hσ' hτ'

theorem check_spec (h : Inference F w.D w.env P) (hc : Conversion F w.D w.env P)
    {G : CheckM FCtx} {x y t : Schema} {Γ : Ctx w.ζ 0 0 n} {a b u : Expr w.ζ 0 n}
    (hG : Interprets w G Γ) (hΓ : w.env[Γ] ⊢ ok)
    (hx : Denotes w x a) (hy : Denotes w y b) (ht : Denotes w t u) :
    ⦃ P ⦄
    check F G x y t
    ⦃ fun _ _ => Rule w.env Γ a b u; fun _ _ => True ⦄ := by
  constructor
  intro s hs
  simp only [check, MonadicWP.wp_bind_eq]
  refine (hG.run_spec h _).le_wp s ⟨hs, ?_⟩
  intro xs s₁ h₁ Δ ρ used hg hΔ _ hτ
  refine (ht.computes Δ ρ used xs _).le_wp s₁ ⟨h.valid h₁, hg, ?_⟩
  intro i s₂ h₂ u' hu su
  refine (hx.computes Δ ρ used xs _).le_wp s₂ ⟨h₂.valid, hg.mono h₂.caches.arena, ?_⟩
  intro j s₃ h₃ a' hx' sx
  arena_mono s₃ at hg
  refine (hy.computes Δ ρ used xs _).le_wp s₃ ⟨h₃.valid, hg, ?_⟩
  intro k s₄ h₄ b' hy' sy
  have he := h₄.trans h₃ |>.trans h₂
  have hρ := hg.locals
  arena_mono s₄ at hρ hu
  apply (discard_spec _ _).le_wp s₄
  refine (h.sorted hΔ i _).le_wp s₄ ⟨h.extend h₁ he, hρ, hu.allFVars, ?_⟩
  intro _ s₅ h₅ _ _ hs
  arena_mono s₅ at hρ hu hx'
  have ⟨_, _, hv⟩ := hs hu
  refine (h.against hΔ j i _).le_wp s₅ ⟨h₅, hρ, hx'.allFVars, ⟨_, hu, _, hv⟩, ?_⟩
  intro s₆ h₆ _ _ ha
  arena_mono s₆ at hρ hu hx' hy'
  have ha := ha hu hx'
  refine (h.against hΔ k i _).le_wp s₆ ⟨h₆, hρ, hy'.allFVars, ⟨_, hu, _, hv⟩, ?_⟩
  intro s₇ h₇ _ _ hb
  arena_mono s₇ at hρ hu hx' hy'
  have hb := hb hu hy'
  refine (hc.terms hΔ j k _).le_wp s₇ ⟨h₇, hρ, _, _, _, hx', hy', ha, hb, ?_⟩
  intro v s' _ _ heq
  apply (guard_spec _ _).le_wp s'
  intro hv'
  have hxy := (sx.eq hΔ ha).symm.trans (heq hv') |>.trans (sy.eq hΔ hb)
  have hr := Defeq.defeqDF (su.eq hΔ hv) hxy
  exact ⟨hΓ, by simpa using hr.substitution hτ⟩

end

theorem sound {G : CheckM FCtx} {x y t : Schema} (w : Model F) {n : Nat}
    {Γ : Ctx w.ζ 0 0 n} {a b u : Expr w.ζ 0 n}
    (hG : Interprets w G Γ) (hΓ : w.env[Γ] ⊢ ok)
    (hx : Denotes w x a) (hy : Denotes w y b) (ht : Denotes w t u)
    (h : (check F G x y t).eval = some ()) : Rule w.env Γ a b u := by
  have hs := check_spec w.valid.inference w.valid.conversion hG hΓ hx hy ht
  simp only [CheckM.eval] at h
  split at h
  · next hr =>
      refine CheckM.spec_iff.mp hs _ ?_ _ _ hr
      exact ⟨.of_replicate F rfl rfl, by simp, by simp [Caches.Related]⟩
  contradiction

end Schema

variable (F)

def presentation : Presentation 0 where
  Model := Model F
  sigs := Model.ζ
  env := Model.env
  Term _ := Schema
  Context _ := CheckM FCtx
  Denotes w _ := Schema.Denotes w
  Interprets w _ := Schema.Interprets w

def language : Language (presentation F) where
  head := Model.nat
  nil := ⟨(pure #[] : CheckM FCtx), fun _ => .nil⟩
  snoc G a := ⟨Schema.snoc F G.val a.val, fun w => .snoc (G.property w) (a.property w)⟩
  var i := ⟨fun G => G[i.val]?, fun _ => .var i⟩
  app g a := ⟨Schema.app g.val a.val, fun w => .app (g.property w) (a.property w)⟩
  nat := ⟨fun _ => mkConst F ``Nat, fun _ => .nat⟩
  zero := ⟨fun _ => mkConst F ``Nat.zero, fun _ => .zero⟩
  succ x := ⟨Schema.app (fun _ => mkConst F ``Nat.succ) x.val, fun w => .succ (x.property w)⟩
  lit k := ⟨fun _ => intern (.natLit k), fun _ => .lit k⟩

def booleans (h : F.bool.isSome) :
    Booleans (presentation F) where
  head w := w.bool h
  bool := ⟨fun _ => mkConst F ``Bool, fun _ => .bool h⟩
  lit b := ⟨fun _ => mkConst F (if b then ``Bool.true else ``Bool.false), fun _ => .boolLit h b⟩

def modelDef (p : Nat) (h : F.DefAt p) : (presentation F).Definition where
  head w := w.head p h
  code := ⟨fun _ => intern (.const p #[]), fun _ => .const h⟩

def modelCheck : (presentation F).Check Option := fun G hG x y t => do
  let ⟨(), h⟩ ← (Schema.check F G.val x.val y.val t.val).eval.attach
  return ⟨fun w => Schema.sound w (G.property w) (hG w) (x.property w) (y.property w)
    (t.property w) h⟩

end Metalean.Checker.Fast

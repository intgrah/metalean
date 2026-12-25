/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Order.BourbakiWitt
public import Metalean.Level.Quot
public import Metalean.Order.Tower
public import Metalean.Syntax.Inductive.Recursor
public import Metalean.Typing.Names

@[expose] public noncomputable section

namespace Metalean

section Domain

open OmegaCompletePartialOrder

inductive Layer.Spine (ζ : Sigs) (ℓ n : Nat) where
  | var (i : Fin n)
  | const {k : Nat} {kind : ConstKind} (η : Head ζ (.const kind k)) (ls : Fin k → Level ℓ)
  | app (f : Layer.Spine ζ ℓ n) (a : Expr ζ ℓ n)
  | proj (idx : Nat) (a : Layer.Spine ζ ℓ n)
  | quotLift (η : Head ζ .init_quot) (u v : Level ℓ) (α r β f h : Expr ζ ℓ n) (a :
      Layer.Spine ζ ℓ n)
  | recr {ι : IndSig} (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (a : Expr ζ ℓ n)

inductive Layer (ζ : Sigs) (ℓ n : Nat) (X : Type) [OmegaCompletePartialOrder X] where
  | bot
  | ne (z : Layer.Spine ζ ℓ n)
  | propNe (z : Layer.Spine ζ ℓ n)
  | sort (u : Level ℓ)
  | pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (dom : X) (body : Expr ζ ℓ n → X →𝒄 X)
  | lam (A : Expr ζ ℓ n) (body : Expr ζ ℓ n → X →𝒄 X)
  | ind {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (types : (c : Fin (ι.nctors s)) → (i : Fin (ι.ctors s c).nfields) →
      (Fin i.val → Expr ζ ℓ n) → (Fin i.val → X) →𝒄 X)
    (positive : (c : Fin (ι.nctors s)) → Fin (ι.ctors s c).nposFields →
      (Fin (ι.ctors s c).nfields → Expr ζ ℓ n) → (Fin (ι.ctors s c).nfields → X) →𝒄 X)
  | ctor {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (gs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ n)
    (xs : Fin (ι.ctors s c).nfields → X) (ys : Fin (ι.ctors s c).nposFields → X)
  | record (major fields : X)
  | quot (η : Head ζ .init_quot) (u : Level ℓ) (α r : Expr ζ ℓ n)
  | quotMk (t : Expr ζ ℓ n) (x : X)

namespace Layer

variable {ζ : Sigs} {ℓ n : Nat} {X Y Z : Type}
  [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y] [OmegaCompletePartialOrder Z]

protected inductive LE : Layer ζ ℓ n X → Layer ζ ℓ n X → Prop where
  | bot {x} : Layer.LE .bot x
  | ne {z} : Layer.LE (.ne z) (.ne z)
  | propNe {z} : Layer.LE (.propNe z) (.propNe z)
  | sort {u} : Layer.LE (.sort u) (.sort u)
  | pi {a b f g A B} : a ≤ b → f ≤ g → Layer.LE (.pi A B a f) (.pi A B b g)
  | lam {A f g} : f ≤ g → Layer.LE (.lam A f) (.lam A g)
  | ind {ι} {b : IndArgs ζ ℓ n ι} {s is f f' g g'} :
    f ≤ f' → g ≤ g' → Layer.LE (.ind b s is f g) (.ind b s is f' g')
  | ctor {ι} {b : IndArgs ζ ℓ n ι} {s c fs gs xs xs' ys ys'} :
    xs ≤ xs' → ys ≤ ys' →
    Layer.LE (.ctor b s c fs gs xs ys) (.ctor b s c fs gs xs' ys')
  | record {x y xs ys} : x ≤ y → xs ≤ ys → Layer.LE (.record x xs) (.record y ys)
  | quot {η u α r} : Layer.LE (.quot η u α r) (.quot η u α r)
  | quotMk {t x y} : x ≤ y → Layer.LE (.quotMk t x) (.quotMk t y)

instance : PartialOrder (Layer ζ ℓ n X) where
  le := Layer.LE
  le_refl x := by cases x <;> constructor <;> rfl
  le_trans _ _ _ h k := by cases h <;> cases k <;> constructor <;> solve_by_elim [le_trans]
  le_antisymm _ _ h k := by cases h <;> cases k <;> congr 1 <;> solve_by_elim [le_antisymm]

instance : OrderBot (Layer ζ ℓ n X) where
  bot := .bot
  bot_le _ := .bot

open Function (uncurry)

private lemma tail_lub {W : Type} [PartialOrder W] (c : Chain W) {k : Nat} {d : Nat → W} {x : W}
    (e : ∀ i, c (k + i) = d i) (h : IsLUB (Set.range d) x) : IsLUB (Set.range c) x :=
  ⟨fun _ ⟨i, hi⟩ => hi ▸ (c.monotone (by omega)).trans (e i ▸ h.1 ⟨i, rfl⟩),
    fun _ hy => h.2 fun _ ⟨i, hi⟩ => hi ▸ e i ▸ hy ⟨_, rfl⟩⟩

private structure ConstructorOrder {W : Type} [PartialOrder W] (j : W → Layer ζ ℓ n X) : Prop where
  le_iff : ∀ a b, j a ≤ j b ↔ a ≤ b
  exists_of_le : ∀ a y, j a ≤ y → ∃ b, y = j b

private lemma constructor_lub {W : Type} [OmegaCompletePartialOrder W] {j : W → Layer ζ ℓ n X}
    (h : ConstructorOrder j)
    (d : Chain W) : IsLUB (Set.range (j ∘ d)) (j (ωSup d)) := by
  refine ⟨fun _ ⟨i, e⟩ => e ▸ (h.le_iff ..).2 (le_ωSup d i), fun y hy => ?_⟩
  obtain ⟨b, rfl⟩ := h.exists_of_le (d 0) y (hy ⟨0, rfl⟩)
  exact (h.le_iff ..).2 (ωSup_le _ _ fun i => (h.le_iff ..).1 (hy ⟨i, rfl⟩))

private abbrev LimitCase (c : Chain (Layer ζ ℓ n X)) (P : Prop) {W : Type}
    [OmegaCompletePartialOrder W] (j : W → Layer ζ ℓ n X) :=
  ∀ k (d : Chain W), (∀ i, c (k + i) = j (d i)) → IsLUB (Set.range c) (j (ωSup d)) → P

local macro "constructor_order" : tactic => `(tactic| (
  constructor
  · intro a b
    constructor
    · intro h
      cases h
      solve_by_elim
    · intro h
      constructor <;> solve_by_elim [And.left, And.right]
  · intro a y h
    cases h
    simp [Prod.exists, uncurry]))

private lemma LimitCase.apply {W : Type} [OmegaCompletePartialOrder W] {j : W → Layer ζ ℓ n X}
    {c : Chain (Layer ζ ℓ n X)} {P : Prop} (h : LimitCase c P j) {k a} (e : c k = j a)
    (ord : ConstructorOrder j := by constructor_order) : P := by
  choose v hv using fun i => ord.exists_of_le a (c (k + i)) (e ▸ c.monotone (by omega))
  let d : Chain W := ⟨v, fun i l hil =>
    (ord.le_iff ..).1 (hv i ▸ hv l ▸ c.monotone (by omega))⟩
  exact h k d hv (tail_lub c hv (constructor_lub ord d))

private lemma limit_cases (c : Chain (Layer ζ ℓ n X)) {P : Prop}
    (constant : ∀ k x, (∀ i, c (k + i) = x) → IsLUB (Set.range c) x → P)
    (hpi : ∀ A B, LimitCase c P (uncurry (pi A B)))
    (hlam : ∀ A, LimitCase c P (lam A))
    (hi : ∀ {ι} (b : IndArgs ζ ℓ n ι) s is, LimitCase c P (uncurry (ind b s is)))
    (hc : ∀ {ι} (b : IndArgs ζ ℓ n ι) s d fs gs,
      LimitCase c P (uncurry (ctor b s d fs gs)))
    (hr : LimitCase c P (uncurry record))
    (hq : ∀ t, LimitCase c P (quotMk t)) : P := by
  have stable (k : Nat) (x : Layer ζ ℓ n X) (e : ∀ i, c (k + i) = x) :=
    constant k x e (tail_lub c e (by simp))
  by_cases! h : ∀ i, c i = .bot
  · exact stable 0 .bot fun i => h _
  obtain ⟨k, hk⟩ := h
  have rigid {x : Layer ζ ℓ n X} (e : c k = x) (h : ∀ y, x ≤ y → y = x) := stable k x
    fun i => h _ (e ▸ c.monotone (by omega))
  cases e : c k with
  | bot => exact (hk e).elim
  | ne | propNe | sort | quot => exact rigid e fun _ h => by cases h; rfl
  | pi A B a g => exact (hpi A B).apply (a := (a, g)) e
  | lam A g => exact (hlam A).apply e
  | ind b s is f g => exact (hi b s is).apply (a := (f, g)) e
  | ctor b s d fs gs xs ys => exact (hc b s d fs gs).apply (a := (xs, ys)) e
  | record x xs => exact hr.apply (a := (x, xs)) e
  | quotMk t x => exact (hq t).apply e

lemma hasSup (c : Chain (Layer ζ ℓ n X)) : ∃ x, IsLUB (Set.range c) x := by
  apply limit_cases c <;> repeat intro
  all_goals exact ⟨_, ‹_›⟩

instance : OmegaCompletePartialOrder (Layer ζ ℓ n X) where
  ωSup c := (hasSup c).choose
  le_ωSup c i := (hasSup c).choose_spec.1 ⟨i, rfl⟩
  ωSup_le c _ h := (hasSup c).choose_spec.2 fun _ ⟨i, e⟩ => e ▸ h i

@[fun_prop]
lemma ωScottContinuous_of_cases [OrderBot Y] (f : Layer ζ ℓ n X → Y) (hb : f .bot = ⊥)
    (hpi : ∀ A B, ωScottContinuous (uncurry fun a b => f (pi A B a b)))
    (hlam : ∀ A, ωScottContinuous fun g => f (lam A g))
    (hi : ∀ {ι} (b : IndArgs ζ ℓ n ι) s is,
      ωScottContinuous (uncurry fun g h => f (ind b s is g h)))
    (hc : ∀ {ι} (b : IndArgs ζ ℓ n ι) s d fs gs,
      ωScottContinuous (uncurry fun xs ys => f (ctor b s d fs gs xs ys)))
    (hr : ωScottContinuous (uncurry fun x xs => f (record x xs)))
    (hq : ∀ t, ωScottContinuous fun x => f (quotMk t x)) : ωScottContinuous f := by
  have hm : Monotone f := by
    intro x y h
    cases h with
    | bot => exact hb.trans_le bot_le
    | ne | propNe | sort | quot => rfl
    | pi h k => exact (hpi _ _).monotone (Prod.mk_le_mk.mpr ⟨h, k⟩)
    | lam h => exact (hlam _).monotone h
    | ind h k => exact (hi _ _ _).monotone (Prod.mk_le_mk.mpr ⟨h, k⟩)
    | ctor h k => exact (hc _ _ _ _ _).monotone (Prod.mk_le_mk.mpr ⟨h, k⟩)
    | record h k => exact hr.monotone (Prod.mk_le_mk.mpr ⟨h, k⟩)
    | quotMk h => exact (hq _).monotone h
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hm, fun c => ?_⟩
  have image {x k d} (e : ∀ i, c (k + i) = d i) (h : IsLUB (Set.range c) x)
      (hf : IsLUB (Set.range (f ∘ d)) (f x)) : f (ωSup c) = ωSup (c.map ⟨f, hm⟩) := by
    rw [← ωSup_eq_of_isLUB h]
    exact ωSup_eq_of_isLUB (tail_lub _ (fun i => congrArg f (e i)) hf)
  apply limit_cases c
  · exact fun k x e h => image e h (by simp [Function.comp_def])
  · exact fun A B k d e h => image e h ((hpi A B).isLUB (c := d))
  · exact fun A k d e h => image e h ((hlam A).isLUB (c := d))
  · exact fun b s is k d e h => image e h ((hi b s is).isLUB (c := d))
  · exact fun b s j fs gs k d e h => image e h ((hc b s j fs gs).isLUB (c := d))
  · exact fun k d e h => image e h (hr.isLUB (c := d))
  · exact fun t k d e h => image e h ((hq t).isLUB (c := d))

private lemma ωScottContinuous_constructor {W : Type} [OmegaCompletePartialOrder W]
    (j : W → Layer ζ ℓ n X) (h : ConstructorOrder j := by constructor_order) :
    ωScottContinuous j :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ hab => (h.le_iff ..).2 hab,
    fun c => ωSup_eq_of_isLUB (constructor_lub h c)⟩

@[fun_prop] lemma ωScottContinuous_pi {a : Z → X} {f : Z → Expr ζ ℓ n → X →𝒄 X} (A B)
    (ha : ωScottContinuous a) (hf : ωScottContinuous f) :
    ωScottContinuous fun z => pi A B (a z) (f z) :=
  (ωScottContinuous_constructor (uncurry (pi A B))).comp (Prod.ωScottContinuous.prodMk ha hf)

@[fun_prop] lemma ωScottContinuous_lam {f : Z → Expr ζ ℓ n → X →𝒄 X} (A)
    (hf : ωScottContinuous f) : ωScottContinuous fun z => lam A (f z) :=
  (ωScottContinuous_constructor (lam A)).comp hf

@[fun_prop] lemma ωScottContinuous_record {x y : Z → X}
    (hx : ωScottContinuous x) (hy : ωScottContinuous y) :
    ωScottContinuous fun z => (record (x z) (y z) : Layer ζ ℓ n X) :=
  (ωScottContinuous_constructor (uncurry record)).comp (Prod.ωScottContinuous.prodMk hx hy)

@[fun_prop] lemma ωScottContinuous_quotMk (t : Expr ζ ℓ n) {f : Z → X} (hf : ωScottContinuous f) :
    ωScottContinuous fun z => quotMk t (f z) :=
  (ωScottContinuous_constructor (quotMk t)).comp hf

variable {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)

@[fun_prop] lemma ωScottContinuous_ind (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    {f : Z → (c : Fin (ι.nctors s)) → (i : Fin (ι.ctors s c).nfields) →
      (Fin i.val → Expr ζ ℓ n) → (Fin i.val → X) →𝒄 X}
    {g : Z → (c : Fin (ι.nctors s)) → Fin (ι.ctors s c).nposFields →
      (Fin (ι.ctors s c).nfields → Expr ζ ℓ n) → (Fin (ι.ctors s c).nfields → X) →𝒄 X}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun z => ind b s is (f z) (g z) :=
  (ωScottContinuous_constructor (uncurry (ind b s is))).comp (Prod.ωScottContinuous.prodMk hf hg)

@[fun_prop] lemma ωScottContinuous_ctor (c : Fin (ι.nctors s)) (fs gs)
    {x : Z → Fin (ι.ctors s c).nfields → X} {y : Z → Fin (ι.ctors s c).nposFields → X}
    (hx : ωScottContinuous x) (hy : ωScottContinuous y) :
    ωScottContinuous fun z => ctor b s c fs gs (x z) (y z) :=
  (ωScottContinuous_constructor (uncurry (ctor b s c fs gs))).comp
    (Prod.ωScottContinuous.prodMk hx hy)

def mapFun (p : X →𝒄 Y) (q : Y →𝒄 X) : Layer ζ ℓ n X → Layer ζ ℓ n Y
  | .bot => .bot
  | .ne z => .ne z
  | .propNe z => .propNe z
  | .sort u => .sort u
  | .pi A B d f => .pi A B (p d) fun a => (p.comp (f a)).comp q
  | .lam A f => .lam A fun a => (p.comp (f a)).comp q
  | .ind b s is f g =>
    .ind b s is (fun c i ts => .ofFun fun ys => p (f c i ts (q ∘ ys)))
      (fun c j ts => .ofFun fun ys => p (g c j ts (q ∘ ys)))
  | .ctor b s c fs gs xs ys => .ctor b s c fs gs (p ∘ xs) (p ∘ ys)
  | .record x xs => .record (p x) (p xs)
  | .quot η u α r => .quot η u α r
  | .quotMk t x => .quotMk t (p x)

def map (p : X →𝒄 Y) (q : Y →𝒄 X) : Layer ζ ℓ n X →𝒄 Layer ζ ℓ n Y :=
  .ofFun (mapFun p q) (by
    apply ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop
      [mapFun, uncurry, Function.comp_def])

@[simp] theorem map_id (x : Layer ζ ℓ n X) : map .id .id x = x := by cases x <;> rfl

@[simp] theorem map_comp (p : X →𝒄 Y) (q : Y →𝒄 X) (f : Y →𝒄 Z) (g : Z →𝒄 Y)
    (x : Layer ζ ℓ n X) : map f g (map p q x) = map (f.comp p) (q.comp g) x := by cases x <;> rfl

@[fun_prop] lemma ωScottContinuous_map (x : Layer ζ ℓ n X) :
    ωScottContinuous fun e : (X →𝒄 Y) × (Y →𝒄 X) => map e.1 e.2 x := by
  simp only [map, ContinuousHom.ofFun_apply]
  cases x <;> fun_prop [mapFun, Function.comp_def]

theorem map_mono {p p' : X →𝒄 Y} {q q' : Y →𝒄 X} (h : p ≤ p') (k : q ≤ q') (x : Layer ζ ℓ n X) :
    map p q x ≤ map p' q' x := (ωScottContinuous_map x).monotone (Prod.mk_le_mk.mpr ⟨h, k⟩)

def lift (e : EmbeddingProjection X Y) : EmbeddingProjection (Layer ζ ℓ n X) (Layer ζ ℓ n Y) where
  embed := map e.embed e.project
  project := map e.project e.embed
  project_embed := by
    intro x
    simp [show e.project.comp e.embed = .id by ext y; exact e.project_embed y]
  embed_project x := by
    simpa using map_mono (p' := .id) (q' := .id) e.embed_project e.embed_project x

end Layer

def stages (ζ : Sigs) (ℓ n : Nat) : Nat → Σ X : Type, OmegaCompletePartialOrder X
  | 0 => ⟨PUnit, inferInstance⟩
  | i + 1 =>
    let ⟨X, _⟩ := stages ζ ℓ n i
    ⟨Layer ζ ℓ n X, inferInstance⟩

instance (ζ : Sigs) (ℓ n : Nat) (i : Nat) : OmegaCompletePartialOrder (stages ζ ℓ n i).1 :=
    (stages ζ ℓ n i).2

def step (ζ : Sigs) (ℓ n : Nat) : (i : Nat) → EmbeddingProjection (stages ζ ℓ n i).1
    (stages ζ ℓ n (i + 1)).1
  | 0 => ⟨.const (⊥ : Layer ζ ℓ n PUnit), .const (), fun _ => rfl, fun _ =>
      bot_le (α := Layer ζ ℓ n PUnit)⟩
  | i + 1 => Layer.lift (step ζ ℓ n i)

def tower (ζ : Sigs) (ℓ n : Nat) : Tower where
  stage i := (stages ζ ℓ n i).1
  step := step ζ ℓ n

variable {ζ : Sigs} {ℓ n : Nat}

local notation "⊹" => tower ζ ℓ n

abbrev V (ζ : Sigs) (ℓ n : Nat) := (tower ζ ℓ n).Limit

instance : OrderBot (V ζ ℓ n) where
  bot := ⊹.embed 0 ()
  bot_le x := ⊹.embed_project_le 0 x

def component : (i : Nat) → Layer ζ ℓ n (V ζ ℓ n) →𝒄 (stages ζ ℓ n i).1
  | 0 => .const ()
  | i + 1 => Layer.map (⊹.project i) (⊹.embed i)

theorem component_project (z : Layer ζ ℓ n (V ζ ℓ n)) (i : Nat) :
    (step ζ ℓ n i).project (component (i + 1) z) = component i z := by
  cases i with
  | zero => rfl
  | succ i =>
    change Layer.map (⊹.step i).project (⊹.step i).embed
      (Layer.map (⊹.project (i + 1)) (⊹.embed (i + 1)) z) = Layer.map (⊹.project i) (⊹.embed i) z
    simp [show (⊹.step i).project.comp (⊹.project (i + 1)) = ⊹.project i by
      ext x; exact x.property i,
      show (⊹.embed (i + 1)).comp (⊹.step i).embed = ⊹.embed i by ext x : 1; exact ⊹.embed_step i x]

def pack : Layer ζ ℓ n (V ζ ℓ n) →𝒄 V ζ ℓ n where
  toFun z := ⟨fun i => component i z, component_project z⟩
  monotone' _ _ h i := (component i).monotone h
  map_ωSup' c := by ext i; exact (component i).continuous c

def layers : Chain (V ζ ℓ n →𝒄 Layer ζ ℓ n (V ζ ℓ n)) where
  toFun i :=
    (Layer.map (⊹.embed i) (⊹.project i)).comp (⊹.project (i + 1))
  monotone' := monotone_nat_of_le_succ fun i x => by
    change Layer.map (⊹.embed i) (⊹.project i) (x.val (i + 1)) ≤ _
    rw [← x.property (i + 1)]
    refine (Layer.map_comp (⊹.step i).project (⊹.step i).embed (⊹.embed i) (⊹.project i)
      (x.val (i + 2))).le.trans (Layer.map_mono (p' := ⊹.embed (i + 1)) (q' :=
        ⊹.project (i + 1)) ?_ ?_ _)
    · intro a
      simpa using (⊹.embed (i + 1)).monotone ((⊹.step i).embed_project a)
    · intro a
      change (⊹.step i).embed (a.val i) ≤ a.val (i + 1)
      rw [← a.property i]
      exact (⊹.step i).embed_project _

def unpack : V ζ ℓ n →𝒄 Layer ζ ℓ n (V ζ ℓ n) := ωSup layers

@[simp] theorem unpack_pack (z : Layer ζ ℓ n (V ζ ℓ n)) : unpack (pack z) = z := by
  let a : Chain (V ζ ℓ n →𝒄 V ζ ℓ n) :=
    ⟨fun i => (⊹.embed i).comp (⊹.project i), fun i j h x => (⊹.approximants x).monotone h⟩
  have h : ωSup a = ContinuousHom.id := by ext x : 1; exact ⊹.sup_approximants x
  have e : Layer.map (ωSup a) (ωSup a) z = _ :=
    (Layer.ωScottContinuous_map z).map_ωSup (a.zip a)
  simp [h] at e
  refine Eq.trans ?_ e.symm
  apply congrArg ωSup
  ext i : 2
  exact Layer.map_comp (⊹.project i) (⊹.embed i) (⊹.embed i) (⊹.project i) z

@[simp] theorem pack_unpack (x : V ζ ℓ n) : pack (unpack x) = x := by
  let a := layers.map ContinuousHom.toMono |>.map (OrderHom.apply x) |>.map pack.toOrderHom
  have agree (i : Nat) : (a i).val (i + 1) = x.val (i + 1) :=
    (Layer.lift ⟨⊹.embed i, ⊹.project i, ⊹.project_embed i, ⊹.embed_project_le i⟩).project_embed _
  change pack (ωSup _) = x
  rw [pack.continuous]
  apply le_antisymm
  · apply ωSup_le
    intro i j
    exact (a.monotone (by omega) j).trans_eq (⊹.agree_below (by omega) (agree (max i j)))
  · intro j
    exact (⊹.agree_below (by omega) (agree j)).ge.trans (le_ωSup a j j)

@[simp] theorem unpack_bot : unpack (⊥ : V ζ ℓ n) = ⊥ :=
  le_antisymm ((unpack.monotone bot_le).trans_eq (unpack_pack _)) bot_le

@[simp] theorem pack_bot : pack (⊥ : Layer ζ ℓ n (V ζ ℓ n)) = ⊥ :=
  (congrArg pack unpack_bot.symm).trans (pack_unpack _)

end Domain

section Destructors

open OmegaCompletePartialOrder

abbrev Body (ζ : Sigs) (ℓ n : Nat) := Expr ζ ℓ n → V ζ ℓ n →𝒄 V ζ ℓ n

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {X : Type} [OmegaCompletePartialOrder X]

def Layer.major : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .record x _ => x
  | x => pack x

def Layer.components : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .record _ xs => xs
  | x => pack x

@[fun_prop] theorem Layer.ωScottContinuous_major :
    ωScottContinuous (major (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  apply ωScottContinuous_of_cases major pack_bot <;> intros <;> fun_prop [major, Function.uncurry]

@[fun_prop] theorem Layer.ωScottContinuous_components :
    ωScottContinuous (components (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  apply ωScottContinuous_of_cases components pack_bot <;> intros <;> fun_prop
    [components, Function.uncurry]

def withFields {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (x y : V ζ ℓ n) : V ζ ℓ n :=
  if Projectible ι s c ∧ ¬IsStructure ι s c then pack (.record x y) else y

@[fun_prop] theorem ωScottContinuous_withFields {ι : IndSig} (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) {x y : X → V ζ ℓ n} (hx : ωScottContinuous x) (hy : ωScottContinuous y) :
    ωScottContinuous fun w => withFields s c (x w) (y w) := by
  simp only [withFields]
  split <;> fun_prop

@[simp] theorem components_withFields_ctor {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs gs xs ys} (x : V ζ ℓ n) :
    (unpack (withFields s c x (pack (.ctor b s c fs gs xs ys)))).components =
      pack (.ctor b s c fs gs xs ys) := by
  simp only [withFields]
  split <;> rw [unpack_pack] <;> rfl

@[simp] theorem major_withFields_ctor {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs gs xs ys} :
    let x := pack (.ctor b s c fs gs xs ys)
    (unpack (withFields s c x x)).major = x := by
  simp only [withFields]
  split <;> rw [unpack_pack] <;> rfl

def Layer.apply : Layer ζ ℓ n (V ζ ℓ n) → Body ζ ℓ n
  | .ne z => fun t => .const (pack (.ne (.app z t)))
  | .lam _ f => f
  | _ => ⊥

def app (f : V ζ ℓ n) : Body ζ ℓ n := (unpack f).apply

@[simp] theorem app_ne (z : Layer.Spine ζ ℓ n) (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    app (pack (.ne z)) t x = pack (.ne (.app z t)) := by
  rw [app, unpack_pack]
  rfl

def pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (d : V ζ ℓ n) (f : Body ζ ℓ n) : V ζ ℓ n :=
  pack (.pi A B d f)

open scoped Classical in
def lam (A : Expr ζ ℓ n) (f : Body ζ ℓ n) : V ζ ℓ n :=
  if f = ⊥ then ⊥ else pack (.lam A f)

@[simp] theorem app_lam (A : Expr ζ ℓ n) (f : Body ζ ℓ n) : app (lam A f) = f := by
  unfold lam
  split
  · subst f
    rw [app, unpack_bot]
    rfl
  · simp [app, Layer.apply]

@[simp] theorem lam_bot (A : Expr ζ ℓ n) : lam A ⊥ = ⊥ := by simp [lam]

@[fun_prop] theorem ωScottContinuous_pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1))
    {d : X → V ζ ℓ n} {f : X → Body ζ ℓ n} (hd : ωScottContinuous d) (hf : ωScottContinuous f) :
    ωScottContinuous fun x => pi A B (d x) (f x) := by fun_prop [pi]

@[fun_prop] theorem ωScottContinuous_lam (A : Expr ζ ℓ n) :
    ωScottContinuous (lam A) := by
  apply ωScottContinuous.strict (f := fun f => pack (.lam A f))
  fun_prop

@[fun_prop] theorem ωScottContinuous_app :
    ωScottContinuous (app (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  refine ωScottContinuous.comp (g := Layer.apply) ?_ (by fun_prop)
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop
    [Layer.apply, Function.uncurry]

open scoped Classical in
def bind (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (f : Body ζ ℓ n) (t : Expr ζ ℓ n) :
    V ζ ℓ n →𝒄 V ζ ℓ n :=
  if E[Γ] ⊢ t : A then f (name E Γ A t) else ⊥

theorem bind_typed {A t : Expr ζ ℓ n} (f : Body ζ ℓ n) (h : E[Γ] ⊢ t : A) :
    bind E Γ A f t = f (name E Γ A t) := ite_eq_left h

theorem bind_ext {A : Expr ζ ℓ n} {f g : Body ζ ℓ n}
    (h : ∀ t, E[Γ] ⊢ t : A → name E Γ A t = t → ∀ x, f t x = g t x) :
    bind E Γ A f = bind E Γ A g := by
  ext t x : 2
  unfold bind
  split
  · rename_i ht
    exact h _ (eq_name ht).right (name_eq (IsType.typeEq ht.regular) (eq_name ht)).symm x
  · rfl

@[fun_prop] theorem ωScottContinuous_bind (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    {f : X → Body ζ ℓ n} (hf : ∀ u d, ωScottContinuous fun x => f x u d) :
    ωScottContinuous fun x => bind E Γ A (f x) := by
  apply ωScottContinuous.of_apply₂
  intro t
  unfold bind
  split <;> fun_prop

end Destructors

end Metalean

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Reduction.Number
public import Metalean.Checker.Fast.Reduction.Projection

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
  {x y j : ExprId} {k : Nat} {e t : Expr ζ ℓ n}
  {ζ' : Sigs} {E' : Env ζ'} {D' : Interpretation ζ'} {ι : IndSig}
  {μ : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem mkConst_spec (F : FEnv) (name : Lean.Name) (ls : Array LevelId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ p r s', F.lookup name = some p → Caches.Extends s' s →
      s'.arena.node? r = some (.const p ls) → post r s' ⦄
    mkConst F name ls
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [mkConst]
  rename_i hp h _ _ _ _ he hr
  exact hp _ _ _ h he hr

theorem literalApps_spec (f x : ExprId) (xs : List ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', Caches.Extends s' s →
      (∀ p ls, s'.arena.node? f = some (.const p ls) →
        s'.arena.node? r = some (.app f ⟨x :: xs⟩)) → post r s' ⦄
    apps f ⟨x :: xs⟩
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  case vc1 h => cases h
  case vc2 hp _ _ hf _ _ he hr =>
    apply hp _ _ he
    intro p ls h
    cases Option.some.inj ((he.arena.node hf).symm.trans h)
    exact hr


theorem FEnv.Inductives.ctorCode {name op : Lean.Name} {ctors : Array Lean.Name} {pos : Nat}
    (hi : F.Inductives D) (hw : D.Valid F E)
    (h : F.inductiveOf name ι ctors = some pos) (hμ : D.head name = some ⟨_, μ⟩)
    (hs : s.val = 0) (hc : ctors[c.val]? = some op) (hp : F.lookup op = some p)
    (hn : ι.nparams = 0) (hf : (ι.ctors s c).nfields = 0 ∨ (ι.ctors s c).nposFields = 0) :
    D.Declares p (FInductive.ctor μ s c (Equiv.refl _) (Equiv.refl _)) := by
  have ⟨_, _, _, hl, hi⟩ := hi.inductiveOf hw h hμ s hs
  have ⟨_, hq, hd⟩ := hi.ctor c (.inl hn) hf
  have he := hl _ _ hq
  rw [hc, Option.bind_some, hp] at he
  cases Option.some.inj he
  exact hd

def ExprId.Expands (a : LocalArena) (D : Interpretation ζ) (E : Env ζ)
    (ρ : Nat → Option Nat) (i : ExprId) (e : Expr ζ ℓ n) : Prop :=
  ∃ v, Denotes a D ρ 0 i v ∧ Step E e v

theorem ExprId.Denotes.expands (hd : Denotes a D ρ 0 i e) : Expands a D E ρ i e :=
  ⟨_, hd, .refl⟩

private theorem ExprId.Reduces.of_expands (hi : Denotes a D ρ 0 i e)
    (hr : Expands a D E ρ r e) (hΓ : E[Γ] ⊢ ok) :
    Reduces i r a D E Γ ρ := by
  intro v t hd ht
  have he := hd.unique hi
  subst v
  have ⟨_, hy, hs⟩ := hr
  exact ⟨_, hy, hs.eq hΓ ht⟩

theorem ExprId.Expands.app {g : Expr ζ ℓ n} (hn : a.node? i = some (.app f #[x]))
    (hf : Denotes a D ρ 0 f g) (hx : Expands a D E ρ x e) :
    Expands a D E ρ i (.app g e) := by
  have ⟨v, hd, he⟩ := hx
  exact ⟨_, .app (xs := #[x]) (args := ![v]) hn hf (Fin.forall_fin_one.mpr hd),
    .app .refl he⟩

theorem ExprId.Expands.ctor
    (hw : D.WF F E) (pre : E.Prefix E') (hD : D'.Extends pre.sigs D) (hE : E' ⊢ ok)
    (hc : D.Declares p (FInductive.ctor μ s c (Equiv.refl _) (Equiv.refl _)))
    (hp : ι.nparams = 0) (ha : ∀ i, ι.arity i = 0)
    (hf : a.node? f = some (.const p ls)) (hl : ls.size = ι.nlevels)
    (hz : ∀ j : Fin ι.nlevels, LevelId.Denotes a.level? ls[j.val] (.zero : RawLevel ℓ))
    (hr : a.node? r = some (.app f args))
    (ys : Metalean.Subst ζ' ℓ (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) n)
    (hs : args.size = ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))
    (hx : ∀ j, Expands a D' E' ρ args[j.val] (ys j)) :
    Expands a D' E' ρ r
      ((FInductive.ctor (μ.map pre.sigs) s c (Equiv.refl _) (Equiv.refl _)){
        fun _ : Param ι.nlevels => (.zero : Level ℓ)}.subst ys) := by
  have hc' : D'.Declares p
      (FInductive.ctor (μ.map pre.sigs) s c (Equiv.refl _) (Equiv.refl _)) := by
    simpa using hc.map hD
  have ⟨v, hv, he⟩ := hc'.ctor_eq hE (hc.typed hw pre hD) hp ha (fun _ => .zero) ys
  unfold Expands at hx
  choose xs hd ht using hx
  refine ⟨_, Denotes.app_of_size (args := xs) hr
    (Denotes.const_of_size (us := fun _ => (RawLevel.zero : RawLevel ℓ)) hf hv hl hz) hs hd,
    he.trans ?_⟩
  exact apps ht
where
  apps {m : Nat} {ys xs : Fin m → Expr ζ' ℓ n} {g : Expr ζ' ℓ n}
      (h : ∀ j, Step E' (ys j) (xs j)) :
      Step E' (g.apps ys) (g.apps xs) := by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      rw [Expr.apps_last, Expr.apps_last]
      exact (ih (fun j => h j.castSucc)).app (h _)

theorem ExprId.Expands.succ {u : Expr ζ' ℓ n}
    (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hp : F.succ = some p) (hη : D.head ``Nat = some ⟨_, η⟩)
    (pre : E.Prefix E') (hD : D'.Extends pre.sigs D) (hE : E' ⊢ ok)
    (hf : a.node? f = some (.const p #[])) (hr : a.node? r = some (.app f #[x]))
    (hx : Expands a D' E' ρ x u) :
    Expands a D' E' ρ r (.succ (η.map pre.sigs) u) := by
  rw [hn.succ] at hp
  have ⟨_, h, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hc := hi.ctorCode (s := 0) (c := 1) hw.valid (hn.nat _ h) hη rfl rfl hp rfl (.inl rfl)
  convert ctor hw pre hD hE hc rfl nofun hf rfl nofun hr ![u] rfl
    (Fin.forall_fin_one.mpr hx) using 1
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.succ, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  exact funext (Fin.forall_fin_one.mpr rfl)

theorem natCtor_spec (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (i : ExprId) (k : Nat) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E i.Typable ∧ a.node? i = some (.natLit k))
      (fun r a => Caches.Stable a D E (i.Reduces r)) (natCtor F k) := by
  intro post
  constructor
  intro s ⟨hv, ⟨hx, ht⟩, hp⟩
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd, hu⟩ := hx
  have ⟨η, hη, _⟩ := (ExprId.Numeral.natLit ht).apply s.arenaWF hw.env hρ hΓ hd hu
  vcgen [natCtor, mkConst, literalApps_spec]
  case vc1 hk hn' hz _ _ _ _ he hr =>
    cases eq_of_beq hk
    apply hp _ _ (hv.mono he) he.arena
    intro ζ' b D' E' pre hb _ hD hE ℓ n Γ ρ _ hΓ
    arena_mono b at ht hr
    exact ExprId.Reduces.of_expands (.natLit ht (hD.head _ hη))
      (ExprId.Denotes.expands (.zero hw.valid hi hn hη hn' hz hD hr)) hΓ
  case vc2 hk _ hs _ _ _ hf _ _ _ hx _ s₃ _ hr =>
    arena_mono s₃ at hv hf
    have hr := hr _ _ hf
    apply hp _ _ hv (by arena_mono)
    intro ζ' b D' E' pre _ _ hD hE ℓ n Γ ρ _ hΓ e t hd hu
    arena_mono b at ht hf hx hr
    have hη' := hD.head _ hη
    refine ExprId.Reduces.of_expands (.natLit ht hη') ?_ hΓ hd hu
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      exact ExprId.Expands.succ hw hi hn hs hη pre hD hE hf hr
        (ExprId.Denotes.expands (.natLit hx hη'))

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a b : LocalArena}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat} {i f r : ExprId}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)} {p : Nat}
  {args : Array ExprId} {ls : Array LevelId}
  {x y j : ExprId} {k : Nat} {e t : Expr ζ ℓ n}
  {ζ' : Sigs} {E' : Env ζ'} {D' : Interpretation ζ'} {α : Type}
  {μ : Head ζ (.inductive List.sig)} {l : LevelId} {u nil cons ofNat : ExprId}

theorem Interpretation.Valid.defCode {name : Lean.Name} (hw : D.Valid F E)
    (hp : F.lookup name = some p) (hq : D.head name = some ⟨_, q⟩) :
    D.code p 0 = some (.const q ![]) := by
  obtain ⟨_, ⟨name, ls, t, entry⟩, hc, rfl⟩ := FEnv.lookup_eq_some_iff.mp hp
  have ⟨_, hh, _, _, _, _, _, hv⟩ := hw.entries _ _ hc
  rw [hq] at hh
  refine FEnv.DefAt.code ?_ hw (Sigs.position_of_lookup hh.symm)
  cases hv with
  | «def» h _ _ _ =>
    rw [h, Sigs.lookup_position] at hh
    have hl : ls.length = 0 := by simpa using (Sigma.mk.inj (Option.some.inj hh)).1.symm
    cases List.length_eq_zero_iff.mp hl
    exact ⟨_, _, _, _, hc⟩
  | «axiom» h _ _ | «opaque» h _ _ | quot h | pending h _ _ =>
    rw [h, Sigs.lookup_position] at hh
    cases (Sigma.mk.inj (Option.some.inj hh)).1
  | «inductive» _ _ h _ _ _ _ _ _ _ _ | ctor _ _ h _ _ _ _ | recr _ _ h _ =>
    rw [h, Sigs.lookup_position] at hh
    cases (Sigma.mk.inj (Option.some.inj hh)).1

theorem FInductive.listNil {μ : Head ζ (.inductive List.sig)} (u : Level ℓ) (t : Expr ζ ℓ n) :
    (FInductive.ctor μ 0 0 (Equiv.refl _) (Equiv.refl _)){fun _ : Param 1 => u}.subst ![t] =
      .listNil μ u t := by
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.listNil, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  all_goals exact funext (Fin.forall_fin_one.mpr rfl)

theorem FInductive.listCons {μ : Head ζ (.inductive List.sig)} (u : Level ℓ) (t x xs : Expr ζ ℓ n) :
    (FInductive.ctor μ 0 1 (Equiv.refl _) (Equiv.refl _)){fun _ : Param 1 => u}.subst ![t, x, xs] =
      .listCons μ u t x xs := by
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.listCons, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  · exact funext (Fin.forall_fin_one.mpr rfl)
  · exact funext (Fin.forall_fin_one.mpr rfl)
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

theorem FInductive.arrayMk {α : Head ζ (.inductive Array.sig)} (u : Level ℓ) (t x : Expr ζ ℓ n) :
    (FInductive.ctor α 0 0 (Equiv.refl _) (Equiv.refl _)){fun _ : Param 1 => u}.subst ![t, x] =
      .ctor α 0 0 ![u] ![] ![t] ![] ![x] := by
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  all_goals exact funext (Fin.forall_fin_one.mpr rfl)

theorem FInductive.byteArrayMk {β : Head ζ (.inductive .singleField)}
    (χ : Head ζ (.inductive .singleField)) (α : Head ζ (.inductive Array.sig)) (v : Expr ζ ℓ n) :
    (FInductive.ctor β 0 0 (Equiv.refl _) (Equiv.refl _)){
      fun _ : Param 0 => (.zero : Level ℓ)}.subst
      ![.ctor α 0 0 ![.zero] ![] ![Expr.uint8 χ] ![] ![v]] = .byteArrayMk χ α β v := by
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.byteArrayMk, Expr.subst]
  congr 1 <;> try exact Subsingleton.elim ..
  exact funext (Fin.forall_fin_one.mpr rfl)

judgement ExprId.LiteralList (a : LocalArena) (u ofNat nil cons : ExprId)
    (toNat : α → Nat) : List α → ExprId → Prop where

  a.node? r = some (.app nil #[u])
  ──────────────────── nil {r : ExprId}
  ExprId.LiteralList a u ofNat nil cons toNat [] r

  ExprId.LiteralList a u ofNat nil cons toNat cs xs
  a.node? i = some (.natLit (toNat c))
  a.node? x = some (.app ofNat #[i])
  a.node? r = some (.app cons #[u, x, xs])
  ──────────────────── cons {r i x xs : ExprId} {c cs}
  ExprId.LiteralList a u ofNat nil cons toNat (c :: cs) r

theorem ExprId.LiteralList.mono {toNat : α → Nat} {cs : List α}
    (h : LiteralList a u ofNat nil cons toNat cs r) (he : b.Extends a) :
    LiteralList b u ofNat nil cons toNat cs r := by
  induction h with
  | nil h => exact .nil (he.node h)
  | cons _ hi hx hr ih => exact .cons ih (he.node hi) (he.node hx) (he.node hr)

theorem ExprId.LiteralList.expands {toNat : α → Nat} {cs : List α} {p₀ p₁ : Nat}
    {v : Expr ζ' ℓ n} {g : Head ζ' (.const .def 0)}
    (h : LiteralList a u ofNat nil cons toNat cs r) (hw : D.WF F E) (hi : F.Inductives D)
    (hs : F.inductiveOf ``List List.sig #[``List.nil, ``List.cons] = some p)
    (hμ : D.head ``List = some ⟨_, μ⟩)
    (hp₀ : F.lookup ``List.nil = some p₀) (hp₁ : F.lookup ``List.cons = some p₁)
    (h₀ : a.node? nil = some (.const p₀ #[l])) (h₁ : a.node? cons = some (.const p₁ #[l]))
    (hl : LevelId.Denotes a.level? l (.zero : RawLevel ℓ))
    (pre : E.Prefix E') (hD : D'.Extends pre.sigs D) (hE : E' ⊢ ok)
    (hη : D.head ``Nat = some ⟨_, η⟩) (hv : Denotes a D' ρ 0 u v)
    (hg : Denotes a D' ρ 0 ofNat (.const g ![] : Expr ζ' ℓ n))
    (es : List α → Expr ζ' ℓ n)
    (hnil : es [] = .listNil (μ.map pre.sigs) .zero v)
    (hcons : ∀ x xs, es (x :: xs) = .listCons (μ.map pre.sigs) .zero v
      (.op₁ g (.natLit (η.map pre.sigs) (toNat x))) (es xs)) :
    Expands a D' E' ρ r (es cs) := by
  induction h with
  | nil hr =>
    have hc := hi.ctorCode (s := 0) (c := 0) hw.valid hs hμ rfl rfl hp₀ rfl (.inl rfl)
    rw [hnil, ← FInductive.listNil]
    exact Expands.ctor hw pre hD hE hc rfl (fun _ => rfl) h₀ rfl
      (Fin.forall_fin_one.mpr hl) hr ![v] rfl (Fin.forall_fin_one.mpr hv.expands)
  | @cons _ i x xs c cs _ hn hx hr ih =>
    have hc := hi.ctorCode (s := 0) (c := 1) hw.valid hs hμ rfl rfl hp₁ rfl (.inl rfl)
    let m := Expr.natLit (η.map pre.sigs) (toNat c) (ℓ := ℓ) (n := n)
    have hx : Denotes a D' ρ 0 x (.op₁ g m) :=
      .app (xs := #[i]) (args := ![m]) hx hg
        (Fin.forall_fin_one.mpr (.natLit hn (hD.head _ hη)))
    rw [hcons, ← FInductive.listCons]
    exact Expands.ctor hw pre hD hE hc rfl (fun _ => rfl) h₁ rfl
      (Fin.forall_fin_one.mpr hl) hr ![v, .op₁ g m, es cs] rfl
      (Fin.forall_fin_succ.mpr ⟨hv.expands, Fin.forall_fin_two.mpr ⟨hx.expands, ih⟩⟩)

theorem ExprId.Denotes.named {name : Lean.Name} {pre : ζ ≤ ζ'} (hw : D.Valid F E)
    (hD : D'.Extends pre D) (hp : F.lookup name = some p) (hq : D.head name = some ⟨_, q⟩)
    (hn : a.node? i = some (.const p #[])) :
    Denotes a D' ρ 0 i (.const (q.map pre) ![] : Expr ζ' ℓ n) := by
  simpa using const_nil (n := n) (ℓ := ℓ) (ρ := ρ) (k := 0) hn
    (hD.code _ _ _ (hw.defCode hp hq))

theorem FEnv.Inductives.charCode {χ : Head ζ (.inductive Char.sig)}
    (hi : F.Inductives D) (hw : D.Valid F E)
    (hp : F.inductiveOf ``Char Char.sig #[``Char.mk] = some p)
    (hχ : D.head ``Char = some ⟨_, χ⟩) :
    D.code p 0 = some (.char χ) := by
  have ⟨_, _, _, _, hf⟩ := hi.inductiveOf hw hp hχ 0 rfl
  apply (hf.ind (.inl rfl)).closed.trans
  dsimp [FInductive.ind, IndArgs.ind, Expr.char]
  congr 2 <;> exact Subsingleton.elim ..

theorem ExprId.Denotes.char {χ : Head ζ (.inductive Char.sig)} {pre : ζ ≤ ζ'}
    (hw : D.Valid F E) (hi : F.Inductives D) (hD : D'.Extends pre D)
    (hp : F.inductiveOf ``Char Char.sig #[``Char.mk] = some p)
    (hχ : D.head ``Char = some ⟨_, χ⟩) (hn : a.node? i = some (.const p #[])) :
    Denotes a D' ρ 0 i (.char (χ.map pre) : Expr ζ' ℓ n) := by
  have he := hi.charCode hw hp hχ
  have hc := const_nil (n := n) (ℓ := ℓ) (ρ := ρ) (k := 0) hn (hD.code _ _ _ he)
  rw [← Expr.subst_closed _ Fin.elim0] at hc
  convert hc using 1
  simp [Expr.char, funext_iff]

theorem Caches.Realized.strLit {str : String} (h : Realized a D E i.Typable)
    (ht : a.node? i = some (.strLit str)) :
    ∃ (η : Head ζ (.inductive Nat.sig)) (μ : Head ζ (.inductive List.sig))
      (χ : Head ζ (.inductive Char.sig)) (f g : Head ζ (.const .def 0)),
      D.head ``Nat = some ⟨_, η⟩ ∧ D.head ``List = some ⟨_, μ⟩ ∧ D.head ``Char = some ⟨_, χ⟩ ∧
      D.head ``Char.ofNat = some ⟨_, f⟩ ∧ D.head ``String.ofList = some ⟨_, g⟩ := by
  have ⟨_, _, _, _, _, _, _, _, hd, _⟩ := h
  cases hd with
  | strLit _ hη hμ hχ hf hg => exact ⟨_, _, _, _, _, hη, hμ, hχ, hf, hg⟩
  | _ => grind

theorem strLitExpand_spec (hw : D.WF F E) (hi : F.Inductives D) (i : ExprId) (str : String) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E i.Typable ∧ a.node? i = some (.strLit str))
      (fun r a => Caches.Stable a D E (i.Reduces r)) (strLitExpand F str) := by
  intro post
  constructor
  intro s ⟨hv, ⟨hx, ht⟩, hp⟩
  vcgen [strLitExpand, mkConst_spec, literalApps_spec]
  case inv1 nil _ _ _ _ s₀ _ _ =>
    exact fun pref _ xs s' => s'.Extends s₀ ∧
      ExprId.LiteralList s'.arena char ofNat nil cons Char.toNat pref.reverse xs
  case vc1 hn _ he h =>
    exact ⟨.refl _, .nil (h _ _ (he.arena.node hn))⟩
  case vc3 hof _ _ _ _ hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ hn
      s₅ _ hx _ s₆ _ hr =>
    have ⟨_, hxs⟩ := h
    arena_mono s₅ at hof
    have hx := hx _ _ hof
    arena_mono s₆ at hxs hn hx hc
    rw [List.reverse_append]
    exact ⟨by arena_mono, .cons hxs hn hx (hr _ _ hc)⟩
  case vc2 hl hz _ hs _ hc _ _ hchar _ _ hfn _ hof _ _ hpr _ hcons
      _ _ _ hp₀ _ hnil _ _ _ _ _ h _ _ _ hlist _ hstr _ s₇ _ hr =>
    have ⟨_, hxs⟩ := h
    rw [List.reverse_reverse] at hxs
    arena_mono s₇ at hv hstr
    have hr := hr _ _ hstr
    apply hp _ _ hv (by arena_mono)
    have ⟨η, μ, χ, f, g, hη, hμ, hχ, hf, hg⟩ := hx.strLit ht
    intro ζ' b D' E' pre _ _ hD hE ℓ n Γ ρ _ hΓ
    arena_mono b at ht hxs hnil hcons hl hchar hof hr hstr
    refine ExprId.Reduces.of_expands (.strLit ht (hD.head _ hη)
      (hD.head _ hμ) (hD.head _ hχ) (hD.head _ hf) (hD.head _ hg)) ?_ hΓ
    have hy := hxs.expands (ρ := ρ) (ℓ := ℓ) (n := n)
      hw hi hs hμ hp₀ hpr hnil hcons (.zero hl hz) pre hD hE hη
      (.char hw.valid hi hD hc hχ hchar) (.named hw.valid hD hfn hf hof)
      (Expr.charList (η.map pre.sigs) (μ.map pre.sigs) (χ.map pre.sigs) (f.map pre.sigs))
      rfl (fun _ _ => rfl)
    exact ExprId.Expands.app hr (.named hw.valid hD hlist hg hstr) hy

theorem FEnv.Inductives.singleFieldCode {χ : Head ζ (.inductive .singleField)}
    {name ctor : Lean.Name} (hi : F.Inductives D) (hw : D.Valid F E)
    (hp : F.inductiveOf name .singleField #[ctor] = some p)
    (hχ : D.head name = some ⟨_, χ⟩) :
    D.code p 0 = some (.ind χ 0 ![] ![] nofun ![]) := by
  have ⟨_, _, _, _, hf⟩ := hi.inductiveOf hw hp hχ 0 rfl
  apply (hf.ind (.inl rfl)).closed.trans
  dsimp [FInductive.ind, IndArgs.ind]
  congr 2 <;> exact Subsingleton.elim ..

theorem ExprId.Denotes.uint8 {χ : Head ζ (.inductive .singleField)} {pre : ζ ≤ ζ'}
    (hw : D.Valid F E) (hi : F.Inductives D) (hD : D'.Extends pre D)
    (hp : F.inductiveOf ``UInt8 .singleField #[``UInt8.ofBitVec] = some p)
    (hχ : D.head ``UInt8 = some ⟨_, χ⟩) (hn : a.node? i = some (.const p #[])) :
    Denotes a D' ρ 0 i (.uint8 (χ.map pre) : Expr ζ' ℓ n) := by
  have he := hi.singleFieldCode hw hp hχ
  have hc := const_nil (n := n) (ℓ := ℓ) (ρ := ρ) (k := 0) hn (hD.code _ _ _ he)
  rw [← Expr.subst_closed _ Fin.elim0] at hc
  convert hc using 1
  simp [Expr.uint8, funext_iff]

theorem Caches.Realized.byteArrayLit {bs : ByteArray} (h : Realized a D E i.Typable)
    (ht : a.node? i = some (.byteArrayLit bs)) :
    ∃ (η : Head ζ (.inductive Nat.sig)) (μ : Head ζ (.inductive List.sig))
      (χ : Head ζ (.inductive .singleField)) (f : Head ζ (.const .def 0))
      (α : Head ζ (.inductive Array.sig)) (β : Head ζ (.inductive .singleField)),
      D.head ``Nat = some ⟨_, η⟩ ∧ D.head ``List = some ⟨_, μ⟩ ∧
      D.head ``UInt8 = some ⟨_, χ⟩ ∧ D.head ``UInt8.ofNat = some ⟨_, f⟩ ∧
      D.head ``Array = some ⟨_, α⟩ ∧ D.head ``ByteArray = some ⟨_, β⟩ := by
  have ⟨_, _, _, _, _, _, _, _, hd, _⟩ := h
  cases hd with
  | byteArrayLit _ hη hμ hχ hf hα hβ => exact ⟨_, _, _, _, _, _, hη, hμ, hχ, hf, hα, hβ⟩
  | _ => grind

private theorem byteList_drop {bs : ByteArray} {pref suff : List Nat} {k : Nat} {v : UInt8}
    (hr : ForIn.toList [:bs.size] = pref ++ k :: suff)
    (hv : bs[bs.size - 1 - k]? = some v) :
    bs.data.toList.drop (bs.size - (pref ++ [k]).length) =
      v :: bs.data.toList.drop (bs.size - pref.length) := by
  have h : List.range' pref.length (bs.size - pref.length) = k :: suff := by
    simpa [List.drop_left] using congrArg (List.drop pref.length) hr
  obtain ⟨rfl, h, _⟩ := List.range'_eq_cons_iff.mp h
  have hi : bs.size - pref.length - 1 < bs.size := by omega
  rw [Nat.sub_right_comm, getElem?_pos bs _ hi] at hv
  rw [List.length_append, List.length_singleton, ← Nat.sub_sub,
    List.drop_eq_getElem_cons (by simpa using hi), Nat.sub_add_cancel h]
  simp [← Option.some.inj hv, ByteArray.getElem_eq_getElem_data]

theorem ExprId.Expands.byteArrayMk {α : Head ζ (.inductive Array.sig)}
    {β : Head ζ (.inductive .singleField)} {χ : Head ζ' (.inductive .singleField)}
    {p₁ p₂ k₁ k₂ : Nat} {f₁ f₂ m xs : ExprId} {v : Expr ζ' ℓ n}
    (hw : D.WF F E) (hi : F.Inductives D)
    (h₁ : F.inductiveOf ``Array Array.sig #[``Array.mk] = some p₁)
    (h₂ : F.inductiveOf ``ByteArray .singleField #[``ByteArray.mk] = some p₂)
    (hα : D.head ``Array = some ⟨_, α⟩) (hβ : D.head ``ByteArray = some ⟨_, β⟩)
    (hk₁ : F.lookup ``Array.mk = some k₁) (hk₂ : F.lookup ``ByteArray.mk = some k₂)
    (hf₁ : a.node? f₁ = some (.const k₁ #[l])) (hf₂ : a.node? f₂ = some (.const k₂ #[]))
    (hl : LevelId.Denotes a.level? l (.zero : RawLevel ℓ))
    (hm : a.node? m = some (.app f₁ #[u, xs])) (hr : a.node? r = some (.app f₂ #[m]))
    (pre : E.Prefix E') (hD : D'.Extends pre.sigs D) (hE : E' ⊢ ok)
    (hu : Denotes a D' ρ 0 u (.uint8 χ : Expr ζ' ℓ n)) (hv : Expands a D' E' ρ xs v) :
    Expands a D' E' ρ r (.byteArrayMk χ (α.map pre.sigs) (β.map pre.sigs) v) := by
  have hc₁ := hi.ctorCode (s := 0) (c := 0) hw.valid h₁ hα rfl rfl hk₁ rfl (.inl rfl)
  have hc₂ := hi.ctorCode (s := 0) (c := 0) hw.valid h₂ hβ rfl rfl hk₂ rfl (.inr rfl)
  have hm' := ctor hw pre hD hE hc₁ rfl (fun _ => rfl) hf₁ rfl
    (Fin.forall_fin_one.mpr hl) hm ![Expr.uint8 χ, v] rfl
    (Fin.forall_fin_two.mpr ⟨hu.expands, hv⟩)
  rw [FInductive.arrayMk] at hm'
  rw [← FInductive.byteArrayMk]
  exact ctor hw pre hD hE hc₂ rfl nofun hf₂ rfl nofun hr ![_] rfl
    (Fin.forall_fin_one.mpr hm')

theorem byteArrayLitExpand_spec (hw : D.WF F E) (hi : F.Inductives D) (i : ExprId)
    (bs : ByteArray) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E i.Typable ∧ a.node? i = some (.byteArrayLit bs))
      (fun r a => Caches.Stable a D E (i.Reduces r)) (byteArrayLitExpand F bs) := by
  intro post
  constructor
  intro s ⟨hv, ⟨hx, ht⟩, hp⟩
  vcgen [byteArrayLitExpand, mkConst_spec, literalApps_spec]
  case inv1 nil _ _ _ _ s₀ _ _ =>
    exact fun pref _ xs s' => s'.Extends s₀ ∧
      ExprId.LiteralList s'.arena u ofNat nil cons UInt8.toNat
        (bs.data.toList.drop (bs.size - pref.length)) xs
  case vc1 hn _ he h =>
    rw [List.drop_eq_nil_iff.mpr (by simp)]
    exact ⟨.refl _, .nil (h _ _ (he.arena.node hn))⟩
  case vc3 hof _ _ _ _ hc _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ h hb _ _ _ hn
      s₅ _ hx _ s₆ _ hr =>
    have ⟨_, hxs⟩ := h
    arena_mono s₅ at hof
    have hx := hx _ _ hof
    arena_mono s₆ at hxs hn hx hc
    rw [byteList_drop hs hb]
    exact ⟨by arena_mono, .cons hxs hn hx (hr _ _ hc)⟩
  case vc2 hl hz _ hs _ ha _ hb _ hc _ _ hu _ _ hfn _ hof _ _ hpr _ hcons
      _ _ _ hp₀ _ hnil _ _ _ _ _ h _ _ _ hmk₁ _ hf₁ _ he₇ ha'
      _ _ _ hmk₂ _ hf₂ _ s₉ _ hr =>
    have ⟨_, hxs⟩ := h
    rw [show (ForIn.toList [:bs.size]).length = bs.size by simp,
      Nat.sub_self, List.drop_zero] at hxs
    have hf₁ := he₇.arena.node hf₁
    have ha' := ha' _ _ hf₁
    arena_mono s₉ at hv hf₂
    have hr := hr _ _ hf₂
    apply hp _ _ hv (by arena_mono)
    have ⟨η, μ, χ, f, α, β, hη, hμ, hχ, hf, hα, hβ⟩ := hx.byteArrayLit ht
    intro ζ' b D' E' pre _ _ hD hE ℓ n Γ ρ _ hΓ
    arena_mono b at ht hu hl hxs hnil hcons hof hf₁ hf₂ ha' hr
    refine ExprId.Reduces.of_expands (.byteArrayLit ht (hD.head _ hη)
      (hD.head _ hμ) (hD.head _ hχ) (hD.head _ hf) (hD.head _ hα) (hD.head _ hβ)) ?_ hΓ
    have hu := ExprId.Denotes.uint8 (ρ := ρ) (ℓ := ℓ) (n := n) hw.valid hi hD hc hχ hu
    have hl := LevelId.Denotes.zero (ℓ := ℓ) hl hz
    have hy := hxs.expands hw hi hs hμ hp₀ hpr hnil hcons hl pre hD hE hη hu
      (.named hw.valid hD hfn hf hof)
      (Expr.byteList (η.map pre.sigs) (μ.map pre.sigs) (χ.map pre.sigs) (f.map pre.sigs))
      rfl (fun _ _ => rfl)
    exact ExprId.Expands.byteArrayMk hw hi ha hb hα hβ hmk₁ hmk₂ hf₁ hf₂ hl ha' hr pre hD hE hu hy

end

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a b : LocalArena}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat} {i f r : ExprId}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)} {p : Nat}
  {args : Array ExprId} {ls : Array LevelId}
  {x y j : ExprId} {k : Nat} {e t : Expr ζ ℓ n}

judgement ExprId.AdditionResult (a : LocalArena) (F : FEnv) (D : Interpretation ζ)
    (E : Env ζ) (p : Nat) (x : ExprId) : Nat → ExprId → Prop where

  ──────────────────── zero
  ExprId.AdditionResult a F D E p x 0 x

  Caches.Stable a D E (x.Numeral m)
  a.node? r = some (.natLit (m + k))
  ──────────────────── literal {m k : Nat} {r : ExprId}
  ExprId.AdditionResult a F D E p x k r

  F.succ = some q
  a.node? f = some (.const q #[])
  ExprId.Added a p x k y
  a.node? r = some (.app f #[y])
  ──────────────────── succ {q k : Nat} {f y r : ExprId}
  ExprId.AdditionResult a F D E p x (k + 1) r

theorem ExprId.AdditionResult.sound (h : AdditionResult a F D E p x k r)
    (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals) (ho : F.Offsets D E)
    (hp : F.add = some p) (hs : Spine a i f #[x, y]) (hf : a.node? f = some (.const p #[]))
    (hy : Caches.Stable a D E (y.Numeral k)) :
    Caches.Stable a D E (i.Reduces r) := by
  have ⟨η, q, hp, _, hη, hq, ha⟩ := ho p hp
  have hcode := hp.code hw.valid hq
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e t hd ht
  have hc : D'.code p 0 = some (.const (q.map pre.sigs) ![]) := by
    simpa using hD.code _ _ _ hcode
  arena_mono b at hs hf
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.add hf hd hc
  have ha := ha.map pre
  have hη' := hD.head _ hη
  have ⟨htu, htv⟩ := ha.inv hE hΓ ht
  have hy := Numeral.eq (hy pre he hb hD hE hρ hΓ) hη' hv htv
  cases h with
  | zero =>
    exact ⟨_, hu, Defeq.retype hE hΓ ((ha.congr hE hΓ htu hy).trans (ha.zero_eq htu)) ht⟩
  | @literal m k _ hx hr =>
    have hx := Numeral.eq (hx pre he hb hD hE hρ hΓ) hη' hu htu
    exact ⟨_, .natLit (he.node hr) hη',
      Defeq.retype hE hΓ ((ha.congr hE hΓ hx hy).trans (ha.literal m k)) ht⟩
  | @succ _ k _ _ _ hs hf h hr =>
    arena_mono b at h hf hr
    have ⟨_, hd, heq⟩ := h.denotes hE hΓ hη' hc ha hu htu
    have h₁ := ha.congr hE hΓ htu hy
      |>.trans (ha.succ_eq htu (Expr.natLit_typed _ k))
      |>.trans (succ_congr heq.symm)
    have ⟨_, hr, h₂⟩ := Expands.succ hw hi hn hs hη pre hD hE hf hr hd.expands
    have h₁ := Defeq.retype hE hΓ h₁ ht
    exact ⟨_, hr, h₁.trans (h₂.eq hΓ h₁.right)⟩

theorem reduceLiteral_spec {read : Number} (hw : D.WF F E) (hi : F.Inductives D)
    (hn : F.Naturals) (ha : F.Accelerates D E) (ho : F.Offsets D E)
    (hr : ReadsNumber F D E read) (i f : ExprId) (p : Nat) (ls : Array LevelId)
    (args : Array ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable ∧
      ExprId.Spine a i f args ∧ a.node? f = some (.const p ls))
      (fun v a => ∀ r, v = some r → Caches.Stable a D E (i.Reduces r))
      (reduceLiteral F read p args) := by
  intro post
  constructor
  intro s ⟨hv, ⟨hx, hs, hf⟩, hp⟩
  have hl {op : Array Nat → Option (Nat ⊕ Bool)} (h : F.accel[p]? = some op) : ls = #[] := by
    have ⟨_, _, _, _, _, hd, _⟩ := ha _ _ h
    exact hs.def_levels hf hw hd hx
  vcgen -errorOnMissingSpec [reduceLiteral]
  case vc1 hop h hu y hy =>
    cases hl hop
    have ⟨hadd, hsize⟩ := Bool.and_eq_true_iff.mp h
    cases ExprId.array_pair (x := x) (y := y) (eq_of_beq hsize) hu hy
    refine (hr y _).le_wp s ⟨hv, hs.arg hy hx, ?_⟩
    intro v b hv he hr'
    simp only [binderNameHint]
    cases v with
    | none => vcgen; exact hp _ _ hv he fun _ h => nomatch h
    | some k =>
      have finish {c : Caches} {r : ExprId} (hv : c.Valid F D E) (hb : c.arena.Extends b.arena)
          (h : ExprId.AdditionResult c.arena F D E p x k r) : post (some r) c := by
        apply hp _ _ hv (by arena_mono)
        rintro _ ⟨⟩
        have hy := hr' _ rfl
        arena_mono c at hs hf hy
        exact h.sound hw hi hn ho (eq_of_beq hadd) hs hf hy
      unfold ReadsNumber CheckM.Spec at hr
      vcgen [hr, literalApps_spec]
      all_goals try assumption
      case vc1 hk =>
        cases eq_of_beq hk
        exact finish hv (.refl _) .zero
      case vc3 => exact (hs.arg hu hx).typable_mono he
      case vc4 hv _ h _ hm _ _ _ s' _ hr =>
        have hx := h _ hm
        arena_mono s' at hv hx
        exact finish hv (by arena_mono) (.literal hx hr)
      case vc5 hk _ hv _ _ _ _ _ _ hm _ _ hf _ _ _ h _ s₃ _ hr =>
        cases k with
        | zero => exact absurd rfl hk
        | succ k =>
          arena_mono s₃ at hv hf h
          exact finish hv (by arena_mono) (.succ hm hf h (hr _ _ hf))
  case vc2 hop _ =>
    cases hl hop
    have hc := calculate_spec hr
    unfold CheckM.Spec at hc
    vcgen [hc, mkConst_spec]
    all_goals try assumption
    case vc2 x h => exact hx.arguments hs x h
    case' vc3 hv _ h _ hk _ _ _ s' _ hn' | vc4 hv _ h _ hk _ _ s' hm _ hn' =>
      have ⟨_, h, hy⟩ := h _ hk
      arena_mono s' at hv hs hf hy
      apply hp _ _ hv (by arena_mono)
      rintro _ ⟨⟩
    case vc3 => exact ExprId.Numeral.reduces (ExprId.Numeral.of_calculate hw ha hop hs hf h hy) hn'
    case vc4 => exact ExprId.Reduces.of_bool hw hi ha hop hs hf h hy hm hn'
    case vc5 hv he _ _ => exact hp _ _ hv he fun _ h => nomatch h
  case vc3 => exact hp _ s hv (.refl _) fun _ h => nomatch h

end Metalean.Checker.Fast

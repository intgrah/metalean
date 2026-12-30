/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.State
public import Metalean.Checker.Acceleration.Literal.Typing
public import Metalean.Syntax.Expr.Application
public import Metalean.Typing.Env.Defs

import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Meta.Judgement
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

structure Interpretation (ζ : Sigs) where
  code (p ℓ : Nat) : Option (Expr ζ ℓ 0)
  position (p : Nat) : Nat
  field (p i : Nat) : Option Nat
  head (name : Lean.Name) : Option (Σ sig, Head ζ sig)

structure Interpretation.Extends {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ≤ ζ₂)
    (D₂ : Interpretation ζ₂) (D₁ : Interpretation ζ₁) : Prop where
  code : ∀ p ℓ e, D₁.code p ℓ = some e → D₂.code p ℓ = some (e.map pre)
  position : ∀ p ℓ e, D₁.code p ℓ = some e → D₂.position p = D₁.position p
  field : ∀ p i j, D₁.field p i = some j → D₂.field p i = some j
  head : ∀ name {sig} {η : Head ζ₁ sig}, D₁.head name = some ⟨sig, η⟩ →
    D₂.head name = some ⟨sig, η.map pre⟩

variable {ζ : Sigs} {ℓ n : Nat}

theorem Interpretation.Extends.refl (D : Interpretation ζ) : D.Extends le_rfl D :=
  ⟨fun _ _ _ h => by rwa [Expr.map_refl], fun _ _ _ _ => rfl, fun _ _ _ => id,
    fun _ _ _ h => by rwa [Head.map_refl]⟩

theorem Interpretation.Extends.trans {ζ₁ ζ₂ ζ₃ : Sigs}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂} {D₃ : Interpretation ζ₃}
    {pre₁ : ζ₁ ≤ ζ₂} {pre₂ : ζ₂ ≤ ζ₃}
    (h₂ : D₃.Extends pre₂ D₂) (h₁ : D₂.Extends pre₁ D₁) :
    D₃.Extends (le_trans pre₁ pre₂) D₁ := by
  constructor
  · intro p k e h
    simpa using h₂.code _ _ _ (h₁.code p k e h)
  · intro p k e h
    exact (h₂.position _ _ _ (h₁.code p k e h)).trans (h₁.position p k e h)
  · exact fun p i j h => h₂.field p i j (h₁.field p i j h)
  intro name sig η h
  simpa using h₂.head _ (h₁.head name h)

judgement ExprId.Denotes (a : LocalArena) (D : Interpretation ζ) (ρ : Nat → Option Nat)
    {ℓ : Nat} : {n : Nat} → Nat → ExprId → Expr ζ ℓ n → Prop where

  a.node? i = some (.bvar j)
  j < k
  ──────────────────── bvar {n k i j} (x : Fin n) (h : x.val + j + 1 = n)
  ExprId.Denotes a D ρ k i (.var x)

  a.node? i = some (.fvar j t)
  ρ i.idx = some x.val
  x.val + k < n
  ──────────────────── fvar {n k i j t} (x : Fin n)
  ExprId.Denotes a D ρ k i (.var x)

  a.node? i = some (.sort j)
  LevelId.Denotes a.level? j l
  ──────────────────── sort {n k i j} {l : RawLevel ℓ}
  ExprId.Denotes a D ρ k i (.sort ⟦l⟧ : Expr ζ ℓ n)

  a.node? i = some (.const p ls)
  D.code p ls.size = some t
  ∀ j, LevelId.Denotes a.level? ls[j] (us j)
  ──────────────────── const {n k i p} {ls : Array LevelId} {t : Expr ζ ls.size 0}
    {us : Fin ls.size → RawLevel ℓ}
  ExprId.Denotes a D ρ k i (t{(fun j => (⟦us j⟧ : Level ℓ))}.wkClosed : Expr ζ ℓ n)

  a.node? i = some (.app f xs)
  ExprId.Denotes a D ρ k f e
  ∀ j, ExprId.Denotes a D ρ k xs[j] (args j)
  ──────────────────── app {n k i f} {xs : Array ExprId} {e : Expr ζ ℓ n}
    {args : Fin xs.size → Expr ζ ℓ n}
  ExprId.Denotes a D ρ k i (e.apps args)

  a.node? i = some (.lam t b)
  ExprId.Denotes a D ρ k t u
  ExprId.Denotes a D ρ (k + 1) b v
  ──────────────────── lam {n k i t b} {u : Expr ζ ℓ n} {v : Expr ζ ℓ (n + 1)}
  ExprId.Denotes a D ρ k i (.lam u v)

  a.node? i = some (.forallE t b)
  ExprId.Denotes a D ρ k t u
  ExprId.Denotes a D ρ (k + 1) b v
  ──────────────────── forallE {n k i t b} {u : Expr ζ ℓ n} {v : Expr ζ ℓ (n + 1)}
  ExprId.Denotes a D ρ k i (.forallE u v)

  a.node? i = some (.letE t x b)
  ExprId.Denotes a D ρ k t u
  ExprId.Denotes a D ρ k x e
  ExprId.Denotes a D ρ (k + 1) b v
  ──────────────────── letE {n k i t x b} {u e : Expr ζ ℓ n} {v : Expr ζ ℓ (n + 1)}
  ExprId.Denotes a D ρ k i (.letE u e v)

  a.node? i = some (.proj p idx x)
  D.field p idx = some j
  ExprId.Denotes a D ρ k x e
  ──────────────────── proj {n k i p idx j x} {e : Expr ζ ℓ n}
  ExprId.Denotes a D ρ k i (.proj j e)

  a.node? i = some (.natLit m)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  ──────────────────── natLit {n k i m} {η : Head ζ (.inductive Nat.sig)}
  ExprId.Denotes a D ρ k i (.natLit η m : Expr ζ ℓ n)

  a.node? i = some (.strLit str)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``Char = some ⟨.inductive Char.sig, χ⟩
  D.head ``Char.ofNat = some ⟨.const .def 0, f⟩
  D.head ``String.ofList = some ⟨.const .def 0, g⟩
  ──────────────────── strLit {n k i str} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ : Head ζ (.inductive Char.sig)}
    {f g : Head ζ (.const .def 0)}
  ExprId.Denotes a D ρ k i (.strLit η μ χ f g str : Expr ζ ℓ n)

  a.node? i = some (.byteArrayLit bs)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``UInt8 = some ⟨.inductive .singleField, χ⟩
  D.head ``UInt8.ofNat = some ⟨.const .def 0, f⟩
  D.head ``Array = some ⟨.inductive Array.sig, α⟩
  D.head ``ByteArray = some ⟨.inductive .singleField, β⟩
  ──────────────────── byteArrayLit {n k i bs} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ β : Head ζ (.inductive .singleField)}
    {f : Head ζ (.const .def 0)} {α : Head ζ (.inductive Array.sig)}
  ExprId.Denotes a D ρ k i (.byteArrayLit η μ χ f α β bs : Expr ζ ℓ n)

variable {a : LocalArena} {D : Interpretation ζ} {ρ : Nat → Option Nat}

judgement ExprId.AllFVars (a : LocalArena) (P : ExprId → Prop) : ExprId → Prop where

  a.node? i = some (.bvar j)
  ──────────────────── bvar {i j}
  ExprId.AllFVars a P i

  a.node? i = some (.fvar j t)
  P i
  ──────────────────── fvar {i j t}
  ExprId.AllFVars a P i

  a.node? i = some (.sort l)
  ──────────────────── sort {i l}
  ExprId.AllFVars a P i

  a.node? i = some (.const p ls)
  ──────────────────── const {i p ls}
  ExprId.AllFVars a P i

  a.node? i = some (.app f xs)
  ExprId.AllFVars a P f
  ∀ x ∈ xs, ExprId.AllFVars a P x
  ──────────────────── app {i f xs}
  ExprId.AllFVars a P i

  a.node? i = some (.lam t b)
  ExprId.AllFVars a P t
  ExprId.AllFVars a P b
  ──────────────────── lam {i t b}
  ExprId.AllFVars a P i

  a.node? i = some (.forallE t b)
  ExprId.AllFVars a P t
  ExprId.AllFVars a P b
  ──────────────────── forallE {i t b}
  ExprId.AllFVars a P i

  a.node? i = some (.letE t v b)
  ExprId.AllFVars a P t
  ExprId.AllFVars a P v
  ExprId.AllFVars a P b
  ──────────────────── letE {i t v b}
  ExprId.AllFVars a P i

  a.node? i = some (.proj p j x)
  ExprId.AllFVars a P x
  ──────────────────── proj {i p j x}
  ExprId.AllFVars a P i

  a.node? i = some (.natLit z)
  ──────────────────── natLit {i z}
  ExprId.AllFVars a P i

  a.node? i = some (.strLit s)
  ──────────────────── strLit {i s}
  ExprId.AllFVars a P i

  a.node? i = some (.byteArrayLit bs)
  ──────────────────── byteArrayLit {i bs}
  ExprId.AllFVars a P i

theorem ExprId.Denotes.allFVars_of {k : Nat} {i : ExprId} {e : Expr ζ ℓ n} {P : ExprId → Prop}
    (h : Denotes a D ρ k i e) (hp : ∀ x v, ρ x.idx = some v → P x) : AllFVars a P i := by
  induction h with
  | bvar _ _ hn _ => exact .bvar hn
  | fvar _ hn hx _ => exact .fvar hn (hp _ _ hx)
  | sort hn _ => exact .sort hn
  | const hn _ _ => exact .const hn
  | app hn _ _ ih ihs =>
    exact .app hn ih (Array.forall_mem_iff_forall_getElem.mpr fun j hj => ihs ⟨j, hj⟩)
  | lam hn _ _ ih₁ ih₂ => exact .lam hn ih₁ ih₂
  | forallE hn _ _ ih₁ ih₂ => exact .forallE hn ih₁ ih₂
  | letE hn _ _ _ ih₁ ih₂ ih₃ => exact .letE hn ih₁ ih₂ ih₃
  | proj hn _ _ ih => exact .proj hn ih
  | natLit hn _ => exact .natLit hn
  | strLit hn _ _ _ _ _ => exact .strLit hn
  | byteArrayLit hn _ _ _ _ _ _ => exact .byteArrayLit hn

theorem ExprId.Denotes.allFVars {k : Nat} {i : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) : AllFVars a (fun x => (ρ x.idx).isSome) i :=
  h.allFVars_of fun _ _ hx => Option.isSome_iff_exists.mpr ⟨_, hx⟩

namespace ExprId.AllFVars

variable {P : ExprId → Prop} {i f r t b : ExprId} {xs : Array ExprId}

theorem mono {b : LocalArena} (h : AllFVars a P i) (he : b.Extends a) :
    AllFVars b P i := by
  induction h with
  | bvar hn => exact .bvar (he.node hn)
  | fvar hn hx => exact .fvar (he.node hn) hx
  | sort hn => exact .sort (he.node hn)
  | const hn => exact .const (he.node hn)
  | app hn _ _ ih ihs => exact .app (he.node hn) ih ihs
  | lam hn _ _ ih₁ ih₂ => exact .lam (he.node hn) ih₁ ih₂
  | forallE hn _ _ ih₁ ih₂ => exact .forallE (he.node hn) ih₁ ih₂
  | letE hn _ _ _ ih₁ ih₂ ih₃ => exact .letE (he.node hn) ih₁ ih₂ ih₃
  | proj hn _ ih => exact .proj (he.node hn) ih
  | natLit hn => exact .natLit (he.node hn)
  | strLit hn => exact .strLit (he.node hn)
  | byteArrayLit hn => exact .byteArrayLit (he.node hn)

theorem of_fvar {j : Nat} (h : AllFVars a P i) (hn : a.node? i = some (.fvar j t)) :
    P i := by
  cases h <;> grind

theorem of_binder (h : AllFVars a P i)
    (hn : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b)) :
    AllFVars a P t ∧ AllFVars a P b := by
  cases h <;> grind

theorem of_letE {x : ExprId} (h : AllFVars a P i) (hn : a.node? i = some (.letE t x b)) :
    AllFVars a P t ∧ AllFVars a P x ∧ AllFVars a P b := by
  cases h <;> grind

theorem of_proj {p j : Nat} (h : AllFVars a P i) (hn : a.node? i = some (.proj p j t)) :
    AllFVars a P t := by
  cases h <;> grind

theorem of_app (h : AllFVars a P i) (hn : a.node? i = some (.app f xs)) :
    AllFVars a P f ∧ ∀ x ∈ xs, AllFVars a P x := by
  cases h with
  | app hn' hf hx =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hf, hx⟩
  | _ => grind

theorem apps {v : ExprNode} (h : AllFVars a P f) (hn : a.node? f = some v)
    (hr : a.node? r = some (v.apps f xs)) (hx : ∀ x ∈ xs, AllFVars a P x) :
    AllFVars a P r := by
  cases v
  case app g ys =>
    have ⟨hg, hy⟩ := h.of_app hn
    refine .app hr hg ?_
    intro x he
    exact (Array.mem_append.mp he).elim (hy x) (hx x)
  all_goals exact .app hr h hx

end ExprId.AllFVars

judgement ExprId.Linked (a : LocalArena) (D : Interpretation ζ) : ExprId → Prop where

  a.node? i = some (.bvar j)
  ──────────────────── bvar {i j}
  ExprId.Linked a D i

  a.node? i = some (.fvar j t)
  ──────────────────── fvar {i j t}
  ExprId.Linked a D i

  a.node? i = some (.sort l)
  ──────────────────── sort {i l}
  ExprId.Linked a D i

  a.node? i = some (.const p ls)
  D.code p ls.size = some t
  ──────────────────── const {i p} {ls : Array LevelId} {t}
  ExprId.Linked a D i

  a.node? i = some (.app f xs)
  ExprId.Linked a D f
  ∀ x ∈ xs, ExprId.Linked a D x
  ──────────────────── app {i f} {xs : Array ExprId}
  ExprId.Linked a D i

  a.node? i = some (.lam t b)
  ExprId.Linked a D t
  ExprId.Linked a D b
  ──────────────────── lam {i t b}
  ExprId.Linked a D i

  a.node? i = some (.forallE t b)
  ExprId.Linked a D t
  ExprId.Linked a D b
  ──────────────────── forallE {i t b}
  ExprId.Linked a D i

  a.node? i = some (.letE t x b)
  ExprId.Linked a D t
  ExprId.Linked a D x
  ExprId.Linked a D b
  ──────────────────── letE {i t x b}
  ExprId.Linked a D i

  a.node? i = some (.proj p idx x)
  D.field p idx = some j
  ExprId.Linked a D x
  ──────────────────── proj {i p idx j x}
  ExprId.Linked a D i

  a.node? i = some (.natLit m)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  ──────────────────── natLit {i m} {η : Head ζ (.inductive Nat.sig)}
  ExprId.Linked a D i

  a.node? i = some (.strLit str)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``Char = some ⟨.inductive Char.sig, χ⟩
  D.head ``Char.ofNat = some ⟨.const .def 0, f⟩
  D.head ``String.ofList = some ⟨.const .def 0, g⟩
  ──────────────────── strLit {i str} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ : Head ζ (.inductive Char.sig)}
    {f g : Head ζ (.const .def 0)}
  ExprId.Linked a D i

  a.node? i = some (.byteArrayLit bs)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``UInt8 = some ⟨.inductive .singleField, χ⟩
  D.head ``UInt8.ofNat = some ⟨.const .def 0, f⟩
  D.head ``Array = some ⟨.inductive Array.sig, α⟩
  D.head ``ByteArray = some ⟨.inductive .singleField, β⟩
  ──────────────────── byteArrayLit {i bs} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ β : Head ζ (.inductive .singleField)}
    {f : Head ζ (.const .def 0)} {α : Head ζ (.inductive Array.sig)}
  ExprId.Linked a D i

theorem ExprId.Denotes.linked {k : Nat} {i : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) : Linked a D i := by
  induction h with
  | bvar _ _ hn _ => exact .bvar hn
  | fvar _ hn _ _ => exact .fvar hn
  | sort hn _ => exact .sort hn
  | const hn hc _ => exact .const hn hc
  | app hn _ _ ih ihs =>
    exact .app hn ih (Array.forall_mem_iff_forall_getElem.mpr fun j hj => ihs ⟨j, hj⟩)
  | lam hn _ _ ih₁ ih₂ => exact .lam hn ih₁ ih₂
  | forallE hn _ _ ih₁ ih₂ => exact .forallE hn ih₁ ih₂
  | letE hn _ _ _ ih₁ ih₂ ih₃ => exact .letE hn ih₁ ih₂ ih₃
  | proj hn hj _ ih => exact .proj hn hj ih
  | natLit hn hη => exact .natLit hn hη
  | strLit hn hη hμ hχ hf hg => exact .strLit hn hη hμ hχ hf hg
  | byteArrayLit hn hη hμ hχ hf hα hβ => exact .byteArrayLit hn hη hμ hχ hf hα hβ

section

variable {ζ₁ ζ₂ : Sigs} {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
  {pre : ζ₁ ≤ ζ₂} {b : LocalArena} {i : ExprId} {k : Nat}

theorem ExprId.Linked.map_mono (h : Linked a D₁ i) (hd : D₂.Extends pre D₁) (ha : b.Extends a) :
    Linked b D₂ i := by
  induction h with
  | bvar hn => exact .bvar (ha.node hn)
  | fvar hn => exact .fvar (ha.node hn)
  | sort hn => exact .sort (ha.node hn)
  | const hn hc => exact .const (ha.node hn) (hd.code _ _ _ hc)
  | app hn _ _ ih ihs => exact .app (ha.node hn) ih ihs
  | lam hn _ _ iht ihb => exact .lam (ha.node hn) iht ihb
  | forallE hn _ _ iht ihb => exact .forallE (ha.node hn) iht ihb
  | letE hn _ _ _ iht ihv ihb => exact .letE (ha.node hn) iht ihv ihb
  | proj hn hj _ ih => exact .proj (ha.node hn) (hd.field _ _ _ hj) ih
  | natLit hn hη => exact .natLit (ha.node hn) (hd.head _ hη)
  | strLit hn hη hμ hχ hf hg =>
    exact .strLit (ha.node hn) (hd.head _ hη) (hd.head _ hμ) (hd.head _ hχ)
      (hd.head _ hf) (hd.head _ hg)
  | byteArrayLit hn hη hμ hχ hf hα hβ =>
    exact .byteArrayLit (ha.node hn) (hd.head _ hη) (hd.head _ hμ) (hd.head _ hχ)
      (hd.head _ hf) (hd.head _ hα) (hd.head _ hβ)

theorem ExprId.Linked.map (h : Linked a D₁ i) (hd : D₂.Extends pre D₁) : Linked a D₂ i :=
  h.map_mono hd (.refl _)

theorem ExprId.Linked.mono (h : Linked a D i) (he : b.Extends a) : Linked b D i :=
  h.map_mono (.refl _) he

private theorem ExprId.Denotes.map_mono_congr {e : Expr ζ₁ ℓ n} {ρ' : Nat → Option Nat}
    (h : Denotes a D₁ ρ k i e) (hd : D₂.Extends pre D₁) (ha : b.Extends a)
    (hρ : AllFVars a (fun y => ρ y.idx = ρ' y.idx) i) :
    Denotes b D₂ ρ' k i (e.map pre) := by
  induction h with
  | bvar x hx hn hj => exact .bvar x hx (ha.node hn) hj
  | fvar x hn hv hx => exact .fvar x (ha.node hn) ((hρ.of_fvar hn).symm.trans hv) hx
  | sort hn hu => exact .sort (ha.node hn) (hu.mono ha)
  | const hn hc hu =>
    rw [Expr.map_wkClosed, Expr.map_instL]
    exact .const (ha.node hn) (hd.code _ _ _ hc) fun j => (hu j).mono ha
  | app hn _ _ ih ihs =>
    rw [Expr.map_apps]
    have ⟨hf, hx⟩ := hρ.of_app hn
    exact .app (ha.node hn) (ih hf) fun j => ihs j (hx _ (Array.getElem_mem _))
  | lam hn _ _ iht ihb =>
    have ⟨ht, hb⟩ := hρ.of_binder (.inl hn)
    exact .lam (ha.node hn) (iht ht) (ihb hb)
  | forallE hn _ _ iht ihb =>
    have ⟨ht, hb⟩ := hρ.of_binder (.inr hn)
    exact .forallE (ha.node hn) (iht ht) (ihb hb)
  | letE hn _ _ _ iht ihv ihb =>
    have ⟨ht, hv, hb⟩ := hρ.of_letE hn
    exact .letE (ha.node hn) (iht ht) (ihv hv) (ihb hb)
  | proj hn hj _ ih => exact .proj (ha.node hn) (hd.field _ _ _ hj) (ih (hρ.of_proj hn))
  | natLit hn hη =>
    rw [Expr.natLit_map]
    exact .natLit (ha.node hn) (hd.head _ hη)
  | strLit hn hη hμ hχ hf hg =>
    simp only [Expr.map, Expr.charList_map]
    exact .strLit (ha.node hn) (hd.head _ hη) (hd.head _ hμ) (hd.head _ hχ)
      (hd.head _ hf) (hd.head _ hg)
  | byteArrayLit hn hη hμ hχ hf hα hβ =>
    rw [Expr.byteArrayLit, Expr.byteArrayMk_map, Expr.byteList_map]
    exact .byteArrayLit (ha.node hn) (hd.head _ hη) (hd.head _ hμ) (hd.head _ hχ)
      (hd.head _ hf) (hd.head _ hα) (hd.head _ hβ)

theorem ExprId.Denotes.map_mono {e : Expr ζ₁ ℓ n}
    (h : Denotes a D₁ ρ k i e) (hd : D₂.Extends pre D₁) (ha : b.Extends a) :
    Denotes b D₂ ρ k i (e.map pre) :=
  h.map_mono_congr hd ha (h.allFVars_of fun _ _ _ => rfl)

theorem ExprId.Denotes.congr {ρ' : Nat → Option Nat} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (hf : AllFVars a (fun y => ρ y.idx = ρ' y.idx) i) :
    Denotes a D ρ' k i e := by
  simpa using h.map_mono_congr (.refl _) (.refl _) hf

theorem ExprId.Denotes.agree {ρ' : Nat → Option Nat} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (hr : ∀ j v, ρ j = some v → ρ' j = some v) :
    Denotes a D ρ' k i e :=
  h.congr (h.allFVars_of fun _ _ hv => hv.trans (hr _ _ hv).symm)

theorem ExprId.Denotes.map {e : Expr ζ₁ ℓ n} (h : Denotes a D₁ ρ k i e)
    (hd : D₂.Extends pre D₁) : Denotes a D₂ ρ k i (e.map pre) :=
  h.map_mono hd (.refl _)

end

theorem ExprId.Denotes.mono {a₁ a₂ : LocalArena} {k : Nat} {i : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a₁ D ρ k i e) (ha : a₂.Extends a₁) : Denotes a₂ D ρ k i e := by
  simpa using h.map_mono (.refl _) ha

theorem ExprId.Linked.denotes {i : ExprId} {d : Info} {k : Nat} (h : Linked a D i)
    (ha : a.WF) (hl : a.DenotesLevels ℓ) (hd : a.info i = some d) (hk : d.loose ≤ k)
    (hρ : ∀ j v, ρ j = some v → v < n) (hf : AllFVars a (fun x => (ρ x.idx).isSome) i) :
    ∃ e : Expr ζ ℓ (n + k), Denotes a D ρ k i e := by
  have hs : Scoped a k i := ⟨d, hd, hk⟩
  clear hd hk
  induction h generalizing k with
  | @bvar i j hn =>
    have ⟨_, hd, hk⟩ := hs
    have he := (ha.bvarInfo hn hd).1
    exact ⟨_, .bvar ⟨n + k - (j + 1), by omega⟩ (by simp; omega) hn (by omega)⟩
  | fvar hn =>
    have ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf.of_fvar hn)
    have hx := hρ _ v hv
    exact ⟨_, .fvar ⟨v, by omega⟩ hn hv (by simp; omega)⟩
  | sort hn =>
    have ⟨_, hc, _⟩ := ha.sortInfo hn hs.choose_spec.1
    have ⟨_, hu⟩ := hl _ _ hc
    exact ⟨_, .sort hn hu⟩
  | @const i p ls t hn hc =>
    have hs (j : Fin ls.size) : ∃ u : RawLevel ℓ, LevelId.Denotes a.level? ls[j] u := by
      have ⟨_, hj, _⟩ := ha.constLevel hn hs.choose_spec.1 j
      exact hl _ _ hj
    exact ⟨_, .const hn hc (fun j => (hs j).choose_spec)⟩
  | @app i f xs hn _ _ ih ihs =>
    have ⟨hf, hxs⟩ := hf.of_app hn
    have ⟨hs, hx⟩ := hs.of_app ha hn
    have ⟨_, he⟩ := ih hf hs
    have hd (j : Fin xs.size) : ∃ e : Expr ζ ℓ (n + k), Denotes a D ρ k xs[j] e :=
      ihs _ (Array.getElem_mem _) (hxs _ (Array.getElem_mem _)) (hx _ (Array.getElem_mem _))
    exact ⟨_, .app hn he (fun j => (hd j).choose_spec)⟩
  | @lam i t b hn _ _ iht ihb | @forallE i t b hn _ _ iht ihb =>
    have hb : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b) := by grind
    have ⟨ht, hx⟩ := hf.of_binder hb
    have ⟨hs₁, hs₂⟩ := (Scoped.binder_iff ha hb).mp hs
    have ⟨_, ht⟩ := iht ht hs₁
    have ⟨_, hx⟩ := ihb hx hs₂
    rcases hb with h | h
    · exact ⟨_, .lam h ht hx⟩
    exact ⟨_, .forallE h ht hx⟩
  | letE hn _ _ _ iht ihx ihb =>
    have ⟨ht, hx, hb⟩ := hf.of_letE hn
    have ⟨hs₁, hs₂, hs₃⟩ := (Scoped.letE_iff ha hn).mp hs
    have ⟨_, ht⟩ := iht ht hs₁
    have ⟨_, hx⟩ := ihx hx hs₂
    have ⟨_, hb⟩ := ihb hb hs₃
    exact ⟨_, .letE hn ht hx hb⟩
  | proj hn hj _ ih =>
    have ⟨_, he⟩ := ih (hf.of_proj hn) ((Scoped.proj_iff ha hn).mp hs)
    exact ⟨_, .proj hn hj he⟩
  | natLit hn hη => exact ⟨_, .natLit hn hη⟩
  | strLit hn hη hμ hχ hg hx => exact ⟨_, .strLit hn hη hμ hχ hg hx⟩
  | byteArrayLit hn hη hμ hχ hg hα hβ => exact ⟨_, .byteArrayLit hn hη hμ hχ hg hα hβ⟩

theorem ExprId.Linked.of_const {i : ExprId} {p : Nat} {ls : Array LevelId} (h : Linked a D i)
    (hi : a.node? i = some (.const p ls)) : ∃ e, D.code p ls.size = some e := by
  cases h with
  | const hn ht =>
    cases Option.some.inj (hn.symm.trans hi)
    exact ⟨_, ht⟩
  | _ => grind

theorem ExprId.Linked.of_binder {i t b : ExprId} (h : Linked a D i)
    (hn : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b)) :
    Linked a D t ∧ Linked a D b := by
  cases h <;> grind

theorem ExprId.Linked.of_letE {i t x b : ExprId} (h : Linked a D i)
    (hn : a.node? i = some (.letE t x b)) :
    Linked a D t ∧ Linked a D x ∧ Linked a D b := by
  cases h <;> grind

theorem ExprId.Linked.of_proj {i x : ExprId} {p k : Nat} (h : Linked a D i)
    (hn : a.node? i = some (.proj p k x)) :
    ∃ j, D.field p k = some j ∧ Linked a D x := by
  cases h with
  | proj hn' hj hx =>
    cases Option.some.inj (hn'.symm.trans hn)
    exact ⟨_, hj, hx⟩
  | _ => grind

theorem ExprId.Linked.of_app {r f : ExprId} {xs : Array ExprId}
    (h : Linked a D r) (hr : a.node? r = some (.app f xs)) :
    Linked a D f ∧ ∀ x ∈ xs, Linked a D x := by
  cases h with
  | app hn hf hx =>
    cases Option.some.inj (hn.symm.trans hr)
    exact ⟨hf, hx⟩
  | _ => grind

theorem ExprId.Linked.of_apps {r f : ExprId} {xs : Array ExprId} {v : ExprNode}
    (h : Linked a D r) (hn : a.node? f = some v) (hr : a.node? r = some (v.apps f xs)) :
    Linked a D f ∧ ∀ x ∈ xs, Linked a D x := by
  cases v
  case app g ys =>
    have ⟨hg, hx⟩ := h.of_app hr
    exact ⟨.app hn hg (fun x h => hx x (Array.mem_append.mpr (.inl h))),
      fun x h => hx x (Array.mem_append.mpr (.inr h))⟩
  all_goals exact h.of_app hr

theorem ExprId.Linked.bound {i : ExprId} {u : Info}
    (h : Linked a D i) (ha : a.WF) (hu : a.info i = some u) (hb : u.Bounded n) :
    u.loose ≤ n := by
  induction h generalizing n u with
  | bvar hn =>
    have ⟨hl, hm⟩ := ha.bvarInfo hn hu
    rw [hl]
    exact hb _ hm (by omega)
  | fvar hn => simp [(ha.fvarInfo hn hu).1]
  | sort hn | const hn _ | natLit hn _
  | strLit hn _ _ _ _ _ | byteArrayLit hn _ _ _ _ _ _ =>
    exact (Scoped.closed ha hn rfl).loose hu
  | app hn _ _ ih ihs =>
    have ⟨⟨v, hv, hs⟩, hx⟩ := ha.appInfo hn hu
    refine (Scoped.app ha hn ⟨v, hv, ih hv (hb.subset hs)⟩ ?_).loose hu
    rw [Array.forall_mem_iff_forall_getElem]
    intro j hj
    have ⟨w, hw, hs⟩ := hx ⟨j, hj⟩
    exact ⟨w, hw, ihs _ (Array.getElem_mem hj) hw (hb.subset hs)⟩
  | @lam i t b hn _ _ ih₁ ih₂ | @forallE i t b hn _ _ ih₁ ih₂ =>
    have h : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b) := by grind
    obtain ⟨_, _, ht, hx, rfl⟩ := ha.binderInfo h hu
    exact max_le (ih₁ ht (hb.subset (.left _ _)))
      (Nat.sub_le_iff_le_add.mpr (ih₂ hx (hb.subset (.right _ _)).under))
  | letE hn _ _ _ ih₁ ih₂ ih₃ =>
    have ⟨_, _, _, ht, hx, hv, he⟩ := ha.letInfo hn hu
    subst u
    have hs := hb.subset (.left _ _)
    exact max_le (max_le (ih₁ ht (hs.subset (.left _ _))) (ih₂ hx (hs.subset (.right _ _))))
      (Nat.sub_le_iff_le_add.mpr (ih₃ hv (hb.subset (.right _ _)).under))
  | proj hn _ _ ih => exact ih (ha.projInfo hn hu) hb

theorem ExprId.Denotes.castLE {ℓ₁ ℓ₂ k : Nat} {i : ExprId} {e : Expr ζ ℓ₁ n}
    (h : Denotes a D ρ k i e) (hl : ℓ₁ ≤ ℓ₂) :
    Denotes a D ρ k i e{Level.param ∘ Fin.castLE hl} := by
  induction h with
  | bvar x hx hn hj => exact .bvar x hx hn hj
  | fvar x hn hv hx => exact .fvar x hn hv hx
  | sort hn hu =>
    simpa [Level.mk_inst, Function.comp_def, Level.param] using
      (Denotes.sort (D := D) (ρ := ρ) (k := _) (n := _) hn (hu.castLE hl))
  | const hn hc hu =>
    simpa [InstLevel.inst_tuple, Level.mk_inst, Function.comp_def, Level.param] using
      (Denotes.const (ρ := ρ) (k := _) (n := _) hn hc fun j => (hu j).castLE hl)
  | app hn _ _ ih ihs =>
    rw [Expr.instL_apps]
    exact .app hn ih ihs
  | lam hn _ _ iht ihb => exact .lam hn iht ihb
  | forallE hn _ _ iht ihb => exact .forallE hn iht ihb
  | letE hn _ _ _ iht ihv ihb => exact .letE hn iht ihv ihb
  | proj hn hj _ ih => exact .proj hn hj ih
  | natLit hn hη =>
    rw [Expr.natLit_instL]
    exact .natLit hn hη
  | strLit hn hη hμ hχ hf hg =>
    convert ExprId.Denotes.strLit hn hη hμ hχ hf hg using 1
    simp [Expr.strLit, Expr.stringOfList]
  | byteArrayLit hn hη hμ hχ hf hα hβ =>
    rw [Expr.byteArrayLit, Expr.byteArrayMk_instL, Expr.byteList_instL]
    exact .byteArrayLit hn hη hμ hχ hf hα hβ

theorem ExprId.Denotes.info {k : Nat} {i : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) : ∃ u, a.info i = some u := by
  cases h <;> apply LocalArena.info_of_node <;> assumption

theorem ExprId.Denotes.scoped {k : Nat} {i : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (ha : a.WF) : Scoped a k i := by
  induction h with
  | bvar _ _ hn hk =>
    have ⟨_, hu⟩ := LocalArena.info_of_node hn
    exact ⟨_, hu, by rwa [(ha.bvarInfo hn hu).1]⟩
  | fvar _ hn _ _ =>
    have ⟨_, hu⟩ := LocalArena.info_of_node hn
    exact ⟨_, hu, by simp [(ha.fvarInfo hn hu).1]⟩
  | sort hn _ | const hn _ _ | natLit hn _
  | strLit hn _ _ _ _ _ | byteArrayLit hn _ _ _ _ _ _ => exact .closed ha hn rfl
  | app hn _ _ ih ihs =>
    exact .app ha hn ih (Array.forall_mem_iff_forall_getElem.mpr fun j hj => ihs ⟨j, hj⟩)
  | lam hn _ _ iht ihb => exact (Scoped.binder_iff ha (.inl hn)).mpr ⟨iht, ihb⟩
  | forallE hn _ _ iht ihb => exact (Scoped.binder_iff ha (.inr hn)).mpr ⟨iht, ihb⟩
  | letE hn _ _ _ iht ihx ihb => exact (Scoped.letE_iff ha hn).mpr ⟨iht, ihx, ihb⟩
  | proj hn _ _ ih => exact (Scoped.proj_iff ha hn).mpr ih

theorem ExprId.Denotes.loose {k : Nat} {i : ExprId} {e : Expr ζ ℓ n} {d : Info}
    (h : Denotes a D ρ k i e) (ha : a.WF) (hd : a.info i = some d) : d.loose ≤ k :=
  (h.scoped ha).loose hd

section

variable {k m d : Nat} {i : ExprId} {ρ₁ ρ₂ : Nat → Option Nat}
  {σ₁ σ₂ : Metalean.Subst ζ ℓ n m}

structure Locals.Reindex (ρ₁ ρ₂ : Nat → Option Nat) (k : Nat)
    (σ₁ σ₂ : Metalean.Subst ζ ℓ n m) (d : Nat := 0) : Prop where
  bound : ∀ x, n ≤ x.val + k → ∃ y, σ₁ x = .var y ∧ y.val + n = x.val + m
  free : ∀ i x, ρ₁ i = some x.val → x.val + k < n → σ₁ x = σ₂ x →
    ∃ y, σ₁ x = .var y ∧ ρ₂ i = some y.val ∧ y.val + (k + d) < m

theorem Locals.Reindex.lift (h : Reindex ρ₁ ρ₂ k σ₁ σ₂ d) :
    Reindex ρ₁ ρ₂ (k + 1) σ₁.lift σ₂.lift d where
  bound x hx := by
    cases x using Fin.lastCases with
    | last => exact ⟨Fin.last m, by simp, by simp; omega⟩
    | cast x =>
      have ⟨y, he, hy⟩ := h.bound x (by simp at hx; omega)
      exact ⟨y.castSucc, by simp [he], by simp; omega⟩
  free i x hi hx he := by
    cases x using Fin.lastCases with
    | last => simp at hx
    | cast x =>
      simp only [Fin.val_castSucc] at hx
      have eq : σ₁ x = σ₂ x := by
        simpa using congrArg (fun e => Expr.inst e .prop) he
      have ⟨y, he, hr, hy⟩ := h.free i x hi (by omega) eq
      exact ⟨y.castSucc, by simp [he], hr, by simp; omega⟩

theorem Locals.Reindex.wk (ρ : Nat → Option Nat) (m : Nat) :
    Reindex ρ ρ m ((Metalean.Subst.wk : Metalean.Subst ζ ℓ n (n + 1)).liftN m)
      (Metalean.Subst.wk.liftN m) := by
  induction m with
  | zero => exact ⟨fun _ h => by omega, fun _ x h _ _ => ⟨x.castSucc, rfl, h, by simp; omega⟩⟩
  | succ m ih => exact ih.lift

theorem ExprId.Denotes.reindex {e : Expr ζ ℓ n} (h : Denotes a D ρ₁ k i e)
    (hr : Locals.Reindex ρ₁ ρ₂ k σ₁ σ₂ d) (he : e.subst σ₁ = e.subst σ₂) :
    Denotes a D ρ₂ (k + d) i (e.subst σ₁) := by
  induction h generalizing m with
  | bvar x hx hn hj =>
    have ⟨y, hy, hxy⟩ := hr.bound x (by omega)
    rw [Expr.subst, hy]
    exact .bvar y (by omega) hn (hj.trans_le (Nat.le_add_right _ _))
  | fvar x hn hv hx =>
    have ⟨y, hy, hr, hlt⟩ := hr.free _ x hv hx he
    rw [Expr.subst, hy]
    exact .fvar y hn hr hlt
  | sort hn hl => exact .sort hn hl
  | const hn hc hl =>
    rw [Expr.wkClosed_subst]
    exact .const hn hc hl
  | app hn _ _ ih ihs =>
    rw [Expr.subst_apps, Expr.subst_apps] at he
    have ⟨hf, hs⟩ := Expr.apps_inj he
    rw [Expr.subst_apps]
    exact .app hn (ih hr hf) fun j => ihs j hr (congrFun hs j)
  | lam hn _ _ iht ihb =>
    have ⟨ht, hb⟩ := Expr.lam.inj he
    exact .lam hn (iht hr ht) (by simpa [Nat.succ_add] using ihb hr.lift hb)
  | forallE hn _ _ iht ihb =>
    have ⟨ht, hb⟩ := Expr.forallE.inj he
    exact .forallE hn (iht hr ht) (by simpa [Nat.succ_add] using ihb hr.lift hb)
  | letE hn _ _ _ iht ihv ihb =>
    have ⟨ht, hv, hb⟩ := Expr.letE.inj he
    exact .letE hn (iht hr ht) (ihv hr hv) (by simpa [Nat.succ_add] using ihb hr.lift hb)
  | proj hn hj _ ih => exact .proj hn hj (ih hr (Expr.proj.inj he).2)
  | natLit hn hη =>
    rw [Expr.natLit_subst]
    exact .natLit hn hη
  | strLit hn hη hμ hχ hf hg =>
    simp only [Expr.subst, Expr.charList_subst]
    exact .strLit hn hη hμ hχ hf hg
  | byteArrayLit hn hη hμ hχ hf hα hβ =>
    rw [Expr.byteArrayLit, Expr.byteArrayMk_subst, Expr.byteList_subst]
    exact .byteArrayLit hn hη hμ hχ hf hα hβ

end

theorem ExprId.Denotes.wkFrom {k m : Nat} {i : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (hm : m + k = n) :
    Denotes a D ρ (k + 1) i (e.wkFrom m) := by
  rw [Expr.wkFrom_eq_subst]
  refine h.reindex (σ₂ := .wkFrom m) (d := 1) ⟨?_, ?_⟩ rfl
  · intro x hx
    exact ⟨x.succ, by simp [Metalean.Subst.wkFrom, show m ≤ x.val by omega], by simp; omega⟩
  intro j x hj hx _
  exact ⟨x.castSucc, by simp [Metalean.Subst.wkFrom, show x.val < m by omega],
    hj, by simp; omega⟩

theorem ExprId.Denotes.wkFrom_of_loose {k m : Nat} {i : ExprId} {e : Expr ζ ℓ n} {d : Info}
    (h : Denotes a D ρ k i e) (ha : a.WF) (hd : a.info i = some d)
    (hm : m + d.loose ≤ n) (hk : n ≤ m + k) :
    Denotes a D ρ (k + 1) i (e.wkFrom m) := by
  have hl : m ≤ n := by omega
  have hs : Scoped a (n - m) i := ⟨_, hd, by omega⟩
  clear hd hm
  induction h with
  | bvar x h hn hlt =>
    have ⟨_, hu, hu'⟩ := hs
    have := (ha.bvarInfo hn hu).1
    rw [Expr.wkFrom_var, ite_eq_right (by omega)]
    exact .bvar _ (by simp; omega) hn (Nat.lt_succ_of_lt hlt)
  | fvar x hn hv hlt =>
    rw [Expr.wkFrom_var, ite_eq_left (by omega)]
    exact .fvar _ hn hv (by simp; omega)
  | sort hn hu => exact .sort hn hu
  | const hn hc hu =>
    rw [Expr.wkFrom_eq_subst, Expr.wkClosed_subst]
    exact .const hn hc hu
  | app hn _ _ ih ihs =>
    have ⟨hf, hx⟩ := hs.of_app ha hn
    rw [Expr.apps_hom (Expr.wkFrom m) (fun _ _ => rfl)]
    exact .app hn (ih hk hl hf) fun j => ihs j hk hl (hx _ (Array.getElem_mem _))
  | lam hn _ _ ih₁ ih₂ =>
    have ⟨ht, hb⟩ := (Scoped.binder_iff ha (.inl hn)).mp hs
    rw [Expr.wkFrom_lam hl]
    exact .lam hn (ih₁ hk hl ht) (ih₂ (by omega) (by omega) (hb.of_le (by omega)))
  | forallE hn _ _ ih₁ ih₂ =>
    have ⟨ht, hb⟩ := (Scoped.binder_iff ha (.inr hn)).mp hs
    rw [Expr.wkFrom_forallE hl]
    exact .forallE hn (ih₁ hk hl ht) (ih₂ (by omega) (by omega) (hb.of_le (by omega)))
  | letE hn _ _ _ ih₁ ih₂ ih₃ =>
    have ⟨ht, hx, hb⟩ := (Scoped.letE_iff ha hn).mp hs
    rw [Expr.wkFrom, Expr.rename, Ren.wkFrom_lift m hl]
    exact .letE hn (ih₁ hk hl ht) (ih₂ hk hl hx) (ih₃ (by omega) (by omega) (hb.of_le (by omega)))
  | proj hn hj _ ih => exact .proj hn hj (ih hk hl ((Scoped.proj_iff ha hn).mp hs))
  | natLit hn hη =>
    rw [Expr.wkFrom, Expr.natLit_rename]
    exact .natLit hn hη
  | strLit hn hη hμ hχ hf hg =>
    simp only [Expr.wkFrom, Expr.rename, Expr.charList_rename]
    exact .strLit hn hη hμ hχ hf hg
  | byteArrayLit hn hη hμ hχ hf hα hβ =>
    rw [Expr.wkFrom_eq_subst, Expr.byteArrayLit, Expr.byteArrayMk_subst, Expr.byteList_subst]
    exact .byteArrayLit hn hη hμ hχ hf hα hβ

theorem ExprId.Denotes.wkN {i : ExprId} {e : Expr ζ ℓ n} (h : Denotes a D ρ 0 i e) (k : Nat) :
    Denotes a D ρ k i (e.wkN k) := by
  rw [Expr.wkN_eq_subst]
  have hr : Locals.Reindex ρ ρ 0 (Metalean.Subst.wkN k : Metalean.Subst ζ ℓ n (n + k))
      (.wkN k) k :=
    ⟨fun _ hx => by omega, fun _ x hj _ _ => ⟨_, rfl, hj, by simp⟩⟩
  have hd := h.reindex hr rfl
  rw [Nat.zero_add] at hd
  exact hd

theorem ExprId.Denotes.wk {i : ExprId} {e : Expr ζ ℓ n} (h : Denotes a D ρ 0 i e) :
    Denotes a D ρ 0 i e.wk := by
  rw [← Expr.subst_wk]
  exact h.reindex (.wk ρ 0) rfl

theorem ExprId.Denotes.wkClosed {i : ExprId} {e : Expr ζ ℓ 0}
    (h : Denotes a D ρ 0 i e) (n : Nat) : Denotes a D ρ 0 i (e.wkClosed : Expr ζ ℓ n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.wk

theorem ExprId.Denotes.unique {k : Nat} {i : ExprId} {e₁ e₂ : Expr ζ ℓ n}
    (h₁ : Denotes a D ρ k i e₁) (h₂ : Denotes a D ρ k i e₂) :
    e₁ = e₂ := by
  induction h₁ <;> cases h₂ <;> simp_all only [Option.some.injEq, reduceCtorEq]
  case const.const t₂ us₂ hn hc₁ hl₁ hc₂ hl₂ _ =>
    cases hn
    cases Option.some.inj (hc₁.symm.trans hc₂)
    rw [show _ = us₂ from funext fun j => (hl₁ j).unique (hl₂ j)]
  case app.app e₂ args₂ hn hf₁ ha₁ ihf iha hf₂ ha₂ _ =>
    cases hn
    rw [ihf hf₂, show _ = args₂ from funext fun j => iha j (ha₂ j)]
  all_goals grind [LevelId.Denotes.unique]

theorem ExprId.Denotes.of_sort {i : ExprId} {e₁ : Expr ζ ℓ n} {l : LevelId}
    (h : Denotes a D ρ 0 i e₁) (hn : a.node? i = some (.sort l)) :
    ∃ v : RawLevel ℓ, LevelId.Denotes a.level? l v ∧ e₁ = .sort ⟦v⟧ := by
  cases h with
  | sort hn' hu =>
    cases Option.some.inj (hn'.symm.trans hn)
    exact ⟨_, hu, rfl⟩
  | _ => grind

theorem ExprId.Denotes.of_const {i : ExprId} {p k : Nat} {ls : Array LevelId} {e : Expr ζ ℓ n}
    (hd : Denotes a D ρ k i e) (hn : a.node? i = some (.const p ls)) :
    ∃ (u : Expr ζ ls.size 0) (σ : Param ls.size → RawLevel ℓ), D.code p ls.size = some u ∧
      (∀ j, LevelId.Denotes a.level? ls[j] (σ j)) ∧
      e = u{fun j => (⟦σ j⟧ : Level ℓ)}.wkClosed := by
  cases hd with
  | const hn' ht hl =>
    cases Option.some.inj (hn'.symm.trans hn)
    exact ⟨_, _, ht, hl, rfl⟩
  | _ => grind

theorem ExprId.Denotes.of_app_fin {i f : ExprId} {xs : Array ExprId} {k : Nat}
    {e : Expr ζ ℓ n} (h : Denotes a D ρ k i e) (hn : a.node? i = some (.app f xs)) :
    ∃ (g : Expr ζ ℓ n) (args : Fin xs.size → Expr ζ ℓ n), e = g.apps args ∧
      Denotes a D ρ k f g ∧ ∀ j, Denotes a D ρ k xs[j] (args j) := by
  cases h with
  | app hi hf hx =>
    cases Option.some.inj (hi.symm.trans hn)
    exact ⟨_, _, rfl, hf, hx⟩
  | _ => grind

theorem ExprId.Denotes.of_lam {i t b₁ : ExprId} {k : Nat} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (hn : a.node? i = some (.lam t b₁)) :
    ∃ u v, e = .lam u v ∧ Denotes a D ρ k t u ∧ Denotes a D ρ (k + 1) b₁ v := by
  cases h with
  | lam hi ht hb =>
    cases Option.some.inj (hi.symm.trans hn)
    exact ⟨_, _, rfl, ht, hb⟩
  | _ => grind

theorem ExprId.Denotes.of_forallE {k : Nat} {i t b : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (hn : a.node? i = some (.forallE t b)) :
    ∃ u v, e = .forallE u v ∧ Denotes a D ρ k t u ∧ Denotes a D ρ (k + 1) b v := by
  cases h with
  | forallE hi ht hb =>
    cases Option.some.inj (hi.symm.trans hn)
    exact ⟨_, _, rfl, ht, hb⟩
  | _ => grind

theorem ExprId.Denotes.of_letE {k : Nat} {i t x b : ExprId} {e : Expr ζ ℓ n}
    (h : Denotes a D ρ k i e) (hn : a.node? i = some (.letE t x b)) :
    ∃ u v w, e = .letE u v w ∧ Denotes a D ρ k t u ∧ Denotes a D ρ k x v ∧
      Denotes a D ρ (k + 1) b w := by
  cases h with
  | letE hi ht hx hb =>
    cases Option.some.inj (hi.symm.trans hn)
    exact ⟨_, _, _, rfl, ht, hx, hb⟩
  | _ => grind

theorem ExprId.Denotes.of_proj {i x : ExprId} {e₁ : Expr ζ ℓ n} {p k l : Nat}
    (h : Denotes a D ρ l i e₁) (hn : a.node? i = some (.proj p k x)) :
    ∃ j e, D.field p k = some j ∧ Denotes a D ρ l x e ∧ e₁ = .proj j e := by
  cases h with
  | proj hn' hj he =>
    cases Option.some.inj (hn'.symm.trans hn)
    exact ⟨_, _, hj, he, rfl⟩
  | _ => grind

theorem ExprId.Denotes.const_of_size {a : LocalArena} {ℓ n k m : Nat} {i : ExprId} {p : Nat}
    {ls : Array LevelId} {t : Expr ζ m 0} {us : Fin m → RawLevel ℓ}
    (hn : a.node? i = some (.const p ls)) (hc : D.code p m = some t) (hs : ls.size = m)
    (hl : ∀ j : Fin m, LevelId.Denotes a.level? ls[j.val] (us j)) :
    Denotes a D ρ k i (t{(fun j => (⟦us j⟧ : Level ℓ))}.wkClosed : Expr ζ ℓ n) := by
  subst m
  exact .const hn hc hl

theorem ExprId.Denotes.app_of_size {k m : Nat} {i f : ExprId}
    {xs : Array ExprId} {e : Expr ζ ℓ n} {args : Fin m → Expr ζ ℓ n}
    (hn : a.node? i = some (.app f xs)) (hf : Denotes a D ρ k f e) (hs : xs.size = m)
    (hx : ∀ j : Fin m, Denotes a D ρ k xs[j.val] (args j)) :
    Denotes a D ρ k i (e.apps args) := by
  subst m
  exact .app hn hf hx

theorem ExprId.Denotes.append {k : Nat} {i f : ExprId} {xs₁ xs₂ : Array ExprId}
    {e : Expr ζ ℓ n} {args₁ : Fin xs₁.size → Expr ζ ℓ n} {args₂ : Fin xs₂.size → Expr ζ ℓ n}
    (hn : a.node? i = some (.app f (xs₁ ++ xs₂))) (hf : Denotes a D ρ k f e)
    (h₁ : ∀ j, Denotes a D ρ k xs₁[j] (args₁ j)) (h₂ : ∀ j, Denotes a D ρ k xs₂[j] (args₂ j)) :
    Denotes a D ρ k i ((e.apps args₁).apps args₂) := by
  rw [← Expr.apps_append]
  refine app_of_size (args := Fin.append args₁ args₂) hn hf (by simp) ?_
  intro j
  induction j using Fin.addCases with
  | left j => simpa [Array.getElem_append_left j.isLt] using h₁ j
  | right j => simpa [Array.getElem_append_right (Nat.le_add_right _ _)] using h₂ j

theorem ExprId.Denotes.apps {k : Nat} {i f : ExprId} {xs : Array ExprId}
    {e : Expr ζ ℓ n} {args : Fin xs.size → Expr ζ ℓ n} {v : ExprNode}
    (hf : Denotes a D ρ k f e)
    (hn : a.node? f = some v)
    (hi : a.node? i = some (v.apps f xs))
    (hx : ∀ j : Fin xs.size, Denotes a D ρ k xs[j] (args j)) :
    Denotes a D ρ k i (e.apps args) := by
  cases v with
  | app g ys =>
    obtain ⟨_, _, rfl, hg, hy⟩ := hf.of_app_fin hn
    exact .append hi hg hy hx
  | _ => exact .app hi hf hx

theorem ExprId.Denotes.apps_of_size {k m : Nat} {i f : ExprId} {xs : Array ExprId}
    {e : Expr ζ ℓ n} {args : Fin m → Expr ζ ℓ n} {v : ExprNode}
    (hf : Denotes a D ρ k f e) (hn : a.node? f = some v)
    (hi : a.node? i = some (v.apps f xs))
    (hs : xs.size = m)
    (hx : ∀ j : Fin m, Denotes a D ρ k xs[j.val] (args j)) :
    Denotes a D ρ k i (e.apps args) := by
  subst m
  exact hf.apps hn hi hx

section

variable {f r : ExprId} {xs : Array ExprId}

theorem ExprId.Apps.linked (h : Apps a f xs r) (hr : Linked a D r) :
    Linked a D f ∧ ∀ x ∈ xs, Linked a D x := by
  unfold Apps at h
  split at h
  · next hx =>
    rw [← h, Array.isEmpty_iff.mp hx]
    exact ⟨hr, by simp⟩
  have ⟨_, hn, h⟩ := h
  exact hr.of_apps hn h

theorem ExprId.Apps.allFVars {P : ExprId → Prop} (h : Apps a f xs r) (hf : AllFVars a P f)
    (hx : ∀ x ∈ xs, AllFVars a P x) : AllFVars a P r := by
  unfold Apps at h
  split at h
  · rwa [h]
  have ⟨_, hn, h⟩ := h
  exact hf.apps hn h hx

theorem ExprId.Apps.denotes {k : Nat} {e : Expr ζ ℓ n} {args : Fin xs.size → Expr ζ ℓ n}
    (h : Apps a f xs r) (hf : Denotes a D ρ k f e)
    (hx : ∀ j : Fin xs.size, Denotes a D ρ k xs[j] (args j)) :
    Denotes a D ρ k r (e.apps args) := by
  unfold Apps at h
  split at h
  · next he => rwa [h, Expr.apps_eq_self_of_zero (Array.isEmpty_iff_size_eq_zero.mp he)]
  have ⟨_, hn, h⟩ := h
  exact hf.apps hn h hx

theorem ExprId.Apps.denotes_of_size {k m : Nat} {e : Expr ζ ℓ n} {args : Fin m → Expr ζ ℓ n}
    (h : Apps a f xs r) (hf : Denotes a D ρ k f e) (hs : xs.size = m)
    (hx : ∀ j : Fin m, Denotes a D ρ k xs[j.val] (args j)) :
    Denotes a D ρ k r (e.apps args) := by
  subst m
  exact h.denotes hf hx

end

theorem ExprId.Denotes.apps_list {k : Nat} {r f : ExprId} {e : Expr ζ ℓ n}
    {xs : Array ExprId} {es : List (Expr ζ ℓ n)}
    (hf : Denotes a D ρ k f e) (hr : Apps a f xs r)
    (hx : List.Forall₂ (Denotes a D ρ k) xs.toList es) :
    Denotes a D ρ k r (es.foldl Expr.app e) := by
  obtain ⟨args, rfl⟩ := List.exists_ofFn (show es.length = xs.size by simpa using hx.length_eq.symm)
  change Denotes a D ρ k r (e.appList (List.ofFn args))
  rw [← Expr.apps_eq_appList]
  have ⟨_, hx⟩ := Array.forall₂_ofFn.mp hx
  exact hr.denotes hf hx

judgement FCtx.Denotes (a : LocalArena) (D : Interpretation ζ) (ρ : Nat → Option Nat)
    {ℓ n : Nat} : FCtx → {m : Nat} → Metalean.Subst ζ ℓ m n → Prop where

  ──────────────────── nil
  FCtx.Denotes a D ρ #[] (m := 0) nofun

  FCtx.Denotes a D ρ G σ
  ExprId.Denotes a D ρ 0 x e
  ──────────────────── push {m} {G : FCtx} {σ : Metalean.Subst ζ ℓ m n} {x e}
  FCtx.Denotes a D ρ (G.push x) (Fin.snoc σ e)

theorem FCtx.Denotes.id :
    FCtx.Denotes a D ρ #[] (Metalean.Subst.id : Metalean.Subst ζ ℓ 0 0) := by
  rw [show (Metalean.Subst.id : Metalean.Subst ζ ℓ 0 0) = nofun from Subsingleton.elim _ _]
  exact .nil

theorem FCtx.Denotes.singleton {i : ExprId} {e : Expr ζ ℓ n}
    (h : ExprId.Denotes a D ρ 0 i e) : FCtx.Denotes a D ρ #[i] ![e] := by
  rw [show ![e] = Fin.snoc (α := fun _ : Fin 1 => Expr ζ ℓ n) nofun e from
    funext (Fin.forall_fin_one.mpr rfl)]
  exact .push .nil h

theorem FCtx.Denotes.mono {a₁ a₂ : LocalArena} {m : Nat} {G : FCtx} {σ : Metalean.Subst ζ ℓ m n}
    (h : Denotes a₁ D ρ G σ) (ha : a₂.Extends a₁) : Denotes a₂ D ρ G σ := by
  induction h with
  | nil => exact .nil
  | push _ hx ih => exact .push ih (hx.mono ha)

theorem FCtx.Denotes.size {m : Nat} {G : FCtx} {σ : Metalean.Subst ζ ℓ m n}
    (h : Denotes a D ρ G σ) : G.size = m := by
  induction h with
  | nil => rfl
  | push _ _ ih => simp [ih]

theorem FCtx.Denotes.getElem {m : Nat} {G : FCtx} {σ : Metalean.Subst ζ ℓ m n}
    (h : Denotes a D ρ G σ) (i : Fin m) :
    ExprId.Denotes a D ρ 0 (G[i.val]'(i.isLt.trans_eq h.size.symm)) (σ i) := by
  induction h with
  | nil => exact Fin.elim0 i
  | push h hx ih =>
    cases i using Fin.lastCases with
    | last => simpa [← h.size] using hx
    | cast i => simpa [Array.getElem_push_lt (i.isLt.trans_eq h.size.symm)] using ih i

theorem FCtx.Denotes.get {m : Nat} {G : FCtx} {σ : Metalean.Subst ζ ℓ m n}
    (h : Denotes a D ρ G σ) (x : Fin m) :
    ∃ i, G[x.val]? = some i ∧ ExprId.Denotes a D ρ 0 i (σ x) :=
  ⟨_, Array.getElem?_eq_getElem (x.isLt.trans_eq h.size.symm), h.getElem x⟩

theorem FCtx.Denotes.ofFn {m : Nat} {f : Fin m → ExprId} {σ : Metalean.Subst ζ ℓ m n}
    (h : ∀ i, ExprId.Denotes a D ρ 0 (f i) (σ i)) :
    FCtx.Denotes a D ρ (Array.ofFn f) σ := by
  induction m with
  | zero =>
    rw [show σ = nofun from Subsingleton.elim _ _, Array.ofFn_zero]
    exact .nil
  | succ m ih =>
    have hp := ih (f := fun i => f i.castSucc) (σ := Fin.init σ) (fun i => h i.castSucc)
    rw [Array.ofFn_succ, ← Fin.snoc_init_self σ]
    exact .push hp (h (Fin.last m))

theorem FCtx.Denotes.append {m k : Nat} {G H : FCtx}
    {σ : Metalean.Subst ζ ℓ m n} {τ : Metalean.Subst ζ ℓ k n}
    (hg : Denotes a D ρ G σ) (hh : Denotes a D ρ H τ) :
    Denotes a D ρ (G ++ H) (Fin.append σ τ) := by
  induction hh with
  | nil => simpa using hg
  | push _ hx ih =>
    rw [Fin.append_snoc, Array.append_push]
    exact .push ih hx

theorem FCtx.Denotes.bound {m : Nat} {G : FCtx} {σ : Metalean.Subst ζ ℓ m n}
    (h : Denotes a D ρ G σ) (x : Fin m) {j : Nat} (hj : x.val + j + 1 = m) :
    ∃ i, G.bound j = some i ∧ ExprId.Denotes a D ρ 0 i (σ x) := by
  have ⟨i, he, hd⟩ := h.get x
  refine ⟨i, ?_, hd⟩
  have hs := h.size
  unfold FCtx.bound
  split
  · rwa [← Array.getElem?_eq_getElem, show G.size - 1 - j = x.val by omega]
  omega

theorem FCtx.Denotes.unique {m : Nat} {G : FCtx} {σ₁ σ₂ : Metalean.Subst ζ ℓ m n}
    (h₁ : Denotes a D ρ G σ₁) (h₂ : Denotes a D ρ G σ₂) :
    σ₁ = σ₂ :=
  funext fun i => (h₁.getElem i).unique (h₂.getElem i)

judgement LevelId.Arguments (a : LocalArena) :
    {ℓ₁ ℓ₂ : Nat} → Array LevelId → (Param ℓ₁ → RawLevel ℓ₂) → Prop where

  ──────────────────── nil {ℓ : Nat}
  LevelId.Arguments a #[] (RawLevel.param : Param ℓ → RawLevel ℓ)

  ∀ p, ∃ i, ls[p.val]? = some i ∧ LevelId.Denotes a.level? i (σ p)
  ──────────────────── inst {ℓ₁ ℓ₂} {ls : Array LevelId} {σ : Param ℓ₁ → RawLevel ℓ₂}
  LevelId.Arguments a ls σ

theorem LevelId.Arguments.mono {a₁ a₂ : LocalArena} {ℓ₁ ℓ₂ : Nat} {ls : Array LevelId}
    {σ : Param ℓ₁ → RawLevel ℓ₂} (h : Arguments a₁ ls σ) (ha : a₂.Extends a₁) :
    Arguments a₂ ls σ := by
  cases h with
  | nil => exact .nil
  | inst hs =>
    constructor
    intro p
    have ⟨i, hi, hd⟩ := hs p
    exact ⟨i, hi, hd.mono ha⟩

end Metalean.Checker.Fast

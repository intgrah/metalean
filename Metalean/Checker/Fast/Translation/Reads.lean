/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Arena.Denotation

import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Meta.Judgement
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {ℓ n : Nat}

def readLevelExpr (lps : List Lean.Name) : ELevel → Option (RawLevel lps.length)
  | .zero => some .zero
  | .param p => .param <$> lps.finIdxOf? p
  | .succ l => .succ <$> readLevelExpr lps l
  | .max u v => do pure (.max (← readLevelExpr lps u) (← readLevelExpr lps v))
  | .imax u v => do pure (.imax (← readLevelExpr lps u) (← readLevelExpr lps v))

judgement FEnv.Reads (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name) :
    {n : Nat} → Export.ExprRef → Expr ζ lps.length n → Prop where

  F.source.get? i = some (.bvar j)
  ──────────────────── bvar {n i j} (x : Fin n) (h : x.val + j + 1 = n)
  FEnv.Reads F D lps i (.var x)

  F.source.get? i = some (.sort l)
  readLevelExpr lps l = some u
  ──────────────────── sort {n i l u}
  FEnv.Reads F D lps i (.sort ⟦u⟧ : Expr ζ lps.length n)

  F.source.get? i = some (.const name ls)
  F.lookup name = some p
  D.code p ls.length = some t
  ∀ j, readLevelExpr lps ls[j] = some (us j)
  ──────────────────── const {n i name p} {ls : List ELevel} {t : Expr ζ ls.length 0}
    {us : Fin ls.length → RawLevel lps.length}
  FEnv.Reads F D lps i
    (t{(fun j => (⟦us j⟧ : Level lps.length))}.wkClosed : Expr ζ lps.length n)

  F.source.get? i = some (.app f x)
  FEnv.Reads F D lps f e
  FEnv.Reads F D lps x a
  ──────────────────── app {n i f x} {e a : Expr ζ lps.length n}
  FEnv.Reads F D lps i (.app e a)

  F.source.get? i = some (.lam t b)
  FEnv.Reads F D lps t u
  FEnv.Reads F D lps b v
  ──────────────────── lam {n i t b} {u : Expr ζ lps.length n} {v : Expr ζ lps.length (n + 1)}
  FEnv.Reads F D lps i (.lam u v)

  F.source.get? i = some (.forallE t b)
  FEnv.Reads F D lps t u
  FEnv.Reads F D lps b v
  ──────────────────── forallE {n i t b} {u : Expr ζ lps.length n} {v : Expr ζ lps.length (n + 1)}
  FEnv.Reads F D lps i (.forallE u v)

  F.source.get? i = some (.letE t x b)
  FEnv.Reads F D lps t u
  FEnv.Reads F D lps x e
  FEnv.Reads F D lps b v
  ──────────────────── letE {n i t x b} {u e : Expr ζ lps.length n}
    {v : Expr ζ lps.length (n + 1)}
  FEnv.Reads F D lps i (.letE u e v)

  F.source.get? i = some (.proj name idx x)
  F.lookup name = some p
  D.field p idx = some j
  FEnv.Reads F D lps x e
  ──────────────────── proj {n i name p idx j x} {e : Expr ζ lps.length n}
  FEnv.Reads F D lps i (.proj j e)

  F.source.get? i = some (.mdata x)
  FEnv.Reads F D lps x e
  ──────────────────── mdata {n i x} {e : Expr ζ lps.length n}
  FEnv.Reads F D lps i e

  F.source.get? i = some (.natLit m)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  ──────────────────── natLit {n i m} {η : Head ζ (.inductive Nat.sig)}
  FEnv.Reads F D lps i (.natLit η m : Expr ζ lps.length n)

  F.source.get? i = some (.stringLit str)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``Char = some ⟨.inductive Char.sig, χ⟩
  D.head ``Char.ofNat = some ⟨.const .def 0, f⟩
  D.head ``String.ofList = some ⟨.const .def 0, g⟩
  ──────────────────── strLit {n i str} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ : Head ζ (.inductive Char.sig)}
    {f g : Head ζ (.const .def 0)}
  FEnv.Reads F D lps i (.strLit η μ χ f g str : Expr ζ lps.length n)

  F.source.get? i = some (.byteArrayLit bs)
  D.head ``Nat = some ⟨.inductive Nat.sig, η⟩
  D.head ``List = some ⟨.inductive List.sig, μ⟩
  D.head ``UInt8 = some ⟨.inductive .singleField, χ⟩
  D.head ``UInt8.ofNat = some ⟨.const .def 0, f⟩
  D.head ``Array = some ⟨.inductive Array.sig, α⟩
  D.head ``ByteArray = some ⟨.inductive .singleField, β⟩
  ──────────────────── byteArrayLit {n i bs} {η : Head ζ (.inductive Nat.sig)}
    {μ : Head ζ (.inductive List.sig)} {χ β : Head ζ (.inductive .singleField)}
    {f : Head ζ (.const .def 0)} {α : Head ζ (.inductive Array.sig)}
  FEnv.Reads F D lps i (.byteArrayLit η μ χ f α β bs : Expr ζ lps.length n)

namespace FEnv.Reads

variable {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {n : Nat} {i : Export.ExprRef} {e : Expr ζ lps.length n}

theorem unique {e₁ e₂ : Expr ζ lps.length n} (h₁ : F.Reads D lps i e₁) (h₂ : F.Reads D lps i e₂) :
    e₁ = e₂ := by
  induction h₁ <;> cases h₂ <;> simp_all only [Option.some.injEq, reduceCtorEq]
  case const.const t₂ us₂ hr hp₁ hc₁ hl₁ hp₂ hc₂ hl₂ _ =>
    cases hr
    cases Option.some.inj (hp₁.symm.trans hp₂)
    cases Option.some.inj (hc₁.symm.trans hc₂)
    rw [show _ = us₂ from funext fun j => Option.some.inj ((hl₁ j).symm.trans (hl₂ j))]
  all_goals grind

section

variable {ζ₁ ζ₂ : Sigs} {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
  {pre : ζ₁ ≤ ζ₂} {e : Expr ζ₁ lps.length n}

theorem map_mono {G : FEnv} (h : F.Reads D₁ lps i e) (hd : D₂.Extends pre D₁)
    (hs : G.source.Extends F.source)
    (hp : ∀ name p, F.lookup name = some p → G.lookup name = some p) :
    G.Reads D₂ lps i (e.map pre) := by
  induction h with
  | bvar x h hr => exact .bvar x h (hs _ _ hr)
  | sort hr hu => exact .sort (hs _ _ hr) hu
  | const hr hn hc hu =>
    rw [Expr.map_wkClosed, Expr.map_instL]
    exact .const (hs _ _ hr) (hp _ _ hn) (hd.code _ _ _ hc) hu
  | app hr _ _ ih₁ ih₂ => exact .app (hs _ _ hr) ih₁ ih₂
  | lam hr _ _ ih₁ ih₂ => exact .lam (hs _ _ hr) ih₁ ih₂
  | forallE hr _ _ ih₁ ih₂ => exact .forallE (hs _ _ hr) ih₁ ih₂
  | letE hr _ _ _ ih₁ ih₂ ih₃ => exact .letE (hs _ _ hr) ih₁ ih₂ ih₃
  | proj hr hn hf _ ih => exact .proj (hs _ _ hr) (hp _ _ hn) (hd.field _ _ _ hf) ih
  | mdata hr _ ih => exact .mdata (hs _ _ hr) ih
  | natLit hr hn =>
    rw [Expr.natLit_map]
    exact .natLit (hs _ _ hr) (hd.head _ hn)
  | strLit hr hn hl hc hf hg =>
    simp only [Expr.map, Expr.charList_map]
    exact .strLit (hs _ _ hr) (hd.head _ hn) (hd.head _ hl) (hd.head _ hc)
      (hd.head _ hf) (hd.head _ hg)
  | byteArrayLit hr hn hl hc hf ha hb =>
    rw [Expr.byteArrayLit, Expr.byteArrayMk_map, Expr.byteList_map]
    exact .byteArrayLit (hs _ _ hr) (hd.head _ hn) (hd.head _ hl) (hd.head _ hc)
      (hd.head _ hf) (hd.head _ ha) (hd.head _ hb)

theorem map (h : F.Reads D₁ lps i e) (hd : D₂.Extends pre D₁) : F.Reads D₂ lps i (e.map pre) :=
  h.map_mono hd (.refl _) fun _ _ => id

end

theorem mono {G : FEnv} (h : F.Reads D lps i e) (hs : G.source.Extends F.source)
    (hp : ∀ name p, F.lookup name = some p → G.lookup name = some p) :
    G.Reads D lps i e := by
  simpa using h.map_mono (.refl _) hs hp

theorem of_app {f a : Export.ExprRef} (he : F.Reads D lps i e)
    (h : F.source.get? i = some (.app f a)) :
    ∃ u v, e = .app u v ∧ F.Reads D lps f u ∧ F.Reads D lps a v := by
  cases he with
  | app hr hf ha =>
    cases Option.some.inj (hr.symm.trans h)
    exact ⟨_, _, rfl, hf, ha⟩
  | _ => grind

theorem of_lam {t b : Export.ExprRef} (he : F.Reads D lps i e)
    (h : F.source.get? i = some (.lam t b)) :
    ∃ u v, e = .lam u v ∧ F.Reads D lps t u ∧ F.Reads D lps b v := by
  cases he with
  | lam hr ht hb =>
    cases Option.some.inj (hr.symm.trans h)
    exact ⟨_, _, rfl, ht, hb⟩
  | _ => grind

theorem mdata_iff {j : Export.ExprRef} (h : F.source.get? i = some (.mdata j)) :
    F.Reads D lps i e ↔ F.Reads D lps j e := by
  refine ⟨fun he => ?_, .mdata h⟩
  cases he with
  | mdata hr he =>
    cases Option.some.inj (hr.symm.trans h)
    exact he
  | _ => grind

theorem view {u : {v : Export.ExprNode // v.Below i.idx}} (h : F.source.view i = some u) :
    ∃ j, F.source.get? j = some u.val ∧ (F.Reads D lps i e ↔ F.Reads D lps j e) := by
  have go (j : Export.ExprRef) (hj : j.idx < i.idx)
      (hv : Export.Source.view.go F.source i j hj = some u) :
      ∃ k, F.source.get? k = some u.val ∧ (F.Reads D lps j e ↔ F.Reads D lps k e) := by
    induction j using (measure Export.ExprRef.idx).wf.induction with
    | h j ih =>
      rw [Export.Source.view.go] at hv
      split at hv
      · cases hv
      · rename_i x hx
        have ⟨k, hk, he⟩ := ih x (Export.Source.below hx) _ hv
        exact ⟨k, hk, (mdata_iff hx).trans he⟩
      · cases hv
        exact ⟨j, by assumption, Iff.rfl⟩
  rw [Export.Source.view] at h
  split at h
  · cases h
  · rename_i x hx
    have ⟨k, hk, he⟩ := go x _ h
    exact ⟨k, hk, (mdata_iff hx).trans he⟩
  · cases h
    exact ⟨i, by assumption, Iff.rfl⟩

theorem of_view {u : {v : Export.ExprNode // v.Below i.idx}} {v : Export.ExprNode}
    (h : F.source.view i = some u) (he : u.val = v)
    (hread : ∀ j, F.source.get? j = some v → F.Reads D lps j e) :
    F.Reads D lps i e := by
  have ⟨j, hj, hh⟩ := view (F := F) (D := D) (lps := lps) (e := e) h
  exact hh.mpr (hread j (he ▸ hj))

end FEnv.Reads

end Metalean.Checker.Fast

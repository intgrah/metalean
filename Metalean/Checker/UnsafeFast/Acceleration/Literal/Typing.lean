/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Spec

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.UnsafeFast

namespace FList

def nil : FCtor List.sig 0 0 where
  ordinary := #v[]
  positive := #v[]
  targetIndices := #v[]

def cons : FCtor List.sig 0 1 where
  ordinary := #v[]
  positive := #v[.input 0 #[], .leaf 0 #[]]
  targetIndices := #v[]

def raw : FInductive List.sig where
  params := #v[]
  inputs _ := #v[]
  inputLevels := #v[.succ (.param 0)]
  indices _ := #v[]
  level := .succ (.param 0)
  ctor
    | ⟨0, _⟩, ⟨0, _⟩ => nil
    | ⟨0, _⟩, ⟨1, _⟩ => cons

variable {ζ : Sigs} {E : Env ζ}

theorem denotes_nil : FCtor.Denotes E nil List.nilDecl where
  ordinary f := f.elim0
  positive f := f.elim0
  targetIndices := ⟨rfl, nofun⟩

theorem denotes_cons : FCtor.Denotes E cons List.consDecl where
  ordinary f := f.elim0
  positive
    | 0 => .input (i := 0) ⟨rfl, nofun⟩
    | 1 => .leaf (t := 0) ⟨rfl, nofun⟩
  targetIndices := ⟨rfl, nofun⟩

theorem denotes : FInductive.Denotes E raw List.block where
  params := .nil
  inputs := fun ⟨0, _⟩ => .nil
  inputLevels := fun ⟨0, _⟩ => ⟨_, .succ (.param (by decide)), rfl⟩
  indices := fun ⟨0, _⟩ => .nil
  level := ⟨_, .succ (.param (by decide)), rfl⟩
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => denotes_nil
    | ⟨0, _⟩, ⟨1, _⟩ => denotes_cons

end FList

def FExpr.listChar (P : StrPos) : FExpr :=
  .ind P.list 0 #[.zero] #[] #[(0, FExpr.char P.char)] #[]

theorem FExpr.Denotes.listChar {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {P : StrPos}
    {ηList : Head ζ (.inductive List.sig)} {ηChar : Head ζ (.inductive Char.sig)}
    (hList : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩) :
    FExpr.Denotes E k (FExpr.listChar P)
      (Expr.list ηList .zero (Expr.char ηChar) : Expr ζ ℓ n) := by
  have h : FExpr.Denotes E k (FExpr.listChar P)
      (.ind ηList 0 (⟦![RawLevel.zero] ·⟧) ![] ![Expr.char ηChar] ![] : Expr ζ ℓ n) :=
    .ind rfl rfl rfl rfl hList rfl (fun ⟨0, _⟩ => .zero) nofun (fun ⟨0, _⟩ => rfl)
      (fun ⟨0, _⟩ => .charType hChar) nofun
  convert h using 2
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

theorem InferSpec.strLit {F : FEnv} {ℓ : Nat} {G : FCtx} {P : StrPos} {str : String}
    {IChar : FInductive Char.sig}
    (hOfNat : InferSpec F ℓ G (.const P.ofNat #[]) (.forallE (FExpr.nat P.nat) (FExpr.char P.char)))
    (hOfList : InferSpec F ℓ G (.const P.ofList #[]) (.forallE (FExpr.listChar P) (FExpr.string P)))
    (hList : F[P.list]? = some (.inductive List.sig FList.raw))
    (hChar : F[P.char]? = some (.inductive Char.sig IChar))
    (hCharLevel : IChar.level = .succ .zero) :
    InferSpec F ℓ G (.strLit P str) (FExpr.string P) := by
  intro ζ E Γ e₀ hS (.strLit (ηList := ηList) (ηChar := ηChar)
    hηNat hηList hηChar hηOfNat hηOfList)
  have ⟨_, ht₁, hty₁⟩ := hOfNat hS (FExpr.Denotes.const₀ hηOfNat)
  obtain rfl := ht₁.unique (.forallE (.nat hηNat) (.charType hηChar))
  have ⟨_, .forallE hdom hC, hty₂⟩ := hOfList hS (FExpr.Denotes.const₀ hηOfList)
  obtain rfl := hdom.unique (.listChar hηList hηChar)
  have ⟨ηL, hηL, hI⟩ := hS.env.inductive hList
  cases hηList.symm.trans hηL
  have hL : (E.get ηList).block = List.block := hI.unique FList.denotes
  have ⟨ηC, hηC, hIC⟩ := hS.env.inductive hChar
  cases hηChar.symm.trans hηC
  have hCl : (E.get ηChar).block.level = .succ .zero := by
    have ⟨l, hl, hleq⟩ := hIC.level
    rw [hCharLevel] at hl
    have .succ .zero := hl
    exact hleq.symm
  have hc : (FExpr.string P).data.looseBVarRange.toNat = 0 := by
    simp [FExpr.string, Data.toNat_looseBVarRange_mk]
  have hr : (FExpr.string P).fvarRange ≤ G.size := by simp [FExpr.string]
  have h₀ := hC.unbind (Nat.le_add_left _ _) hc
  have ⟨S, hSd⟩ := h₀.strengthen hr hc
  obtain rfl := h₀.unique hSd.wk
  have ⟨_, hsort⟩ := hty₂.regular
  have ⟨_, _, _, hcodT, _⟩ := hsort.forallE_ty_inv
  exact ⟨_, hSd, by typing⟩

theorem InferSpec.byteArrayLit {F : FEnv} {ℓ : Nat} {G : FCtx} {P : ByteArrayPos} {bs : ByteArray}
    {IUInt8 : FInductive .singleField}
    (ho : InferSpec F ℓ G (.const P.ofNat #[]) (.forallE (FExpr.nat P.nat) (FExpr.uint8 P)))
    (hl : F[P.list]? = some (.inductive List.sig FList.raw))
    (hu : F[P.uint8]? = some (.inductive .singleField IUInt8))
    (hlevel : IUInt8.level = .succ .zero)
    (hm : InferSpec F ℓ (G.push (FExpr.listUInt8 P)) (FExpr.byteArrayMk P (.fvar G.size))
      (FExpr.byteArray P)) :
    InferSpec F ℓ G (.byteArrayLit P bs) (FExpr.byteArray P) := by
  intro ζ E Γ e hS (.byteArrayLit hn hηl hηu hηo ha hb)
  have ⟨_, ht, hty⟩ := ho hS (FExpr.Denotes.const₀ hηo)
  obtain rfl := ht.unique (.forallE (.nat hn) (.uint8 hηu))
  have ⟨_, h₁, hL⟩ := hS.env.inductive hl
  cases hηl.symm.trans h₁
  have ⟨_, h₂, hU⟩ := hS.env.inductive hu
  cases hηu.symm.trans h₂
  have ⟨_, h, heq⟩ := hU.level
  rw [hlevel] at h
  have .succ .zero := h
  have hbs := Expr.byteList_typed (hL.unique FList.denotes) heq.symm hty bs.data.toList
  have ⟨_, hs⟩ := hbs.regular
  have ⟨_, hdt, hmk⟩ := hm.apply (hS.snoc (.listUInt8 hηl hηu) hs)
    (.byteArrayMk hηu ha hb (.fvar (by omega)))
  obtain rfl := hdt.unique (.byteArray hb)
  refine ⟨_, .byteArray hb, ?_⟩
  simpa [Subst.extend, Fin.snoc] using
    hmk.substitution_congr (.extend .id hbs.regular (by rw [Expr.subst_id]; exact hbs))

end Metalean.Checker.UnsafeFast

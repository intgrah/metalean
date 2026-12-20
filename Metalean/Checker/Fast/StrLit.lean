/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Spec

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Fast

namespace FList

def nil : FCtor where
  ordinary := #[]
  recursive := #[]
  targetIndices := #[]

def cons : FCtor where
  ordinary := #[]
  recursive := #[.input 0 #[], .leaf 0 #[]]
  targetIndices := #[]

def raw : FInductive where
  params := #[]
  inputs := #[#[]]
  inputLevels := #[.succ (.param 0)]
  indices := #[#[]]
  level := .succ (.param 0)
  ctors := #[#[nil, cons]]

variable {ζ : Sigs} {E : Env ζ}

theorem denotes_nil : FCtor.Denotes E nil List.nilDecl where
  ordinarySize := rfl
  ordinary f := f.elim0
  recursiveSize := rfl
  recursive f := f.elim0
  targetIndices := ⟨rfl, nofun⟩

theorem denotes_cons : FCtor.Denotes E cons List.consDecl where
  ordinarySize := rfl
  ordinary f := f.elim0
  recursiveSize := rfl
  recursive
    | 0 => .input (i := 0) ⟨rfl, nofun⟩
    | 1 => .leaf (t := 0) ⟨rfl, nofun⟩
  targetIndices := ⟨rfl, nofun⟩

theorem denotes : FInductive.Denotes E raw List.block where
  params := .nil
  inputsSize := rfl
  inputs := fun ⟨0, _⟩ => .nil
  inputLevelsSize := rfl
  inputLevels := fun ⟨0, _⟩ => ⟨_, .succ (.param (by decide)), rfl⟩
  indicesSize := rfl
  indices := fun ⟨0, _⟩ => .nil
  level := ⟨_, .succ (.param (by decide)), rfl⟩
  ctorsSize := rfl
  ctorsRow := fun ⟨0, _⟩ => rfl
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
    {cod : FExpr} {IList : FBlock List.sig} {IChar : FBlock Char.sig}
    (hOfNat : InferSpec F ℓ G (.const P.ofNat #[]) (.forallE (FExpr.nat P.nat) (FExpr.char P.char)))
    (hOfList : InferSpec F ℓ G (.const P.ofList #[]) (.forallE (FExpr.listChar P) cod))
    (hList : F[P.list]? = some (.inductive List.sig IList)) (hraw : IList.toFInductive = FList.raw)
    (hChar : F[P.char]? = some (.inductive Char.sig IChar))
    (hCharLevel : IChar.level = .succ .zero)
    (hc : cod.data.looseBVarRange.toNat = 0) (hr : cod.fvarRange ≤ G.size) :
    InferSpec F ℓ G (.strLit P str) cod := by
  intro ζ E n Γ e₀ hS hden
  have .strLit (ηNat := ηNat) (ηList := ηList) (ηChar := ηChar) (ηOfNat := ηOfNat)
    (ηOfList := ηOfList) hηNat hηList hηChar hηOfNat hηOfList := hden
  have ⟨_, ht₁, hty₁⟩ := hOfNat hS (FExpr.Denotes.const₀ hηOfNat)
  obtain rfl := ht₁.unique (.forallE (.nat hηNat) (.charType hηChar))
  have ⟨_, ht₂, hty₂⟩ := hOfList hS (FExpr.Denotes.const₀ hηOfList)
  have .forallE hdom hC := ht₂
  obtain rfl := hdom.unique (.listChar hηList hηChar)
  have ⟨ηL, hηL, hI⟩ := hS.env.inductive hList
  cases hηList.symm.trans hηL
  rw [hraw] at hI
  have hL : (E.get ηList).block = List.block := hI.unique FList.denotes
  have ⟨ηC, hηC, hIC⟩ := hS.env.inductive hChar
  cases hηChar.symm.trans hηC
  have hCl : (E.get ηChar).block.level = .succ .zero := by
    have ⟨l, hl, hleq⟩ := hIC.level
    rw [hCharLevel] at hl
    have .succ .zero := hl
    exact hleq.symm
  have hn := hS.size
  subst hn
  have h₀ := hC.unbind (Nat.le_add_left _ _) hc
  have ⟨S, hSd⟩ := h₀.strengthen hr hc
  obtain rfl := h₀.unique hSd.wk
  have ⟨_, hsort⟩ := hty₂.regular
  have ⟨_, _, _, hcodT, _⟩ := hsort.forallE_ty_inv
  exact ⟨_, hSd, by typing⟩

theorem InferSpec.byteArrayLit {F : FEnv} {ℓ : Nat} {G : FCtx} {P : ByteArrayPos} {bs : ByteArray}
    {IList : FBlock List.sig} {IUInt8 : FBlock .singleField}
    (ho : InferSpec F ℓ G (.const P.ofNat #[]) (.forallE (FExpr.nat P.nat) (FExpr.uint8 P)))
    (hl : F[P.list]? = some (.inductive List.sig IList)) (hraw : IList.toFInductive = FList.raw)
    (hu : F[P.uint8]? = some (.inductive .singleField IUInt8))
    (hlevel : IUInt8.level = .succ .zero)
    (hm : InferSpec F ℓ (G.push (FExpr.listUInt8 P)) (FExpr.byteArrayMk P (.fvar G.size))
      (FExpr.byteArray P)) :
    InferSpec F ℓ G (.byteArrayLit P bs) (FExpr.byteArray P) := by
  intro ζ E n Γ e hS hd
  have .byteArrayLit hn hηl hηu hηo ha hb := hd
  have ⟨_, ht, hty⟩ := ho hS (FExpr.Denotes.const₀ hηo)
  obtain rfl := ht.unique (.forallE (.nat hn) (.uint8 hηu))
  have ⟨_, h₁, hL⟩ := hS.env.inductive hl
  cases hηl.symm.trans h₁
  rw [hraw] at hL
  have ⟨_, h₂, hU⟩ := hS.env.inductive hu
  cases hηu.symm.trans h₂
  have ⟨_, h, heq⟩ := hU.level
  rw [hlevel] at h
  have .succ .zero := h
  have hbs := Expr.byteList_typed (hL.unique FList.denotes) heq.symm hty bs.data.toList
  have ⟨_, hs⟩ := hbs.regular
  have hn := hS.size
  subst hn
  have ⟨_, hdt, hmk⟩ := hm (hS.snoc (.listUInt8 hηl hηu) hs)
    (.byteArrayMk hηu ha hb (.fvar (by omega)))
  obtain rfl := hdt.unique (.byteArray hb)
  refine ⟨_, .byteArray hb, ?_⟩
  simpa [Expr.inst, Subst.extend, Fin.snoc] using hmk.inst_congr hbs

end Metalean.Checker.Fast

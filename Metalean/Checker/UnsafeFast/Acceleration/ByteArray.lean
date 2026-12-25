/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Base
public import Metalean.Checker.Acceleration.ByteArray.Operations

@[expose] public section

namespace Metalean.Checker.UnsafeFast.ByteArrayLit

open FExpr

variable (P : ByteArrayPos)

@[instance_reducible] def codec : Literal ByteArray where
  sig := .singleField
  type p := .ind p 0 #[] #[] #[] #[]
  encode _ := .byteArrayLit P
  decode _
    | .byteArrayLit Q bs => if h : Q = P then some ⟨bs, by subst Q; rfl⟩ else none
    | _ => none

open Acceleration.ByteArray (getAsNat)

attribute [local fexpr_unfold] uint8 listUInt8 byteNil byteCons byteArrayMk op₁

def nilType : Schema :=
  schema% ⊢ byteNil P : listUInt8 P

def consType : Schema :=
  schema% (b : nat P.nat) (bs : listUInt8 P) ⊢ byteCons P b bs : listUInt8 P

variable (pos : Nat)

def sizeNil : Schema :=
  schema% ⊢ op₁ pos (byteArrayMk P (byteNil P)) ≡ .natLit P.nat 0 : nat P.nat

def sizeCons : Schema :=
  schema% (b : nat P.nat) (bs : listUInt8 P) ⊢
    op₁ pos (byteArrayMk P (byteCons P b bs)) ≡ succ P.nat (op₁ pos (byteArrayMk P bs)) : nat P.nat

def succCongr : Schema :=
  schema% (i : nat P.nat) ⊢ succ P.nat i : nat P.nat

def getNil : Schema :=
  schema% (i : nat P.nat) ⊢ op₂ pos (byteArrayMk P (byteNil P)) i ≡ .natLit P.nat 0 : nat P.nat

def getZero (mod : Nat) : Schema :=
  schema% (b : nat P.nat) (bs : listUInt8 P) ⊢
    op₂ pos (byteArrayMk P (byteCons P b bs)) (.natLit P.nat 0) ≡
    op₂ mod b (.natLit P.nat 256) : nat P.nat

def getSucc : Schema :=
  schema% (b : nat P.nat) (bs : listUInt8 P) (i : nat P.nat) ⊢
    op₂ pos (byteArrayMk P (byteCons P b bs)) (succ P.nat i) ≡
    op₂ pos (byteArrayMk P bs) i : nat P.nat

def getCongr : Schema :=
  schema% (bs : listUInt8 P) (i : nat P.nat) ⊢ op₂ pos (byteArrayMk P bs) i : nat P.nat

structure Spec (F : FEnv) (P : ByteArrayPos) : Prop where
  nat : NatSpec F P.nat
  sig : ∃ I, F[P.byteArray]? = some (.inductive .singleField I)
  wf : WFSpec F 0 0 0 (.byteArrayLit P ByteArray.empty)
  nil : Schema.Spec F (nilType P)
  cons : Schema.Spec F (consType P)

variable {P pos} {F : FEnv} {ζ : Sigs} {E : Env ζ}

theorem Spec.compact (h : Spec F P) (hF : FEnv.Denotes F E) {bs : ByteArray} {e : Expr ζ 0 0} :
    Denotes E 0 (byteArrayLitExpand P bs) e →
    Denotes E 0 (.byteArrayLit P bs) e := by
  intro hd
  have ⟨_, .byteArrayLit hn hl hu ho ha hb⟩ := h.wf hF
  have hbs := Denotes.byteArrayLit (E := E) (ℓ := 0) (n := 0) (k := 0) (bs := bs) hn hl hu ho ha hb
  exact hd.unique hbs.ofByteArrayLit ▸ hbs

theorem Spec.typed (h : Spec F P) (hF : FEnv.Denotes F E) (hE : E ⊢ ok) (bs : List UInt8) :
    FEq E (byteListExpand P bs) (byteListExpand P bs) (listUInt8 P) := by
  induction bs with
  | nil => exact h.nil.closed hF hE
  | cons b bs ih =>
    have hb := FEq.natLit hF h.nat b.toNat
    apply_schema hc := h.cons using hb, ih
    exact hc

theorem Spec.sizeEq (h : Spec F P) (hF : FEnv.Denotes F E) (hE : E ⊢ ok)
    (hn : Schema.Spec F (sizeNil P pos)) (hc : Schema.Spec F (sizeCons P pos))
    (hs : Schema.Spec F (succCongr P)) (bs : List UInt8) :
    FEq E (op₁ pos (byteArrayMk P (byteListExpand P bs))) (.natLit P.nat bs.length)
      (FExpr.nat P.nat) := by
  induction bs with
  | nil => exact hn.closed hF hE
  | cons b bs ih =>
    have hb := FEq.natLit hF h.nat b.toNat
    have ht := h.typed hF hE bs
    apply_schema h₁ := hc using hb, ht
    apply_schema h₂ := hs using ih
    exact h₁.trans (h₂.trans (FEq.succLit hF h.nat bs.length))

theorem Spec.getEq (h : Spec F P) (hF : FEnv.Denotes F E) (hE : E ⊢ ok)
    {mod : Nat} (hm : OpSpec F Nat.mod (P.nat, P.nat, P.nat) mod)
    (hn : Schema.Spec F (getNil P pos)) (hz : Schema.Spec F (getZero P pos mod))
    (hs : Schema.Spec F (getSucc P pos)) (hc : Schema.Spec F (getCongr P pos))
    (bs : List UInt8) (i : Nat) :
    FEq E (op₂ pos (byteArrayMk P (byteListExpand P bs)) (.natLit P.nat i))
      (.natLit P.nat (ByteArray.getAsNat!.go bs i)) (FExpr.nat P.nat) := by
  induction bs generalizing i with
  | nil =>
    have hi := FEq.natLit hF h.nat i
    apply_schema h₁ := hn using hi
    exact h₁
  | cons b bs ih =>
    have hb := FEq.natLit hF h.nat b.toNat
    have ht := h.typed hF hE bs
    cases i with
    | zero =>
      apply_schema h₁ := hz using hb, ht
      have h₂ : FEq E (op₂ mod (.natLit P.nat b.toNat) (.natLit P.nat 256))
          (.natLit P.nat (b.toNat % 256)) (FExpr.nat P.nat) := hm.eq hF hE b.toNat 256
      rw [Nat.mod_eq_of_lt b.toNat_lt] at h₂
      exact h₁.trans h₂
    | succ i =>
      have hi := FEq.natLit hF h.nat i
      have hi' := (FEq.succLit hF h.nat i).symm
      have ht' := h.typed hF hE (b :: bs)
      apply_schema h₁ := hc using ht', hi'
      apply_schema h₂ := hs using hb, ht, hi
      exact h₁.trans (h₂.trans (ih i))

variable (P F) (hints : PArray Export.Hints)

def check : OptionT BaseIO (PLift (Spec F P)) := do
  pure ⟨(← natAt F P.nat).down, (← inductiveSig F .singleField P.byteArray).down,
    (← FExpr.wf F 0 0 0 (.byteArrayLit P ByteArray.empty)).down,
    (← (nilType P).check F hints).down, (← (consType P).check F hints).down⟩

def verifySize (pos : Nat) : OptionT BaseIO (Accel F → Accel F) := do
  let := codec P
  let ⟨h⟩ ← check P F hints
  let ⟨hd⟩ ← constDef F pos
  let ⟨hn⟩ ← (sizeNil P pos).check F hints
  let ⟨hc⟩ ← (sizeCons P pos).check F hints
  let ⟨hs⟩ ← (succCongr P).check F hints
  let op : Op F ByteArray.size := ⟨(P.byteArray, P.nat), pos,
    .arg h.sig (.result h.nat.sig), hd, by
      intro ζ E hF hE bs
      have ⟨hd, hr, ht, he⟩ := h.sizeEq hF hE hn hc hs bs.data.toList
      have .app hf ha := hd
      exact ⟨.app hf (h.compact hF (bs := bs) ha), hr, ht, he⟩⟩
  return fun a => a.register op

def verifyGet (pos : Nat) (mod : Op F Nat.mod) : OptionT BaseIO (Accel F → Accel F) := do
  let := codec P
  let ⟨h⟩ ← check P F hints
  let ⟨hd⟩ ← constDef F pos
  let ⟨hm⟩ ← mod.at F (P.nat, P.nat, P.nat)
  let ⟨hn⟩ ← (getNil P pos).check F hints
  let ⟨hz⟩ ← (getZero P pos mod.pos).check F hints
  let ⟨hs⟩ ← (getSucc P pos).check F hints
  let ⟨hc⟩ ← (getCongr P pos).check F hints
  let op : Op F getAsNat := ⟨(P.byteArray, P.nat, P.nat), pos,
    .arg h.sig (.arg h.nat.sig (.result h.nat.sig)), hd, by
      intro ζ E hF hE bs i
      have ⟨hd, hr, ht, he⟩ := h.getEq hF hE hm hn hz hs hc bs.data.toList i
      have .app (.app hf ha) hi := hd
      change FEq E (op₂ pos (.byteArrayLit P bs) (.natLit P.nat i))
        (.natLit P.nat (getAsNat bs i)) (nat P.nat)
      have heq : getAsNat bs i = bs.getAsNat! i := ByteArray.getAsNat!_eq.symm
      rw [heq]
      exact ⟨.app (.app hf (h.compact hF (bs := bs) ha)) hi, hr, ht, he⟩⟩
  return fun a => a.register op

end Metalean.Checker.UnsafeFast.ByteArrayLit

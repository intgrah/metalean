/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Basic

@[expose] public section

namespace Metalean.Checker.Acceleration.ByteArray

variable {ζ : Sigs} (η : Head ζ (.inductive Nat.sig)) (list : Head ζ (.inductive List.sig))
  (byte : Head ζ (.inductive .singleField))

def byteCases {n : Nat} (xs : Expr ζ 0 n) (body : Expr ζ 0 (n + 4)) : Expr ζ 0 n :=
  let motive : Expr ζ 0 n := .lam (.list list .zero (.uint8 byte)) (.nat η)
  let cons : Expr ζ 0 n :=
    .lam (.uint8 byte) (.lam (.uint8 byte)
      (.lam (.list list .zero (.uint8 byte)) (.lam (.list list .zero (.uint8 byte)) body)))
  .recr list 0 ![.zero] ![] (fun _ => .uint8 byte) ![.succ .zero]
    (fun _ => .uint8 byte) (fun _ => .var (Fin.last _))
    ⟨.succ .zero, ![motive], fun _ => ![.zero η, cons], fun _ _ _ => .skip⟩ ![] xs

def byteAt
    (lengthOnly : Bool) {n : Nat} (xs : Expr ζ 0 n) : Nat → Expr ζ 0 n
  | 0 =>
    byteCases η list byte xs <| if lengthOnly then .succ η (.zero η)
      else .proj 0 (.proj 0 (.proj 0 (.var (Fin.last n).castSucc.castSucc.castSucc)))
  | k + 1 =>
    byteCases η list byte xs
      (byteAt lengthOnly (.var (Fin.last (n + 2)).castSucc) k)

def byteDifference (a b : ByteArray) : Option (Nat × Bool) := do
  let len := min a.size b.size
  let mut i := 0
  for j in [:len] do
    if a[j]? != b[j]? then break
    i := i + 1
  guard (i < len ∨ a.size ≠ b.size)
  pure (i, i == len)

def observe {ζ : Sigs} (η : Head ζ (.inductive Nat.sig))
    (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig))
    (payload : Nat → Option (String ⊕ ByteArray)) (p : Nat) (q : Option Nat) :
    Option (Expr ζ 0 1) := do
  let x ← payload p
  let y ← q.mapM payload
  let data : Expr ζ 0 1 := .proj 0 (.proj 0 (.var 0))
  let ((i, lengthOnly), xs) ← match x, y with
    | .inl s, some (.inl t) => do pure (← byteDifference s.toUTF8 t.toUTF8, Expr.proj 0 data)
    | .inr a, some (.inr b) => do pure (← byteDifference a b, data)
    | .inl s, none => some ((s.utf8ByteSize, true), Expr.proj 0 data)
    | .inr a, none => some ((a.size, true), data)
    | _, _ => none
  let list ← resolve (.inductive List.sig) ``List
  let byte ← resolve (.inductive .singleField) ``UInt8
  pure (byteAt η list byte lengthOnly xs i)

end Metalean.Checker.Acceleration.ByteArray

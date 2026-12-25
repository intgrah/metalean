/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Catalogue
public import Metalean.Checker.UnsafeFast.Acceleration.Literal.Generate

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open Acceleration (Signature Native)
open Acceleration.Nat (Language Booleans Kind)

variable {F : FEnv} {p q pos : Nat}

def NatSpec.language (h : NatSpec F p) : Language (presentation F) where
  toSyntax := modelSyntax F
  head := Model.head (F := F) (p := p) (sig := .inductive Nat.sig) (by
    have ⟨_, hd⟩ := h.sig
    exact ⟨_, hd, rfl⟩)
  nat := ⟨FExpr.nat p, fun _ => FExpr.Denotes.nat (by apply Sigs.At.lookup)⟩
  zero := ⟨FExpr.zero p, fun _ => FExpr.Denotes.zero (by apply Sigs.At.lookup)⟩
  succ a := ⟨FExpr.succ p a.val, fun w => FExpr.Denotes.succ (by apply Sigs.At.lookup)
    (a.property w)⟩
  lit k := ⟨FExpr.natLit p k, fun _ => FExpr.Denotes.natLit (by apply Sigs.At.lookup)⟩

def booleans (h : ∃ I, F[q]? = some (.inductive Bool.sig I)) : Booleans (presentation F) where
  head := Model.head (F := F) (p := q) (sig := .inductive Bool.sig) (by
    have ⟨_, hd⟩ := h
    exact ⟨_, hd, rfl⟩)
  bool := ⟨FExpr.bool q, fun _ => FExpr.Denotes.boolType (by apply Sigs.At.lookup)⟩
  lit b := ⟨FExpr.boolLit q b, fun _ => FExpr.Denotes.boolLit (by apply Sigs.At.lookup) b⟩

namespace Arithmetic

@[instance_reducible] def signature {α : Type} : Signature Kind α → Signature Literal α
  | .result .nat => .result inferInstance
  | .result .bool => .result inferInstance
  | .arg .nat s => .arg inferInstance (signature s)
  | .arg .bool s => .arg inferInstance (signature s)

def guard {α : Type} : (s : Signature Kind α) → s.Guard → (signature s).Guard
  | .result .nat | .result .bool => id
  | .arg .nat s | .arg .bool s => fun g x => guard s (g x)

abbrev Boolean (F : FEnv) := {q : Nat // ∃ I, F[q]? = some (.inductive Bool.sig I)}

def boolean (b : Option (Boolean F)) := b.map fun q => booleans q.property

variable (hn : NatSpec F p) (b : Option (Boolean F))

structure Layout {α : Type} (s : Signature Kind α) where
  positions : (signature s).Layout Nat
  valid : Valid F (signature s) positions
  spec : ∀ (w : Model F) (fe : FExpr) (e : Expr w.ζ 0 0), FExpr.Denotes w.env 0 fe e →
    ∀ g, (signature s).Simulates encoding FExpr.app (Result w.env) positions fe g ↔
    s.Simulates Acceleration.Nat.encoding
      (Acceleration.Nat.applyValue (hn.language.head w) ((boolean b).map (·.head w)))
      (fun _ _ => Acceleration.Nat.Result w.env (hn.language.head w) ((boolean b).map (·.head w)))
      (Acceleration.Nat.layout s) (some e) g

theorem denotes_eq {ζ : Sigs} {E : Env ζ} {a b t : FExpr} {x y u : Expr ζ 0 0}
    (ha : FExpr.Denotes E 0 a x) (hb : FExpr.Denotes E 0 b y) (ht : FExpr.Denotes E 0 t u) :
    FEq E a b t ↔ E[#t[]] ⊢ x ≡ y : u := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h⟩
    exact h₁.unique ha ▸ h₂.unique hb ▸ h₃.unique ht ▸ h
  · exact fun h => ⟨ha, hb, ht, h⟩

def compile {α : Type} : (s : Signature Kind α) → Option (Layout hn b s)
  | .result .nat => some ⟨p, .result hn.sig, by
      intro w fe e he x
      have hη := Sigs.lookup_position (hn.language.head w)
      exact denotes_eq he (.natLit hη) (.nat hη)⟩
  | .result .bool => do
    let ⟨q, hq⟩ ← b.attach
    pure ⟨q.val, .result q.property, by
      intro w fe e he x
      have hβ := Sigs.lookup_position ((booleans q.property).head w)
      have h := denotes_eq he (.boolLit hβ x) (.boolType hβ)
      rw [hq]
      simpa [Signature.Simulates, Acceleration.Nat.Result, Acceleration.Nat.encoding, boolean,
        encoding, Result] using! h⟩
  | .arg .nat s => do
    let t ← compile s
    pure ⟨(p, t.positions), .arg hn.sig t.valid, by
      intro w fe e he g
      have hη := Sigs.lookup_position (hn.language.head w)
      exact forall_congr' fun x => t.spec w _ _ (.app he (.natLit hη)) (g x)⟩
  | .arg .bool s => do
    let ⟨q, hq⟩ ← b.attach
    let t ← compile s
    pure ⟨(q.val, t.positions), .arg q.property t.valid, by
      intro w fe e he g
      have hβ := Sigs.lookup_position ((booleans q.property).head w)
      apply forall_congr'
      intro x
      have e' := t.spec w _ _ (.app he (.boolLit hβ x)) (g x)
      subst b
      exact e'⟩

end Arithmetic

end Metalean.Checker.UnsafeFast

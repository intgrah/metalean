/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.CheckInductive
public import Metalean.Checker.UnsafeFast.Translate

@[expose] public section

namespace Metalean.Checker.UnsafeFast

namespace FEq

variable {ζ : Sigs} {E : Env ζ}

def fctor : FCtor Eq.sig 0 0 where
  ordinary := #v[]
  positive := #v[]
  targetIndices := #v[.fvar 1]

def raw : FInductive Eq.sig where
  params := #v[.sort (.param 0), .fvar 0]
  inputs := nofun
  inputLevels := #v[]
  indices _ := #v[.fvar 0]
  level := .zero
  ctor := fun ⟨0, _⟩ ⟨0, _⟩ => fctor

theorem denotes_ctor : FCtor.Denotes E fctor Eq.ctorDecl where
  ordinary f := f.elim0
  positive f := f.elim0
  targetIndices := ⟨rfl, fun ⟨0, _⟩ => .fvar (by decide)⟩

theorem denotes : FInductive.Denotes E raw Eq.block where
  params :=
    (FCtx.Denotes.nil.snoc (.sort (.param (by decide)))).snoc (.fvar (by decide))
  inputs := nofun
  inputLevels := nofun
  indices := fun ⟨0, _⟩ => .snoc .nil (.fvar (by decide))
  level := ⟨.zero, .zero, rfl⟩
  ctors := fun ⟨0, _⟩ ⟨0, _⟩ => denotes_ctor

end FEq

variable (F : FEnv) (hints : PArray Export.Hints) (accel : Accel F)

def EntryWFSpec (fe : FEntry) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃entry : Entry ζ fe.sig⦄,
  FEnv.Denotes F E →
  E ⊢ ok →
  FEntry.Denotes E fe entry →
  E ⊢ entry entry

def checkAxiom (nlevels : Nat) (ft : FExpr) :
    CheckM F nlevels (PLift (EntryWFSpec F (.axiom nlevels ft))) := do
  let ⟨_, ht⟩ ← inferSortedLevel F nlevels hints accel #[] ft
  pure ⟨fun {_ _ _} hF hE (.axiom ht') =>
    have hS := Sem.nil (ℓ := nlevels) hF hE
    have ⟨_, .sort _, hty⟩ := ht hS ht'
    .axiom ⟨_, hty⟩⟩

def checkDef (nlevels : Nat) (ft v : FExpr) :
    CheckM F nlevels (PLift (EntryWFSpec F (.def nlevels ft v))) := do
  let ⟨hv⟩ ← checkTyped F nlevels hints accel #[] v ft
  pure ⟨fun {_ _ _} hF hE (.def ht' hv') =>
    have hS := Sem.nil (ℓ := nlevels) hF hE
    have hty := hv hS hv' ht'
    .def hty.regular hty⟩

def checkOpaque (nlevels : Nat) (ft : FExpr) (v : Witnessed F nlevels 0 0) (requireProp : Bool) :
    CheckM F nlevels (PLift (EntryWFSpec F (.opaque nlevels ft))) := do
  let ⟨l, ht⟩ ← inferSortedLevel F nlevels hints accel #[] ft
  if requireProp && !l.alwaysZero then failure
  let ⟨hc⟩ ← checkValue F nlevels hints accel #[] 0 le_rfl v.val ft
  have hv := TypedSpec.ofCheck ht hc
  pure ⟨fun {_ _ _} hF hE (.opaque ht') =>
    have hS := Sem.nil (ℓ := nlevels) hF hE
    have ⟨_, hv'⟩ := v.property hF
    have hty := hv hS hv' ht'
    .opaque hty hty.regular⟩

def checkQuot (eqPos : Nat) :
    Option (PLift (EntryWF F (.init_quot eqPos)) × PLift (EntryWFSpec F (.init_quot eqPos))) := do
  let ⟨hfe⟩ ← guardProof (F[eqPos]? = some (.inductive Eq.sig FEq.raw))
  let hex : EntryWF F (.init_quot eqPos) := fun {_ _} hF =>
    have ⟨η, hη, _⟩ := hF.inductive hfe
    ⟨.init_quot η, .quot hη⟩
  pure ⟨⟨hex⟩, ⟨fun {_ _ _} hF _ (.quot hη) => by
    have ⟨_, hη', hI⟩ := hF.inductive hfe
    cases Sigs.lookup_head_eq hη' hη
    exact .quot (hI.unique FEq.denotes)⟩⟩

def checkInductiveEntry (ι : IndSig) (I : FInductive ι) :
    CheckM F ι.nlevels (PLift (EntryWFSpec F (.inductive ι I))) := do
  let ⟨h⟩ ← checkInductive F hints accel ι I
  pure ⟨fun {_ E _} hF hE hd => by
    obtain ⟨I', hI', rfl⟩ := hd.inductive_inv
    exact .inductive (h hF hE hI')⟩

end Metalean.Checker.UnsafeFast

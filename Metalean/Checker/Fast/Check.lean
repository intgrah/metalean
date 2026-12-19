/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.CheckInductive
public import Metalean.Checker.Fast.Translate

@[expose] public section

namespace Metalean.Checker.Fast

namespace FEq

variable {ζ : Sigs} {E : Env ζ}

def fctor : FCtor where
  ordinary := #[]
  recursive := #[]
  targetIndices := #[.fvar 1]

def raw : FInductive where
  params := #[.sort (.param 0), .fvar 0]
  inputs := #[]
  inputLevels := #[]
  indices := #[#[.fvar 0]]
  level := .zero
  ctors := #[#[fctor]]

theorem denotes_ctor : FCtor.Denotes E fctor Eq.ctorDecl where
  ordinarySize := rfl
  ordinary f := f.elim0
  recursiveSize := rfl
  recursive f := f.elim0
  targetIndices := ⟨rfl, fun ⟨0, _⟩ => .fvar (by decide)⟩

theorem denotes : FInductive.Denotes E raw Eq.block where
  params :=
    (FCtx.Denotes.nil.snoc (.sort (.param (by decide)))).snoc (.fvar (by decide))
  inputsSize := rfl
  inputs := nofun
  inputLevelsSize := rfl
  inputLevels := nofun
  indicesSize := rfl
  indices := fun ⟨0, _⟩ => .snoc .nil (.fvar (by decide))
  level := ⟨.zero, .zero, rfl⟩
  ctorsSize := rfl
  ctorsRow := fun ⟨0, _⟩ => rfl
  ctors := fun ⟨0, _⟩ ⟨0, _⟩ => denotes_ctor

end FEq

variable (F : FEnv) (hints : PArray Export.Hints) (accel : Accel F)

def EntryWFSpec (fe : FEntry) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃entry : Entry ζ fe.sig⦄,
  FEnv.Denotes F E →
  EnvWF E →
  FEntry.Denotes E fe entry →
  Metalean.EntryWF E entry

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
  let ⟨hc⟩ ← checkAgainst F nlevels hints accel #[] v.val ft
  have hv := TypedSpec.ofCheck ht hc
  pure ⟨fun {_ _ _} hF hE (.opaque ht') =>
    have hS := Sem.nil (ℓ := nlevels) hF hE
    have ⟨_, hv'⟩ := v.property hF
    have hty := hv hS hv' ht'
    .opaque hty hty.regular⟩

def checkQuot (eqPos : Nat) :
    Option (PLift (EntryWF F (.init_quot eqPos)) × PLift (EntryWFSpec F (.init_quot eqPos))) :=
  match hfe : F[eqPos]? with
  | some (.inductive ι I) => do
    let ⟨hι⟩ ← guardProof (ι = Eq.sig)
    let ⟨hI⟩ ← guardProof (I.toFInductive = FEq.raw)
    let hex : EntryWF F (.init_quot eqPos) := fun {_ _} hF => by
      obtain rfl : ι = Eq.sig := hι
      have ⟨η, hη, _⟩ := hF.get hfe
      exact ⟨.quot η, .quot hη⟩
    pure ⟨⟨hex⟩, ⟨fun {ζ E _} hF _ hd => by
      obtain rfl : ι = Eq.sig := hι
      have .quot (η := η) hη := hd
      have ⟨η', hη', hden⟩ := hF.get hfe
      have hη'' : ζ.lookup eqPos = some ⟨Sig.inductive Eq.sig, η'⟩ := hη'
      obtain rfl : η' = η := Sigs.lookup_head_eq hη'' hη
      have ⟨I', hI', hentry'⟩ := hden.inductive_inv
      have hentry'' : E.get (sig := Sig.inductive Eq.sig) η' = Entry.inductive I' := hentry'
      refine .quot ?_
      rw [hentry'']
      rw [hI] at hI'
      exact hI'.unique FEq.denotes⟩⟩
  | _ => failure

def checkInductiveEntry (ι : IndSig) (I : FBlock ι) :
    CheckM F ι.nlevels (PLift (EntryWFSpec F (.inductive ι I))) := do
  let ⟨h⟩ ← checkInductive F hints accel ι I
  pure ⟨fun {_ E _} hF hE hd => by
    obtain ⟨I', hI', rfl⟩ := hd.inductive_inv
    exact .inductive (h hF hE hI')⟩

end Metalean.Checker.Fast

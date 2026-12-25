/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Instantiate
public import Metalean.Checker.Export.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}

namespace FExpr

def relType (α : FExpr) : FExpr :=
  .forallE α (.forallE α (.sort .zero))

def eqApp (eqPos : Nat) (l : FLevel) (α fe₁ fe₂ : FExpr) : FExpr :=
  .ind eqPos 0 #[l] #[α, fe₁] #[] #[fe₂]

def compatType (eqPos : Nat) (l : FLevel) (α r β ff : FExpr) : FExpr :=
  .forallE α (.forallE α (.forallE (.appList r [.bvar 1, .bvar 0])
    (eqApp eqPos l β (.app ff (.bvar 2)) (.app ff (.bvar 1)))))

def quotMotiveType (pos : Nat) (l : FLevel) (α r : FExpr) : FExpr :=
  .forallE (.quot pos l α r) (.sort .zero)

def quotMinorType (pos : Nat) (l : FLevel) (α r β : FExpr) : FExpr :=
  .forallE α (.app β (.quotMk pos l α r (.bvar 0)))

def quotTerm (pos eqPos : Nat) : Export.QuotKind → List FLevel → Option FExpr
  | .type, [u] =>
    pure (lamTele 0 #[.sort u, relType (.fvar 0)] (.quot pos u (.fvar 0) (.fvar 1)))
  | .ctor, [u] =>
    pure (lamTele 0 #[.sort u, relType (.fvar 0), .fvar 0]
      (.quotMk pos u (.fvar 0) (.fvar 1) (.fvar 2)))
  | .lift, [u, v] =>
    pure (lamTele 0
      #[.sort u, relType (.fvar 0), .sort v, .forallE (.fvar 0) (.fvar 2),
        compatType eqPos v (.fvar 0) (.fvar 1) (.fvar 2) (.fvar 3),
        .quot pos u (.fvar 0) (.fvar 1)]
      (.quotLift pos u v (.fvar 0) (.fvar 1) (.fvar 2) (.fvar 3) (.fvar 4) (.fvar 5)))
  | .ind, [u] =>
    pure (lamTele 0
      #[.sort u, relType (.fvar 0), quotMotiveType pos u (.fvar 0) (.fvar 1),
        quotMinorType pos u (.fvar 0) (.fvar 1) (.fvar 2), .quot pos u (.fvar 0) (.fvar 1)]
      (.quotInd pos u (.fvar 0) (.fvar 1) (.fvar 2) (.fvar 3) (.fvar 4)))
  | _, _ => none

end FExpr

theorem FExpr.Denotes.relType {α : FExpr} {α' : Expr ζ ℓ n} :
    FExpr.Denotes E 0 α α' →
    FExpr.Denotes E 0 (FExpr.relType α) (Quot.relType α') := fun hα =>
  .forallE hα (.forallE hα.wkOpen (.sort .zero))

theorem FExpr.Denotes.eqApp {k eqPos : Nat} {ηeq : Head ζ (.inductive Eq.sig)}
    (hη : ζ.lookup eqPos = some ⟨.inductive Eq.sig, ηeq⟩) {l : FLevel} {l' : RawLevel ℓ}
    {α fe₁ fe₂ : FExpr} {α' e₁ e₂ : Expr ζ ℓ n} :
    FLevel.Denotes l l' →
    FExpr.Denotes E k α α' →
    FExpr.Denotes E k fe₁ e₁ →
    FExpr.Denotes E k fe₂ e₂ →
    FExpr.Denotes E k (FExpr.eqApp eqPos l α fe₁ fe₂) (Quot.eqApp ηeq ⟦l'⟧ α' e₁ e₂) :=
  fun hl hα he₁ he₂ => by
    rw [Quot.eqApp, show (![⟦l'⟧] : Fin 1 → Level ℓ) =
      (⟦![l'] ·⟧) from funext (Fin.cases rfl nofun)]
    exact .ind rfl rfl rfl rfl hη rfl (fun ⟨0, _⟩ => hl) (fun | ⟨0, _⟩ => hα | ⟨1, _⟩ => he₁)
      nofun nofun (fun ⟨0, _⟩ => he₂)

theorem FExpr.Denotes.compatType {eqPos : Nat} {ηeq : Head ζ (.inductive Eq.sig)}
    (hη : ζ.lookup eqPos = some ⟨.inductive Eq.sig, ηeq⟩) {l : FLevel} {l' : RawLevel ℓ}
    {α r β ff : FExpr} {α' r' β' f : Expr ζ ℓ n} :
    FLevel.Denotes l l' →
    FExpr.Denotes E 0 α α' →
    FExpr.Denotes E 0 r r' →
    FExpr.Denotes E 0 β β' →
    FExpr.Denotes E 0 ff f →
    FExpr.Denotes E 0 (FExpr.compatType eqPos l α r β ff) (Quot.compatType ηeq ⟦l'⟧ α' r' β' f) :=
      by
  intro hl hα hr hβ hf
  refine .forallE hα (.forallE hα.wkOpen (.forallE ?_ ?_)) <;>
    denote [FExpr.Denotes.eqApp hη hl, hr.wkNOpen 2, hβ.wkNOpen 3, hf.wkNOpen 3,
      Nat.zero_lt_succ, Nat.succ_lt_succ]

theorem FExpr.Denotes.quotMotiveType {pos : Nat} {η : Head ζ .init_quot}
    (hη : ζ.lookup pos = some ⟨.init_quot, η⟩) {l : FLevel} {l' : RawLevel ℓ} {α r : FExpr}
    {α' r' : Expr ζ ℓ n} :
    FLevel.Denotes l l' →
    FExpr.Denotes E 0 α α' →
    FExpr.Denotes E 0 r r' →
    FExpr.Denotes E 0 (FExpr.quotMotiveType pos l α r) (Quot.motiveType η ⟦l'⟧ α' r') :=
  fun hl hα hr => .forallE (.quot hη hl hα hr) (.sort .zero)

theorem FExpr.Denotes.quotMinorType {pos : Nat} {η : Head ζ .init_quot}
    (hη : ζ.lookup pos = some ⟨.init_quot, η⟩) {l : FLevel} {l' : RawLevel ℓ} {α r β : FExpr}
    {α' r' β' : Expr ζ ℓ n} :
    FLevel.Denotes l l' →
    FExpr.Denotes E 0 α α' →
    FExpr.Denotes E 0 r r' →
    FExpr.Denotes E 0 β β' →
    FExpr.Denotes E 0 (FExpr.quotMinorType pos l α r β) (Quot.minorType η ⟦l'⟧ α' r' β') := by
  intro hl hα hr hβ
  denote [FExpr.Denotes.wkOpen, Nat.zero_lt_succ]

end Metalean.Checker.UnsafeFast

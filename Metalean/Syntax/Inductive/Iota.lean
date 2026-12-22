/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Fin
public import Metalean.Syntax.Inductive.Ctor
public import Metalean.Syntax.Inductive.Recursor

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n m k : Nat} {ι : IndSig}

namespace CtorSig

variable (χ : CtorSig)

def liftCaseSubst (σ : Subst ζ ℓ m n) :
    Subst ζ ℓ (m + χ.nfields + 2 * χ.nposFields) (n + χ.nfields + 2 * χ.nposFields) :=
  (σ.liftN χ.nfields).liftN (2 * χ.nposFields)

def caseSubst (fs : Subst ζ ℓ χ.nfields n) (xs ihs : Subst ζ ℓ χ.nposFields n) :
    Subst ζ ℓ (n + χ.nfields + 2 * χ.nposFields) n :=
  Fin.append (Fin.append Subst.id fs) (Fin.interleave xs ihs)

def caseOrdinary : Subst ζ ℓ χ.nfields (n + χ.nfields + 2 * χ.nposFields) :=
  Expr.boundVars n χ.nfields (2 * χ.nposFields)

def casePositive : Subst ζ ℓ χ.nposFields (n + χ.nfields + 2 * χ.nposFields) :=
  fun j => .var (Fin.natAdd (n + χ.nfields) (⟨2 * j.val, by omega⟩ : Fin (2 * χ.nposFields)))

end CtorSig

namespace Lifting

def tele : {k : Nat} → (Fin k → Lifting ζ ℓ n) → Ctx ζ ℓ n (n + 2 * k)
  | 0 => fun _ => .nil
  | k + 1 => fun as =>
    let a := (as (Fin.last k)).subst (Subst.wkN (2 * k))
    ((tele fun j : Fin k => as j.castSucc).snoc a.type).snoc a.predicate

end Lifting

def IndArgs.posField (a : IndArgs ζ ℓ n ι) (E : Env ζ) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    PosField ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j) :=
  let fd := ((E.get a.head).block.ctors s c).positive j
  fd{a.levels}.subst (a.params.liftN _)

theorem IndArgs.posField_type (a : IndArgs ζ ℓ n ι) (E : Env ζ) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    (a.posField E s c j).type (a.subst (Subst.wkN _)) =
      ((E.get a.head).block.ctors s c).positiveFieldExpr
        (a.subst (Subst.wkN _)) (Expr.boundVars n (ι.ctors s c).nfields 0) j := by
  rw [posField, Subst.liftN_eq_append]
  rfl

theorem IndArgs.fieldTele_eq (a : IndArgs ζ ℓ n ι) (E : Env ζ) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) :
    ((E.get a.head).block.ctors s c).fieldTele a =
      ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params ++
        Ctx.ofTypes fun j => (a.posField E s c j).type (a.subst (Subst.wkN _)) := by
  simp [Ctor.fieldTele, Ctor.positiveFieldTeleAux, posField_type]

namespace Eliminator

variable (E : Env ζ) (F : Eliminator ζ ℓ n ι)
  (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

def field (j : Fin (ι.ctors s c).nposFields) :
    Lifting ζ ℓ (n + (ι.ctors s c).nfields) :=
  (F.args.posField E s c j).interpret E (F.subst (Subst.wkN _)) (F.choices s c j)

theorem field_type {E : Env ζ} (F : Eliminator ζ ℓ n ι) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (j : Fin (ι.ctors s c).nposFields) :
    (F.field E s c j).type =
      ((E.get F.args.head).block.ctors s c).positiveFieldExpr
        (F.args.subst (Subst.wkN _)) (Expr.boundVars n (ι.ctors s c).nfields 0) j := by
  rw [field, PosField.interpret_type]
  exact F.args.posField_type E s c j

def targetIndices (fs : Subst ζ ℓ (ι.ctors s c).nfields n) : Subst ζ ℓ (ι.nindices s) n :=
  ((E.get F.args.head).block.ctors s c).targetIndex F.args.levels F.args.params fs

variable (fs : Subst ζ ℓ (ι.ctors s c).nfields n)
  (xs : Subst ζ ℓ (ι.ctors s c).nposFields n)

def iotaType : Expr ζ ℓ n :=
  Inductive.motiveResult (F.motive s) (F.targetIndices E s c fs) (F.args.ctor s c fs xs)

def iotaLhs : Expr ζ ℓ n :=
  F.apply s (F.targetIndices E s c fs) (F.args.ctor s c fs xs)

def iotaIH (j : Fin (ι.ctors s c).nposFields) : Expr ζ ℓ n :=
  let a := (F.field E s c j).subst (Fin.append Subst.id fs)
  a.value.inst (xs j)

def iotaRhs : Expr ζ ℓ n :=
  ((F.minor s c).apps fs).apps (Fin.interleave xs (F.iotaIH E s c fs xs))

def caseTele : Ctx ζ ℓ n (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nposFields) :=
  let ctor := (E.get F.args.head).block.ctors s c
  ctor.ordinaryFieldTele F.args.levels F.args.params ++ Lifting.tele (F.field E s c)

def caseType : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nposFields) :=
  let χ := ι.ctors s c
  let G := F.subst ((Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nposFields)))
  G.iotaType E s c χ.caseOrdinary χ.casePositive

def caseFnType : Expr ζ ℓ n :=
  (F.caseTele E s c).pi (F.caseType E s c)

end Eliminator

end Metalean

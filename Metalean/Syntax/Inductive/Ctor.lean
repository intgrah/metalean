/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.RecField

@[expose] public section

namespace Metalean

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n nparams nsorts : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {χ : CtorSig ι.nsorts}
  (ctor : Ctor ζ₁ ι s χ)
  (pre : Sigs.Prefix ζ₁ ζ₂)
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (ls' : Param ℓ → Level ℓ')

namespace CtorSig

def fieldParams {ι : IndSig} (χ : CtorSig ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Fin ι.nparams → Expr ζ₁ ℓ (n + χ.nfields + χ.nrecFields) :=
  fun i => ((ps i).wkN χ.nfields).wkN χ.nrecFields

def fieldOrdinary (χ : CtorSig nsorts) :
    Fin χ.nfields → Expr ζ₁ ℓ (n + χ.nfields + χ.nrecFields) :=
  fun f => (Expr.var (f.natAdd n)).wkN χ.nrecFields

def fieldRecursive (χ : CtorSig nsorts) :
    Fin χ.nrecFields → Expr ζ₁ ℓ (n + χ.nfields + χ.nrecFields) :=
  fun f => .var (f.natAdd (n + χ.nfields))

@[simp] theorem fieldParams_map {ι : IndSig} (χ : CtorSig ι.nsorts)
    (pre : Sigs.Prefix ζ₁ ζ₂) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (i : Fin ι.nparams) :
    (χ.fieldParams ps i).map pre =
      χ.fieldParams (fun i => (ps i).map pre) i := by
  simp [fieldParams]

@[simp] theorem fieldOrdinary_map (χ : CtorSig nsorts)
    (pre : Sigs.Prefix ζ₁ ζ₂) (i : Fin χ.nfields) :
    (χ.fieldOrdinary (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i).map pre =
      χ.fieldOrdinary i := by
  simp! [fieldOrdinary]

@[simp] theorem fieldRecursive_map (χ : CtorSig nsorts)
    (pre : Sigs.Prefix ζ₁ ζ₂) (i : Fin χ.nrecFields) :
    (χ.fieldRecursive (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i).map pre =
      χ.fieldRecursive i := by
  simp! [fieldRecursive]

@[simp] theorem fieldParams_instL {ι : IndSig} (χ : CtorSig ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (i : Fin ι.nparams) :
    (χ.fieldParams ps i){ls'} = χ.fieldParams ps{ls'} i := by
  simp [fieldParams]

@[simp] theorem fieldOrdinary_instL (χ : CtorSig nsorts)
    (i : Fin χ.nfields) :
    (χ.fieldOrdinary (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i){ls'} =
      χ.fieldOrdinary i := by
  simp [fieldOrdinary]

@[simp] theorem fieldRecursive_instL (χ : CtorSig nsorts)
    (i : Fin χ.nrecFields) :
    (χ.fieldRecursive (ζ₁ := ζ₁) (ℓ := ℓ) (n := n) i){ls'} =
      χ.fieldRecursive i := by
  simp! [fieldRecursive]

@[simp] theorem targetSubst_boundVars {ι : IndSig}
    (χ : CtorSig ι.nsorts) :
    Fin.append
        (fun param => (.var (param.castLE (Nat.le_add_right _ _)) :
          Expr ζ₁ ℓ (ι.nparams + χ.nfields)))
        (Expr.boundVars ι.nparams χ.nfields 0) =
      Subst.id := by
  funext v
  cases v using Fin.addCases with
  | left param => simp; rfl
  | right f => simp; rfl

theorem fieldParams_vars {ι : IndSig}
    (χ : CtorSig ι.nsorts) :
    χ.fieldParams (fun i => (.var i : Expr ζ₁ ℓ ι.nparams)) =
      fun param => (.var (param.castLE (by omega)) :
        Expr ζ₁ ℓ (ι.nparams + χ.nfields + χ.nrecFields)) := by
  funext param
  unfold fieldParams
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename]
  rfl

theorem targetSubst_fields {ι : IndSig} (χ : CtorSig ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Fin.append (χ.fieldParams ps) χ.fieldOrdinary =
      Subst.rename (Ren.wkN χ.nrecFields)
        (Fin.append (fun i => (ps i).wkN χ.nfields) (Expr.boundVars n χ.nfields 0)) := by
  funext v
  cases v using Fin.addCases with
  | left param =>
    simpa [fieldParams, Subst.rename] using Expr.wkN_eq_rename _ _
  | right f =>
    simp [Subst.rename]
    exact Expr.wkN_eq_rename _ _

end CtorSig

namespace Ctor

def fieldType (f : Fin χ.nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  (ctor.ordinary f).type{ls}.subst (Fin.append ps previous)

@[simp] theorem fieldType_map (f : Fin χ.nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (ctor.fieldType ls ps f previous).map pre =
      (ctor.map pre).fieldType ls (fun i => (ps i).map pre) f fun i => (previous i).map pre := by
  simp [fieldType, map, Field.map]

@[simp] theorem fieldType_instL (f : Fin χ.nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (ctor.fieldType ls ps f previous){ls'} = ctor.fieldType ls{ls'} ps{ls'} f previous{ls'} := by
  simp [fieldType, InstLevel.inst_tuple, Fin.append_comp]

def ordinaryFieldExpr (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (f : Fin χ.nfields) : Expr ζ₁ ℓ n :=
  ctor.fieldType ls ps f fun prior => fds (prior.castLE f.isLt.le)

def recursiveFieldExpr
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nrecFields) : Expr ζ₁ ℓ n :=
  (ctor.recursive field).instantiatedType η ls ps (Fin.append ps fds)

@[simp] theorem ordinaryFieldExpr_map
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nfields) :
    (ctor.ordinaryFieldExpr ls ps fds field).map pre =
      (ctor.map pre).ordinaryFieldExpr ls
        (fun i => (ps i).map pre)
        (fun i => (fds i).map pre) field :=
  ctor.fieldType_map pre ls ps field _

@[simp] theorem recursiveFieldExpr_map
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nrecFields) :
    (ctor.recursiveFieldExpr η ls ps fds field).map pre =
      (ctor.map pre).recursiveFieldExpr (η.map pre) ls
        (fun i => (ps i).map pre)
        (fun i => (fds i).map pre) field := by
  simp [recursiveFieldExpr, map]

@[simp] theorem ordinaryFieldExpr_instL
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nfields) :
    (ctor.ordinaryFieldExpr ls ps fds field){ls'} =
      ctor.ordinaryFieldExpr ls{ls'} ps{ls'} fds{ls'} field :=
  ctor.fieldType_instL ls ps ls' field _

@[simp] theorem recursiveFieldExpr_instL
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nrecFields) :
    (ctor.recursiveFieldExpr η ls ps fds field){ls'} =
      ctor.recursiveFieldExpr η ls{ls'} ps{ls'} fds{ls'} field := by
  simp [recursiveFieldExpr]

theorem recursiveFieldExpr_eq
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nrecFields) :
    ctor.recursiveFieldExpr η ls ps fds field =
      Ctx.pi
        (.ind η (χ.recursiveTarget field) ls
          (fun i => (ps i).wkN (χ.recursiveArity field))
          ((ctor.recursive field).instantiatedIndices ls
            (Fin.append ps fds)))
        ((ctor.recursive field).instantiatedTelescope ls
          (Fin.append ps fds)) :=
  rfl

theorem recursiveFieldExpr_eq_ind
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (field : Fin χ.nrecFields)
    (h : χ.recursiveArity field = 0) :
    ∃ is : Fin (ι.nindices (χ.recursiveTarget field)) → Expr ζ₁ ℓ n,
      ctor.recursiveFieldExpr η ls ps fds field =
        .ind η (χ.recursiveTarget field) ls ps is :=
  (ctor.recursive field).instantiatedType_of_arity_eq_zero h η ls ps _

def targetIndex
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (i : Fin (ι.nindices s)) : Expr ζ₁ ℓ n :=
  (ctor.targetIndices i){ls}.subst (Fin.append ps fds)

@[simp] theorem targetIndex_map
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (i : Fin (ι.nindices s)) :
    (ctor.targetIndex ls ps fds i).map pre =
      (ctor.map pre).targetIndex ls
        (fun i => (ps i).map pre)
        (fun i => (fds i).map pre) i := by
  simp [targetIndex, map]

@[simp] theorem targetIndex_instL
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (i : Fin (ι.nindices s)) :
    (ctor.targetIndex ls ps fds i){ls'} =
      ctor.targetIndex ls{ls'} ps{ls'} fds{ls'} i := by
  simp [targetIndex]

@[simp] theorem targetIndex_tuple_instL
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n) :
    (ctor.targetIndex ls ps fds){ls'} =
      ctor.targetIndex ls{ls'} ps{ls'} fds{ls'} := by
  funext i
  simp

def ordinaryFieldTeleAux
    (_η : Head ζ₁ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (count : Nat) (hcount : count ≤ χ.nfields) : Ctx ζ₁ ℓ n (n + count) :=
  Ctx.substN ps count ((ctor.ordinaryTeleAux count hcount){ls})

def ordinaryFieldTele : Ctx ζ₁ ℓ n (n + χ.nfields) :=
  ordinaryFieldTeleAux ctor η ls ps χ.nfields le_rfl

@[simp] theorem ordinaryFieldTeleAux_entry
    (count : Nat) (hcount : count ≤ χ.nfields) (f : Fin count) :
    Ctx.entry (p := n + f.val)
        (ctor.ordinaryFieldTeleAux η ls ps count hcount)
        (by omega) (by omega) =
      (ctor.ordinary (f.castLE hcount)).type{ls}.subst
        (Subst.liftN ps f.val) := by
  simp [ordinaryFieldTeleAux, ordinaryTeleAux, Ctx.ofEntries_substN]

def recursiveFieldTeleAux (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (count : Nat) (hcount : count ≤ χ.nrecFields) : Ctx ζ₁ ℓ n (n + count) :=
  Ctx.ofTypes fun f : Fin count =>
    (ctor.recursive (f.castLE hcount)).instantiatedType η ls ps (Fin.append ps fds)

abbrev recursiveFieldTele
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n) :
    Ctx ζ₁ ℓ n (n + χ.nrecFields) :=
  ctor.recursiveFieldTeleAux η ls ps fds χ.nrecFields le_rfl

def fieldTele
    (stop : Fin (χ.nrecFields + 1) := ⟨χ.nrecFields, Nat.lt_succ_self _⟩) :
    Ctx ζ₁ ℓ n (n + χ.nfields + stop.val) :=
  ctor.ordinaryFieldTele η ls ps ++ ctor.recursiveFieldTeleAux
    η ls (fun i => (ps i).wkN χ.nfields) (Expr.boundVars n χ.nfields 0)
    stop.val (Nat.le_of_lt_succ stop.isLt)

@[simp] theorem ordinaryFieldTeleAux_map (count : Nat)
    (hcount : count ≤ χ.nfields) :
    (ctor.ordinaryFieldTeleAux η ls ps count hcount).map pre =
      (ctor.map pre).ordinaryFieldTeleAux (η.map pre) ls
        (fun i => (ps i).map pre) count hcount :=
  (Ctx.map_substN pre ps count _).trans
    (congrArg (Ctx.substN _ _) ((Ctx.map_instL pre ls _).trans
      (congrArg (·{ls}) (ordinaryTeleAux_map pre ctor count hcount))))

@[simp] theorem ordinaryFieldTele_map :
    (ctor.ordinaryFieldTele η ls ps).map pre =
      (ctor.map pre).ordinaryFieldTele (η.map pre) ls
        fun i => (ps i).map pre :=
  ctor.ordinaryFieldTeleAux_map pre η ls ps _ _

@[simp] theorem recursiveFieldTeleAux_map
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n) (count : Nat)
    (hcount : count ≤ χ.nrecFields) :
    (ctor.recursiveFieldTeleAux η ls ps fds count hcount).map pre =
      (ctor.map pre).recursiveFieldTeleAux (η.map pre) ls
        (fun i => (ps i).map pre)
        (fun i => (fds i).map pre) count hcount := by
  refine (Ctx.ofTypes_map _ pre).trans ?_
  simp [recursiveFieldTeleAux, map]

@[simp] theorem fieldTele_map
    (stop : Fin (χ.nrecFields + 1) := ⟨χ.nrecFields, Nat.lt_succ_self _⟩) :
    (ctor.fieldTele η ls ps stop).map pre =
      (ctor.map pre).fieldTele (η.map pre) ls
        (fun i => (ps i).map pre) stop :=
  (Ctx.map_append pre _ _).trans
    (congrArg₂ Tele.append
      (ctor.ordinaryFieldTele_map pre η ls ps)
      ((ctor.recursiveFieldTeleAux_map pre η ls _ _ _ _).trans (by simp)))

@[simp] theorem ordinaryFieldTeleAux_instL
    (count : Nat) (hcount : count ≤ χ.nfields) :
    (ctor.ordinaryFieldTeleAux η ls ps count hcount){ls'} =
      ctor.ordinaryFieldTeleAux η ls{ls'} ps{ls'} count hcount := by
  simp [ordinaryFieldTeleAux]

@[simp] theorem ordinaryFieldTele_instL :
    (ctor.ordinaryFieldTele η ls ps){ls'} =
      ctor.ordinaryFieldTele η ls{ls'} ps{ls'} :=
  ctor.ordinaryFieldTeleAux_instL η ls ps ls' _ _

@[simp] theorem recursiveFieldTeleAux_instL
    (fds : Fin χ.nfields → Expr ζ₁ ℓ n)
    (count : Nat) (hcount : count ≤ χ.nrecFields) :
    (ctor.recursiveFieldTeleAux η ls ps fds count hcount){ls'} =
      ctor.recursiveFieldTeleAux η ls{ls'} ps{ls'} fds{ls'} count hcount := by
  simp [recursiveFieldTeleAux, InstLevel.inst_tuple, Fin.append_comp]

@[simp] theorem fieldTele_instL
    (stop : Fin (χ.nrecFields + 1) := ⟨χ.nrecFields, Nat.lt_succ_self _⟩) :
    (ctor.fieldTele η ls ps stop){ls'} =
      ctor.fieldTele η ls{ls'} ps{ls'} stop := by
  simp [fieldTele, InstLevel.inst_tuple]
  congr 1

theorem targetIndex_boundVars
    (i : Fin (ι.nindices s)) :
    ctor.targetIndex ls
        (fun param => (.var (param.castLE (Nat.le_add_right _ _)) :
          Expr ζ₁ ℓ (ι.nparams + χ.nfields)))
        (Expr.boundVars ι.nparams χ.nfields 0) i =
      (ctor.targetIndices i){ls} := by
  simp [targetIndex]

@[simp] theorem targetIndex_fields
    (i : Fin (ι.nindices s)) :
    ctor.targetIndex ls (χ.fieldParams ps) χ.fieldOrdinary i =
      (ctor.targetIndex ls (fun i => (ps i).wkN χ.nfields)
        (Expr.boundVars n χ.nfields 0) i).wkN χ.nrecFields := by
  rw [targetIndex, targetIndex, CtorSig.targetSubst_fields,
    ← Expr.subst_rename, Expr.wkN_eq_rename]

theorem targetIndex_fieldVars
    (i : Fin (ι.nindices s)) :
    ctor.targetIndex ls
        (fun param => (.var (param.castLE (by omega)) :
          Expr ζ₁ ℓ (ι.nparams + χ.nfields + χ.nrecFields)))
        χ.fieldOrdinary i =
      (ctor.targetIndices i){ls}.wkN χ.nrecFields := by
  rw [← χ.fieldParams_vars, ctor.targetIndex_fields,
    Expr.vars_wkN, ctor.targetIndex_boundVars]

theorem targetType_fields :
    (Expr.ind η s ls
        (fun param => (.var (param.castLE (Nat.le_add_right _ _)) :
          Expr ζ₁ ℓ (ι.nparams + χ.nfields)))
        ctor.targetIndices{ls}).wkN
      χ.nrecFields =
      Expr.ind η s ls
        (χ.fieldParams fun param => (.var param : Expr ζ₁ ℓ ι.nparams))
        fun i => ctor.targetIndex ls
          (χ.fieldParams fun param => (.var param : Expr ζ₁ ℓ ι.nparams))
          χ.fieldOrdinary i := by
  rw [Expr.wkN_ind]
  congr 1
  · funext param
    congr 1
    rw [Expr.wkN_eq_rename]
    rfl
  · funext i
    rw [χ.fieldParams_vars]
    exact (ctor.targetIndex_fieldVars ls i).symm

end Ctor

end Metalean

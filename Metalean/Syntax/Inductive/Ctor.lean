/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.RecField

@[expose] public section

namespace Metalean

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (ctor : Ctor ζ₁ ι s c)
  (pre : Sigs.Prefix ζ₁ ζ₂)
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Subst ζ₁ ℓ ι.nparams n)
  (ls' : Param ℓ → Level ℓ')

namespace CtorSig

def fieldOrdinary (χ : CtorSig) :
    Fin χ.nfields → Expr ζ₁ ℓ (n + χ.nfields + χ.nrecFields) :=
  Expr.boundVars n χ.nfields χ.nrecFields

def fieldRecursive (χ : CtorSig) :
    Fin χ.nrecFields → Expr ζ₁ ℓ (n + χ.nfields + χ.nrecFields) :=
  Expr.boundVars (n + χ.nfields) χ.nrecFields 0

end CtorSig

namespace Ctor

variable (a : IndArgs ζ₁ ℓ n ι)

def fieldType (f : Fin (ι.ctors s c).nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  (ctor.ordinary f).type{ls}.subst (Fin.append ps previous)

@[simp] theorem fieldType_map (f : Fin (ι.ctors s c).nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (ctor.fieldType ls ps f previous).map pre =
      (ctor.map pre).fieldType ls (fun i => (ps i).map pre) f fun i => (previous i).map pre := by
  simp [fieldType, map, Field.map]

@[simp] theorem fieldType_instL (f : Fin (ι.ctors s c).nfields) (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (ctor.fieldType ls ps f previous){ls'} = ctor.fieldType ls{ls'} ps{ls'} f previous{ls'} := by
  simp [fieldType, InstLevel.inst_tuple, Fin.append_comp]

@[simp] theorem fieldType_subst (f : Fin (ι.ctors s c).nfields)
    (previous : Subst ζ₁ ℓ f.val n) (σ : Subst ζ₁ ℓ n m) :
    (ctor.fieldType ls ps f previous).subst σ =
      ctor.fieldType ls (ps.comp σ) f (previous.comp σ) := by
  simp [fieldType]

def ordinaryFieldExpr (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (f : Fin (ι.ctors s c).nfields) : Expr ζ₁ ℓ n :=
  ctor.fieldType ls ps f fun prior => fds (prior.castLE f.isLt.le)

def recursiveFieldExpr
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (field : Fin (ι.ctors s c).nrecFields) : Expr ζ₁ ℓ n :=
  (ctor.recursive field).instantiatedType a (Fin.append a.params fds)

@[simp] theorem ordinaryFieldExpr_map
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (field : Fin (ι.ctors s c).nfields) :
    (ctor.ordinaryFieldExpr ls ps fds field).map pre =
      (ctor.map pre).ordinaryFieldExpr ls
        (fun i => (ps i).map pre)
        (fun i => (fds i).map pre) field :=
  ctor.fieldType_map pre ls ps field _

@[simp] theorem recursiveFieldExpr_map
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (field : Fin (ι.ctors s c).nrecFields) :
    (ctor.recursiveFieldExpr a fds field).map pre =
      (ctor.map pre).recursiveFieldExpr (a.map pre) (fds.map pre) field := by
  simp [recursiveFieldExpr, map]
  rfl

@[simp] theorem ordinaryFieldExpr_instL
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (field : Fin (ι.ctors s c).nfields) :
    (ctor.ordinaryFieldExpr ls ps fds field){ls'} =
      ctor.ordinaryFieldExpr ls{ls'} ps{ls'} fds{ls'} field :=
  ctor.fieldType_instL ls ps ls' field _

@[simp] theorem recursiveFieldExpr_instL
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (field : Fin (ι.ctors s c).nrecFields) :
    (ctor.recursiveFieldExpr a fds field){ls'} =
      ctor.recursiveFieldExpr a{ls'} fds{ls'} field := by
  simp [recursiveFieldExpr]

@[simp] theorem ordinaryFieldExpr_subst (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (f : Fin (ι.ctors s c).nfields) (σ : Subst ζ₁ ℓ n m) :
    (ctor.ordinaryFieldExpr ls ps fds f).subst σ =
      ctor.ordinaryFieldExpr ls (ps.comp σ) (fds.comp σ) f :=
  ctor.fieldType_subst ls ps f _ σ

@[simp] theorem recursiveFieldExpr_subst (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (f : Fin (ι.ctors s c).nrecFields) (σ : Subst ζ₁ ℓ n m) :
    (ctor.recursiveFieldExpr a fds f).subst σ =
      ctor.recursiveFieldExpr (a.subst σ) (fds.comp σ) f := by
  simp [recursiveFieldExpr, IndArgs.subst]

def targetIndex
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (i : Fin (ι.nindices s)) : Expr ζ₁ ℓ n :=
  (ctor.targetIndices i){ls}.subst (Fin.append ps fds)

@[simp] theorem targetIndex_map
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (i : Fin (ι.nindices s)) :
    (ctor.targetIndex ls ps fds i).map pre =
      (ctor.map pre).targetIndex ls
        (fun i => (ps i).map pre)
        (fun i => (fds i).map pre) i := by
  simp [targetIndex, map]

@[simp] theorem targetIndex_instL
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (i : Fin (ι.nindices s)) :
    (ctor.targetIndex ls ps fds i){ls'} =
      ctor.targetIndex ls{ls'} ps{ls'} fds{ls'} i := by
  simp [targetIndex]

@[simp] theorem targetIndex_tuple_instL
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n) :
    (ctor.targetIndex ls ps fds){ls'} =
      ctor.targetIndex ls{ls'} ps{ls'} fds{ls'} := by
  funext i
  simp

@[simp] theorem targetIndex_subst (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (i : Fin (ι.nindices s)) (σ : Subst ζ₁ ℓ n m) :
    (ctor.targetIndex ls ps fds i).subst σ =
      ctor.targetIndex ls (ps.comp σ) (fds.comp σ) i := by
  simp [targetIndex]

def ordinaryFieldTeleAux
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Subst ζ₁ ℓ ι.nparams n)
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) : Ctx ζ₁ ℓ n (n + count) :=
  Ctx.substN ps count ((ctor.ordinaryTeleAux count hcount){ls})

def ordinaryFieldTele : Ctx ζ₁ ℓ n (n + (ι.ctors s c).nfields) :=
  ordinaryFieldTeleAux ctor ls ps (ι.ctors s c).nfields le_rfl

@[simp] theorem ordinaryFieldTeleAux_entry
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) (f : Fin count) :
    Ctx.entry (p := n + f.val)
        (ctor.ordinaryFieldTeleAux ls ps count hcount)
        (by omega) (by omega) =
      (ctor.ordinary (f.castLE hcount)).type{ls}.subst
        (Subst.liftN ps f.val) := by
  simp [ordinaryFieldTeleAux, ordinaryTeleAux, Ctx.ofEntries_substN]

@[simp] theorem ordinaryFieldTele_entry_subst (σ : Subst ζ₁ ℓ n m)
    (fs : Subst ζ₁ ℓ (ι.ctors s c).nfields m) (f : Fin (ι.ctors s c).nfields) :
    ((ctor.ordinaryFieldTele ls ps).entry (by omega) (by omega)).subst
        (Fin.append σ fun i => fs (i.castLE f.isLt.le)) =
      ctor.ordinaryFieldExpr ls (ps.comp σ) fs f := by
  rw [ordinaryFieldTele, ordinaryFieldTeleAux_entry, Expr.subst_subst, Subst.liftN_comp_append]
  rfl

@[simp] theorem ordinaryFieldTele_get (Γ : Ctx ζ₁ ℓ 0 n) (f : Fin (ι.ctors s c).nfields) :
    Ctx.get (f.natAdd n) (Γ ++ ctor.ordinaryFieldTele ls ps) =
      ctor.ordinaryFieldExpr ls (ps.comp (Subst.wkN _)) (Expr.boundVars n _ 0) f := by
  simpa using Ctx.get_subst_append_right Γ (ctor.ordinaryFieldTele ls ps)
    (Subst.wkN _) (Expr.boundVars n _ 0) f

def recursiveFieldTeleAux (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nrecFields) : Ctx ζ₁ ℓ n (n + count) :=
  Ctx.ofTypes fun f : Fin count =>
    ctor.recursiveFieldExpr a fds (f.castLE hcount)

abbrev recursiveFieldTele
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n) :
    Ctx ζ₁ ℓ n (n + (ι.ctors s c).nrecFields) :=
  ctor.recursiveFieldTeleAux a fds (ι.ctors s c).nrecFields le_rfl

def fieldTele
    (stop : Fin ((ι.ctors s c).nrecFields + 1) := ⟨(ι.ctors s c).nrecFields, Nat.lt_succ_self _⟩) :
    Ctx ζ₁ ℓ n (n + (ι.ctors s c).nfields + stop.val) :=
  ctor.ordinaryFieldTele a.levels a.params ++ ctor.recursiveFieldTeleAux
    (a.subst (Subst.wkN _)) (Expr.boundVars n (ι.ctors s c).nfields 0)
    stop.val (Nat.le_of_lt_succ stop.isLt)

@[simp] theorem ordinaryFieldTeleAux_map (count : Nat)
    (hcount : count ≤ (ι.ctors s c).nfields) :
    (ctor.ordinaryFieldTeleAux ls ps count hcount).map pre =
      (ctor.map pre).ordinaryFieldTeleAux ls
        (fun i => (ps i).map pre) count hcount :=
  (Ctx.map_substN pre ps count _).trans
    (congrArg (Ctx.substN _ _) ((Ctx.map_instL pre ls _).trans
      (congrArg (·{ls}) (ordinaryTeleAux_map pre ctor count hcount))))

@[simp] theorem ordinaryFieldTele_map :
    (ctor.ordinaryFieldTele ls ps).map pre =
      (ctor.map pre).ordinaryFieldTele ls
        fun i => (ps i).map pre :=
  ctor.ordinaryFieldTeleAux_map pre ls ps _ _

@[simp] theorem recursiveFieldTeleAux_map
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n) (count : Nat)
    (hcount : count ≤ (ι.ctors s c).nrecFields) :
    (ctor.recursiveFieldTeleAux a fds count hcount).map pre =
      (ctor.map pre).recursiveFieldTeleAux (a.map pre) (fds.map pre) count hcount := by
  simp [recursiveFieldTeleAux]

@[simp] theorem fieldTele_map
    (stop : Fin ((ι.ctors s c).nrecFields + 1) := ⟨(ι.ctors s c).nrecFields, Nat.lt_succ_self _⟩) :
    (ctor.fieldTele a stop).map pre = (ctor.map pre).fieldTele (a.map pre) stop := by
  simp [fieldTele]
  rfl

@[simp] theorem ordinaryFieldTeleAux_instL
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields) :
    (ctor.ordinaryFieldTeleAux ls ps count hcount){ls'} =
      ctor.ordinaryFieldTeleAux ls{ls'} ps{ls'} count hcount := by
  simp [ordinaryFieldTeleAux]

@[simp] theorem ordinaryFieldTele_instL :
    (ctor.ordinaryFieldTele ls ps){ls'} =
      ctor.ordinaryFieldTele ls{ls'} ps{ls'} :=
  ctor.ordinaryFieldTeleAux_instL ls ps ls' _ _

@[simp] theorem recursiveFieldTeleAux_instL
    (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nrecFields) :
    (ctor.recursiveFieldTeleAux a fds count hcount){ls'} =
      ctor.recursiveFieldTeleAux a{ls'} fds{ls'} count hcount := by
  simp [recursiveFieldTeleAux, InstLevel.inst_tuple]

@[simp] theorem fieldTele_instL
    (stop : Fin ((ι.ctors s c).nrecFields + 1) := ⟨(ι.ctors s c).nrecFields, Nat.lt_succ_self _⟩) :
    (ctor.fieldTele a stop){ls'} = ctor.fieldTele a{ls'} stop := by
  simp [fieldTele, InstLevel.inst_tuple]
  congr 1

@[simp] theorem ordinaryFieldTeleAux_subst (count : Nat) (hcount : count ≤ (ι.ctors s c).nfields)
    (σ : Subst ζ₁ ℓ n m) :
    (ctor.ordinaryFieldTeleAux ls ps count hcount).substN σ count =
      ctor.ordinaryFieldTeleAux ls (ps.comp σ) count hcount := by
  simp [ordinaryFieldTeleAux]

@[simp] theorem ordinaryFieldTele_subst (σ : Subst ζ₁ ℓ n m) :
    (ctor.ordinaryFieldTele ls ps).substN σ (ι.ctors s c).nfields =
      ctor.ordinaryFieldTele ls (ps.comp σ) :=
  ctor.ordinaryFieldTeleAux_subst ls ps _ _ σ

@[simp] theorem recursiveFieldTeleAux_subst (fds : Subst ζ₁ ℓ (ι.ctors s c).nfields n)
    (count : Nat) (hcount : count ≤ (ι.ctors s c).nrecFields) (σ : Subst ζ₁ ℓ n m) :
    (ctor.recursiveFieldTeleAux a fds count hcount).substN σ count =
      ctor.recursiveFieldTeleAux (a.subst σ) (fds.comp σ) count hcount := by
  simp [recursiveFieldTeleAux]

theorem fieldTele_subst (σ : Subst ζ₁ ℓ n m)
    (stop : Fin ((ι.ctors s c).nrecFields + 1) := ⟨(ι.ctors s c).nrecFields, Nat.lt_succ_self _⟩) :
    Ctx.Lifts σ (ctor.fieldTele a stop) (ctor.fieldTele (a.subst σ) stop)
      ((σ.liftN (ι.ctors s c).nfields).liftN stop.val) := by
  refine (Ctx.Lifts.substN (ctor.ordinaryFieldTele_subst a.levels a.params σ)).append
    (.substN ?_)
  rw [recursiveFieldTeleAux_subst, IndArgs.subst_subst, Subst.wkN_comp_liftN,
    IndArgs.subst_subst]
  congr 1
  exact Expr.boundVars_subst σ (ι.ctors s c).nfields 0

end Ctor

end Metalean

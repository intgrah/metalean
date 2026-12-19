/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Env
public import Metalean.Syntax.Substitution.Basic

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}

@[simp] theorem Subst.wkN_map (pre : Sigs.Prefix ζ₁ ζ₂) (k : Nat) :
    (Subst.wkN (ℓ := ℓ) (n := n) k).map pre = Subst.wkN k := rfl

@[simp] theorem Subst.wkN_instL (ls : Param ℓ → Level ℓ') (k : Nat) :
    (Subst.wkN (ζ := ζ) (ℓ := ℓ) (n := n) k){ls} = Subst.wkN k := rfl

structure IndArgs (ζ : Sigs) (ℓ n : Nat) (ι : IndSig) where
  head : Head ζ (.inductive ι)
  levels : Fin ι.nlevels → Level ℓ
  params : Subst ζ ℓ ι.nparams n
  inputs (i : Fin ι.nnestables) : Expr ζ ℓ (n + ι.arity i)
deriving DecidableEq

namespace IndArgs

def subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ m ι where
  head := a.head
  levels := a.levels
  params := a.params.comp σ
  inputs i := (a.inputs i).subst (σ.liftN _)

def map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) : IndArgs ζ₂ ℓ n ι where
  head := a.head.map pre
  levels := a.levels
  params := a.params.map pre
  inputs i := (a.inputs i).map pre

@[simp] theorem head_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) :
    (a.map pre).head = a.head.map pre := rfl

@[simp] theorem levels_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) :
    (a.map pre).levels = a.levels := rfl

@[simp] theorem params_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) :
    (a.map pre).params = a.params.map pre := rfl

def instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ' n ι where
  head := a.head
  levels := a.levels{ls}
  params := a.params{ls}
  inputs i := (a.inputs i){ls}

instance : InstLevel (Param ℓ → Level ℓ') (IndArgs ζ ℓ n ι) (IndArgs ζ ℓ' n ι) :=
  ⟨instL⟩

@[simp] theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m)
    (a : IndArgs ζ₁ ℓ n ι) : (a.subst σ).map pre = (a.map pre).subst (σ.map pre) := by
  simp [subst, map, funext_iff]
  exact fun _ => rfl

@[simp] theorem instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ n m)
    (a : IndArgs ζ ℓ n ι) : (a.subst σ){ls} = a{ls}.subst σ{ls} := by
  change (a.subst σ).instL ls = (a.instL ls).subst σ{ls}
  simp [subst, instL, funext_iff]
  exact fun _ => rfl

@[simp] theorem instL_eq (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) :
    a.instL ls = a{ls} := rfl

@[simp] theorem head_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) :
    a{ls}.head = a.head := rfl

@[simp] theorem levels_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) :
    a{ls}.levels = a.levels{ls} := rfl

@[simp] theorem params_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) :
    a{ls}.params = a.params{ls} := rfl

@[simp] theorem inputs_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) (i : Fin ι.nnestables) :
    a{ls}.inputs i = (a.inputs i){ls} := rfl

@[simp] theorem subst_id (a : IndArgs ζ ℓ n ι) : a.subst Subst.id = a := by
  simp [subst]

@[simp] theorem subst_subst (σ : Subst ζ ℓ n m) (τ : Subst ζ ℓ m k) (a : IndArgs ζ ℓ n ι) :
    (a.subst σ).subst τ = a.subst (σ.comp τ) := by
  simp [subst, Subst.comp_assoc]

def ind (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) :
    Expr ζ ℓ n :=
  .ind a.head s a.levels a.params a.inputs is

def ctor (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Subst ζ ℓ (ι.ctors s c).nfields n) (xs : Subst ζ ℓ (ι.ctors s c).nrecFields n) :
    Expr ζ ℓ n :=
  .ctor a.head s c a.levels a.params a.inputs fs xs

@[simp] theorem ind_subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) :
    (a.ind s is).subst σ = (a.subst σ).ind s (is.comp σ) := rfl

@[simp] theorem ind_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ₁ ℓ (ι.nindices s) n) :
    (a.ind s is).map pre = (a.map pre).ind s (is.map pre) := rfl

@[simp] theorem ind_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) :
    (a.ind s is){ls} = a{ls}.ind s is{ls} := rfl

@[simp] theorem ctor_subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Subst ζ ℓ (ι.ctors s c).nfields n) (xs : Subst ζ ℓ (ι.ctors s c).nrecFields n) :
    (a.ctor s c fs xs).subst σ = (a.subst σ).ctor s c (fs.comp σ) (xs.comp σ) := rfl

@[simp] theorem ctor_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Subst ζ₁ ℓ (ι.ctors s c).nfields n) (xs : Subst ζ₁ ℓ (ι.ctors s c).nrecFields n) :
    (a.ctor s c fs xs).map pre = (a.map pre).ctor s c (fs.map pre) (xs.map pre) := rfl

@[simp] theorem ctor_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Subst ζ ℓ (ι.ctors s c).nfields n) (xs : Subst ζ ℓ (ι.ctors s c).nrecFields n) :
    (a.ctor s c fs xs){ls} = a{ls}.ctor s c fs{ls} xs{ls} := rfl

end IndArgs

namespace RecField

def type {n : Nat} {d : FieldSig ι.toIndArity} (a : IndArgs ζ ℓ n ι) :
    RecField ζ ℓ n d → Expr ζ ℓ n
  | .const t _ => t
  | .pi t _ b => .forallE t (b.type (a.subst Subst.wk))
  | .leaf (t := t) is => a.ind t is
  | .input (i := i) xs => (a.inputs i).subst (Fin.append Subst.id xs)
  | .nested (t := t) η ls ps args is =>
    .ind η t ls ps (fun i => (args i).type (a.subst (Subst.wkN _))) is

def level (E : Env ζ) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ)
    {n : Nat} {d : FieldSig ι.toIndArity} :
    RecField ζ ℓ n d → Level ℓ
  | .const _ u => u
  | .pi _ u b => .imax u (b.level E I ls)
  | .leaf _ => I.level{ls}
  | .input (i := i) _ => (I.inputLevels i){ls}
  | .nested η ls _ _ _ => (E.get η).block.level{ls}

@[simp] theorem level_map {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    (I : Inductive ζ₁ ι) (ls : Fin ι.nlevels → Level ℓ) (fd : RecField ζ₁ ℓ n d) :
    (fd.map pre.sigs).level E₂ (I.map pre.sigs) ls = fd.level E₁ I ls := by
  induction fd <;> simp [level, map, Env.get_map, *] <;> rfl

@[simp] theorem level_instL (ls' : Param ℓ → Level ℓ') (E : Env ζ) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level ℓ) (fd : RecField ζ ℓ n d) :
    (fd.level E I ls){ls'} = fd{ls'}.level E I ls{ls'} := by
  change (fd.level E I ls){ls'} = (fd.instL ls').level E I ls{ls'}
  induction fd <;> simp [level, instL, InstLevel.inst_tuple, *]

@[simp] theorem level_subst (E : Env ζ) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ ℓ n m) (fd : RecField ζ ℓ n d) :
    (fd.subst σ).level E I ls = fd.level E I ls := by
  induction fd generalizing m <;> simp [subst, level, *]

def instantiatedType (a : IndArgs ζ ℓ n ι) (σ : Subst ζ ℓ m n)
    (fd : RecField ζ ι.nlevels m d) : Expr ζ ℓ n :=
  (fd{a.levels}.subst σ).type a

@[simp] theorem map_instL (pre : Sigs.Prefix ζ₁ ζ₂) (ls : Param ℓ → Level ℓ')
    (fd : RecField ζ₁ ℓ n d) : fd{ls}.map pre = (fd.map pre){ls} := by
  change (fd.instL ls).map pre = (fd.map pre).instL ls
  induction fd <;> simp [instL, map, Subst.map, funext_iff, *]

@[simp] theorem instL_instL (ls₁ : Param ℓ → Level ℓ') (ls₂ : Param ℓ' → Level k)
    (fd : RecField ζ ℓ n d) : fd{ls₁}{ls₂} = fd{ls₁{ls₂}} := by
  change (fd.instL ls₁).instL ls₂ = fd.instL ls₁{ls₂}
  induction fd <;> simp [instL, InstLevel.inst_tuple, *]

@[simp] theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m)
    (fd : RecField ζ₁ ℓ n d) : (fd.subst σ).map pre = (fd.map pre).subst (σ.map pre) := by
  induction fd generalizing m <;> simp [subst, map, Subst.comp, Subst.map, funext_iff, *]

@[simp] theorem instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ n m)
    (fd : RecField ζ ℓ n d) : (fd.subst σ){ls} = fd{ls}.subst σ{ls} := by
  change (fd.subst σ).instL ls = (fd.instL ls).subst σ{ls}
  induction fd generalizing m <;> simp [subst, instL, Subst.comp, funext_iff, *]

@[simp] theorem type_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι)
    (fd : RecField ζ₁ ℓ n d) : (fd.type a).map pre = (fd.map pre).type (a.map pre) := by
  induction fd with
  | const | leaf => simp [type, map]
  | pi _ _ _ ih => simp [type, map, ih]; rfl
  | nested η ls ps args is ih =>
    simp [type, map, ih]
    exact ⟨rfl, rfl⟩
  | input xs =>
    simp [type, map, IndArgs.map, Subst.id]
    rfl

@[simp] theorem type_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) : (fd.type a){ls} = fd{ls}.type a{ls} := by
  change (fd.type a){ls} = (fd.instL ls).type (a.instL ls)
  induction fd with
  | const | leaf | nested => simp [type, instL, *]
  | pi _ _ _ ih => simp [type, instL, ih]; rfl
  | input xs =>
    simp [type, instL, Subst.id]
    rfl

@[simp] theorem type_subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) : (fd.type a).subst σ = (fd.subst σ).type (a.subst σ) := by
  induction fd generalizing m with
  | const | leaf | pi | nested => simp [type, subst, *]
  | input xs =>
    rw [type, Expr.subst_subst, subst, type, IndArgs.subst, Expr.subst_subst,
      Subst.append_comp_liftN]

@[simp] theorem instantiatedType_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι)
    (σ : Subst ζ₁ ℓ m n) (fd : RecField ζ₁ ι.nlevels m d) :
    (fd.instantiatedType a σ).map pre = (fd.map pre).instantiatedType (a.map pre) (σ.map pre) := by
  simp [instantiatedType, IndArgs.map]

@[simp] theorem instantiatedType_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι)
    (σ : Subst ζ ℓ m n) (fd : RecField ζ ι.nlevels m d) :
    (fd.instantiatedType a σ){ls} = fd.instantiatedType a{ls} σ{ls} := by
  simp [instantiatedType]

@[simp] theorem instantiatedType_subst (a : IndArgs ζ ℓ n ι)
    (σ : Subst ζ ℓ m n) (τ : Subst ζ ℓ n k) (fd : RecField ζ ι.nlevels m d) :
    (fd.instantiatedType a σ).subst τ = fd.instantiatedType (a.subst τ) (σ.comp τ) := by
  simp [instantiatedType, IndArgs.subst]

end RecField

end Metalean

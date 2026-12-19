/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Destructors

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

abbrev Val (ζ : Sigs) (ℓ n m : Nat) := Fin m → V ζ ℓ n

abbrev Evaluation (ζ : Sigs) (ℓ n : Nat) :=
  ∀ m, Expr ζ ℓ m → Subst ζ ℓ m n → Val ζ ℓ n m →𝒄 V ζ ℓ n

variable {ζ : Sigs} {ℓ n m k : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def apps (d : V ζ ℓ n) (ts : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) : V ζ ℓ n :=
  Fin.foldl k (fun f i => app f (ts i) (xs i)) d

theorem apps_last (d : V ζ ℓ n) (ts : Fin (k + 1) → Expr ζ ℓ n) (xs : Val ζ ℓ n (k + 1)) :
    apps d ts xs = app (apps d (Fin.init ts) (Fin.init xs)) (ts (Fin.last k)) (xs (Fin.last k)) :=
  Fin.foldl_succ_last ..

@[fun_prop] theorem ωScottContinuous_apps {d : X → V ζ ℓ n}
    (ts : Fin k → Expr ζ ℓ n) {xs : X → Val ζ ℓ n k}
    (hd : ωScottContinuous d) (hx : ωScottContinuous xs) :
    ωScottContinuous fun w => apps (d w) ts (xs w) := by
  induction k with
  | zero => simpa [apps]
  | succ k ih =>
    simp only [apps_last]
    have h := ih (Fin.init ts) (xs := fun w => Fin.init (xs w)) (by fun_prop [Fin.init])
    fun_prop

def fieldFamily (b : IndArgs ζ ℓ m ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nrecFields) : Expr ζ ℓ m :=
  let C := (E.get b.head).block.ctors s c
  (C.ordinaryFieldTele b.levels b.params).lam
    ((b.recField E s c j).type (b.subst (Subst.wkN _)))

variable (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)

def inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (r : Evaluation ζ ℓ n) (xs : Val ζ ℓ n ι.nparams)
    (gs : (c : Fin (ι.nctors s)) → Fin (ι.ctors s c).nrecFields → V ζ ℓ n) : V ζ ℓ n :=
  let a := indArgsName E Γ b
  pack (.ind a s (indexNames E Γ b s is)
    (fun c i ts => .ofFun fun ys => r _ (((E.get b.head).block.ctors s c).ordinary i).type{b.levels}
      (Fin.append a.params ts) (Fin.append xs ys))
    fun c j ts => if (ι.fields s c j).Nonrecursive then .ofFun fun ys => apps (gs c j) ts ys else ⊥)

@[fun_prop] theorem ωScottContinuous_inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    {r : X → Evaluation ζ ℓ n} {xs : X → Val ζ ℓ n ι.nparams}
    {gs : X → (c : Fin (ι.nctors s)) → Fin (ι.ctors s c).nrecFields → V ζ ℓ n}
    (hr : ωScottContinuous r) (hx : ωScottContinuous xs) (hg : ωScottContinuous gs) :
    ωScottContinuous fun w => inductiveCode E Γ b s is (r w) (xs w) (gs w) := by
  simp only [inductiveCode]
  apply ωScottContinuous.comp (g := pack) (by fun_prop)
  apply Layer.ωScottContinuous_ind
  · fun_prop
  · apply ωScottContinuous.of_apply₂
    intro c
    apply ωScottContinuous.of_apply₂
    intro j
    split <;> fun_prop

variable (c : Fin (ι.nctors s)) (fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
  (gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)

def constructorValue (xs : Val ζ ℓ n (ι.ctors s c).nfields)
    (ys : Val ζ ℓ n (ι.ctors s c).nrecFields) : V ζ ℓ n :=
  let I := (E.get b.head).block
  let C := I.ctors s c
  if I.level{b.levels}.rel then
    pack (.ctor (indArgsName E Γ b) s c
      (fun i => name E Γ (C.ordinaryFieldExpr b.levels b.params fs i) (fs i))
      (fun i => name E Γ (C.recursiveFieldExpr b fs i) (gs i)) xs ys)
  else ⊥

@[fun_prop] theorem ωScottContinuous_constructorValue
    {xs : X → Val ζ ℓ n (ι.ctors s c).nfields} {ys : X → Val ζ ℓ n (ι.ctors s c).nrecFields}
    (hx : ωScottContinuous xs) (hy : ωScottContinuous ys) :
    ωScottContinuous fun w => constructorValue E Γ b s c fs gs (xs w) (ys w) := by
  simp only [constructorValue]
  split <;> fun_prop

end Metalean

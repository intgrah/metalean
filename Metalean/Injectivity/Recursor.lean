/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Inductive
public import Metalean.Injectivity.Reflector

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def choiceName {n : Nat} (Γ : Ctx ζ ℓ 0 n) {α : IndArity} {fields}
    (F : Eliminator ζ ℓ n ⟨α, fields⟩) {d : FieldSig α} :
    RecField ζ ℓ n d → FieldElim ζ ℓ n d → FieldElim ζ ℓ n d
  | _, .skip => .skip
  | .pi t _ fd, .pi q => .pi (choiceName (Γ.snoc t) (F.subst Subst.wk) fd q)
  | .leaf .., .leaf => .leaf
  | .input .., .input => .input
  | .nested η ls ps args _, .nested ⟨u, ms, cs, qs⟩ es =>
    let I := (E.get η).block
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    .nested ⟨u, fun s => name E Γ (G.motiveType s E) (ms s),
      fun s c => name E Γ (G.caseFnType E s c) (cs s c),
      fun s c j => choiceName (Γ ++ (I.ctors s c).ordinaryFieldTele ls ps)
        (G.subst (Subst.wkN _)) (G.args.recField E s c j) (qs s c j)⟩
      fun i => choiceName (Γ ++ I.inputTele ls ps i) (F.subst (Subst.wkN _)) (args i) (es i)

def canonical (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ n ι :=
  let a := F.args
  let I := (E.get a.head).block
  let Δ i := (Γ ++ I.inputTele a.levels a.params i).snoc (a.inputs i)
  { F with
    args := indArgsName E Γ a
    predicates i := name E (Δ i) (.sort (F.predLevels i)) (F.predicates i)
    sections i := name E (Δ i) (F.predicates i) (F.sections i)
    motive s := name E Γ (F.motiveType s E) (F.motive s)
    minor s c := name E Γ (F.caseFnType E s c) (F.minor s c)
    choices s c j := choiceName E (Γ ++ (I.ctors s c).ordinaryFieldTele a.levels a.params)
      (F.subst (Subst.wkN _)) (a.recField E s c j) (F.choices s c j) }

def caseBody (F : Eliminator ζ ℓ m ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Expr ζ ℓ m :=
  let χ := ι.ctors s c
  let G := F.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nrecFields))
  (((E.get F.args.head).block.ctors s c).fieldTele F.args).lam
    (G.iotaRhs E s c χ.fieldOrdinary χ.fieldRecursive)

variable (s : Fin ι.nsorts) (cases : Fin (ι.nctors s) → V ζ ℓ n)

open scoped Classical in
def runAt (b : Σ κ : IndSig, Fin κ.nsorts) :
    (c : Fin (b.1.nctors b.2)) → V ζ ℓ n :=
  if h : b = ⟨ι, s⟩ then by subst b; exact cases else ⊥

def dataCase (z : Layer.Spine ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne _ => pack (.ne z)
  | .ctor _ i c fs gs xs ys => apps (apps (runAt s cases ⟨_, i⟩ c) fs xs) gs ys
  | _ => ⊥

structure ConstructorArgs (ζ : Sigs) (ℓ n : Nat) {ι : IndSig} (s : Fin ι.nsorts) where
  c : Fin (ι.nctors s)
  fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n
  gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n

def Matches (b : IndArgs ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : ConstructorArgs ζ ℓ n s) : Prop :=
  ∃ d : IndArgs ζ ℓ n ι,
    let js := ((E.get d.head).block.ctors s a.c).targetIndex d.levels d.params a.fs
    E[Γ] ⊢ d.ctor s a.c a.fs a.gs : d.ind s js ∧ indName E Γ d s js = b.ind s is

open scoped Classical in
def eliminate (F : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : Expr ζ ℓ n) (x : V ζ ℓ n) : V ζ ℓ n :=
  let z := Layer.Spine.recr F s is a
  if (E.get F.args.head).block.level{F.args.levels}.rel then
    dataCase s cases z (unpack (unpack x).major)
  else if h : ∃ v, Matches E Γ s F.args is v then
    let v := h.choose
    apps (apps (cases v.c) v.fs ⊥) v.gs ⊥
  else pack (.ne z)

def recursor (F : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : Expr ζ ℓ n) (d x : V ζ ℓ n) : V ζ ℓ n :=
  let t := Inductive.motiveResult (F.motive s) is a
  project E Γ (name E Γ t (F.apply s is a))
    (d, eliminate E Γ s cases (canonical E Γ F) (indexNames E Γ F.args s is)
      (name E Γ (F.args.ind s is) a) x)

variable {cases : X → Fin (ι.nctors s) → V ζ ℓ n}

@[fun_prop] theorem ωScottContinuous_runAt (b : Σ κ : IndSig, Fin κ.nsorts)
    (c : Fin (b.1.nctors b.2)) (hc : ωScottContinuous cases) :
    ωScottContinuous fun w => runAt s (cases w) b c := by
  by_cases h : b = ⟨ι, s⟩
  · subst b
    simp only [runAt, dite_true]
    fun_prop
  · simp [runAt, h]

@[fun_prop] theorem ωScottContinuous_dataCase (z : Layer.Spine ζ ℓ n)
    {v : X → Layer ζ ℓ n (V ζ ℓ n)} (hc : ωScottContinuous cases) (hv : ωScottContinuous v) :
    ωScottContinuous fun w => dataCase s (cases w) z (v w) := by
  refine (ωScottContinuous.fromProd (f := fun p : X × Layer ζ ℓ n (V ζ ℓ n) =>
    dataCase s (cases p.1) z p.2) ?_ ?_).comp (Prod.ωScottContinuous.prodMk ωScottContinuous.id hv)
  · intro w
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [dataCase]
  · intro a
    cases a <;> fun_prop [dataCase]

@[fun_prop] theorem ωScottContinuous_recursor (F : Eliminator ζ ℓ n ι)
    (is : Subst ζ ℓ (ι.nindices s) n) (a : Expr ζ ℓ n) {d x : X → V ζ ℓ n}
    (hc : ωScottContinuous cases) (hd : ωScottContinuous d) (hx : ωScottContinuous x) :
    ωScottContinuous fun w => recursor E Γ s (cases w) F is a (d w) (x w) := by
  simp only [recursor, eliminate]
  split
  · fun_prop
  · split <;> fun_prop

end Metalean

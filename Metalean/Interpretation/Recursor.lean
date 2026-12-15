/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Inductive
public import Metalean.Interpretation.Reflector
public import Metalean.Syntax.Inductive.Recovery
public import Metalean.Syntax.Inductive.Recursor.Substitution

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder IndSig

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)

structure Instance (ζ : Sigs) (ℓ n : Nat) {ι : IndSig} (s : Fin ι.nsorts) where
  c : Fin (ι.nctors s)
  fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n
  gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n

abbrev Args (ζ : Sigs) (ℓ n : Nat) {ι : IndSig} (s : Fin ι.nsorts) :=
  Subst ζ ℓ (ι.recrEnd s) n

def canonical (σ : Args ζ ℓ n s) : Args ζ ℓ n s :=
  fun v => name E Γ ((((E.get η).block.recrTele η s ls l).get v).subst σ) (σ v)

def caseBody (c : Fin (ι.nctors s)) :
    Expr ζ ℓ (ι.recrEnd s + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  let C := ι.ctors s c
  let arg (b : RecrBinder ι s) := ((Expr.var b.resolve : Expr ζ ℓ _).wkN C.nfields).wkN C.nrecFields
  (E.get η).block.iotaRhs η ls l (fun i => arg (.param i)) (fun i => arg (.motive i))
    (fun i j => arg (.case i j)) s c C.fieldOrdinary C.fieldRecursive

variable (σ : Args ζ ℓ n s) (r : Evaluation ζ ℓ n) (ρ : Val ζ ℓ n (ι.recrEnd s))

def runCase (a : Instance ζ ℓ n s) (xs : Val ζ ℓ n (ι.ctors s a.c).nfields)
    (ys : Val ζ ℓ n (ι.ctors s a.c).nrecFields) : V ζ ℓ n :=
  r _ (caseBody E η s ls l a.c) (Fin.append (Fin.append σ a.fs) a.gs)
    (Fin.append (Fin.append ρ xs) ys)

open scoped Classical in
def runAt (b : Σ ι : IndSig, Fin ι.nsorts) :
    (a : Instance ζ ℓ n b.2) → Val ζ ℓ n (b.1.ctors b.2 a.c).nfields →
      Val ζ ℓ n (b.1.ctors b.2 a.c).nrecFields → V ζ ℓ n :=
  if h : b = ⟨ι, s⟩ then by subst b; exact runCase E η s ls l σ r ρ
  else fun _ _ _ => ⊥

def dataCase : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne _ => pack (.ne (.recr η s ls l σ))
  | .ctor _ i c _ _ fs gs xs ys => runAt E η s ls l σ r ρ ⟨_, i⟩ ⟨c, fs, gs⟩ xs ys
  | _ => ⊥

def recovered (h : (E.get η).block.Subsingleton) (a : Instance ζ ℓ n s)
    (f : Fin (ι.ctors s a.c).nfields) : V ζ ℓ n :=
  let C := (E.get η).block.ctors s a.c
  if hf : (C.ordinary f).level{ls}.rel then
    ρ (RecrBinder.index (Ctor.recoveryIndex_exists (h.eligible s a.c) ls f hf).choose).resolve
  else ⊥

def Matches (a : Instance ζ ℓ n s) : Prop :=
  ∃ ps, let is := ((E.get η).block.ctors s a.c).targetIndex ls ps a.fs
    E[Γ] ⊢ .ctor η s a.c ls ps a.fs a.gs : .ind η s ls ps is ∧
    indName E Γ η s ls ps is = .ind η s ls (fun p => σ (RecrBinder.param p).resolve)
      (fun i => σ (RecrBinder.index i).resolve)

open scoped Classical in
def eliminate : V ζ ℓ n :=
  let I := (E.get η).block
  if I.level{ls}.rel then
    dataCase E η s ls l σ r ρ (unpack (ρ RecrBinder.major.resolve))
  else if h : I.Subsingleton ∧ ∃ a, Matches E Γ η s ls σ a then
    runCase E η s ls l σ r ρ h.2.choose (recovered E η s ls ρ h.1 h.2.choose) ⊥
  else pack (.ne (.recr η s ls l σ))

def recursor (t : Expr ζ ℓ n) : V ζ ℓ n :=
  let b := ι.recrBody s
  project E Γ (name E Γ (b.subst σ) t)
    (r _ b σ ρ, eliminate E Γ η s ls l (canonical E Γ η s ls l σ) r ρ)

variable {r : X → Evaluation ζ ℓ n} {ρ : X → Val ζ ℓ n (ι.recrEnd s)}

@[fun_prop] theorem ωScottContinuous_runCase (a : Instance ζ ℓ n s)
    {xs : X → Val ζ ℓ n (ι.ctors s a.c).nfields} {ys : X → Val ζ ℓ n (ι.ctors s a.c).nrecFields}
    (hr : ωScottContinuous r) (hρ : ωScottContinuous ρ) (hx : ωScottContinuous xs)
    (hy : ωScottContinuous ys) :
    ωScottContinuous fun w => runCase E η s ls l σ (r w) (ρ w) a (xs w) (ys w) := by
  fun_prop [runCase]

@[fun_prop] theorem ωScottContinuous_recovered (h : (E.get η).block.Subsingleton)
    (a : Instance ζ ℓ n s) (hρ : ωScottContinuous ρ) :
    ωScottContinuous fun w => recovered E η s ls (ρ w) h a := by
  apply ωScottContinuous.of_apply₂
  intro f
  simp only [recovered]
  split <;> fun_prop

@[fun_prop] theorem ωScottContinuous_runAt (b : Σ ι : IndSig, Fin ι.nsorts)
    (a : Instance ζ ℓ n b.2) {xs : X → Val ζ ℓ n (b.1.ctors b.2 a.c).nfields}
    {ys : X → Val ζ ℓ n (b.1.ctors b.2 a.c).nrecFields}
    (hr : ωScottContinuous r) (hρ : ωScottContinuous ρ) (hx : ωScottContinuous xs)
    (hy : ωScottContinuous ys) :
    ωScottContinuous fun w => runAt E η s ls l σ (r w) (ρ w) b a (xs w) (ys w) := by
  by_cases h : b = ⟨ι, s⟩
  · subst b
    simpa [runAt] using ωScottContinuous_runCase E η s ls l σ a hr hρ hx hy
  · simp [runAt, h]

@[fun_prop] theorem ωScottContinuous_dataCase {v : X → Layer ζ ℓ n (V ζ ℓ n)}
    (hr : ωScottContinuous r) (hρ : ωScottContinuous ρ) (hv : ωScottContinuous v) :
    ωScottContinuous fun w => dataCase E η s ls l σ (r w) (ρ w) (v w) := by
  refine (ωScottContinuous.fromProd (f := fun p : X × Layer ζ ℓ n (V ζ ℓ n) =>
    dataCase E η s ls l σ (r p.1) (ρ p.1) p.2) ?_ ?_).comp (Prod.ωScottContinuous.prodMk ωScottContinuous.id hv)
  · intro w
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [dataCase]
  · intro a
    cases a <;> fun_prop [dataCase]

@[fun_prop] theorem ωScottContinuous_recursor (t : Expr ζ ℓ n) (hr : ωScottContinuous r)
    (hρ : ωScottContinuous ρ) :
    ωScottContinuous fun w => recursor E Γ η s ls l σ (r w) (ρ w) t := by
  simp only [recursor, eliminate]
  split
  · fun_prop
  · split <;> fun_prop

end Metalean

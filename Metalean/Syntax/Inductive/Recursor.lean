/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.RecField

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat} {ι : IndSig}

abbrev Inductive.motiveResult (motive : Expr ζ ℓ n) (is : Fin k → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  (motive.apps is).app maj

structure Eliminator (ζ : Sigs) (ℓ n : Nat) (ι : IndSig) where
  args : IndArgs ζ ℓ n ι
  predLevels : Fin ι.nnestables → Level ℓ
  predicates (i : Fin ι.nnestables) : Expr ζ ℓ (n + ι.arity i + 1)
  sections (i : Fin ι.nnestables) : Expr ζ ℓ (n + ι.arity i + 1)
  level : Level ℓ
  motive (s : Fin ι.nsorts) : Expr ζ ℓ n
  minor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Expr ζ ℓ n
  choices (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields) :
    FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)
deriving DecidableEq

namespace Eliminator

def map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι) : Eliminator ζ₂ ℓ n ι where
  args := F.args.map pre
  predLevels := F.predLevels
  predicates i := (F.predicates i).map pre
  sections i := (F.sections i).map pre
  level := F.level
  motive s := (F.motive s).map pre
  minor s c := (F.minor s c).map pre
  choices s c j := (F.choices s c j).map pre

def instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ' n ι where
  args := F.args{ls}
  predLevels := F.predLevels{ls}
  predicates i := (F.predicates i){ls}
  sections i := (F.sections i){ls}
  level := F.level{ls}
  motive s := (F.motive s){ls}
  minor s c := (F.minor s c){ls}
  choices s c j := (F.choices s c j).instL ls

instance : InstLevel (Param ℓ → Level ℓ') (Eliminator ζ ℓ n ι) (Eliminator ζ ℓ' n ι) :=
  ⟨instL⟩

def subst (σ : Subst ζ ℓ n m) (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ m ι where
  args := F.args.subst σ
  predLevels := F.predLevels
  predicates i := (F.predicates i).subst (σ.liftN _).lift
  sections i := (F.sections i).subst (σ.liftN _).lift
  level := F.level
  motive s := (F.motive s).subst σ
  minor s c := (F.minor s c).subst σ
  choices s c j := (F.choices s c j).subst (σ.liftN _)

@[simp] theorem subst_id (F : Eliminator ζ ℓ n ι) : F.subst Subst.id = F := by
  simp [subst]

@[simp] theorem subst_subst (σ : Subst ζ ℓ n m) (τ : Subst ζ ℓ m k)
    (F : Eliminator ζ ℓ n ι) : (F.subst σ).subst τ = F.subst (σ.comp τ) := by
  simp [subst]

variable (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)

theorem wkN_subst (σ : Subst ζ ℓ n m) (k : Nat) :
    (F.subst (Subst.wkN k)).subst (σ.liftN k) = (F.subst σ).subst (Subst.wkN k) := by
  simp

def blockElim : BlockElim ζ ℓ n ι :=
  ⟨F.level, F.motive, F.minor, F.choices⟩

def apply (is : Subst ζ ℓ (ι.nindices s) n) (x : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .recr F.args.head s F.args.levels F.args.params F.args.inputs F.predLevels
    F.predicates F.sections F.blockElim is x

@[simp] theorem apply_subst (σ : Subst ζ ℓ n m) (is : Subst ζ ℓ (ι.nindices s) n)
    (x : Expr ζ ℓ n) :
    (F.apply s is x).subst σ = (F.subst σ).apply s (is.comp σ) (x.subst σ) := rfl

def motiveType (E : Env ζ) : Expr ζ ℓ n :=
  let Δ := (E.get F.args.head).block.indexTele F.args.levels s F.args.params
  let a := F.args.subst (Subst.wkN (ι.nindices s))
  (Δ.snoc (a.ind s (Expr.boundVars n _ 0))).pi (.sort F.level)

end Eliminator

structure Lifting (ζ : Sigs) (ℓ n : Nat) where
  type : Expr ζ ℓ n
  level : Level ℓ
  predicate : Expr ζ ℓ (n + 1)
  value : Expr ζ ℓ (n + 1)
deriving DecidableEq

namespace Lifting

def map (pre : Sigs.Prefix ζ₁ ζ₂) (a : Lifting ζ₁ ℓ n) : Lifting ζ₂ ℓ n where
  type := a.type.map pre
  level := a.level
  predicate := a.predicate.map pre
  value := a.value.map pre

def instL (ls : Param ℓ → Level ℓ') (a : Lifting ζ ℓ n) : Lifting ζ ℓ' n where
  type := a.type{ls}
  level := a.level{ls}
  predicate := a.predicate{ls}
  value := a.value{ls}

instance : InstLevel (Param ℓ → Level ℓ') (Lifting ζ ℓ n) (Lifting ζ ℓ' n) := ⟨instL⟩

def subst (σ : Subst ζ ℓ n m) (a : Lifting ζ ℓ n) : Lifting ζ ℓ m where
  type := a.type.subst σ
  level := a.level
  predicate := a.predicate.subst σ.lift
  value := a.value.subst σ.lift

def const (type : Expr ζ ℓ n) (level : Level ℓ) : Lifting ζ ℓ n :=
  ⟨type, level, type.wk, .var (Fin.last n)⟩

def pi (t : Expr ζ ℓ n) (u : Level ℓ) (a : Lifting ζ ℓ (n + 1)) : Lifting ζ ℓ n :=
  let x : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  let σ := (Subst.wk).lift.extend (x.applyBound 1)
  { type := .forallE t a.type
    level := .imax u a.level
    predicate := .forallE t.wk (a.predicate.subst σ)
    value := .lam t.wk (a.value.subst σ) }

def ofEliminator (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) : Lifting ζ ℓ n :=
  let x := Expr.var (Fin.last n)
  { type := F.args.ind s is
    level := F.level
    predicate := Inductive.motiveResult (F.motive s).wk (fun i => (is i).wk) x
    value := (F.subst Subst.wk).apply s (fun i => (is i).wk) x }

@[simp] theorem subst_id (a : Lifting ζ ℓ n) : a.subst Subst.id = a := by
  simp [subst]

@[simp] theorem subst_subst (σ : Subst ζ ℓ n m) (τ : Subst ζ ℓ m k) (a : Lifting ζ ℓ n) :
    (a.subst σ).subst τ = a.subst (σ.comp τ) := by
  simp [subst]

@[simp] theorem const_subst (σ : Subst ζ ℓ n m) (t : Expr ζ ℓ n) (u : Level ℓ) :
    (const t u).subst σ = const (t.subst σ) u := by
  simp [const, subst]

@[simp] theorem pi_subst (σ : Subst ζ ℓ n m) (t : Expr ζ ℓ n) (u : Level ℓ)
    (a : Lifting ζ ℓ (n + 1)) :
    (pi t u a).subst σ = pi (t.subst σ) u (a.subst σ.lift) := by
  let τ {j : Nat} : Subst ζ ℓ (j + 2) (j + 2) :=
    (Subst.wk).lift.extend ((Expr.var (Fin.last j) : Expr ζ ℓ (j + 1)).applyBound 1)
  have h : τ.comp σ.lift.lift = σ.lift.lift.comp τ := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [τ, Subst.comp, Expr.applyBound]
    | cast v =>
      cases v using Fin.lastCases with
      | last => simp [τ, Subst.comp]
      | cast v =>
        have hw (e : Expr ζ ℓ m) : e.wk.wk.subst τ = e.wk.wk := by
          dsimp only [τ]
          rw [Expr.wk_subst_extend, Expr.wk_subst_lift, Expr.subst_wk]
        simpa [τ, Subst.comp, Subst.wk] using (hw (σ v)).symm
  simpa [pi, subst, τ] using
    congrArg (fun ρ => Lifting.mk (.forallE (t.subst σ) (a.type.subst σ.lift))
      (.imax u a.level) (.forallE (t.subst σ).wk (a.predicate.subst ρ))
      (.lam (t.subst σ).wk (a.value.subst ρ))) h

@[simp] theorem ofEliminator_subst (σ : Subst ζ ℓ n m) (F : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) :
    (ofEliminator F s is).subst σ = ofEliminator (F.subst σ) s (is.comp σ) := by
  simp only [ofEliminator, subst, Expr.subst, IndArgs.ind_subst, Expr.subst_apps, Expr.wk_subst_lift,
    Subst.lift_last, Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_lift]
  have hi : Subst.comp (fun i => (is i).wk) σ.lift = fun i => (is.comp σ i).wk :=
    funext fun i => Expr.wk_subst_lift σ (is i)
  simp [Eliminator.subst, hi, Subst.comp]

end Lifting

def inputLifting (F : Eliminator ζ ℓ n ι) (i : Fin ι.nnestables) : Lifting ζ ℓ (n + ι.arity i) :=
  ⟨F.args.inputs i, F.predLevels i, F.predicates i, F.sections i⟩

@[simp] theorem inputLifting_subst (F : Eliminator ζ ℓ n ι) (i : Fin ι.nnestables) (σ : Subst ζ ℓ n m) :
    inputLifting (F.subst σ) i = (inputLifting F i).subst (σ.liftN _) :=
  rfl

def Eliminator.ofLiftings (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n)
    (as : (i : Fin ι.nnestables) → Lifting ζ ℓ (n + ι.arity i)) :
    BlockElim ζ ℓ n ι → Eliminator ζ ℓ n ι
  | ⟨u, ms, mins, qs⟩ =>
    ⟨⟨η, ls, ps, fun i => (as i).type⟩, fun i => (as i).level,
      fun i => (as i).predicate, fun i => (as i).value, u, ms, mins, qs⟩

@[simp] theorem Eliminator.ofLiftings_subst (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n)
    (as : (i : Fin ι.nnestables) → Lifting ζ ℓ (n + ι.arity i))
    (b : BlockElim ζ ℓ n ι) (σ : Subst ζ ℓ n m) :
    (ofLiftings η ls ps as b).subst σ =
      ofLiftings η ls (ps.comp σ) (fun i => (as i).subst (σ.liftN _)) (b.subst σ) := by
  cases b
  rfl

namespace RecField

def skip (E : Env ζ) {d : FieldSig ι.toIndArity} (a : IndArgs ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) : Lifting ζ ℓ n :=
  .const (fd.type a) (fd.level E (E.get a.head).block a.levels)

def interpret (E : Env ζ) {n : Nat} {d : FieldSig ι.toIndArity} (F : Eliminator ζ ℓ n ι) :
    RecField ζ ℓ n d → FieldElim ζ ℓ n d → Lifting ζ ℓ n
  | fd, .skip => fd.skip E F.args
  | .pi t u b, .pi q => .pi t u (b.interpret E (F.subst Subst.wk) q)
  | .leaf (t := t) is, .leaf => .ofEliminator F t is
  | .input (i := i) xs, .input => (inputLifting F i).subst (Fin.append Subst.id xs)
  | .nested (t := t) η ls ps args is, .nested b es =>
    let as := fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)
    .ofEliminator (.ofLiftings η ls ps as b) t is

@[simp] theorem interpret_skip (E : Env ζ) {d : FieldSig ι.toIndArity} (F : Eliminator ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) : fd.interpret E F .skip = fd.skip E F.args := by
  rw [interpret]

@[simp] theorem interpret_type (E : Env ζ) {d : FieldSig ι.toIndArity} (F : Eliminator ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) (q : FieldElim ζ ℓ n d) :
    (fd.interpret E F q).type = fd.type F.args := by
  induction fd with
  | const | leaf | input => cases q <;> rfl
  | pi t u b ih =>
    cases q with
    | skip => rfl
    | pi q =>
      simp only [interpret, Lifting.pi, type, ih]
      rfl
  | nested η ls ps args is ih =>
    cases q with
    | skip => rfl
    | nested b es =>
      have ⟨u, ms, mins, qs⟩ := b
      simp [interpret, Lifting.ofEliminator, IndArgs.ind, type, Eliminator.ofLiftings, Eliminator.subst, ih]

@[simp] theorem skip_subst (E : Env ζ) {d : FieldSig ι.toIndArity} (a : IndArgs ζ ℓ n ι)
    (σ : Subst ζ ℓ n m) (fd : RecField ζ ℓ n d) :
    (fd.skip E a).subst σ = (fd.subst σ).skip E (a.subst σ) := by
  simp [skip, IndArgs.subst]

@[simp] theorem interpret_subst (E : Env ζ) {d : FieldSig ι.toIndArity} (F : Eliminator ζ ℓ n ι)
    (σ : Subst ζ ℓ n m) (fd : RecField ζ ℓ n d) (q : FieldElim ζ ℓ n d) :
    (fd.interpret E F q).subst σ = (fd.subst σ).interpret E (F.subst σ) (q.subst σ) := by
  induction fd generalizing m with
  | const | leaf => cases q <;> simp [subst, interpret, Eliminator.subst]
  | pi t u b ih =>
    cases q with
    | skip => simp [subst, interpret, Eliminator.subst]
    | pi q => simp [subst, interpret, ih]
  | input xs =>
    cases q with
    | skip => simp [subst, interpret, Eliminator.subst]
    | input =>
      rw [interpret, subst, FieldElim.subst, interpret, inputLifting_subst,
        Lifting.subst_subst, Lifting.subst_subst, Subst.append_comp_liftN]
  | @nested n κ fields t ds η ls ps args is ih =>
    cases q with
    | skip => simp [subst, interpret, Eliminator.subst]
    | nested b es =>
      simp [subst, interpret, ih]

end RecField

end Metalean

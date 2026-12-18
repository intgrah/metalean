/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.FreeM
public import Metalean.NormalForm.Determinism
public import Metalean.Normalisation.Fundamental
import Metalean.Injectivity.Inversion
public import Metalean.Syntax.Inductive.Pre
public import Metalean.Typing.Env
public import Metalean.Typing.InstLevel
public import Metalean.Typing.Inversion
import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Slow

open Normalisation FreeM

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

inductive Query (E : Env ζ) (ℓ : Nat) : Type → Type 1 where
  | head {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Query E ℓ (Expr ζ ℓ n)
  | type {n : Nat} (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    Query E ℓ ((Form E ℓ n .normal × Level ℓ) × Expr ζ ℓ n)
  | term {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Query E ℓ (Form E ℓ n .normal)
  | neutral {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Query E ℓ (Form E ℓ n .neutral × Expr ζ ℓ n)
  | choice {n : Nat} (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (F : Eliminator ζ ℓ n ι)
    {d : FieldSig ι.toIndArity} (fd : RecField ζ ℓ n d) (q : FieldElim ζ ℓ n d) :
    Query E ℓ (Form.Choice E ℓ n d)

namespace Query

section

variable {α : Type*}

def select {k : Nat} (P : Fin k → Prop) [DecidablePred P]
    (yes : ∀ i, P i → α) (no : α) : α :=
  if h : ∃ i, P i then yes _ (Fin.find_spec h) else no

theorem select_yes {k : Nat} {P : Fin k → Prop} {d : DecidablePred P} {i : Fin k}
    {yes : ∀ j, P j → α} {no : α} (h : P i) (hu : ∀ j, P j → j = i) :
    @select α k P d yes no = yes i h := by
  unfold select
  rw [dite_eq_left (show ∃ j, P j from ⟨i, h⟩)]
  exact congrArg (fun j : Subtype P => yes j.val j.property)
    (show (⟨_, Fin.find_spec (show ∃ j, P j from ⟨i, h⟩)⟩ : Subtype P) = ⟨i, h⟩ from
      Subtype.ext (hu _ (Fin.find_spec _)))

theorem select_no {k : Nat} {P : Fin k → Prop} {d : DecidablePred P}
    {yes : ∀ j, P j → α} {no : α} (h : ∀ j, ¬P j) : @select α k P d yes no = no :=
  letI := d
  dite_eq_right (not_exists.mpr h)

end

variable {α : Type}

scoped instance (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) :
    Decidable (SingletonCase E η c) :=
  decidable_of_iff
    ((∀ j, j = c) ∧ (∀ _ : Fin (ι.ctors s c).nfields, False) ∧
      (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧ ¬(E.get η).block.IsStructure E s c)
    ⟨fun ⟨hu, hf, hr, hn⟩ => ⟨hu, ⟨hf⟩, ⟨hr⟩, hn⟩,
      fun h => ⟨h.unique, h.fields.elim, h.recursive.elim, h.nonstruct⟩⟩

section

variable (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n)
  (F : Eliminator ζ ℓ n ι)
  (is : Fin (ι.nindices s) → Expr ζ ℓ n)

def params :=
  Fin.mapM fun p => of (Query.term (E := E) Γ (ps p) ((E.get η).block.paramType ls ps p))

def inputs (as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)) :=
  let I := (E.get η).block
  Fin.mapM fun i => of (Query.term (E := E) (Γ ++ I.inputTele ls ps i)
    (as i) (.sort (I.inputLevels i){ls}))

def indices :=
  Fin.mapM fun i => of (Query.term (E := E) Γ (is i) ((E.get η).block.indexType ls s ps is i))

def proofRecr (a : Expr ζ ℓ n) : FreeM (Query E ℓ) (Option (Expr ζ ℓ n)) :=
  let D := (E.get F.args.head).block
  select (D.IsStructure E s)
    (fun c h => pure (some (F.iotaRhs E s c
      (fun f => h.projTerm F.args f a) (fun j => h.projRecursive F.args j a))))
    (select (SingletonCase E F.args.head) (fun c h => do
      let js := (D.ctors s c).targetIndex F.args.levels F.args.params h.fields.elim
      let xs ← indices Γ F.args.head s F.args.levels F.args.params is
      let ys ← indices Γ F.args.head s F.args.levels F.args.params js
      pure (if xs = ys then some (F.iotaRhs E s c h.fields.elim h.recursive.elim)
        else none)) (pure none))

def decideProjection {c : Fin (ι.nctors s)}
    (h : (E.get F.args.head).block.IsStructure E s c) (a : Expr ζ ℓ n)
    (u : Level ℓ) (t : Expr ζ ℓ (n + 1))
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    Decidable (F.apply s is a = (h.projection F.args u t x).apply s h.indices a) :=
  let G := h.projection F.args u t x
  decidable_of_iff
    (F.predLevels = G.predLevels ∧ F.predicates = G.predicates ∧ F.sections = G.sections ∧
      F.blockElim = G.blockElim)
    (by
      have hi : is = h.indices := funext h.no_indices.elim
      simp [G, Eliminator.apply, Inductive.IsStructure.projection, hi])

scoped instance {c : Fin (ι.nctors s)} (h : (E.get F.args.head).block.IsStructure E s c)
    (f : Fin (ι.ctors s c).nfields) (a : Expr ζ ℓ n) :
    Decidable (F.apply s is a = h.projTerm F.args f a) := by
  rw [h.projTerm_eq_recr]
  exact decideProjection s F is h a _ _ _

scoped instance {c : Fin (ι.nctors s)} (h : (E.get F.args.head).block.IsStructure E s c)
    (j : Fin (ι.ctors s c).nrecFields) (a : Expr ζ ℓ n) :
    Decidable (F.apply s is a = h.projRecursive F.args j a) := by
  rw [Inductive.IsStructure.projRecursive]
  exact decideProjection s F is h a _ _ _

variable (E) in
def stuckRecr (a : Expr ζ ℓ n) : Option (Expr ζ ℓ n) :=
  let D := (E.get F.args.head).block
  select (D.IsStructure E s) (fun c h =>
    let fs := fun f => h.projTerm F.args f a
    let rs := fun j => h.projRecursive F.args j a
    if (∃ f, F.apply s is a = fs f) ∨ (∃ j, F.apply s is a = rs j) then none
    else some (F.iotaRhs E s c fs rs)) none

def dataRecr : Expr ζ ℓ n → FreeM (Query E ℓ) (Option (Expr ζ ℓ n))
  | .ctor (ι := ι') _ t c _ _ _ fs rs =>
    if he : ι' = ι then by
      subst ι'
      exact if ht : t = s then by
        subst t
        exact pure (some (F.iotaRhs E s c fs rs))
      else .invalid
    else .invalid
  | a => pure (stuckRecr E s F is a)

def betaStep (a : Expr ζ ℓ n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .lam _ b => some (b.inst a)
  | _ => none

def quotIotaStep (f : Expr ζ ℓ n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .quotMk _ _ _ _ b => some (.app f b)
  | _ => none

variable (E) in
def reduce : Expr ζ ℓ n → FreeM (Query E ℓ) (Option (Expr ζ ℓ n))
  | .const (kind := .def) η ls => pure (some (E.get η).defValue{ls}.wkClosed)
  | .letE _ v b => pure (some (b.inst v))
  | .app f a => do
    if let some g ← reduce f then pure (some (.app g a))
    else pure (betaStep a f)
  | .quotLift η u v d r b f h a => do
    if let some a' ← reduce a then pure (some (.quotLift η u v d r b f h a'))
    else pure (quotIotaStep f a)
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is a =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    if (E.get η).block.level{ls} = .zero then proofRecr Γ s F is a
    else do
      if let some a' ← reduce a then pure (some (F.apply s is a'))
      else dataRecr s F is a
  | _ => pure none

def readBlock : FreeM (Query E ℓ) (Form.BlockElim E ℓ n ι) := do
  let ms ← Fin.mapM fun t => of (.term Γ (F.motive t) (F.motiveType t E))
  let cs ← Fin.mapM fun t => Fin.mapM fun c =>
    of (.term Γ (F.minor t c) (F.caseFnType E t c))
  let qs ← Fin.mapM fun t => Fin.mapM fun c => Fin.mapM fun j =>
    let D := (E.get F.args.head).block
    let Δ := (D.ctors t c).ordinaryFieldTele F.args.levels F.args.params
    of (.choice (Γ ++ Δ) (F.subst (Subst.wkN _))
      (F.args.recField E t c j) (F.choices t c j))
  return ⟨F.level, ms, cs, qs⟩

def readChoice {d : FieldSig ι.toIndArity} :
    RecField ζ ℓ n d → FieldElim ζ ℓ n d → FreeM (Query E ℓ) (Form.Choice E ℓ n d)
  | _, .skip => pure .skip
  | .leaf .., .leaf => pure .leaf
  | .input .., .input => pure .input
  | .pi t _ b, .pi q => do
    pure (.pi (← of (.choice (Γ.snoc t) (F.subst Subst.wk) b q)))
  | .nested η ls ps args _, .nested b es => do
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) b
    let b ← readBlock Γ G
    let es' ← Fin.mapM fun i => of (.choice (Γ ++ (E.get η).block.inputTele ls ps i)
      (F.subst (Subst.wkN _)) (args i) (es i))
    pure (.nested b es')

def readRecr (a : Expr ζ ℓ n) : FreeM (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n) := do
  let b := F.args
  let D := (E.get b.head).block
  let ps' ← params Γ b.head b.levels b.params
  let as' ← inputs Γ b.head b.levels b.params b.inputs
  select (D.IsStructure E s) (fun _ h => do
    let (a', _) ← of (.neutral Γ a)
    select (fun f => F.apply s is a = h.projTerm b f a) (fun f _ =>
      pure (.proj b.head h b.levels ps' as' f a', h.projType b f a))
      (select (fun j => F.apply s is a = h.projRecursive b j a) (fun j _ =>
        pure (.projRecursive b.head h b.levels ps' as' j a', h.projRecursiveType b j a)) .invalid)) do
    let Δ := fun i => (Γ ++ D.inputTele b.levels b.params i).snoc (b.inputs i)
    let preds ← Fin.mapM fun i => of (.term (Δ i) (F.predicates i) (.sort (F.predLevels i)))
    let secs ← Fin.mapM fun i => of (.term (Δ i) (F.sections i) (F.predicates i))
    let elim ← readBlock Γ F
    let is' ← indices Γ b.head s b.levels b.params is
    let a' ← of (.term Γ a (b.ind s is))
    pure (.recr b.head s b.levels ps' as' F.predLevels preds secs elim is' a',
      Inductive.motiveResult (F.motive s) is a)

def readNeutral : Expr ζ ℓ n → FreeM (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n)
  | .var i => pure (.var i, Γ.get i)
  | .const (kind := kind) η ls =>
    if h : kind ≠ .def then pure (.const η ls h, (E.get η).constType{ls}.wkClosed)
    else .invalid
  | .app f a => do
    let (f', F) ← of (.neutral Γ f)
    let .forallE A B ← of (.head Γ F) | .invalid
    pure (.app f' (← of (.term Γ a A)), B.inst a)
  | .quotLift η u v d r b f h a => do
    let (d', _) ← of (.type Γ d)
    let r' ← of (.term Γ r (Quot.relType d))
    let (b', _) ← of (.type Γ b)
    let f' ← of (.term Γ f (.forallE d b.wk))
    let h' ← of (.term Γ h (Quot.compatType (E.get η).eqHead v d r b f))
    let (a', _) ← of (.neutral Γ a)
    pure (.quotLift η u v d'.1 r' b'.1 f' h' a', b)
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is a =>
    readRecr Γ s ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩ is a
  | _ => .invalid

def readType : Expr ζ ℓ n → FreeM (Query E ℓ) (Form E ℓ n .normal × Level ℓ)
  | .sort u => pure (.sort u, .succ u)
  | .forallE A B => do
    let ((d, u), _) ← of (.type Γ A)
    let ((c, v), _) ← of (.type (Γ.snoc A) B)
    pure (.forallE d c, .imax u v)
  | .ind η s ls ps as is => do
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let is' ← indices Γ η s ls ps is
    pure (.ind η s ls ps' as' is', (E.get η).block.level{ls})
  | .quot η u d r => do
    let ((d', _), _) ← of (.type Γ d)
    pure (.quot η u d' (← of (.term Γ r (Quot.relType d))), .max .one u)
  | a => do
    let (z, T) ← of (.neutral Γ a)
    let .sort u ← of (.head Γ T) | .invalid
    pure (.ne z, u)

def readData : Expr ζ ℓ n → FreeM (Query E ℓ) (Form E ℓ n .normal)
  | .ctor η s c ls ps as fs rs => do
    let C := (E.get η).block.ctors s c
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let fs' ← Fin.mapM fun f => of (.term Γ (fs f) (C.ordinaryFieldExpr ls ps fs f))
    let rs' ← Fin.mapM fun r => of (.term Γ (rs r) (C.recursiveFieldExpr ⟨η, ls, ps, as⟩ fs r))
    pure (.ctor η s c ls ps' as' fs' rs')
  | .quotMk η u d r a => do
    let ((d', _), _) ← of (.type Γ d)
    let r' ← of (.term Γ r (Quot.relType d))
    pure (.quotMk η u d' r' (← of (.term Γ a d)))
  | a => do pure (.ne (← of (.neutral Γ a)).1)

def canonical (a : Expr ζ ℓ n) : Expr ζ ℓ n → FreeM (Query E ℓ) (Form E ℓ n .normal)
  | .sort _ => do pure (← readType Γ a).1
  | .forallE A B => do
    let ((d, _), _) ← of (.type Γ A)
    let b ← of (.term (Γ.snoc A) (.app a.wk (.var (Fin.last n))) B)
    pure (.lam d b)
  | .ind η s ls ps as _ => select ((E.get η).block.IsStructure E s) (fun c h => do
    let b := IndArgs.mk η ls ps as
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let fs' ← Fin.mapM fun f => of (.term Γ (h.projTerm b f a) (h.projType b f a))
    let rs' ← Fin.mapM fun j => of (.term Γ (h.projRecursive b j a) (h.projRecursiveType b j a))
    pure (.ctor η s c ls ps' as' fs' rs')) (readData Γ a)
  | _ => readData Γ a

end

def body : Query E ℓ α → FreeM (Query E ℓ) α
  | .head Γ a => do
    if let some b ← reduce E Γ a then of (.head Γ b)
    else pure a
  | .type Γ A => do
    let T ← of (.head Γ A)
    pure (← readType Γ T, T)
  | .term Γ a A => do
    let T ← of (.head Γ A)
    let (d, u) ← readType Γ T
    if u = .zero then pure (.proof d)
    else canonical Γ (← of (.head Γ a)) T
  | .neutral Γ a => readNeutral Γ a
  | .choice Γ F fd q => readChoice Γ F fd q

end Query

open Query

variable {a b A T : Expr ζ ℓ n} {x : Form E ℓ n .normal} {z : Form E ℓ n .neutral}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {u : Level ℓ} {F : Eliminator ζ ℓ n ι}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}

abbrev Runs {α : Type} (p : FreeM (Query E ℓ) α) (a : α) := Returns Query.body p a

private theorem not_structure (h : SingletonCase E η c) :
    ∀ j, ¬(E.get η).block.IsStructure E s j := by
  intro j
  rw [h.unique j]
  exact h.nonstruct

private theorem dataRecr_ne (h : E[Γ] ⊢ a whne) :
    dataRecr (E := E) s F is a = pure (stuckRecr E s F is a) := by
  cases h <;> rfl

private theorem readType_ne (h : E[Γ] ⊢ a whne)
    (hn : Runs (of (.neutral Γ a)) (z, T))
    (ht : Runs (E := E) (of (.head Γ T)) (.sort u)) :
    Runs (readType Γ a) (.ne z, u) := by
  cases h <;> exact .bind hn (.bind ht .done)

private theorem readData_ne (h : E[Γ] ⊢ a whne) (hn : Runs (of (.neutral Γ a)) (z, T)) :
    Runs (readData Γ a) (.ne z) := by
  cases h <;> exact .bind hn .done

private theorem canonical_ne (h : E[Γ] ⊢ a whne)
    (hp : ∀ D C, A ≠ Expr.forallE D C)
    (hs : ∀ {ι} (η : Head ζ (.inductive ι)) s ls ps as is c,
      A = .ind η s ls ps as is → ¬(E.get η).block.IsStructure E s c)
    (hn : Runs (of (.neutral Γ a)) (z, T))
    (ht : ∀ u, A = .sort u → Runs (E := E) (of (.head Γ T)) (.sort u)) :
    Runs (Query.canonical Γ a A) (.ne z) := by
  cases A with
  | sort u => exact .bind (readType_ne h hn (ht u rfl)) .done
  | forallE => exact (hp _ _ rfl).elim
  | ind => rw [Query.canonical, select_no (fun c => hs _ _ _ _ _ _ c rfl)]; exact readData_ne h hn
  | _ => exact readData_ne h hn

private theorem canonical_sort (h : Runs (readType Γ a) (x, u)) :
    Runs (Query.canonical Γ a (.sort u)) x ∧
    ∀ v, Expr.sort u = (Expr.sort v : Expr ζ ℓ n) → Runs (readType Γ a) (x, v) := by
  refine ⟨.bind h .done, ?_⟩
  intro v he
  cases he
  exact h

theorem executes (h : E[Γ] ⊢ a ⇓ x : A) :
    Runs (of (.term Γ a A)) x ∧
    ∀ u, A = .sort u →
    ∃ b, (E[Γ] ⊢ a ↠ b : .sort u) ∧ Runs (E := E) (of (.head Γ a)) b ∧
      Runs (of (.type Γ a)) ((x, u), b) := by
  induction n, Γ, a, x, A, h using Normalises.brecOn
    (motive_1 := fun Γ a b _ => Runs (reduce E Γ a) (some b))
    (motive_2 := fun Γ a _ => Runs (reduce E Γ a) none)
    (motive_3 := fun Γ a _ => Runs (reduce E Γ a) none)
    (motive_4 := fun Γ a b _ _ => Runs (E := E) (of (.head Γ a)) b)
    (motive_6 := fun Γ a z A _ => Runs (of (.neutral Γ a)) (z, A))
    (motive_7 := fun Γ a x A _ => Runs (Query.canonical Γ a A) x ∧
      ∀ u, A = .sort u → Runs (readType Γ a) (x, u))
    (motive_8 := fun {_} Γ {_} F {_} fd q x _ => Runs (of (.choice Γ F fd q)) x) with
  | F_1 Γ a b h ih =>
    cases ih with
    | beta | zeta | delta | quotIota => exact .done
    | app _ _ ih | quotLift _ _ ih => exact .bind ih .done
    | recr hz _ _ ih =>
      exact .ite_false hz (.bind ih .done)
    | iota hz =>
      refine .ite_false hz ?_
      refine .bind .done ?_
      simp [dataRecr]
      exact .done
    | eta hs hz hn hf hj _ ihn =>
      exact .ite_false hz (.bind ihn (by
        rw [dataRecr_ne hn, stuckRecr, select_yes hs (fun c _ => hs.ctor_unique c)]
        dsimp only
        split
        next hg => exact ((not_or.mpr ⟨not_exists.mpr hf, not_exists.mpr hj⟩) hg).elim
        next => exact .done))
    | proofStruct hs hz =>
      refine .ite_true hz ?_
      rw [proofRecr, select_yes hs (fun c _ => hs.ctor_unique c)]
      exact .done
    | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs rs js _ hz hc _ _ he _ ihi _ ihj =>
      subst js
      obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
      obtain rfl : rs = hc.recursive.elim := funext hc.recursive.elim
      refine .ite_true hz ?_
      rw [proofRecr, select_no (not_structure hc), select_yes hc (fun j _ => hc.unique j)]
      exact .bind (.mapM fun i => (ihi i).1) (.bind (.mapM fun i => (ihj i).1) (by
        rw [ite_eq_left rfl]
        exact .done))
  | F_2 Γ a h ih =>
    cases ih with
    | ne _ _ ih => exact ih
    | sort | pi | lam | ind | ctor | quot | quotMk => exact .done
  | F_3 Γ a h ih =>
    cases ih with
    | var => exact .done
    | @const _ _ kind _ _ _ hn =>
      cases kind with
      | «def» => exact (hn rfl).elim
      | «axiom» | «opaque» => exact .done
    | app hn _ ih | quotLift hn _ ih =>
      exact .bind ih (by cases hn <;> exact .done)
    | @recr _ _ ι η s ls u ps as vs preds sections ms cs qs is a hz hn hp _ ih =>
      exact .ite_false hz (.bind ih (by
        rw [dataRecr_ne hn, stuckRecr]
        by_cases hs : ∃ c, (E.get η).block.IsStructure E s c
        · have ⟨c, hc⟩ := hs
          rw [select_yes hc (fun j _ => hc.ctor_unique j)]
          dsimp only
          split
          next => exact .done
          next hg => exact (hg (hp c hc)).elim
        · rw [select_no (fun c hc => hs ⟨c, hc⟩)]
          exact .done))
    | empty hz he =>
      refine .ite_true hz ?_
      rw [proofRecr, select_no (fun i _ => he.elim i), select_no (fun i _ => he.elim i)]
      exact .done
    | @mismatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs js is' js' hz hc _ _ he hn _ ihi _ ihj =>
      subst js
      obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
      refine .ite_true hz ?_
      rw [proofRecr, select_no (not_structure hc), select_yes hc (fun j _ => hc.unique j)]
      exact .bind (.mapM fun i => (ihi i).1) (.bind (.mapM fun i => (ihj i).1) (by
        rw [ite_eq_right hn]
        exact .done))
  | F_4 Γ a b A h ih =>
    cases ih with
    | refl _ _ _ ih => exact .of (.bind ih .done)
    | step _ _ _ _ ihs _ ihr => exact .of (.bind ihs ihr)
  | F_5 Γ a x A h ih =>
    cases ih with
    | proof _ ht hc _ iht _ ihc =>
      exact ⟨.of (.bind iht (.bind (ihc.2 .zero rfl) (by
        dsimp only
        rw [ite_eq_left rfl]
        exact .done))), fun u he => by
        cases he
        exact (Level.succ_ne_zero u ((ht.normal_type hc).level_unique (normal_sort E Γ u)).symm).elim⟩
    | term hu ht _ ha _ _ iht _ ihc _ iha _ ihn =>
      exact ⟨.of (.bind iht (.bind (ihc.2 _ rfl) (by
        dsimp only
        rw [ite_eq_right hu]
        exact .bind iha ihn.1))), fun u he => by
          cases he
          obtain rfl := ht.unique (.refl .sort .sortDF)
          exact ⟨_, ha, iha, .of (.bind iha (.bind (ihn.2 u rfl) .done))⟩⟩
  | @F_6 n Γ a z A h ih =>
    cases ih with
    | var => exact .of .done
    | @const _ _ kind _ _ _ hn _ =>
      cases kind with
      | «def» => exact (hn rfl).elim
      | «axiom» | «opaque» => exact .of .done
    | app _ _ _ _ _ ihf _ iht _ iha =>
      exact .of (.bind ihf (.bind iht (.bind iha.1 .done)))
    | quotLift _ _ _ _ _ _ _ _ ihα _ ihr _ ihβ _ ihf _ ihh _ iha =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      have ⟨_, _, _, hβ⟩ := ihβ.2 _ rfl
      exact .of (.bind hα (.bind ihr.1 (.bind hβ (.bind ihf.1 (.bind ihh.1 (.bind iha .done))))))
    | @proj _ _ ι η s c ls u ps as vs preds secs ms cs qs is f a _ _ _ _ hs
        _ _ _ _ _ _ he _ ihp _ ihas _ iha =>
      let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
      let G : Eliminator ζ ℓ n ι := ⟨b, vs, preds, secs, u, ms, cs, qs⟩
      have he' : G.apply s is a = hs.projTerm b f a := he
      exact .of (.bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1) (by
        rw [select_yes hs (fun c _ => hs.ctor_unique c)]
        exact .bind iha (by
          dsimp only
          rw [select_yes (P := fun f => G.apply s is a = hs.projTerm G.args f a)
            he' (fun f hf => proj_injective hs a (hf.symm.trans he'))]
          exact .done))))
    | @projRecursive _ _ ι η s c ls u ps as vs preds secs ms cs qs is j a _ _ _ _ hs
        _ _ _ _ _ _ he _ ihp _ ihas _ iha =>
      let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
      let G : Eliminator ζ ℓ n ι := ⟨b, vs, preds, secs, u, ms, cs, qs⟩
      have he' : G.apply s is a = hs.projRecursive b j a := he
      exact .of (.bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1) (by
        rw [select_yes hs (fun c _ => hs.ctor_unique c)]
        exact .bind iha (by
          dsimp only
          rw [select_no (P := fun f => G.apply s is a = hs.projTerm G.args f a)
            (fun f hf => proj_ne_projRecursive hs f j (hf.symm.trans he')),
            select_yes (P := fun j => G.apply s is a = hs.projRecursive G.args j a)
              he' (fun j hj => projRecursive_injective hs a (hj.symm.trans he'))]
          exact .done))))
    | recr _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihP _ ihsec _ ihm _ ihc _ ihq _ ihi _ iha =>
      exact .of (.bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1) (by
        rw [select_no hs]
        exact .bind (.mapM fun i => (ihP i).1) (.bind (.mapM fun i => (ihsec i).1)
          (.bind (.bind (.mapM fun t => (ihm t).1) (.bind (.mapM fun t => .mapM fun c => (ihc t c).1)
            (.bind (.mapM fun t => .mapM fun c => .mapM fun j => ihq t c j) .done)))
            (.bind (.mapM fun i => (ihi i).1) (.bind iha.1 .done)))))))
  | F_7 Γ a x A h ih =>
    cases ih with
    | sort => exact canonical_sort .done
    | pi _ _ _ ihd _ ihc =>
      have ⟨_, _, _, hd⟩ := ihd.2 _ rfl
      have ⟨_, _, _, hc⟩ := ihc.2 _ rfl
      exact canonical_sort (.bind hd (.bind hc .done))
    | lam _ _ _ _ _ _ _ ihd _ ihb =>
      have ⟨_, _, _, hd⟩ := ihd.2 _ rfl
      exact ⟨.bind hd (.bind ihb.1 .done), fun _ h => nomatch h⟩
    | quot _ _ _ ihα _ ihr =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      exact canonical_sort (.bind hα (.bind ihr.1 .done))
    | quotMk _ _ _ _ _ ihα _ ihr _ iha =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      exact ⟨.bind hα (.bind ihr.1 (.bind iha.1 .done)), fun _ h => nomatch h⟩
    | ind _ _ _ _ ihp _ ihas _ ihi =>
      exact canonical_sort (.bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1)
        (.bind (.mapM fun i => (ihi i).1) .done)))
    | ctor _ hn _ _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
      exact ⟨by
        rw [Query.canonical, select_no hn]
        exact .bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1)
          (.bind (.mapM fun f => (ihf f).1) (.bind (.mapM fun r => (ihr r).1) .done))),
        fun _ h => nomatch h⟩
    | eta hs _ _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
      exact ⟨by
        rw [Query.canonical, select_yes hs (fun c _ => hs.ctor_unique c)]
        exact .bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1)
          (.bind (.mapM fun f => (ihf f).1) (.bind (.mapM fun r => (ihr r).1) .done))),
        fun _ h => nomatch h⟩
    | ne _ hp hs hn _ _ _ _ _ _ _ _ iha _ ihl =>
      exact ⟨canonical_ne hn hp hs iha ihl, fun u he => readType_ne hn iha (ihl u he)⟩
  | F_8 Γ F fd q x h ih =>
    cases ih with
    | skip | leaf | input => exact .of .done
    | pi _ _ ih => exact .of (.bind ih .done)
    | nested _ _ _ _ _ _ ihm _ ihc _ ihq _ ihe =>
      exact .of (.bind (.bind (.mapM fun s => (ihm s).1) (.bind (.mapM fun s => .mapM fun c => (ihc s c).1)
        (.bind (.mapM fun s => .mapM fun c => .mapM fun j => ihq s c j) .done))) (.bind (.mapM ihe) .done))

variable {e t A : Expr ζ ℓ n} {u : Level ℓ}

def normalise (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (he : E[Γ] ⊢ e : t) :
    {x // E[Γ] ⊢ e ⇓ x : t} :=
  run Query.body (of (.term Γ e t)) (by
    have ⟨x, hx⟩ : ∃ x, E[Γ] ⊢ e ⇓ x : t := (validity hE ℓ).total hE hΓ he
    exact ⟨x, (executes hx).1, hx⟩)

def whnfType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    {T : Expr ζ ℓ n // ∃ u, E[Γ] ⊢ t ↠ T : .sort u} :=
  run (Query.body (E := E)) (of (.head Γ t)) (by
    have ⟨u, ht⟩ := ht
    have ⟨x, hx⟩ : ∃ x, E[Γ] ⊢ t ⇓ x : .sort u := (validity hE ℓ).total hE hΓ ht
    have ⟨b, hr, hb, _⟩ := (executes hx).2 u rfl
    exact ⟨b, hb, u, hr⟩)

def normaliseType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    {r : (Form E ℓ n .normal × Level ℓ) × Expr ζ ℓ n //
      (E[Γ] ⊢ t ⇓ r.1.1 : .sort r.1.2) ∧ (E[Γ] ⊢ t ↠ r.2 : .sort r.1.2)} :=
  run Query.body (of (.type Γ t)) (by
    have ⟨u, ht⟩ := ht
    have ⟨x, hx⟩ : ∃ x, E[Γ] ⊢ t ⇓ x : .sort u := (validity hE ℓ).total hE hΓ ht
    have ⟨b, hr, _, hb⟩ := (executes hx).2 u rfl
    exact ⟨((x, u), b), hb, hx, hr⟩)

def isDefEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  let r₁ := normalise hE hΓ e₁ t he₁
  let r₂ := normalise hE hΓ e₂ t he₂
  decidable_of_iff (r₁.val = r₂.val)
    ⟨fun h => r₁.property.defeq hE hΓ (h.symm ▸ r₂.property),
      fun h => r₁.property.eq_of_defeq hE hΓ h r₂.property⟩

def checkTypeEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n)
    (ht₁ : E[Γ] ⊢ t₁ typ) (ht₂ : E[Γ] ⊢ t₂ typ) :
    Decidable (E[Γ] ⊢ t₁ ≡ t₂ typ) :=
  if h : t₁ = t₂ then .isTrue (h ▸ ht₁.typeEq)
  else
    let w₁ := whnfType hE hΓ t₁ ht₁
    let w₂ := whnfType hE hΓ t₂ ht₂
    have h₁ := w₁.property.elim fun _ h => TypeEq.ofDefEq h.defeq
    have h₂ := w₂.property.elim fun _ h => TypeEq.ofDefEq h.defeq
    letI := go hΓ (w₁.val, w₂.val) h₁.right h₂.right
    decidable_of_iff (E[Γ] ⊢ w₁.val ≡ w₂.val typ)
      ⟨fun h => h₁.trans (h.trans h₂.symm), fun h => h₁.symm.trans (h.trans h₂)⟩
where
  go {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
      (ts : Expr ζ ℓ n × Expr ζ ℓ n) → E[Γ] ⊢ ts.1 typ → E[Γ] ⊢ ts.2 typ →
      Decidable (E[Γ] ⊢ ts.1 ≡ ts.2 typ)
    | (.forallE A₁ B₁, .forallE A₂ B₂) => fun ht₁ ht₂ =>
      have ⟨ha₁, hb₁⟩ := ht₁.elim fun _ h => h.forallE_inv
      have ⟨ha₂, hb₂⟩ := ht₂.elim fun _ h => h.forallE_inv
      letI : Decidable ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) :=
        decideAnd (go hΓ (A₁, A₂) ha₁ ha₂) fun ha =>
          go (hΓ.snoc ha₁) (B₁, B₂) hb₁ (ha.symm.snocConvTy hb₂.typeEq).left
      decidable_of_iff ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ)
        ⟨fun ⟨ha, hb⟩ => .forallE_congr ha hb, fun h =>
          have ⟨ha, hb, _⟩ := TypeEq.forallE_inj hE hΓ h
          ⟨ha, hb⟩⟩
    | (t₁, t₂) => fun ht₁ ht₂ =>
      if h : t₁ = t₂ then .isTrue (h ▸ ht₁.typeEq)
      else
        let r₁ := normaliseType hE hΓ t₁ ht₁
        let r₂ := normaliseType hE hΓ t₂ ht₂
        decidable_of_iff (r₁.val.1.1 = r₂.val.1.1) (by
          have h₁ := r₁.property.1
          have h₂ := r₂.property.1
          exact ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
            fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩)
  termination_by ts => sizeOf ts.1

theorem normalType_shape {x : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ t ≡ A typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) :
    ∃ v, E[Γ] ⊢ (whnfType hE hΓ t he.left).val ⇓ᵥ x : .sort v := by
  have ⟨_, hw⟩ := (whnfType hE hΓ t he.left).property
  have hn := (normaliseType hE hΓ t he.left).property.1
  have ⟨_, hr, hc⟩ := hn.type_inv
  rw [hr.unique hw, hn.eq_of_defeq hE hΓ (he.sortEq hE hΓ hn.typed) ha] at hc
  exact ⟨_, hc⟩

theorem normalType_typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ e : (whnfType hE hΓ t he.regular).val := by
  have ⟨_, h⟩ := (whnfType hE hΓ t he.regular).property
  exact (TypeEq.ofDefEq h.defeq).conv he

def expectSort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun u => E[Γ] ⊢ e : .sort u :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) :
        (whnfType hE hΓ t ht.regular).val = .sort u := by
      have ⟨_, hc⟩ := normalType_shape hE hΓ (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      generalize (whnfType hE hΓ t ht.regular).val = T at hc ⊢
      cases hc
      rfl
    have hw := normalType_typed hE hΓ ht
    generalize (whnfType hE hΓ t ht.regular).val = T at hw hs
    cases T with
    | sort u => exact .isTrue u hw
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu

def expectForall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun AB : Expr ζ ℓ n × Expr ζ ℓ (n + 1) => E[Γ] ⊢ e : .forallE AB.1 AB.2 :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (he : E[Γ] ⊢ e : .forallE A B) :
        ∃ d c, (whnfType hE hΓ t ht.regular).val = .forallE d c := by
      have hn := (normaliseType hE hΓ (.forallE A B) he.regular).property.1
      have ⟨_, _, _, _, _, _, h⟩ := forallE_inv hn
      have ⟨_, hc⟩ := normalType_shape hE hΓ (Defeq.uniqTy hE hΓ ht he) hn
      rw [h] at hc
      generalize (whnfType hE hΓ t ht.regular).val = T at hc ⊢
      cases hc
      exact ⟨_, _, rfl⟩
    have hw := normalType_typed hE hΓ ht
    generalize (whnfType hE hΓ t ht.regular).val = T at hw hs
    cases T with
    | forallE A B => exact .isTrue (A, B) hw
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he

def expectType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n}
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    (DecidableExists fun A => E[Γ] ⊢ e : A) → Decidable (E[Γ] ⊢ e : t)
  | .isFalse hn => .isFalse fun he => hn ⟨_, he⟩
  | .isTrue A he =>
    letI := checkTypeEq hE hΓ A t he.regular ht
    decidable_of_iff (E[Γ] ⊢ A ≡ t typ) ⟨fun h => h.conv he, Defeq.uniqTy hE hΓ he⟩

structure TypedSubst (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (m : Nat) where
  subst : Subst ζ ℓ m n
  type : Subst ζ ℓ m n
  «ok» : E[Γ] ⊢ ok
  typed : ∀ v, E[Γ] ⊢ subst v : type v

variable {m : Nat}

def TypedSubst.extend (τ : TypedSubst E Γ m) (h : E[Γ] ⊢ e : A) : TypedSubst E Γ (m + 1) where
  subst := τ.subst.extend e
  type := τ.type.extend A
  «ok» := τ.ok
  typed := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa using h
    | cast i => simpa using τ.typed i

def TypedSubst.liftN (τ : TypedSubst E Γ m) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) : TypedSubst E (Γ ++ Δ) (m + k) where
  subst := τ.subst.liftN k
  type := Fin.append (fun i => (τ.type i).wkN k) (fun i => (Γ ++ Δ).get (i.natAdd n))
  «ok» := hΔ.appendCtxWF τ.ok
  typed := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa using (τ.typed i).wkN (Δ := Δ)
    | right i => simpa using (hΔ.appendCtxWF τ.ok).var (i.natAdd n)

def TypedSubst.lift (τ : TypedSubst E Γ m) (h : E[Γ] ⊢ A typ) :
    TypedSubst E (Γ.snoc A) (m + 1) :=
  τ.liftN (Δ := .snoc .nil A) (.snoc .nil (h.imp fun _ h => ⟨trivial, h⟩))

set_option linter.longDeclaration false in
mutual

def inferSubst (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n} (τ : TypedSubst E Γ m) :
    (e : Expr ζ ℓ m) → DecidableExists fun t => E[Γ] ⊢ e.subst τ.subst : t
  | .var v => .isTrue (τ.type v) (τ.typed v)
  | .sort l => .isTrue (.sort (.succ l)) .sortDF
  | .const η ls =>
    .isTrue (E.get η).constType{ls}.wkClosed <|
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      .constDF htype
  | .ind η s ls ps as is =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    have hB := (hE.entryWF η).block
    .ofDecidable (Defeq.ind_typed (a := a) hE τ.ok)
      (fun ⟨hp, ha, hi⟩ => ⟨_, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i))) fun _ =>
    Fin.decideForallLt fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))
  | .ctor η s c ls ps as fds recFds =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    have hB := (hE.entryWF η).block
    .ofDecidable (Defeq.ctor_typed (a := a) hE τ.ok)
      (fun ⟨hp, ha, hf, hr⟩ => ⟨_, .ctor_congr (a₁ := a) (a₂ := a) hE (.id τ.ok) rfl rfl hp ha hf hr⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i))) fun ha =>
    decideAnd (Fin.decideForallLt fun f hlt =>
      expectType hE τ.ok _ ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp hlt).left⟩
        (inferSubst hE τ (fds f))) fun hf =>
    @Nat.decidableForallFin _ _ fun f =>
      expectType hE τ.ok _ ((hB.ctors s c).recursiveFieldExpr (a := a) hE τ.ok f hp ha hf)
        (inferSubst hE τ (recFds f))
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is maj =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    let xs := fun i => Lifting.mk (a.inputs i) (vs i)
      ((preds i).subst (τ.subst.liftN _).lift) ((secs i).subst (τ.subst.liftN _).lift)
    let b := BlockElim.mk u ms cs qs
    let F := Eliminator.ofLiftings η ls a.params xs (b.subst τ.subst)
    have hB := (hE.entryWF η).block
    .ofDecidable (fun h =>
      have ⟨hp, ha, hP, hh, hr, hm, hc, hq, hi, hx⟩ := Defeq.recr_typed (F := F) hE τ.ok h
      ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩)
      (fun ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩ =>
        ⟨_, .recr (F₁ := F) (F₂ := F) rfl rfl hp ha rfl hP hh rfl hr hm hc hq hi hx⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    let ρ i := τ.liftN (hB.inputTele i hp)
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      expectType hE (ρ i).ok _ ⟨_, .sortDF⟩ (inferSubst hE (ρ i) (as i))) fun ha =>
    let υ i := (ρ i).lift ⟨_, ha i⟩
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      expectType hE (υ i).ok (.sort (vs i)) ⟨_, .sortDF⟩ (inferSubst hE (υ i) (preds i))) fun hP =>
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      expectType hE (υ i).ok _ ⟨_, hP i⟩ (inferSubst hE (υ i) (secs i))) fun _ =>
    decideAnd (checkBlock hE τ η ls a.params xs b ⟨hp, fun i => ⟨ha i, rfl, hP i⟩⟩) fun _ =>
    decideAnd (Fin.decideForallLt fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))) fun hi =>
    expectType hE τ.ok (a.ind s (Subst.comp is τ.subst)) ⟨_, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩
      (inferSubst hE τ maj)
  | .quot _ _ α r =>
    .ofDecidable (fun h => h.quot_formation_inv)
      (fun ⟨hα, hr⟩ => ⟨_, .quotDF hα hr⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)
  | .quotMk _ _ α r e =>
    .ofDecidable (fun h => h.quotMk_typed)
      (fun ⟨hα, hr, he⟩ => ⟨_, .quotMkDF hα hr he⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun _ =>
    expectType hE τ.ok _ ⟨_, hα⟩ (inferSubst hE τ e)
  | .quotLift η _ _ α r β f h a =>
    .ofDecidable (fun he => he.quotLift_typed (hE.eqBlock η))
      (fun ⟨hα, hr, hβ, hf, hh, ha⟩ => ⟨_, .quotLiftDF hα hr hβ hf hh ha⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ β)) fun hβ =>
    decideAnd (expectType hE τ.ok _ ⟨_, .forallEDF hα (hβ.wk _) (hβ.wk _)⟩
      (inferSubst hE τ f)) fun hf =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf⟩
      (inferSubst hE τ h)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ a)
  | .quotInd _ _ α r β f e =>
    .ofDecidable (fun h => h.quotInd_typed)
      (fun ⟨hα, hr, hβ, hf, he⟩ => ⟨_, .quotIndDF hα hr hβ hf he
        (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAnd (expectType hE τ.ok _ (by typing) (inferSubst hE τ β)) fun hβ =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.minorType_congr hα hr hβ⟩ (inferSubst hE τ f)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ e)
  | .app f a =>
    (expectForall hE τ.ok (inferSubst hE τ f)).bind
      (fun h => h.app_inv.elim fun A h => h.elim fun B h => ⟨(A, B), h.1⟩) fun ⟨A, B⟩ hf =>
    have hinv : E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ B typ :=
      have ⟨_, hpi⟩ := hf.regular
      hpi.forallE_inv
    .ofDecidable (p := E[Γ] ⊢ a.subst τ.subst : A) (fun h =>
      have ⟨_, _, hf', ha, _⟩ := Defeq.app_inv h
      ((Defeq.uniqTy hE τ.ok hf' hf).forallE_inj hE τ.ok).1.conv ha)
      (fun ha => ⟨B.inst (a.subst τ.subst),
        have ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hinv
        .appDF hA hB hf ha (hB.inst_congr ha)⟩)
      (expectType hE τ.ok A hinv.1 (inferSubst hE τ a))
  | .lam A b =>
    (expectSort hE τ.ok (inferSubst hE τ A)).bind
      (fun h => h.lam_inv.elim fun _ h => h.1) fun u hA =>
    (inferSubst hE (τ.lift ⟨u, hA⟩) b).bind
      (fun h => h.lam_inv.imp fun _ h => h.2.1) fun B hb =>
    .isTrue (.forallE (A.subst τ.subst) B) <|
      have ⟨_, hB⟩ := hb.regular
      .lamDF hA hB hB hb hb
  | .forallE A B =>
    (expectSort hE τ.ok (inferSubst hE τ A)).bind
      (fun h => h.forallE_ty_inv.imp fun _ h => h.elim fun _ h => h.1) fun u hA =>
    let τ' := τ.lift ⟨u, hA⟩
    (expectSort hE τ'.ok (inferSubst hE τ' B)).bind
      (fun h => h.forallE_ty_inv.elim fun _ h => h.imp fun _ h => h.2.1) fun v hB =>
    .isTrue (.sort (.imax u v)) (.forallEDF hA hB hB)
  | .letE A v b =>
    (expectSort hE τ.ok (inferSubst hE τ A)).bind
      (fun h => h.letE_inv.elim fun _ h => h.1) fun u hA =>
    match expectType hE τ.ok _ ⟨u, hA⟩ (inferSubst hE τ v) with
    | .isFalse hn => .isFalse fun ⟨_, h⟩ => have ⟨_, _, hv, _⟩ := h.letE_inv; hn hv
    | .isTrue hv =>
      let r := inferSubst hE (τ.extend hv) b
      have hb : DecidableExists fun t => E[Γ] ⊢ (b.subst τ.subst.lift).inst (v.subst τ.subst) : t := by
        rw [Expr.inst_subst_lift]
        exact r
      hb.bind
        (fun h => h.letE_inv.imp fun _ h => h.2.2.1) fun B hb =>
      .isTrue B <|
        have ⟨_, hB⟩ := hb.regular
        (Defeq.zeta hA hv hB hb).left

def checkChoice (hE : EnvWF E) {n p : Nat} {Γ : Ctx ζ ℓ 0 n} (τ : TypedSubst E Γ p)
    {α : IndArity} {fields} (F : Eliminator ζ ℓ n ⟨α, fields⟩) {m : Nat} (σ : Subst ζ ℓ m n)
    {Δ : Ctx ζ α.nlevels 0 m} {ps : Subst ζ α.nlevels α.nparams m} (hΔ : E[Δ] ⊢ ok)
    (hσ : E[Γ] ⊢ σ ⊣ Δ{F.args.levels})
    (he : Subst.comp ps{F.args.levels} σ = F.args.params)
    (hP : PredicatesWF E Γ F)
    (hm : ∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) {d : FieldSig α} :
    (fd : RecField ζ α.nlevels m d) → (q : FieldElim ζ ℓ p d) →
    RecFieldWF E (E.get F.args.head).block Δ ps fd →
    Decidable (ChoiceEq E Γ F F (fd{F.args.levels}.subst σ) (fd{F.args.levels}.subst σ)
      (q.subst τ.subst) (q.subst τ.subst))
  | _, .skip => fun _ => .isTrue .skip
  | .leaf .., .leaf => fun _ => .isTrue .leaf
  | .input .., .input => fun _ => .isTrue .input
  | .pi t _ b, .pi q => fun hd => by
    have ht : E[Δ] ⊢ t typ := match hd with | .pi ht _ => ⟨_, ht⟩
    have hti : E[Δ{F.args.levels}] ⊢ t{F.args.levels} typ := by
      have ⟨u, h⟩ := ht
      exact ⟨u{F.args.levels}, h.instLevel F.args.levels⟩
    have ht' : E[Γ] ⊢ t{F.args.levels}.subst σ typ := hti.substitution hσ
    let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{F.args.levels}.subst σ)
    let d := checkChoice hE (τ.lift ht') (F.subst Subst.wk)
      σ.lift (hΔ.snoc ht) (SubstEq.lift hti hσ) (Inductive.params_lift he)
      (hP.wkN (Θ := Θ)) (Defeq.motives_wkN (Θ := Θ) hm) b q (match hd with | .pi _ hb => hb)
    exact @decidable_of_decidable_of_iff _ _ d ⟨.pi, fun h => by cases h; assumption⟩
  | .nested (κ := κ) η ls qs args _, .nested ⟨u, ms, cs, rs⟩ es => fun hd =>
    let us := ls{F.args.levels}
    let params := Subst.comp qs{F.args.levels} σ
    let inputs := fun i => (args i){F.args.levels}.subst (σ.liftN (κ.arity i))
    let xs := fun i => (inputs i).interpret E (F.subst (Subst.wkN _)) ((es i).subst (τ.subst.liftN _))
    let b := BlockElim.mk u ms cs rs
    have hB := (hE.entryWF η).block
    have hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p :=
      match hd with | .nested hqs _ _ _ => hqs
    have hp' : ∀ p, E[Γ] ⊢ params p : (E.get η).block.paramType us params p := by
      intro p
      have h := ((hqs p).instLevel F.args.levels).substitution hσ
      rw [Inductive.paramType_instL, Inductive.paramType_subst] at h
      exact h
    have hΔ' (i : Fin κ.nnestables) : E[Δ ++ (E.get η).block.inputTele ls qs i] ⊢ ok :=
      (hB.inputTele i hqs).appendCtxWF hΔ
    have hσ' i := hB.liftInput i hqs hσ
    let d := decideAnd (@Nat.decidableForallFin κ.nnestables _ fun i =>
      checkChoice hE (τ.liftN (hB.inputTele i hp'))
        (F.subst (Subst.wkN (κ.arity i))) (σ.liftN (κ.arity i))
        (hΔ' i) (hσ' i) (Inductive.params_lift he)
        hP.wkN (Defeq.motives_wkN hm)
        (args i) (es i) (match hd with | .nested _ ha _ _ => ha i)) fun he' =>
      have hargs' (i : Fin κ.nnestables) :
          PredicateEq E (Γ ++ (E.get η).block.inputTele us params i)
            ((E.get η).block.inputLevels i){us}
            (xs i) (xs i) := by
        match hd with
        | .nested _ hargs hlevels _ =>
          have ⟨hi, _⟩ := (hargs i).interpret (he' i)
            hE rfl (hΔ' i) ((hB.inputTele i hp').appendCtxWF τ.ok)
            (Inductive.params_lift he) (Inductive.params_lift he) rfl rfl
            hP.wkN.params hP.wkN.inputs rfl (Defeq.motives_wkN hm)
            (hσ' i)
          rw [hlevels i, Level.inst_inst] at hi
          exact hi
      checkBlock hE τ η us params xs b ⟨hp', hargs'⟩
    @decidable_of_decidable_of_iff _ _ d
      ⟨fun ⟨he', hr, hm', hq, hc⟩ => .nested he' hr hm' hc hq, fun h => by
        cases h with
        | nested he' hr hm hc hq => exact ⟨he', hr, hm, hq, hc⟩⟩

@[instance_reducible] def checkBlock (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    (τ : TypedSubst E Γ m)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Subst ζ ℓ ι.nparams n) (xs : (i : Fin ι.nnestables) → Lifting ζ ℓ (n + ι.arity i)) :
    (b : BlockElim ζ ℓ m ι) →
    let F := Eliminator.ofLiftings η ls ps xs (b.subst τ.subst)
    PredicatesWF E Γ F →
    Decidable (
      (E.get F.args.head).block.RecAllowed E F.level ∧
      (∀ t, E[Γ] ⊢ F.motive t : F.motiveType t E) ∧
      (∀ t c j, ChoiceEq E
        (Γ ++ ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels F.args.params)
        (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _))
        (F.args.recField E t c j) (F.args.recField E t c j) (F.choices t c j) (F.choices t c j)) ∧
      ∀ t c, E[Γ] ⊢ F.minor t c : F.caseFnType E t c)
  | ⟨u, ms, cs, qs⟩ => fun hP =>
    let F := Eliminator.ofLiftings η ls ps xs ((BlockElim.mk u ms cs qs).subst τ.subst)
    have hB := (hE.entryWF η).block
    decideAnd inferInstance fun _ =>
    decideAnd (@Nat.decidableForallFin _ _ fun t =>
      expectType hE τ.ok _ (hB.motiveType τ.ok hP.params fun i => (hP.inputs i).type)
        (inferSubst hE τ (ms t))) fun hm =>
    decideAnd (@Nat.decidableForallFin _ _ fun t => @Nat.decidableForallFin _ _ fun c =>
      let C := (E.get η).block.ctors t c
      @Nat.decidableForallFin _ _ fun j =>
        checkChoice hE (τ.liftN ((hB.ctors t c).ordinaryFieldTele hP.params))
          (F.subst (Subst.wkN _)) (F.args.params.liftN _) ((hB.ctors t c).ordinaryCtx hB)
          ((hB.ctors t c).boundOrdinarySubstWF hP.params)
          (by simp [Eliminator.subst, IndArgs.subst])
          hP.wkN (Defeq.motives_wkN hm)
          (C.recursive j) (qs t c j) ((hB.ctors t c).recursive j)) fun hq =>
    @Nat.decidableForallFin _ _ fun t => @Nat.decidableForallFin _ _ fun c =>
      expectType hE τ.ok _ (Eliminator.caseFnType_congr hE τ.ok t c
        rfl rfl hP.params hP.inputs rfl hm (hq t c)).left (inferSubst hE τ (cs t c))

end

def infer (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    DecidableExists fun t => E[Γ] ⊢ e : t := by
  simpa using inferSubst hE ⟨Subst.id, Γ.get, hΓ, hΓ.var⟩ e

def checkIsType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => E[Γ] ⊢ t : .sort u :=
  expectSort hE hΓ (infer hE hΓ t)

def checkAgainst (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Decidable (E[Γ] ⊢ e : t) :=
  expectType hE hΓ t ht (infer hE hΓ e)

def decideDefeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e₁ e₂ t : Expr ζ ℓ n) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  match checkIsType hE hΓ t with
  | .isFalse hn => .isFalse fun h => hn h.regular
  | .isTrue u ht =>
    match checkAgainst hE hΓ e₁ t ⟨u, ht⟩ with
    | .isFalse hn => .isFalse fun h => hn h.left
    | .isTrue h₁ =>
      match checkAgainst hE hΓ e₂ t ⟨u, ht⟩ with
      | .isFalse hn => .isFalse fun h => hn h.right
      | .isTrue h₂ => isDefEq hE hΓ t e₁ e₂ h₁ h₂

theorem checkIsType_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : .sort u) :
    checkIsType hE hΓ t = .isTrue u ht := by
  cases checkIsType hE hΓ t with
  | isFalse hn => exact absurd ⟨_, ht⟩ hn
  | isTrue v hv =>
    have h : v = u := (Defeq.uniqTy hE hΓ hv ht).sort_inj hE hΓ
    cases h
    rfl

def checkField (P : Level ℓ → Prop) [DecidablePred P]
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => P u ∧ E[Γ] ⊢ t : .sort u :=
  (checkIsType hE hΓ t).bind (fun {u} h => ⟨u, h.2⟩) fun u ht =>
    if hu : P u then .isTrue u ⟨hu, ht⟩
    else .isFalse fun ⟨v, hv, ht'⟩ => by
      obtain rfl := DecidableExists.isTrue.inj
        ((checkIsType_eq hE hΓ ht).symm.trans (checkIsType_eq hE hΓ ht'))
      exact hu hv

def checkTele (P : Level ℓ → Prop) [DecidablePred P]
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} :
    (Δ : Ctx ζ ℓ n m) → Decidable (TeleWF E P Γ Δ)
  | .nil => .isTrue .nil
  | .snoc Δ t =>
    match checkTele P hE hΓ Δ with
    | .isFalse hn => .isFalse fun h => hn (Tele.Forall.init h)
    | .isTrue hΔ =>
      match (checkField P hE (hΔ.appendCtxWF hΓ) t).decidable with
      | .isFalse hn => .isFalse fun h => hn (Tele.Forall.last h)
      | .isTrue ht => .isTrue (.snoc hΔ ht)

def checkFields (P : Level ℓ → Prop) [DecidablePred P]
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {k : Nat}
    (ts : (i : Fin k) → Expr ζ ℓ (n + i.val)) :
    DecidableExists fun us : Fin k → Level ℓ => ∀ i,
      P (us i) ∧ E[Γ ++ Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)] ⊢
        ts i : .sort (us i) :=
  Fin.decideFamily fun i h =>
    have hΔ : TeleWF E P Γ (Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)) :=
      .ofEntries fun j => h (j.castLE i.isLt.le) j.isLt
    checkField P hE (hΔ.appendCtxWF hΓ) (ts i)

def checkIdx (hE : EnvWF E) (I : Inductive ζ ι) (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n) (is : Subst ζ ℓ (ι.nindices s) n) :
    Decidable (I.IdxWF E Γ s ls ps is) :=
  @Nat.decidableForallFin _ _ fun i =>
    match checkIsType hE hΓ (I.indexType ls s ps is i) with
    | .isFalse hn => .isFalse fun h => hn h.regular
    | .isTrue u ht => checkAgainst hE hΓ (is i) _ ⟨u, ht⟩

def inferLevels (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {α : IndArity} {d : FieldSig α} :
    PreRecField ζ ℓ n d → Option (d.Levels ℓ)
  | .const t => do
    let .isTrue u _ := checkIsType hE hΓ t | none
    return u
  | .pi t b => do
    let .isTrue u ht := checkIsType hE hΓ t | none
    return (u, ← inferLevels hE (hΓ.snoc ⟨u, ht⟩) b)
  | .leaf _ | .input _ => some ()
  | .nested η ls ps args _ =>
    Fin.mapM fun i => do
      let .isTrue h := checkTele (fun _ => True) hE hΓ ((E.get η).block.inputTele ls ps i) | none
      inferLevels hE (h.appendCtxWF hΓ) (args i)

theorem inferLevels_eq (hE : EnvWF E) {I : Inductive ζ ι}
    {Γ : Ctx ζ ι.nlevels 0 n} (hΓ : E[Γ] ⊢ ok) {ps : Subst ζ ι.nlevels ι.nparams n}
    {d : FieldSig ι.toIndArity} (fd : PreRecField ζ ι.nlevels n d) (us : d.Levels ι.nlevels)
    (h : RecFieldWF E I Γ ps (fd.withLevels us)) :
    inferLevels hE hΓ fd = some us := by
  induction fd with
  | const t =>
    cases h with
    | const ht => rw [inferLevels, checkIsType_eq hE hΓ ht]; rfl
  | pi t b ih =>
    cases h with
    | pi ht hb =>
      rw [inferLevels, checkIsType_eq hE hΓ ht]
      simp only [ih (hΓ.snoc ⟨_, ht⟩) _ hb]
      rfl
  | leaf | input => rfl
  | nested η ls qs args is ih =>
    cases h with
    | nested hp ha _ _ =>
      rw [inferLevels]
      apply Fin.mapM_eq_pure
      intro i
      have ht := (hE.entryWF η).block.inputTele i hp
      cases checkTele (fun _ => True) hE hΓ ((E.get η).block.inputTele ls qs i) with
      | isTrue h => exact ih i (h.appendCtxWF hΓ) _ (ha i)
      | isFalse hn => exact absurd ht hn

def checkRecField (hE : EnvWF E) (I : Inductive ζ ι) {n : Nat}
    {Γ : Ctx ζ ι.nlevels 0 n} (hΓ : E[Γ] ⊢ ok) (ps : Subst ζ ι.nlevels ι.nparams n)
    {d : FieldSig ι.toIndArity} :
    (fd : RecField ζ ι.nlevels n d) → Decidable (RecFieldWF E I Γ ps fd)
  | .const t u =>
    match checkAgainst hE hΓ t (.sort u) ⟨_, .sortDF⟩ with
    | .isTrue ht => .isTrue (.const ht)
    | .isFalse hn => .isFalse fun h => by cases h; contradiction
  | .pi t u b =>
    match checkAgainst hE hΓ t (.sort u) ⟨_, .sortDF⟩ with
    | .isFalse hn => .isFalse fun h => by cases h; contradiction
    | .isTrue ht =>
      match checkRecField hE I (hΓ.snoc ⟨u, ht⟩) (ps.comp Subst.wk) b with
      | .isTrue hb => .isTrue (.pi ht hb)
      | .isFalse hn => .isFalse fun h => by cases h; contradiction
  | .leaf (t := s) is =>
    match checkIdx hE I hΓ (s := s) Level.param ps is with
    | .isTrue hi => .isTrue (.leaf hi)
    | .isFalse hn => .isFalse fun h => by cases h; contradiction
  | .input (i := i) xs =>
    let d := @Nat.decidableForallFin (ι.arity i)
      (fun j => E[Γ] ⊢ xs j : I.inputType Level.param ps i xs j) fun j =>
      match checkIsType hE hΓ (I.inputType Level.param ps i xs j) with
      | .isFalse hn => .isFalse fun h => hn h.regular
      | .isTrue u ht => checkAgainst hE hΓ (xs j) _ ⟨u, ht⟩
    match d with
    | .isTrue hx => .isTrue (.input hx)
    | .isFalse hn => .isFalse fun h => by cases h; contradiction
  | .nested (κ := κ) (t := t) η ls qs args is =>
    have hB := (hE.entryWF η).block
    let d := decideAnd (Fin.decideForallLt (P := fun p =>
        E[Γ] ⊢ qs p : (E.get η).block.paramType ls qs p) fun p h =>
      checkAgainst hE hΓ (qs p) _ (Inductive.paramType_isType hB p h)) fun hp =>
      decideAnd (@Nat.decidableForallFin κ.nnestables _ fun i =>
        checkRecField hE I ((hB.inputTele i hp).appendCtxWF hΓ)
          (ps.comp (Subst.wkN _)) (args i)) fun _ =>
      decideAnd (inferInstanceAs (Decidable (∀ i,
        (args i).level E I Level.param = ((E.get η).block.inputLevels i){ls}))) fun _ =>
      checkIdx hE (E.get η).block hΓ (s := t) ls qs is
    match d with
    | .isTrue ⟨hp, ha, hl, hi⟩ => .isTrue (.nested hp ha hl hi)
    | .isFalse hn => .isFalse fun h => by
      cases h with
      | nested hp ha hl hi => exact hn ⟨hp, ha, hl, hi⟩

def checkCtorDecl (hE : EnvWF E) (I : Inductive ζ ι)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hord : ∀ f, FieldWF E I (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
      ((I.ctors s c).ordinary f)) :
    Decidable (CtorWF E I (I.ctors s c)) :=
  have hΓo : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    (Ctor.wfOrdinaryTeleAux (ctor := I.ctors s c) _ le_rfl hord).appendCtxWF hΓp
  match @Nat.decidableForallFin _ _ (fun j =>
      checkRecField hE I hΓo (Subst.wkN _) ((I.ctors s c).recursive j)) with
  | .isFalse hn => .isFalse fun h => hn h.recursive
  | .isTrue hrec =>
    if hl : ∀ j, I.LevelOK (((I.ctors s c).recursive j).level E I Level.param) then
      match checkIdx hE I hΓo (s := s) Level.param (Subst.wkN _) (I.ctors s c).targetIndices with
      | .isFalse hn => .isFalse fun h => hn h.targetIndices
      | .isTrue hidx => .isTrue ⟨hord, hrec, hl, hidx⟩
    else .isFalse fun h => hl h.levelOK

def checkPreInductive (hE : EnvWF E) (pre : PreInductive ζ ι) :
    DecidableExists fun levels => EntryWF E (.inductive (pre.withLevels levels)) :=
  match checkTele (fun _ => True) hE (Γ := .nil) .nil pre.params with
  | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.params
  | .isTrue hparams =>
    have hΓp := hparams.ctxWF
    let ordinary := Fin.decideFamily fun s : Fin ι.nsorts => fun _ =>
      Fin.decideFamily fun c : Fin (ι.nctors s) => fun _ =>
        checkFields (fun u => pre.level = .zero ∨ u ≤ pre.level) hE hΓp (pre.ctors s c).ordinary
    ordinary.bind (fun {levels} h => ⟨fun s c => (levels s c).ordinary, fun s c f =>
      have hf := (h.block.ctors s c).ordinary f
      ⟨hf.levelOK, hf.typeExact⟩⟩) fun us hord =>
    let recursive := Fin.mapM fun s : Fin ι.nsorts => Fin.mapM fun c : Fin (ι.nctors s) =>
      have hΔ : TeleWF E (fun u => pre.level = .zero ∨ u ≤ pre.level) pre.params
          (pre.ctors s c).ordinaryTele := .ofEntries fun f => ⟨_, hord s c f⟩
      Fin.mapM fun j => inferLevels hE (hΔ.appendCtxWF hΓp) ((pre.ctors s c).recursive j)
    have hr (levels) (hwf : EntryWF E (.inductive (pre.withLevels levels))) :
        recursive = some (fun s c => (levels s c).recursive) :=
      Fin.mapM_eq_pure fun s => Fin.mapM_eq_pure fun c => Fin.mapM_eq_pure fun j =>
        inferLevels_eq hE _ ((pre.ctors s c).recursive j) _ ((hwf.block.ctors s c).recursive j)
    match he : recursive with
    | none => .isFalse fun ⟨levels, hwf⟩ => by cases hr levels hwf
    | some vs =>
      let levels := fun s c => CtorLevels.mk (ι := ι) (s := s) (c := c) (us s c) (vs s c)
      let I := pre.withLevels levels
      let d := decideAnd (@Nat.decidableForallFin ι.nnestables _ fun i =>
        checkTele (fun _ => True) hE hΓp (I.inputs i)) fun _ =>
        decideAnd (@Nat.decidableForallFin ι.nsorts _ fun s =>
          checkTele (fun _ => True) hE hΓp (I.indices s)) fun _ =>
        @Nat.decidableForallFin ι.nsorts _ fun s => @Nat.decidableForallFin (ι.nctors s) _ fun c =>
          checkCtorDecl hE I hΓp s c fun f => ⟨(hord s c f).2, (hord s c f).1⟩
      match d with
      | .isTrue ⟨ha, hi, hc⟩ => .isTrue levels (.inductive ⟨hparams, ha, hi, hc⟩)
      | .isFalse hn => .isFalse fun ⟨ls, hwf⟩ => by
        have hv := Option.some.inj (hr ls hwf)
        have hu : us = fun s c => (ls s c).ordinary := by
          funext s c f
          have h₁ := (hord s c f).2
          have h₂ := ((hwf.block.ctors s c).ordinary f).typeExact
          have hΔ : TeleWF E (fun u => pre.level = .zero ∨ u ≤ pre.level) pre.params
              ((pre.ctors s c).ordinaryTeleAux f.val (by omega)) :=
            .ofEntries fun j => ⟨_, hord s c (j.castLE f.isLt.le)⟩
          exact DecidableExists.isTrue.inj
            ((checkIsType_eq hE (hΔ.appendCtxWF hΓp) h₁).symm.trans (checkIsType_eq hE _ h₂))
        have h : levels = ls := by
          funext s c
          simp [levels, hu, hv]
        rw [← h] at hwf
        exact hn ⟨hwf.block.inputs, hwf.block.indices, hwf.block.ctors⟩

end Metalean.Checker.Slow

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.FreeM
public import Metalean.Normalisation.Fundamental

@[expose] public section

namespace Metalean.Checker.Safe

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
  dite_eq_right (not_exists.mpr h)

end

variable {α : Type}

scoped instance (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) :
    Decidable (SingletonCase E η c) :=
  decidable_of_iff
    ((∀ j, j = c) ∧ (∀ _ : Fin (ι.ctors s c).nfields, False) ∧
      (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧ ¬IsStructure ι s c)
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
  select (IsStructure ι s)
    (fun c _ => pure (some (F.iotaRhs E s c
      (fun f => .proj f.val a) (fun j => .proj ((ι.ctors s c).nfields + j.val) a))))
    (select (SingletonCase E F.args.head) (fun c h => do
      let js := (D.ctors s c).targetIndex F.args.levels F.args.params h.fields.elim
      let xs ← indices Γ F.args.head s F.args.levels F.args.params is
      let ys ← indices Γ F.args.head s F.args.levels F.args.params js
      pure (if xs = ys then some (F.iotaRhs E s c h.fields.elim h.recursive.elim)
        else none)) (pure none))

variable (E) in
def stuckRecr (a : Expr ζ ℓ n) : Option (Expr ζ ℓ n) :=
  select (IsStructure ι s) (fun c _ => some (F.iotaRhs E s c
    (fun f => .proj f.val a) (fun j => .proj ((ι.ctors s c).nfields + j.val) a))) none

def dataRecr : Expr ζ ℓ n → FreeM (Query E ℓ) (Option (Expr ζ ℓ n))
  | .ctor (ι := ι') _ t c _ _ _ fs rs =>
    if he : ι' = ι then by
      subst ι'
      exact if ht : t = s then by
        subst t
        exact pure (some (F.iotaRhs E s c fs rs))
      else .invalid
    else .invalid
  | a => pure (stuckRecr E s F a)

def projStep (idx : Nat) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .ctor (ι := ι) _ s c _ _ _ fs rs => ((ι.ctors s c).field? idx).map (Sum.elim fs rs)
  | _ => none

def betaStep (a : Expr ζ ℓ n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .lam _ b => some (b.inst a)
  | _ => none

def quotIotaStep (f : Expr ζ ℓ n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .quotMk _ _ _ _ b => some (.app f b)
  | _ => none

variable (E) in
def reduce : Expr ζ ℓ n → FreeM (Query E ℓ) (Option (Expr ζ ℓ n))
  | .const (kind := .def) η ls => pure (some (Expr.subst Fin.elim0 (E.get η).defValue{ls}))
  | .letE _ v b => pure (some (b.inst v))
  | .app f a => do
    if let some g ← reduce f then pure (some (.app g a))
    else pure (betaStep a f)
  | .quotLift η u v d r b f h a => do
    if let some a' ← reduce a then pure (some (.quotLift η u v d r b f h a'))
    else pure (quotIotaStep f a)
  | .proj idx a => do
    if let some a' ← reduce a then pure (some (.proj idx a'))
    else pure (projStep idx a)
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is a =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    if (E.get η).block.level{ls} = .zero then proofRecr Γ s F is a
    else do
      if let some a' ← reduce a then pure (some (F.apply s is a'))
      else dataRecr s F a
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
    if h : kind ≠ .def then pure (.const η ls h, Expr.subst Fin.elim0 (E.get η).constType{ls})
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
  | .proj idx a => do
    let (a', A) ← of (.neutral Γ a)
    let .ind (ι := ι) η s ls ps as _ ← of (.head Γ A) | .invalid
    select (Projectible ι s) (fun c h => do
      let some f := (ι.ctors s c).field? idx | .invalid
      pure (.proj idx a', h.projectionType E ⟨η, ls, ps, as⟩ f a)) .invalid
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
  | .ind (ι := ι) η s ls ps as _ => select (IsStructure ι s) (fun c h => do
    let b := IndArgs.mk η ls ps as
    let ps' ← params Γ η ls ps
    let as' ← inputs Γ η ls ps as
    let fs' ← Fin.mapM fun f => of (.term Γ (.proj f.val a) (h.projType E b f a))
    let rs' ← Fin.mapM fun j =>
      of (.term Γ (.proj ((ι.ctors s c).nfields + j.val) a) (h.projRecursiveType E b j a))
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
    ∀ j, ¬IsStructure ι s j := by
  intro j
  rw [h.unique j]
  exact h.nonstruct

private theorem dataRecr_ne (h : E[Γ] ⊢ a whne) :
    dataRecr (E := E) s F a = pure (stuckRecr E s F a) := by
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
      A = .ind η s ls ps as is → ¬IsStructure ι s c)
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
    | beta | zeta | quotIota => exact .done
    | delta =>
      rw [reduce, Expr.subst_closed]
      exact .done
    | app _ _ ih | quotLift _ _ ih | proj _ _ ih => exact .bind ih .done
    | projCtor hf =>
      cases hf
      refine .bind .done ?_
      simp [projStep]
      exact .done
    | recr hz _ _ ih =>
      exact .ite_false hz (.bind ih .done)
    | iota hz =>
      refine .ite_false hz ?_
      refine .bind .done ?_
      simp [dataRecr]
      exact .done
    | eta hs hz hn _ ihn =>
      exact .ite_false hz (.bind ihn (by
        rw [dataRecr_ne hn, stuckRecr, select_yes hs (fun c _ => hs.ctor_unique c)]
        exact .done))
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
    | app hn _ ih | quotLift hn _ ih | proj hn _ ih =>
      exact .bind ih (by cases hn <;> exact .done)
    | recr hz hn hs _ ih =>
      exact .ite_false hz (.bind ih (by
        rw [dataRecr_ne hn, stuckRecr, select_no hs]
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
      | «axiom» | «opaque» =>
        rw [← Expr.subst_closed _ Fin.elim0]
        exact .of .done
    | app _ _ _ _ _ ihf _ iht _ iha =>
      exact .of (.bind ihf (.bind iht (.bind iha.1 .done)))
    | quotLift _ _ _ _ _ _ _ _ ihα _ ihr _ ihβ _ ihf _ ihh _ iha =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      have ⟨_, _, _, hβ⟩ := ihβ.2 _ rfl
      exact .of (.bind hα (.bind ihr.1 (.bind hβ (.bind ihf.1 (.bind ihh.1 (.bind iha .done))))))
    | proj hs hf _ _ _ _ iha _ iht =>
      cases hf
      refine .of (.bind iha (.bind iht ?_))
      simp only [select_yes hs (fun c _ => hs.ctor_unique c), CtorSig.field?_index]
      exact .done
    | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihP _ ihsec _ ihm _ ihc _ ihq _ ihi _ iha =>
      exact .of (.bind (.mapM fun p => (ihp p).1) (.bind (.mapM fun i => (ihas i).1)
        (.bind (.mapM fun i => (ihP i).1) (.bind (.mapM fun i => (ihsec i).1)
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

end Metalean.Checker.Safe

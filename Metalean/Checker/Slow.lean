/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control
public import Metalean.Normalisation.Fundamental
public import Metalean.Syntax.Expr.Zeta
public import Metalean.Syntax.Inductive.Pre
import Metalean.Meta.Judgement
import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Slow

inductive Program (Q : Type → Type 1) (α : Type) : Type 1 where
  | done (a : α)
  | call {β : Type} (q : Q β) (f : β → Program Q α)
  | invalid

namespace Program

variable {Q : Type → Type 1} {α β γ : Type}

protected def bind (f : α → Program Q β) : Program Q α → Program Q β
  | .done a => f a
  | .call q k => .call q fun b => (k b).bind f
  | .invalid => .invalid

instance : Monad (Program Q) where
  pure := .done
  bind p f := p.bind f

def ask (q : Q α) : Program Q α := .call q .done

theorem assoc (p : Program Q α) (f : α → Program Q β) (g : β → Program Q γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  induction p with
  | done | invalid => rfl
  | call q k ih => exact congrArg (call q) (funext ih)

theorem bind_done (p : Program Q α) : (p >>= done) = p := by
  induction p with
  | done | invalid => rfl
  | call q k ih => exact congrArg (call q) (funext ih)

abbrev Body (Q : Type → Type 1) := ∀ {α}, Q α → Program Q α

judgement Returns (body : Body Q) {α : Type} : Program Q α → α → Prop where

  ──────────────────── done {a}
  Returns body (.done a) a

  Returns body (body q >>= f) a
  ──────────────────── call {β : Type} {q : Q β} {f : β → Program Q α} {a}
  Returns body (.call q f) a

variable {body : Body Q} {p : Program Q α} {a : α} {b : β}

theorem Returns.bind {f : α → Program Q β} (hp : Returns body p a)
    (hf : Returns body (f a) b) : Returns body (p >>= f) b := by
  induction hp with
  | done => exact hf
  | call _ ih =>
    have h := ih hf
    rw [assoc] at h
    exact .call h

theorem Returns.ask {q : Q α} (h : Returns body (body q) a) : Returns body (ask q) a :=
  .call (by rw [bind_done]; exact h)

theorem Returns.seq {f : Program Q (α → β)} {g : α → β}
    (hf : Returns body f g) (ha : Returns body p a) : Returns body (f <*> p) (g a) :=
  Returns.bind (f := fun g => p >>= fun a => pure (g a)) hf (Returns.bind ha .done)

theorem Returns.map (f : α → β) (h : Returns body p a) : Returns body (f <$> p) (f a) :=
  Returns.bind (f := fun a => pure (f a)) h .done

theorem Returns.mapM {n : Nat} {δ : Fin n → Type} {f : (i : Fin n) → Program Q (δ i)}
    {xs : (i : Fin n) → δ i} (h : ∀ i, Returns body (f i) (xs i)) :
    Returns body (Fin.mapM f) xs := by
  induction n with
  | zero =>
    rw [Fin.mapM]
    rw [show xs = fun i => i.elim0 from funext fun i => i.elim0]
    exact .done
  | succ n ih =>
    rw [Fin.mapM]
    have h₁ := ih (δ := fun i => δ i.succ) (f := fun i => f i.succ)
      (xs := fun i => xs i.succ) fun i => h i.succ
    refine Eq.mp (congrArg (Returns body _) ?_) (.seq (.map _ (h 0)) h₁)
    funext i
    cases i using Fin.cases <;> rfl

private inductive Subcall (body : Body Q) : Program Q α → Program Q α → Prop where
  | call {β : Type} {q : Q β} {f : β → Program Q α} : Subcall body (body q >>= f) (.call q f)

private theorem Returns.acc (h : Returns body p a) : Acc (Subcall body) p := by
  induction h with
  | done => exact .intro _ fun _ h => nomatch h
  | call _ ih => exact .intro _ fun _ h => by cases h; exact ih

theorem Returns.unique {a' : α} (h : Returns body p a) (h' : Returns body p a') :
    a = a' := by
  induction h with
  | done => cases h'; rfl
  | call _ ih => cases h' with | call h' => exact ih h'

private def eval (body : Body Q) (p : Program Q α) (h : ∃ a, Returns body p a) :
    {a // Returns body p a} := by
  let D := {p : Program Q α // ∃ a, Returns body p a}
  have wf : WellFounded (InvImage (Subcall body) (Subtype.val : D → _)) :=
    ⟨fun p => InvImage.accessible _ p.property.choose_spec.acc⟩
  refine wf.fix (C := fun p => {a // Returns body p.val a}) ?_ ⟨p, h⟩
  intro ⟨p, hp⟩ rec
  cases p with
  | done a => exact ⟨a, .done⟩
  | invalid => exact False.elim (by have ⟨_, h⟩ := hp; cases h)
  | call q f =>
    have hs : ∃ a, Returns body (body q >>= f) a := by
      have ⟨a, ha⟩ := hp
      cases ha with | call h => exact ⟨a, h⟩
    let r := rec ⟨_, hs⟩ .call
    exact ⟨r.val, .call r.property⟩

@[no_expose] def run (body : Body Q) (p : Program Q α) {P : α → Prop}
    (h : ∃ a, Returns body p a ∧ P a) :
    {a // P a} :=
  let r := eval body p (h.imp fun _ h => h.1)
  ⟨r.val, by
    have ⟨a, hr, ha⟩ := h
    exact r.property.unique hr ▸ ha⟩

end Program

open Normalisation Program

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

inductive Query (E : Env ζ) (ℓ : Nat) : Type → Type 1 where
  | head {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Query E ℓ (Expr ζ ℓ n)
  | type {n : Nat} (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    Query E ℓ ((Form E ℓ n .normal × Level ℓ) × Expr ζ ℓ n)
  | term {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Query E ℓ (Form E ℓ n .normal)
  | neutral {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Query E ℓ (Form E ℓ n .neutral × Expr ζ ℓ n)

namespace Query

section

variable {α : Type*}

def select {k : Nat} (P : Fin k → Prop) [DecidablePred P]
    (yes : ∀ i, P i → α) (no : α) : α :=
  if h : ∃ i, P i then yes _ (Fin.find_spec h) else no

theorem select_yes {k : Nat} {P : Fin k → Prop} [DecidablePred P] {i : Fin k}
    {yes : ∀ j, P j → α} {no : α} (h : P i) (hu : ∀ j, P j → j = i) :
    select P yes no = yes i h := by
  unfold select
  rw [dite_eq_left (show ∃ j, P j from ⟨i, h⟩)]
  exact congrArg (fun j : Subtype P => yes j.val j.property)
    (show (⟨_, Fin.find_spec (show ∃ j, P j from ⟨i, h⟩)⟩ : Subtype P) = ⟨i, h⟩ from
      Subtype.ext (hu _ (Fin.find_spec _)))

theorem select_no {k : Nat} {P : Fin k → Prop} [DecidablePred P]
    {yes : ∀ j, P j → α} {no : α} (h : ∀ j, ¬P j) : select P yes no = no :=
  dite_eq_right (not_exists.mpr h)

end

variable {α : Type}

scoped instance (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Decidable (SingletonCase (E := E) η (s := s) c) :=
  decidable_of_iff
    ((∀ j, j = c) ∧ (∀ _ : Fin (ι.ctors s c).nfields, False) ∧
      (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧ ¬(E.get η).block.IsStructure s c)
    ⟨fun ⟨hu, hf, hr, hn⟩ => ⟨hu, ⟨hf⟩, ⟨hr⟩, hn⟩,
      fun h => ⟨h.unique, h.fields.elim, h.recursive.elim, h.nonstruct⟩⟩

section

variable (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
  (cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n)
  (is : Fin (ι.nindices s) → Expr ζ ℓ n)
  (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α)

def params :=
  Fin.mapM fun p => ask (Query.term (E := E) Γ (ps p) ((E.get η).block.paramType ls ps p))

def indices :=
  Fin.mapM fun i => ask (Query.term (E := E) Γ (is i) ((E.get η).block.indexType ls s ps is i))

def proofRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) α :=
  let D := (E.get η).block
  select (D.IsStructure s)
    (fun c h => next (D.iotaRhs η ls u ps ms cs s c (fun f => h.projTerm η ls ps f a) h.recursive))
    (select (SingletonCase (E := E) η (s := s)) (fun c h => do
      let js := (D.ctors s c).targetIndex ls ps h.fields.elim
      let xs ← indices Γ η s ls ps is
      let ys ← indices Γ η s ls ps js
      if xs = ys then next (D.iotaRhs η ls u ps ms cs s c h.fields.elim h.recursive.elim)
      else stop) stop)

def stuckRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) α :=
  let D := (E.get η).block
  select (D.IsStructure s) (fun c h =>
    let fs := fun f => h.projTerm η ls ps f a
    if ∃ f, Expr.recr η s ls u ps ms cs is a = fs f then stop
    else next (D.iotaRhs η ls u ps ms cs s c fs h.recursive)) stop

def dataRecr : Expr ζ ℓ n → Program (Query E ℓ) α
  | .ctor (ι := ι') _ t c _ _ fs rs =>
    if he : ι' = ι then by
      subst ι'
      exact if ht : t = s then by
        subst t
        exact next ((E.get η).block.iotaRhs η ls u ps ms cs s c fs rs)
      else .invalid
    else .invalid
  | a => stuckRecr η s ls u ps ms cs is stop next a

def applyFn (a : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) α
  | .lam _ b => next (b.inst a)
  | _ => stop

def liftQuot (f : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) α
  | .quotMk _ _ _ _ b => next (.app f b)
  | _ => stop

def reduce (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α) :
    Expr ζ ℓ n → Program (Query E ℓ) α
  | .const (kind := .def) η ls => next (E.get η).defValue{ls}.wkClosed
  | .letE _ v b => next (b.inst v)
  | .app f a => reduce (applyFn stop next a f) (fun g => next (.app g a)) f
  | .quotLift η u v d r b f h a =>
    reduce (liftQuot stop next f a) (fun a' => next (.quotLift η u v d r b f h a')) a
  | .recr η s ls u ps ms cs is a =>
    if (E.get η).block.level{ls} = .zero then proofRecr Γ η s ls u ps ms cs is stop next a
    else reduce (dataRecr η s ls u ps ms cs is stop next a)
      (fun a' => next (.recr η s ls u ps ms cs is a')) a
  | _ => stop

def readRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n) :=
  let D := (E.get η).block
  select (D.IsStructure s) (fun _ h =>
    select (fun f => Expr.recr η s ls u ps ms cs is a = h.projTerm η ls ps f a) (fun f _ => do
      let ps' ← params Γ η ls ps
      let (a', _) ← ask (.neutral Γ a)
      pure (.proj η h ls ps' f a', h.projType η ls ps f a)) .invalid) do
    let ps' ← params Γ η ls ps
    let ms' ← Fin.mapM fun t => ask (.term Γ (ms t) (D.motiveType η ls ps u t))
    let cs' ← Fin.mapM fun t => Fin.mapM fun c => ask (.term Γ (cs t c) (D.caseFnType η ls ps ms t c))
    let is' ← indices Γ η s ls ps is
    let a' ← ask (.term Γ a (.ind η s ls ps is))
    pure (.recr η s ls u ps' ms' cs' is' a', Inductive.motiveResult (ms s) is a)

def readNeutral : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n)
  | .var i => pure (.var i, Γ.get i)
  | .const (kind := kind) η ls =>
    if h : kind ≠ .def then pure (.const η ls h, (E.get η).constType{ls}.wkClosed)
    else .invalid
  | .app f a => do
    let (f', F) ← ask (.neutral Γ f)
    let .forallE A B ← ask (.head Γ F) | .invalid
    pure (.app f' (← ask (.term Γ a A)), B.inst a)
  | .quotLift η u v d r b f h a => do
    let (d', _) ← ask (.type Γ d)
    let r' ← ask (.term Γ r (Quot.relType d))
    let (b', _) ← ask (.type Γ b)
    let f' ← ask (.term Γ f (.forallE d b.wk))
    let h' ← ask (.term Γ h (Quot.compatType (E.get η).eqHead v d r b f))
    let (a', _) ← ask (.neutral Γ a)
    pure (.quotLift η u v d'.1 r' b'.1 f' h' a', b)
  | .recr η s ls u ps ms cs is a => readRecr Γ η s ls u ps ms cs is a
  | _ => .invalid

def readType : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal × Level ℓ)
  | .sort u => pure (.sort u, .succ u)
  | .forallE A B => do
    let ((d, u), _) ← ask (.type Γ A)
    let ((c, v), _) ← ask (.type (Γ.snoc A) B)
    pure (.forallE d c, .imax u v)
  | .ind η s ls ps is => do
    let ps' ← params Γ η ls ps
    let is' ← indices Γ η s ls ps is
    pure (.ind η s ls ps' is', (E.get η).block.level{ls})
  | .quot η u d r => do
    let ((d', _), _) ← ask (.type Γ d)
    pure (.quot η u d' (← ask (.term Γ r (Quot.relType d))), .max .one u)
  | a => do
    let (z, T) ← ask (.neutral Γ a)
    let .sort u ← ask (.head Γ T) | .invalid
    pure (.ne z, u)

def readData : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal)
  | .ctor η s c ls ps fs rs => do
    let C := (E.get η).block.ctors s c
    let ps' ← params Γ η ls ps
    let fs' ← Fin.mapM fun f => ask (.term Γ (fs f) (C.ordinaryFieldExpr ls ps fs f))
    let rs' ← Fin.mapM fun r => ask (.term Γ (rs r) (C.recursiveFieldExpr η ls ps fs r))
    pure (.ctor η s c ls ps' fs' rs')
  | .quotMk η u d r a => do
    let ((d', _), _) ← ask (.type Γ d)
    let r' ← ask (.term Γ r (Quot.relType d))
    pure (.quotMk η u d' r' (← ask (.term Γ a d)))
  | a => do pure (.ne (← ask (.neutral Γ a)).1)

def canonical (a : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal)
  | .sort _ => do pure (← readType Γ a).1
  | .forallE A B => do
    let ((d, _), _) ← ask (.type Γ A)
    let b ← ask (.term (Γ.snoc A) (.app a.wk (.var (Fin.last n))) B)
    pure (.lam d b)
  | .ind η s ls ps _ => select ((E.get η).block.IsStructure s) (fun c h => do
    let ps' ← params Γ η ls ps
    let fs' ← Fin.mapM fun f => ask (.term Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a))
    pure (.ctor η s c ls ps' fs' h.no_recursive.elim)) (readData Γ a)
  | _ => readData Γ a

end

def body : Query E ℓ α → Program (Query E ℓ) α
  | .head Γ a => reduce Γ (pure a) (fun b => ask (.head Γ b)) a
  | .type Γ A => do
    let T ← ask (.head Γ A)
    pure (← readType Γ T, T)
  | .term Γ a A => do
    let T ← ask (.head Γ A)
    let (d, u) ← readType Γ T
    if u = .zero then pure (.proof d)
    else canonical Γ (← ask (.head Γ a)) T
  | .neutral Γ a => readNeutral Γ a

end Query

open Query

variable {a b A T : Expr ζ ℓ n} {x : Form E ℓ n .normal} {z : Form E ℓ n .neutral}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ms : Fin ι.nsorts → Expr ζ ℓ n} {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}

abbrev Runs {α : Type} (p : Program (Query E ℓ) α) (a : α) := Returns Query.body p a

private theorem not_structure (h : SingletonCase (E := E) η (s := s) c) :
    ∀ j, ¬(E.get η).block.IsStructure s j := by
  intro j
  rw [h.unique j]
  exact h.nonstruct

private theorem dataRecr_ne {α : Type} (stop : Program (Query E ℓ) α)
    (next : Expr ζ ℓ n → Program (Query E ℓ) α) (h : E[Γ] ⊢ a whne) :
    dataRecr η s ls u ps ms cs is stop next a = stuckRecr η s ls u ps ms cs is stop next a := by
  cases h <;> rfl

private theorem readType_ne (h : E[Γ] ⊢ a whne)
    (hn : Runs (ask (.neutral Γ a)) (z, T))
    (ht : Runs (E := E) (ask (.head Γ T)) (.sort u)) :
    Runs (readType Γ a) (.ne z, u) := by
  cases h <;> exact .bind hn (.bind ht .done)

private theorem readData_ne (h : E[Γ] ⊢ a whne) (hn : Runs (ask (.neutral Γ a)) (z, T)) :
    Runs (readData Γ a) (.ne z) := by
  cases h <;> exact .bind hn .done

private theorem canonical_ne (h : E[Γ] ⊢ a whne)
    (hp : ∀ D C, A ≠ Expr.forallE D C)
    (hs : ∀ {ι} (η : Head ζ (.inductive ι)) s ls ps is c,
      A = .ind η s ls ps is → ¬(E.get η).block.IsStructure s c)
    (hn : Runs (ask (.neutral Γ a)) (z, T))
    (ht : ∀ u, A = .sort u → Runs (E := E) (ask (.head Γ T)) (.sort u)) :
    Runs (Query.canonical Γ a A) (.ne z) := by
  cases A with
  | sort u => exact .bind (readType_ne h hn (ht u rfl)) .done
  | forallE => exact (hp _ _ rfl).elim
  | ind => rw [Query.canonical, select_no (fun c => hs _ _ _ _ _ c rfl)]; exact readData_ne h hn
  | _ => exact readData_ne h hn

private theorem neutral (h : Runs (readNeutral Γ a) (z, T)) :
    Runs (ask (.neutral Γ a)) (z, T) :=
  .ask h

private theorem canonical_sort (h : Runs (readType Γ a) (x, u)) :
    Runs (Query.canonical Γ a (.sort u)) x ∧
    ∀ v, Expr.sort u = (Expr.sort v : Expr ζ ℓ n) → Runs (readType Γ a) (x, v) := by
  refine ⟨.bind h .done, ?_⟩
  intro v he
  cases he
  exact h

theorem executes (h : E[Γ] ⊢ a ⇓ x : A) :
    Runs (ask (.term Γ a A)) x ∧
    ∀ u, A = .sort u →
    ∃ b, (E[Γ] ⊢ a ↠ b : .sort u) ∧ Runs (ask (.type Γ a)) ((x, u), b) := by
  apply Normalises.rec
    (motive_1 := fun {n} Γ a b _ => ∀ (stop : Program (Query E ℓ) (Expr ζ ℓ n)) next y,
      Runs (next b) y → Runs (reduce Γ stop next a) y)
    (motive_2 := fun {n} Γ a _ => ∀ (stop : Program (Query E ℓ) (Expr ζ ℓ n)) next y,
      Runs stop y → Runs (reduce Γ stop next a) y)
    (motive_3 := fun {n} Γ a _ => ∀ (stop : Program (Query E ℓ) (Expr ζ ℓ n)) next y,
      Runs stop y → Runs (reduce Γ stop next a) y)
    (motive_4 := fun Γ a b _ _ => Runs (E := E) (ask (.head Γ a)) b)
    (motive_5 := fun Γ a x A _ => Runs (ask (.term Γ a A)) x ∧
      ∀ u, A = .sort u →
      ∃ b, (E[Γ] ⊢ a ↠ b : .sort u) ∧ Runs (ask (.type Γ a)) ((x, u), b))
    (motive_6 := fun Γ a z A _ => Runs (ask (.neutral Γ a)) (z, A))
    (motive_7 := fun Γ a x A _ => Runs (Query.canonical Γ a A) x ∧
      ∀ u, A = .sort u → Runs (readType Γ a) (x, u)) (t := h)
  all_goals intros
  case beta hy | zeta hy | delta hy | quotIota hy => exact hy
  case app ih stop next y hy => rw [reduce]; exact ih _ _ _ hy
  case quotLift ih stop next y hy => rw [reduce]; exact ih _ _ _ hy
  case recr hz _ ih stop next y hy => rw [reduce, ite_eq_right hz]; exact ih _ _ _ hy
  case iota hz stop next y hy =>
    simpa [reduce, hz, dataRecr] using hy
  case eta hs hz hn hf ih stop next y hy =>
    rw [reduce, ite_eq_right hz]
    apply ih
    rw [dataRecr_ne _ _ hn, stuckRecr, select_yes hs (fun j _ => hs.ctor_unique j)]
    simpa [not_exists.mpr hf] using hy
  case proofStruct hs hz stop next y hy =>
    rw [reduce, ite_eq_left hz, proofRecr, select_yes hs (fun j _ => hs.ctor_unique j)]
    exact hy
  case transport fs rs js _ hz hc _ _ he ii ij stop next y hy =>
    obtain rfl := he
    obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
    obtain rfl : rs = hc.recursive.elim := funext hc.recursive.elim
    rw [reduce, ite_eq_left hz, proofRecr, select_no (not_structure hc), select_yes hc (fun j _ => hc.unique j)]
    refine .bind (.mapM fun i => (ii i).1) (.bind (.mapM fun i => (ij i).1) ?_)
    simpa using hy
  case sort hy | pi hy | lam hy | ind hy | ctor hy | quot hy | quotMk hy => exact hy
  case ne ih stop next y hy => exact ih _ _ _ hy
  case var hy => exact hy
  case const kind _ _ _ hk stop next y hy =>
    cases kind <;> try exact hy
    exact (hk rfl).elim
  case app hf ih stop next y hy =>
    rw [reduce]
    apply ih
    cases hf <;> exact hy
  case quotLift ha ih stop next y hy =>
    rw [reduce]
    apply ih
    cases ha <;> exact hy
  case recr hz ha hp ih stop next y hy =>
    rw [reduce, ite_eq_right hz]
    apply ih
    simp only [dataRecr_ne _ _ ha, stuckRecr, select]
    split
    case isTrue hex =>
      simp only [ite_eq_left (hp _ (Fin.find_spec hex))]
      exact hy
    exact hy
  case empty hz he stop next y hy =>
    rw [reduce, ite_eq_left hz, proofRecr, select_no (fun j _ => he.elim j), select_no (fun j _ => he.elim j)]
    exact hy
  case mismatch fs js _ _ hz hc _ _ he hn ii ij stop next y hy =>
    obtain rfl := he
    obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
    rw [reduce, ite_eq_left hz, proofRecr, select_no (not_structure hc), select_yes hc (fun j _ => hc.unique j)]
    refine .bind (.mapM fun i => (ii i).1) (.bind (.mapM fun i => (ij i).1) ?_)
    simpa [hn] using hy
  case refl ih => exact .ask (ih _ _ _ .done)
  case step ih hr => exact .ask (ih _ _ _ hr)
  case proof ht hc iht ih =>
    refine ⟨.ask (.bind iht (.bind (ih.2 _ rfl) ?_)), ?_⟩
    · simp; exact .done
    intro u he
    subst_vars
    exact (Level.succ_ne_zero u ((normal_sort _ _ u).level_unique (ht.normal_type hc))).elim
  case term hu ht _ ha _ iht ic ia ih =>
    constructor
    · refine .ask (.bind iht (.bind (ic.2 _ rfl) ?_))
      simp only [ite_eq_right hu]
      exact .bind ia ih.1
    intro u he
    subst_vars
    obtain rfl := ht.unique (.refl .sort ht.defeq.left)
    exact ⟨_, ha, .ask (.bind ia (.bind (ih.2 u rfl) .done))⟩
  case var => exact .ask .done
  case const hk _ =>
    apply neutral
    rw [readNeutral, dite_eq_left hk]
    exact .done
  case app ihf iht iha => exact .ask (.bind ihf (.bind iht (.bind iha.1 .done)))
  case quotLift id ir ib ifn ih ia =>
    exact .ask (.bind (id.2 _ rfl).choose_spec.2 (.bind ir.1 (.bind (ib.2 _ rfl).choose_spec.2
      (.bind ifn.1 (.bind ih.1 (.bind ia .done))))))
  case proj hs _ _ _ _ _ he ip ia =>
    apply neutral
    rw [readNeutral, readRecr, select_yes hs (fun j _ => hs.ctor_unique j),
      select_yes he (fun j hj => proj_injective hs _ _ _ (hj.symm.trans he))]
    exact .bind (.mapM fun i => (ip i).1) (.bind ia .done)
  case recr hn _ _ _ _ _ _ _ ip im ic ii ia =>
    apply neutral
    rw [readNeutral, readRecr, select_no hn]
    exact .bind (.mapM fun i => (ip i).1) (.bind (.mapM fun t => (im t).1)
      (.bind (.mapM fun t => .mapM fun j => (ic t j).1) (.bind (.mapM fun i => (ii i).1)
        (.bind ia.1 .done))))
  case sort => exact canonical_sort .done
  case pi id ic =>
    exact canonical_sort (.bind (id.2 _ rfl).choose_spec.2 (.bind (ic.2 _ rfl).choose_spec.2 .done))
  case lam _ id ib => exact ⟨.bind (id.2 _ rfl).choose_spec.2 (.bind ib.1 .done), nofun⟩
  case quot id ir => exact canonical_sort (.bind (id.2 _ rfl).choose_spec.2 (.bind ir.1 .done))
  case quotMk id ir ia =>
    exact ⟨.bind (id.2 _ rfl).choose_spec.2 (.bind ir.1 (.bind ia.1 .done)), nofun⟩
  case ind ip ii =>
    exact canonical_sort (.bind (.mapM fun i => (ip i).1) (.bind (.mapM fun i => (ii i).1) .done))
  case ctor hn _ _ _ _ ip iff ir =>
    refine ⟨?_, nofun⟩
    rw [Query.canonical, select_no hn, readData]
    exact .bind (.mapM fun i => (ip i).1) (.bind (.mapM fun f => (iff f).1)
      (.bind (.mapM fun r => (ir r).1) .done))
  case eta hs _ _ _ _ _ _ ip iff =>
    refine ⟨?_, nofun⟩
    rw [Query.canonical, select_yes hs (fun j _ => hs.ctor_unique j)]
    exact .bind (.mapM fun i => (ip i).1) (.bind (.mapM fun f => (iff f).1) .done)
  case ne hp hs hn _ _ _ _ _ ih it =>
    refine ⟨canonical_ne hn hp hs ih it, fun u he => readType_ne hn ih (it u he)⟩

variable {e t A : Expr ζ ℓ n} {u : Level ℓ}

def normalise (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (he : E[Γ] ⊢ e : t) :
    {x // E[Γ] ⊢ e ⇓ x : t} :=
  run Query.body (ask (.term Γ e t)) (by
    have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ he
    exact ⟨x, (executes hx).1, hx⟩)

def normaliseType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    {r : (Form E ℓ n .normal × Level ℓ) × Expr ζ ℓ n //
      (E[Γ] ⊢ t ⇓ r.1.1 : .sort r.1.2) ∧ (E[Γ] ⊢ t ↠ r.2 : .sort r.1.2)} :=
  run Query.body (ask (.type Γ t)) (by
    have ⟨u, ht⟩ := ht
    have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ ht
    have ⟨b, hr, hb⟩ := (executes hx).2 u rfl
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
  let r₁ := normaliseType hE hΓ t₁ ht₁
  let r₂ := normaliseType hE hΓ t₂ ht₂
  decidable_of_iff (r₁.val.1.1 = r₂.val.1.1) (by
    have h₁ := r₁.property.1
    have h₂ := r₂.property.1
    exact ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
      fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩)

theorem normalType_shape {x : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ t ≡ A typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) :
    ∃ v, E[Γ] ⊢ (normaliseType hE hΓ t he.left).val.2 ⇓ᵥ x : .sort v := by
  have ⟨hn, hw⟩ := (normaliseType hE hΓ t he.left).property
  have ⟨_, hr, hc⟩ := hn.type_inv
  rw [hr.unique hw, hn.eq_of_defeq hE hΓ (he.sortEq hE hΓ hn.typed) ha] at hc
  exact ⟨_, hc⟩

theorem normalType_typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ e : (normaliseType hE hΓ t he.regular).val.2 :=
  (TypeEq.ofDefEq (normaliseType hE hΓ t he.regular).property.2.defeq).conv he

def expectSort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun u => E[Γ] ⊢ e : .sort u :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) :
        (normaliseType hE hΓ t ht.regular).val.2 = .sort u := by
      have ⟨_, hc⟩ := normalType_shape hE hΓ (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      grind [cases Canonical]
    have hw := normalType_typed hE hΓ ht
    generalize (normaliseType hE hΓ t ht.regular).val.2 = T at hw hs
    cases T with
    | sort u => exact .isTrue u hw
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu

def expectForall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun AB : Expr ζ ℓ n × Expr ζ ℓ (n + 1) => E[Γ] ⊢ e : .forallE AB.1 AB.2 :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (he : E[Γ] ⊢ e : .forallE A B) :
        ∃ d c, (normaliseType hE hΓ t ht.regular).val.2 = .forallE d c := by
      have hn := (normaliseType hE hΓ (.forallE A B) he.regular).property.1
      have ⟨_, _, _, _, _, _, h⟩ := forallE_inv hn
      have ⟨_, hc⟩ := normalType_shape hE hΓ (Defeq.uniqTy hE hΓ ht he) hn
      rw [h] at hc
      grind [cases Canonical]
    have hw := normalType_typed hE hΓ ht
    generalize (normaliseType hE hΓ t ht.regular).val.2 = T at hw hs
    cases T with
    | forallE A B => exact .isTrue (A, B) hw
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he

private theorem height_le {k : Nat} (es : Fin k → Expr ζ ℓ n) (i : Fin k) :
    (es i).zetaHeight (fun _ => 0) ≤ Finset.univ.sup (fun j => (es j).zetaHeight (fun _ => 0)) :=
  Finset.le_sup (f := fun j => (es j).zetaHeight (fun _ => 0)) (Finset.mem_univ i)

def expectType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n}
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    (DecidableExists fun A => E[Γ] ⊢ e : A) → Decidable (E[Γ] ⊢ e : t)
  | .isFalse hn => .isFalse fun he => hn ⟨_, he⟩
  | .isTrue A he =>
    letI := checkTypeEq hE hΓ A t he.regular ht
    decidable_of_iff (E[Γ] ⊢ A ≡ t typ) ⟨fun h => h.conv he, Defeq.uniqTy hE hΓ he⟩

def infer (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → DecidableExists fun t => E[Γ] ⊢ e : t
  | .var v => .isTrue (Γ.get v) (hΓ.var v)
  | .sort l => .isTrue (.sort (.succ l)) .sortDF
  | .const η ls =>
    .isTrue (E.get η).constType{ls}.wkClosed <|
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      .constDF htype
  | .ind η s ls ps is =>
    have hB := (hE.entryWF η).block
    .ofDecidable (fun h => h.ind_typed hE)
      (fun ⟨hps, his⟩ => ⟨_, .indDF hps his⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE hΓ _ (Inductive.paramType_isType hB p hlt) (infer hE hΓ (ps p))) fun hps =>
    Fin.decideForallLt fun i hlt =>
      expectType hE hΓ _ (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt) (infer hE hΓ (is i))
  | .ctor η s c ls ps fds recFds =>
    have hB := (hE.entryWF η).block
    .ofDecidable (fun h => h.ctor_typed hE)
      (fun ⟨hps, hfds, hrecFds⟩ => ⟨_, .ctor_congr hB hps hfds hrecFds⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE hΓ _ (Inductive.paramType_isType hB p hlt) (infer hE hΓ (ps p))) fun hps =>
    decideAnd (Fin.decideForallLt fun f hlt =>
      expectType hE hΓ _ ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps hlt).left⟩
        (infer hE hΓ (fds f))) fun hfds =>
    @Nat.decidableForallFin _ _ fun f =>
      expectType hE hΓ _ ((hB.ctors s c).recursiveFieldExpr rfl f hΓ hps hfds)
        (infer hE hΓ (recFds f))
  | .recr η s ls l ps ms mins is maj =>
    have hB := (hE.entryWF η).block
    .ofDecidable (fun h => h.recr_typed hE)
      (fun ⟨hl, hp, hm, hc, hi, ha⟩ => ⟨_, .recr hl hp hm hc hi ha⟩) <|
    decideAnd inferInstance fun _ =>
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE hΓ _ (Inductive.paramType_isType hB p hlt) (infer hE hΓ (ps p))) fun hps =>
    decideAnd (@Nat.decidableForallFin _ _ fun t =>
      expectType hE hΓ _ (Inductive.motiveType_congr hB hps).left (infer hE hΓ (ms t))) fun hms =>
    decideAnd (@Nat.decidableForallFin _ _ fun t => @Nat.decidableForallFin _ _ fun c =>
      expectType hE hΓ _ (Inductive.caseFnType_congr hB hps hms).left
        (infer hE hΓ (mins t c))) fun _ =>
    decideAnd (Fin.decideForallLt fun i hlt =>
      expectType hE hΓ _ (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt)
        (infer hE hΓ (is i))) fun his =>
    expectType hE hΓ _ ⟨_, .indDF hps his⟩ (infer hE hΓ maj)
  | .quot _ _ α r =>
    .ofDecidable (fun h => h.quot_formation_inv)
      (fun ⟨hα, hr⟩ => ⟨_, .quotDF hα hr⟩) <|
    decideAnd (expectType hE hΓ _ ⟨_, .sortDF⟩ (infer hE hΓ α)) fun hα =>
    expectType hE hΓ _ ⟨_, Quot.relType_congr hα⟩ (infer hE hΓ r)
  | .quotMk _ _ α r e =>
    .ofDecidable (fun h => h.quotMk_typed)
      (fun ⟨hα, hr, he⟩ => ⟨_, .quotMkDF hα hr he⟩) <|
    decideAnd (expectType hE hΓ _ ⟨_, .sortDF⟩ (infer hE hΓ α)) fun hα =>
    decideAnd (expectType hE hΓ _ ⟨_, Quot.relType_congr hα⟩ (infer hE hΓ r)) fun _ =>
    expectType hE hΓ α ⟨_, hα⟩ (infer hE hΓ e)
  | .quotLift η _ _ α r β f h a =>
    .ofDecidable (fun he => he.quotLift_typed (hE.eqBlock η))
      (fun ⟨hα, hr, hβ, hf, hh, ha⟩ => ⟨β, .quotLiftDF hα hr hβ hf hh ha⟩) <|
    decideAnd (expectType hE hΓ _ ⟨_, .sortDF⟩ (infer hE hΓ α)) fun hα =>
    decideAnd (expectType hE hΓ _ ⟨_, Quot.relType_congr hα⟩ (infer hE hΓ r)) fun hr =>
    decideAnd (expectType hE hΓ _ ⟨_, .sortDF⟩ (infer hE hΓ β)) fun hβ =>
    decideAnd (expectType hE hΓ _ ⟨_, .forallEDF hα (hβ.wk α) (hβ.wk α)⟩ (infer hE hΓ f)) fun hf =>
    decideAnd (expectType hE hΓ _ ⟨_, Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf⟩
      (infer hE hΓ h)) fun _ =>
    expectType hE hΓ _ ⟨_, .quotDF hα hr⟩ (infer hE hΓ a)
  | .quotInd _ _ α r β f e =>
    .ofDecidable (fun h => h.quotInd_typed)
      (fun ⟨hα, hr, hβ, hf, he⟩ => ⟨_, .quotIndDF hα hr hβ hf he
        (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩) <|
    decideAnd (expectType hE hΓ _ ⟨_, .sortDF⟩ (infer hE hΓ α)) fun hα =>
    decideAnd (expectType hE hΓ _ ⟨_, Quot.relType_congr hα⟩ (infer hE hΓ r)) fun hr =>
    decideAnd (expectType hE hΓ _ (by typing) (infer hE hΓ β)) fun hβ =>
    decideAnd (expectType hE hΓ _ ⟨_, Quot.minorType_congr hα hr hβ⟩ (infer hE hΓ f)) fun _ =>
    expectType hE hΓ _ ⟨_, .quotDF hα hr⟩ (infer hE hΓ e)
  | .app f a =>
    (expectForall hE hΓ (infer hE hΓ f)).bind
      (fun h => h.app_inv.elim fun A h => h.elim fun B h => ⟨(A, B), h.1⟩) fun ⟨A, B⟩ hf =>
    have hinv : E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ B typ :=
      have ⟨_, hpi⟩ := hf.regular
      hpi.forallE_inv
    .ofDecidable (fun h =>
      have ⟨_, _, hf', ha, _⟩ := Defeq.app_inv h
      ((Defeq.uniqTy hE hΓ hf' hf).forallE_inj hE hΓ).1.conv ha)
      (fun ha => ⟨B.inst a,
        have ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hinv
        .appDF hA hB hf ha (hB.inst_congr ha)⟩)
      (expectType hE hΓ A hinv.1 (infer hE hΓ a))
  | .lam A b =>
    (expectSort hE hΓ (infer hE hΓ A)).bind
      (fun h => h.lam_inv.elim fun _ h => h.1) fun u hA =>
    (infer hE (hΓ.snoc ⟨u, hA⟩) b).bind
      (fun h => h.lam_inv.imp fun _ h => h.2.1) fun B hb =>
    .isTrue (.forallE A B) <|
      have ⟨_, hB⟩ := hb.regular
      .lamDF hA hB hB hb hb
  | .forallE A B =>
    (expectSort hE hΓ (infer hE hΓ A)).bind
      (fun h => h.forallE_ty_inv.imp fun _ h => h.elim fun _ h => h.1) fun u hA =>
    have hΓ' := hΓ.snoc ⟨u, hA⟩
    (expectSort hE hΓ' (infer hE hΓ' B)).bind
      (fun h => h.forallE_ty_inv.elim fun _ h => h.imp fun _ h => h.2.1) fun v hB =>
    .isTrue (.sort (.imax u v)) (.forallEDF hA hB hB)
  | .letE A v b =>
    (expectSort hE hΓ (infer hE hΓ A)).bind
      (fun h => h.letE_inv.elim fun _ h => h.1) fun u hA =>
    match expectType hE hΓ A ⟨u, hA⟩ (infer hE hΓ v) with
    | .isFalse hn => .isFalse fun ⟨_, h⟩ => have ⟨_, _, hv, _⟩ := h.letE_inv; hn hv
    | .isTrue hv =>
      (infer hE hΓ (b.inst v)).bind
        (fun h => h.letE_inv.imp fun _ h => h.2.2.1) fun B hb =>
      .isTrue B <|
        have ⟨_, hB⟩ := hb.regular
        (Defeq.zeta hA hv hB hb).left
termination_by e => e.zetaHeight (fun _ => 0)
decreasing_by
  all_goals
    have h : Fin.snoc (fun _ : Var n => 0) 0 = (fun _ : Var (n + 1) => (0 : Nat)) :=
      Fin.snoc_init_self (fun _ => (0 : Nat))
    simp only [Expr.zetaHeight, Expr.zetaHeight_inst, h, Nat.add_assoc]
    try omega
  all_goals apply Nat.lt_one_add_iff.mpr
  any_goals solve_by_elim only [Nat.le_add_right_of_le, Nat.le_add_left_of_le, height_le]
  exact Nat.le_add_left_of_le (Nat.le_add_left_of_le (Nat.le_add_right_of_le
    (Finset.le_sup_of_le (Finset.mem_univ t) (height_le (mins t) c))))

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

variable {P : Level ℓ → Prop} [DecidablePred P]

def checkField (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => P u ∧ E[Γ] ⊢ t : .sort u :=
  (checkIsType hE hΓ t).bind (fun {u} h => ⟨u, h.2⟩) fun u ht =>
    if hu : P u then .isTrue u ⟨hu, ht⟩
    else .isFalse fun ⟨_, hv, ht'⟩ => hu ((Defeq.uniqTy hE hΓ ht' ht).sort_inj hE hΓ ▸ hv)

def checkTele (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} :
    (Δ : Ctx ζ ℓ n m) → Decidable (TeleWF E P Γ Δ)
  | .nil => .isTrue .nil
  | .snoc Δ t =>
    match checkTele hE hΓ Δ with
    | .isFalse hn => .isFalse fun h => hn (Tele.Forall.init h)
    | .isTrue hΔ =>
      match (checkField (P := P) hE (hΔ.appendCtxWF hΓ) t).decidable with
      | .isFalse hn => .isFalse fun h => hn (Tele.Forall.last h)
      | .isTrue ht => .isTrue (.snoc hΔ ht)

def checkFields (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {k : Nat}
    (ts : (i : Fin k) → Expr ζ ℓ (n + i.val)) :
    DecidableExists fun us : Fin k → Level ℓ => ∀ i,
      P (us i) ∧ E[Γ ++ Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)] ⊢
        ts i : .sort (us i) :=
  Fin.decideFamily fun i h =>
    have hΔ : TeleWF E P Γ (Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)) :=
      .ofEntries fun j => h (j.castLE i.isLt.le) j.isLt
    checkField hE (hΔ.appendCtxWF hΓ) (ts i)

def checkIdx (hE : EnvWF E) (I : Inductive ζ ι) {m : Nat}
    {Δ : Ctx ζ ι.nlevels 0 m} (hΔ : E[Δ] ⊢ ok) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ι.nlevels)
    (ps : Fin ι.nparams → Expr ζ ι.nlevels m)
    (is : Fin (ι.nindices s) → Expr ζ ι.nlevels m) :
    Decidable (I.IdxWF E Δ s ls ps is) :=
  @Nat.decidableForallFin _ _ fun i =>
    match checkIsType hE hΔ (I.indexType ls s ps is i) with
    | .isFalse hn => .isFalse fun h => hn h.regular
    | .isTrue u ht => checkAgainst hE hΔ (is i) _ ⟨u, ht⟩

def checkRecField (hE : EnvWF E) (I : Inductive ζ ι) {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts} (ctor : Ctor ζ ι s csig)
    (hΓo : E[I.params ++ ctor.ordinaryTele] ⊢ ok) (f : Fin csig.nrecFields) :
    Decidable (RecFieldWF E I (I.params ++ ctor.ordinaryTele) (ctor.recursive f)) :=
  let fd := ctor.recursive f
  match checkTele (P := fun l => Level.imax l I.level ≤ I.level) hE hΓo fd.tele with
  | .isFalse hn => .isFalse fun h => hn h.tele
  | .isTrue htele =>
    match checkIdx hE I (htele.appendCtxWF hΓo) (csig.recursiveTarget f) Level.param
        (fun p => .var ⟨p.val, p.isLt.trans_le
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩) fd.indices with
    | .isFalse hn => .isFalse fun h => hn h.indices
    | .isTrue hidx => .isTrue ⟨htele, hidx⟩

def checkCtorDecl (hE : EnvWF E) (I : Inductive ζ ι)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hord : ∀ f, FieldWF E I (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
      ((I.ctors s c).ordinary f)) :
    Decidable (CtorWF E I (I.ctors s c)) :=
  have hΓo : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    (Ctor.wfOrdinaryTeleAux (ctor := I.ctors s c) _ le_rfl hord).appendCtxWF hΓp
  match @Nat.decidableForallFin _ _ (checkRecField hE I (I.ctors s c) hΓo) with
  | .isFalse hn => .isFalse fun h => hn h.recursive
  | .isTrue hrec =>
    match checkIdx hE I hΓo s Level.param (fun p => .var ⟨p.val, p.isLt.trans_le (Nat.le_add_right _ _)⟩)
        (I.ctors s c).targetIndices with
    | .isFalse hn => .isFalse fun h => hn h.targetIndices
    | .isTrue hidx => .isTrue ⟨hord, hrec, hidx⟩

def checkPreInductive (hE : EnvWF E) (pre : PreInductive ζ ι) :
    DecidableExists fun levels => EntryWF E (.inductive (pre.withLevels levels)) :=
  match checkTele (P := fun _ => True) hE (Γ := .nil) .nil pre.params with
  | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.params
  | .isTrue hparams =>
    have hΓp : E[pre.params] ⊢ ok := by simpa using hparams.appendCtxWF .nil
    let ordinary := Fin.decideFamily fun s : Fin ι.nsorts => fun _ =>
      Fin.decideFamily fun c : Fin (ι.nctors s) => fun _ =>
        checkFields (P := fun u => pre.level = .zero ∨ u ≤ pre.level) hE hΓp (pre.ctors s c).ordinary
    ordinary.bind (fun {levels} h => ⟨levels, fun s c f =>
      have hf := (h.block.ctors s c).ordinary f
      ⟨hf.levelOK, hf.typeExact⟩⟩) fun levels hord =>
    let I := pre.withLevels levels
    match @Nat.decidableForallFin _ _ (fun s => checkTele (P := fun _ => True) hE hΓp (I.indices s)) with
    | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.indices
    | .isTrue hindices =>
      match @Nat.decidableForallFin _ _ (fun s => @Nat.decidableForallFin _ _ fun c =>
          checkCtorDecl hE I hΓp s c fun f => ⟨(hord s c f).2, (hord s c f).1⟩) with
      | .isTrue hctors => .isTrue levels (.inductive ⟨hparams, hindices, hctors⟩)
      | .isFalse hn => .isFalse fun ⟨levels', hwf⟩ => by
        have he : levels' = levels := by
          funext s c f
          have hc := hwf.block.ctors s c
          have hΓ := (hc.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hΓp
          exact (Defeq.uniqTy hE hΓ (hc.ordinary f).typeExact (hord s c f).2).sort_inj hE hΓ
        subst levels'
        exact hn hwf.block.ctors

end Metalean.Checker.Slow

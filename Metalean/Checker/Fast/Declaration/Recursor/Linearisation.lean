/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.FEnv
public import Metalean.Typing.Inductive.Interpret
public import Metalean.Checker.Frontend.Elimination
public import Metalean.Syntax.Substitution.Basic

@[expose] public section

namespace Metalean.Checker.Fast

namespace FRecursor

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Metalean.Subst ζ ℓ n m} {ι : IndSig} {R : Eliminator ζ ℓ n ι}

abbrev Assignment (ζ : Sigs) (ℓ n : Nat) :=
  Nat → Option (Σ ι : IndSig, Eliminator ζ ℓ n ι)

structure Cases (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (R : Eliminator ζ ℓ n ι) : Prop where
  allowed : (E.get R.args.head).block.RecAllowed E R.level
  motives : ∀ s, E[Γ] ⊢ R.motive s : R.motiveType s E
  minors : ∀ s c, E[Γ] ⊢ R.minor s c : R.caseFnType E s c
  choices : ∀ s c j,
    E[Γ ++ ((E.get R.args.head).block.ctors s c).ordinaryFieldTele
      R.args.levels R.args.params] ⊢
    [R.subst (Metalean.Subst.wkN _); R.args.posField E s c j] R.choices s c j ≡
    [R.subst (Metalean.Subst.wkN _); R.args.posField E s c j] R.choices s c j

def Slots (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (r : Assignment ζ ℓ n) (ι : IndSig) : Prop :=
  ∀ i (R : Eliminator ζ ℓ n ι), r i = some ⟨ι, R⟩ → Cases E Γ R

theorem Cases.wkN (h : Cases E Γ R) (Δ : Ctx ζ ℓ n (n + k)) :
    Cases E (Γ ++ Δ) (R.subst (.wkN k)) :=
  ⟨h.allowed, Defeq.motives_wkN (Θ := Δ) (F₁ := R) (F₂ := R) h.motives,
    Defeq.minors_wkN (Θ := Δ) (F₁ := R) (F₂ := R) h.minors,
    ChoiceEq.choices_wkN (Θ := Δ) (F₁ := R) (F₂ := R) h.choices⟩

structure Raised (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Metalean.Subst ζ ℓ n m) : Prop where
  predicates : ∀ {ι} {R : Eliminator ζ ℓ n ι},
    PredicatesWF E Γ R → PredicatesWF E Δ (R.subst σ)
  cases : ∀ {ι} {R : Eliminator ζ ℓ n ι}, Cases E Γ R → Cases E Δ (R.subst σ)

theorem Raised.id : Raised E Γ Γ .id :=
  ⟨fun h => by simpa using h, fun h => by simpa using h⟩

theorem Raised.wkN (h : Raised E Γ Δ σ) (Θ : Ctx ζ ℓ m (m + k)) :
    Raised E Γ (Δ ++ Θ) (σ.comp (.wkN k)) := by
  constructor
  · intro ι R hp
    rw [← Eliminator.subst_subst]
    exact (h.predicates hp).wkN
  intro ι R hc
  rw [← Eliminator.subst_subst]
  exact (h.cases hc).wkN Θ

structure Typed (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (R : Eliminator ζ ℓ n ι) : Prop
    extends Cases E Γ R where
  args : E[Γ] ⊢ R.args ≡ R.args args
  predicates : ∀ i, E[(Γ ++ (E.get R.args.head).block.inputTele R.args.levels
    R.args.params i).snoc (R.args.inputs i)] ⊢ R.predicates i : .sort (R.predLevels i)
  sections : ∀ i, E[(Γ ++ (E.get R.args.head).block.inputTele R.args.levels
    R.args.params i).snoc (R.args.inputs i)] ⊢ R.sections i : R.predicates i

theorem Typed.wkN (h : Typed E Γ R) (Δ : Ctx ζ ℓ n (n + k)) :
    Typed E (Γ ++ Δ) (R.subst (.wkN k)) := by
  have hp : PredicatesWF E Γ R :=
    ⟨h.args.params, fun i => ⟨h.args.inputs i, rfl, h.predicates i⟩⟩
  exact ⟨h.toCases.wkN Δ, h.args.wkN Δ, fun i => ((hp.wkN (Θ := Δ)).inputs i).predicate,
    Defeq.sections_wkN (Θ := Δ) (F₁ := R) (F₂ := R) h.sections⟩

end

structure Elimination (ζ : Sigs) (ℓ n : Nat) where
  blocks : Array Frontend.Specialization
  elim : Frontend.Elimination
  level : Level ℓ
  minor (i : Nat) : Option (Expr ζ ℓ n)

namespace Elimination

open Frontend (Specialization Traversal)

variable {ζ : Sigs} {ℓ n m k idx : Nat} {ι : IndSig}

def motivePos (r : Elimination ζ ℓ n) (S : Specialization) (s : Nat) : Nat :=
  r.elim.params.length + S.motiveStart + s

def minorPos (ι : IndSig) (S : Specialization) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Nat :=
  S.minorStart + (Fin.encodeSigma ι.nctors ⟨s, c⟩).val

mutual

inductive Choice (r : Elimination ζ ℓ n) :
    {m : Nat} → Metalean.Subst ζ ℓ n m → {α : IndArity} → {d : FieldSig α} →
    Traversal → FieldElim ζ ℓ m d → Prop where
  | skip {m σ α d} :
    Choice r (m := m) σ (α := α) (d := d) .skip .skip
  | leaf {m σ α s} :
    Choice r (m := m) σ (α := α) (d := .leaf s) .leaf .leaf
  | input {m σ α i} :
    Choice r (m := m) σ (α := α) (d := .input i) .input .input
  | pi {m σ α d q e} :
    Choice r (σ.comp .wk) (α := α) (d := d) q e →
    Choice r (m := m) σ (.pi q) (.pi e)
  | nested {m σ α} {κ : IndArity} {fields t ds idx args b es}
      {choices : Fin κ.nnestables → Traversal} :
    Block r (m := m) (ι := ⟨κ, fields⟩) σ idx b →
    (∀ i : Fin κ.nnestables, args[i.val]? = some (choices i)) →
    (∀ i, Choice r (σ.comp (.wkN (κ.arity i))) (choices i) (es i)) →
    Choice r σ (α := α) (d := .nested κ fields t ds) (.nested idx args) (.nested b es)

inductive Block (r : Elimination ζ ℓ n) :
    {m : Nat} → Metalean.Subst ζ ℓ n m → Nat → {ι : IndSig} → BlockElim ζ ℓ m ι → Prop where
  | mk {m σ idx} {ι : IndSig} {u ms mins qs S}
      {choices : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) →
        Fin (ι.ctors s c).nposFields → Traversal} :
    r.blocks[idx]? = some S →
    u = r.level →
    (∀ s : Fin ι.nsorts, ∃ h, ms s = σ ⟨r.motivePos S s.val, h⟩) →
    (∀ s c, ∃ t, r.minor (minorPos ι S s c) = some t ∧ mins s c = t.subst σ) →
    (∀ s c (j : Fin (ι.ctors s c).nposFields),
      (r.elim.minors[minorPos ι S s c]?.bind (·.choices[j.val]?)) = some (choices s c j)) →
    (∀ s c j, Choice r (σ.comp (.wkN (ι.ctors s c).nfields)) (choices s c j) (qs s c j)) →
    Block r (m := m) σ idx (ι := ι) ⟨u, ms, mins, qs⟩

end

variable {r : Elimination ζ ℓ n} {σ : Metalean.Subst ζ ℓ n m}
  {α : IndArity} {d : FieldSig α} {q : Traversal} {e e' : FieldElim ζ ℓ m d}
  {b b' : BlockElim ζ ℓ m ι}

namespace Block

theorem source (h : r.Block σ idx b) : ∃ S, r.blocks[idx]? = some S := by
  cases h with
  | mk hs => exact ⟨_, hs⟩

variable {u : Level ℓ} {ms : Fin ι.nsorts → Expr ζ ℓ m}
  {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ m}
  {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
    FieldElim ζ ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)}
  {S : Specialization} (h : r.Block σ idx (ι := ι) ⟨u, ms, mins, qs⟩)

include h

theorem level : u = r.level := by
  cases h with
  | mk _ hu => exact hu

theorem motive (hs : r.blocks[idx]? = some S) (s : Fin ι.nsorts) :
    ∃ h, ms s = σ ⟨r.motivePos S s.val, h⟩ := by
  cases h with
  | mk hS _ hm =>
    cases hs.symm.trans hS
    exact hm s

theorem minor (hs : r.blocks[idx]? = some S) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ t, r.minor (minorPos ι S s c) = some t ∧ mins s c = t.subst σ := by
  cases h with
  | mk hS _ _ hc =>
    cases hs.symm.trans hS
    exact hc s c

theorem choice (hs : r.blocks[idx]? = some S) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields) :
    ∃ q, (r.elim.minors[minorPos ι S s c]?.bind (·.choices[j.val]?)) = some q ∧
    r.Choice (σ.comp (.wkN (ι.ctors s c).nfields)) q (qs s c j) := by
  cases h with
  | mk hS _ _ _ hh hq =>
    cases hs.symm.trans hS
    exact ⟨_, hh s c j, hq s c j⟩

end Block

private theorem Block.unique_of (h : r.Block σ idx b) (h' : r.Block σ idx b')
    (ih : ∀ s c j {m} {σ : Metalean.Subst ζ ℓ n m} {q} {e e' : FieldElim ζ ℓ m (ι.fields s c j)},
      r.Choice σ q e → r.Choice σ q e' → e = e') :
    b = b' := by
  cases h with
  | mk hs hu hm hc hh hq =>
    cases b' with
    | mk u ms cs qs =>
      congr 1
      · exact hu.trans h'.level.symm
      · funext s
        have ⟨_, hm⟩ := hm s
        have ⟨_, hm'⟩ := h'.motive hs s
        exact hm.trans hm'.symm
      · funext s c
        have ⟨_, he, ht⟩ := hc s c
        have ⟨_, he', ht'⟩ := h'.minor hs s c
        cases he.symm.trans he'
        exact ht.trans ht'.symm
      · funext s c j
        have ⟨_, he, hq'⟩ := h'.choice hs s c j
        cases he.symm.trans (hh s c j)
        exact ih _ _ _ (hq s c j) hq'

theorem Choice.unique (h : r.Choice σ q e) (h' : r.Choice σ q e') :
    e = e' := by
  induction d generalizing m q with
  | const | leaf | input => cases h <;> cases h' <;> rfl
  | pi d ih =>
    cases h with
    | skip => cases h'; rfl
    | pi hh =>
      cases h' with
      | pi hh' => exact congrArg FieldElim.pi (ih hh hh')
  | nested κ fields t ds ib ie =>
    cases h with
    | skip => cases h'; rfl
    | nested hb ha he =>
      cases h' with
      | nested hb' ha' he' =>
        congr 1
        · exact hb.unique_of hb' ib
        funext i
        have hq := he' i
        rw [Option.some.inj ((ha' i).symm.trans (ha i))] at hq
        exact ie i (he i) hq

theorem Block.unique (h : r.Block σ idx b) (h' : r.Block σ idx b') :
    b = b' :=
  h.unique_of h' fun _ _ _ _ _ _ _ _ => Choice.unique

private theorem Block.subst_of (h : r.Block σ idx b) (τ : Metalean.Subst ζ ℓ m k)
    (ih : ∀ s c j {m k} {σ : Metalean.Subst ζ ℓ n m} {q} {e : FieldElim ζ ℓ m (ι.fields s c j)},
      r.Choice σ q e → ∀ τ : Metalean.Subst ζ ℓ m k, r.Choice (σ.comp τ) q (e.subst τ)) :
    r.Block (σ.comp τ) idx (b.subst τ) := by
  cases h with
  | mk hs hu hm hc hh hq =>
    refine .mk hs hu ?_ ?_ hh ?_
    · intro s
      have ⟨hl, he⟩ := hm s
      exact ⟨hl, congrArg (Expr.subst τ) he⟩
    · intro s c
      have ⟨t, ht, he⟩ := hc s c
      exact ⟨t, ht, by simp [he]⟩
    · intro s c j
      rw [← Metalean.Subst.comp_wkN_liftN (σ₁ := σ) (σ₂ := τ) rfl]
      exact ih _ _ _ (hq s c j) _

theorem Choice.subst (h : r.Choice σ q e) (τ : Metalean.Subst ζ ℓ m k) :
    r.Choice (σ.comp τ) q (e.subst τ) := by
  induction d generalizing m k q with
  | const | leaf | input => cases h <;> constructor
  | pi d ih =>
    cases h with
    | skip => exact .skip
    | pi hh =>
      refine .pi ?_
      rw [Metalean.Subst.comp_assoc, ← Metalean.Subst.wk_comp_lift,
        ← Metalean.Subst.comp_assoc]
      exact ih hh _
  | nested κ fields t ds ib ie =>
    cases h with
    | skip => exact .skip
    | nested hb ha he =>
      refine .nested (hb.subst_of τ ib) ha ?_
      intro i
      rw [← Metalean.Subst.comp_wkN_liftN (σ₁ := σ) (σ₂ := τ) rfl]
      exact ie i (he i) _

theorem Block.subst (h : r.Block σ idx b) (τ : Metalean.Subst ζ ℓ m k) :
    r.Block (σ.comp τ) idx (b.subst τ) :=
  h.subst_of τ fun _ _ _ _ _ _ _ _ => Choice.subst

section

variable (elim : Frontend.Elimination) (blocks : Array Specialization) (n : Nat)

def checkFields (ι : IndSig) (idx : Nat)
    (f : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) →
      Fin (ι.ctors s c).nposFields → Traversal → Bool) : Bool :=
  blocks[idx]?.any fun S =>
    (List.finRange ι.nsorts).all fun s =>
      decide (elim.params.length + S.motiveStart + s.val < n) &&
      (List.finRange (ι.nctors s)).all fun c =>
        elim.minors[minorPos ι S s c]?.any fun minor =>
          (List.finRange (ι.ctors s c).nposFields).all fun j =>
            minor.choices[j.val]?.any (f s c j)

def checkChoice {α : IndArity} : FieldSig α → Traversal → Bool
  | _, .skip => true
  | .leaf _, .leaf | .input _, .input => true
  | .pi d, .pi q => checkChoice d q
  | .nested κ fields _ ds, .nested idx args =>
    checkFields elim blocks n ⟨κ, fields⟩ idx (fun s c j => checkChoice (fields s c j)) &&
      (List.finRange κ.nnestables).all fun i =>
        args[i.val]?.any (checkChoice (ds i))
  | _, _ => false
termination_by structural d _ => d

def checkBlock (ι : IndSig) (idx : Nat) : Bool :=
  checkFields elim blocks n ι idx fun s c j => checkChoice elim blocks n (ι.fields s c j)

end

variable (hminor : ∀ i < r.elim.minors.size, (r.minor i).isSome)

include hminor

private theorem checkFields_spec
    (ih : ∀ s c j {m q} (σ : Metalean.Subst ζ ℓ n m),
      checkChoice r.elim r.blocks n (ι.fields s c j) q →
      ∃ e : FieldElim ζ ℓ m (ι.fields s c j), r.Choice σ q e)
    (σ : Metalean.Subst ζ ℓ n m) (h : checkBlock r.elim r.blocks n ι idx) :
    ∃ b : BlockElim ζ ℓ m ι, r.Block σ idx b := by
  simp only [checkBlock, checkFields, Option.any_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.and_eq_true, decide_eq_true_eq] at h
  have ⟨S, hs, h⟩ := h
  let ms := fun s : Fin ι.nsorts => σ ⟨r.motivePos S s.val, (h s).1⟩
  choose minors hm choices hh hc using fun s c => (h s).2 c
  choose mins hmins using fun s c =>
    Option.isSome_iff_exists.mp (hminor _ (Array.getElem?_eq_some_iff.mp (hm s c)).choose)
  choose qs hq using fun s c j =>
    ih s c j (σ.comp (.wkN (ι.ctors s c).nfields)) (hc s c j)
  exact ⟨⟨r.level, ms, fun s c => (mins s c).subst σ, qs⟩,
    .mk (choices := choices) hs rfl (fun s => ⟨(h s).1, rfl⟩) (fun s c => ⟨_, hmins s c, rfl⟩)
      (fun s c j => by simp [hm s c, hh s c j]) hq⟩

theorem checkChoice_spec (σ : Metalean.Subst ζ ℓ n m)
    (h : checkChoice r.elim r.blocks n d q) :
    ∃ e : FieldElim ζ ℓ m d, r.Choice σ q e := by
  induction d generalizing m q with
  | const | leaf | input =>
    cases q <;> simp [checkChoice] at h <;> exact ⟨_, by constructor⟩
  | pi d ih =>
    cases q with
    | skip => exact ⟨_, .skip⟩
    | pi q =>
      have ⟨e, he⟩ := ih (σ.comp .wk) h
      exact ⟨_, .pi he⟩
    | _ => contradiction
  | nested κ fields t ds ib ie =>
    cases q with
    | skip => exact ⟨_, .skip⟩
    | nested idx args =>
      simp only [checkChoice, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
        forall_const, Option.any_eq_true] at h
      have ⟨b, hb⟩ := checkFields_spec (ι := ⟨κ, fields⟩) hminor ib σ h.1
      choose choices ha hc using h.2
      choose es he using fun i => ie i (σ.comp (.wkN (κ.arity i))) (hc i)
      exact ⟨_, .nested hb ha he⟩
    | _ => contradiction

theorem checkBlock_spec (h : checkBlock r.elim r.blocks n ι idx) :
    ∃ b : BlockElim ζ ℓ n ι, r.Block .id idx b :=
  checkFields_spec hminor (fun _ _ _ _ _ σ => checkChoice_spec hminor σ) .id h

end FRecursor.Elimination

end Metalean.Checker.Fast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Injectivity.Inversion
public import Metalean.Syntax.Inductive.Pre

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

class TermChecker (E : Env ζ) where
  checkIsType {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => E[Γ] ⊢ t : .sort u
  checkAgainst {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) : Decidable (E[Γ] ⊢ e : t)

open TermChecker

variable [TermChecker E]

theorem checkIsType_eq {t : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : .sort u) :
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
    (hord : ∀ f, FieldWF E I (I.params ++ (I.ctors s c).ordinaryTeleAux f.val)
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
  match decideAnd (inferInstance : Decidable (ι.FlagsWF pre.level)) fun _ =>
    checkTele (fun _ => True) hE (Γ := .nil) .nil pre.params with
  | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn ⟨hwf.block.flags, hwf.block.params⟩
  | .isTrue ⟨hflags, hparams⟩ =>
    have hΓp := hparams.ctxWF
    let levelOK := fun u => pre.level = .zero ∧ ι.isImpredicative ∨ u ≤ pre.level
    let ordinary := Fin.decideFamily fun s : Fin ι.nsorts => fun _ =>
      Fin.decideFamily fun c : Fin (ι.nctors s) => fun _ =>
        checkFields levelOK hE hΓp (pre.ctors s c).ordinary
    ordinary.bind (fun {levels} h => ⟨fun s c => (levels s c).ordinary, fun s c f =>
      have hf := (h.block.ctors s c).ordinary f
      ⟨hf.levelOK, hf.typeExact⟩⟩) fun us hord =>
    let recursive := Fin.mapM fun s : Fin ι.nsorts => Fin.mapM fun c : Fin (ι.nctors s) =>
      have hΔ : TeleWF E levelOK pre.params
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
      | .isTrue ⟨ha, hi, hc⟩ => .isTrue levels (.inductive ⟨hflags, hparams, ha, hi, hc⟩)
      | .isFalse hn => .isFalse fun ⟨ls, hwf⟩ => by
        have hv := Option.some.inj (hr ls hwf)
        have hu : us = fun s c => (ls s c).ordinary := by
          funext s c f
          have h₁ := (hord s c f).2
          have h₂ := ((hwf.block.ctors s c).ordinary f).typeExact
          have hΔ : TeleWF E levelOK pre.params
              ((pre.ctors s c).ordinaryTeleAux f.val) :=
            .ofEntries fun j => ⟨_, hord s c (j.castLE f.isLt.le)⟩
          exact DecidableExists.isTrue.inj
            ((checkIsType_eq hE (hΔ.appendCtxWF hΓp) h₁).symm.trans (checkIsType_eq hE _ h₂))
        have h : levels = ls := by
          funext s c
          simp [levels, hu, hv]
        rw [← h] at hwf
        exact hn ⟨hwf.block.inputs, hwf.block.indices, hwf.block.ctors⟩

end Metalean.Checker.Shared

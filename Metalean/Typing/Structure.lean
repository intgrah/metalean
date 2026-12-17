/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive
public import Metalean.Typing.Env.Defs
import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Inductive.IsStructure

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {maj maj₁ maj₂ : Expr ζ ℓ n}

structure Projection
    (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (h : I.IsStructure s c)
    (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ ℓ n) : Prop where
  type : E[Γ] ⊢ h.projType η ls ps f maj :
    .sort ((I.ctors s c).ordinary f).level{ls}
  result : E[Γ] ⊢ Inductive.motiveResult
        (h.projectionMotives η ls ps f s) h.indices maj ≡
      h.projType η ls ps f maj :
        .sort ((I.ctors s c).ordinary f).level{ls}
  term : E[Γ] ⊢ h.projTerm η ls ps f maj : h.projType η ls ps f maj
  case : E[Γ] ⊢ h.projectionCases η ls ps f
        (h.projectionMotives η ls ps f) s c :
    I.caseFnType η ls ps
      (h.projectionMotives η ls ps f) s c
  motive (other : Fin ι.nsorts) : E[Γ] ⊢ h.projectionMotives η ls ps f other :
      I.motiveType η ls ps ((I.ctors s c).ordinary f).level{ls} other
  iota (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (heq : maj = .ctor η s c ls ps fds h.recursive)
      (hfields : ∀ current, E[Γ] ⊢ fds current :
        (I.ctors s c).ordinaryFieldExpr ls ps fds current) :
    E[Γ] ⊢ h.projTerm η ls ps f
        (.ctor η s c ls ps fds h.recursive) ≡
      fds f :
        h.projType η ls ps f
          (.ctor η s c ls ps fds h.recursive)

variable (h : (E.get η).block.IsStructure s c)
  (hB : InductiveWF E (E.get η).block)
  (f : Fin (ι.ctors s c).nfields)

include h

theorem indices_eq {α : Sort _} (g : Fin (ι.nindices s) → α) : g = h.indices :=
  funext h.no_indices.elim

theorem recursive_eq {α : Sort _} (g : Fin (ι.ctors s c).nrecFields → α) :
    g = h.recursive :=
  funext h.no_recursive.elim

theorem indType :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ (.ind η s ls ps h.indices : Expr ζ ℓ n) :
      .sort (E.get η).block.level{ls} :=
  fun hps => .indDF hps h.no_indices.elim

theorem wkParams
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (p : Fin ι.nparams) :
    E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ (ps p).wk :
      (E.get η).block.paramType ls (fun p => (ps p).wk) p := by
  simpa [Expr.wk] using (hps p).wk (.ind η s ls ps h.indices)

theorem varMajor (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ .var (Fin.last n) :
      .ind η s ls (fun p => (ps p).wk) h.indices := by
  have hΓ' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ ok :=
    hΓ.snoc ⟨_, h.indType hps⟩
  have hv := hΓ'.var (Fin.last n)
  rw [Ctx.get_last, Expr.wk, Expr.wkFrom_ind,
    h.indices_eq fun i => Expr.wkFrom n (h.indices i)] at hv
  exact hv

include hB

theorem projection_spec {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {maj : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps h.indices)
    (f : Fin (ι.ctors s c).nfields) :
    Projection E Γ h η ls ps f maj := by
  have hni := Fin.eq_zero_of_isEmpty h.no_indices
  have hnr := Fin.eq_zero_of_isEmpty h.no_recursive
  let u := (((E.get η).block.ctors s c).ordinary f).level{ls}
  let ms := h.projectionMotives η ls ps f
  let mins := h.projectionCases η ls ps f ms
  have hmsDef : ms = h.projectionMotives η ls ps f := rfl
  have hminsDef : mins = h.projectionCases η ls ps f ms := rfl
  have hbody {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      {t : Expr ζ ℓ m} (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p)
      (ht : E[Δ] ⊢ t : .ind η s ls qs h.indices) :
      E[Δ] ⊢ h.projType η ls qs f t : .sort u := by
    rw [projType_eq, Ctor.ordinaryFieldExpr]
    refine (hB.ctors s c).fieldType f hqs fun prior => ?_
    have hp := (projection_spec hΔ hqs ht (prior.castLT (prior.isLt.trans f.isLt))).term
    rwa [projType_eq] at hp
  have hsnoc {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p) :
      E[Δ.snoc (.ind η s ls qs h.indices)] ⊢
        h.projType η ls (fun p => (qs p).wk) f (.var (Fin.last m)) : .sort u :=
    hbody (hΔ.snoc ⟨_, h.indType hqs⟩) (h.wkParams hqs) (h.varMajor hΔ hqs)
  have hbeta {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      {t : Expr ζ ℓ m} (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p)
      (ht : E[Δ] ⊢ t : .ind η s ls qs h.indices) :
      E[Δ] ⊢ .app (h.projectionMotives η ls qs f s) t ≡
        h.projType η ls qs f t : .sort u := by
    rw [h.projectionMotives_self]
    simpa [Expr.inst, Expr.wk_subst_extend] using (hsnoc hΔ hqs).beta_inst ht
  have hiotaType {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      {gds : Fin (ι.ctors s c).nfields → Expr ζ ℓ m} (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p)
      (ht : E[Δ] ⊢ .ctor η s c ls qs gds h.recursive :
        .ind η s ls qs h.indices)
      (hgds : ∀ current, E[Δ] ⊢ gds current :
        ((E.get η).block.ctors s c).ordinaryFieldExpr ls qs gds current) :
      E[Δ] ⊢ h.projType η ls qs f (.ctor η s c ls qs gds h.recursive) ≡
        ((E.get η).block.ctors s c).ordinaryFieldExpr ls qs gds f : .sort u := by
    rw [projType_eq]
    refine (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hqs fun prior hlt => ?_
    have hp := (projection_spec hΔ hqs ht prior).iota gds rfl hgds
    rwa [projType_eq] at hp
  have hmotive : E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps u s := by
    rw [hmsDef, h.projectionMotives_self, h.motiveType_self]
    exact .lamDF (h.indType hps) .sortDF .sortDF (hsnoc hΓ hps) (hsnoc hΓ hps)
  have hms : ∀ target, E[Γ] ⊢ ms target :
      (E.get η).block.motiveType η ls ps u target := fun target => by
    obtain rfl := h.sort_unique target
    exact hmotive
  have hfieldsTele := (hB.ctors s c).ordinaryFieldTele (η := η) hps
  have hΓcase := (hB.caseTele (c := c) hΓ hps hms).appendCtxWF hΓ
  have hcaseParams := (Inductive.caseParams_congr (c := c) (ms := ms) · hps)
  have hcaseOrdinary := (hB.caseOrdinary_typed (c := c) (ms := ms) · hps)
  have hcaseIdx : ((E.get η).block.ctors s c).targetIndex ls
      ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary = h.indices :=
    h.indices_eq _
  have hcaseRec : ((ι.ctors s c).caseRecursive :
      Fin (ι.ctors s c).nrecFields → Expr ζ ℓ
        (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields +
          (ι.ctors s c).nrecFields)) = h.recursive :=
    h.recursive_eq _
  have hcaseMajor : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
      .ctor η s c ls ((ι.ctors s c).caseParams ps)
        (ι.ctors s c).caseOrdinary h.recursive :
      .ind η s ls ((ι.ctors s c).caseParams ps) h.indices := by
    rw [← hcaseRec, ← hcaseIdx]
    exact .ctor_congr hB hcaseParams hcaseOrdinary h.no_recursive.elim
  have hcaseMotive : (((ms s).wkN (ι.ctors s c).nfields).wkN
        (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields =
      h.projectionMotives η ls ((ι.ctors s c).caseParams ps) f s := by
    simp only [hmsDef, h.projectionMotives_wkN]
    rfl
  have hcaseBeta : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
      (E.get η).block.caseType η ls ps ms s c ≡
        ((E.get η).block.ctors s c).ordinaryFieldExpr ls ((ι.ctors s c).caseParams ps)
          (ι.ctors s c).caseOrdinary f :
        .sort u := by
    rw [Inductive.caseType, Inductive.motiveResult, hcaseMotive,
      Expr.apps_eq_self_of_zero hni, hcaseRec]
    exact (hbeta hΓcase hcaseParams hcaseMajor).trans
      (hiotaType hΓcase hcaseParams hcaseMajor hcaseOrdinary)
  have hcase : E[Γ] ⊢ mins s c :
      (E.get η).block.caseFnType η ls ps ms s c :=
    Ctx.lam_congr hΓcase (.defeqDF hcaseBeta.symm (hcaseOrdinary f))
  have hmins : ∀ target targetCtor, E[Γ] ⊢ mins target targetCtor :
      (E.get η).block.caseFnType η ls ps ms target targetCtor :=
    fun target targetCtor => by
      obtain rfl := h.sort_unique target
      obtain rfl := h.ctor_unique targetCtor
      exact hcase
  have hresult : E[Γ] ⊢ Inductive.motiveResult (ms s) h.indices maj ≡
        h.projType η ls ps f maj : .sort u := by
    rw [Inductive.motiveResult, hmsDef, Expr.apps_eq_self_of_zero hni]
    exact hbeta hΓ hps hmaj
  have hterm : E[Γ] ⊢ h.projTerm η ls ps f maj :
      h.projType η ls ps f maj := by
    rw [h.projTerm_eq_recr]
    exact .defeqDF hresult (.recr (.inl (by simpa using h.largeElim))
      hps hms hmins h.no_indices.elim hmaj)
  refine ⟨hresult.right, hresult, hterm, hcase, hms, ?_⟩
  intro fds rfl hfields
  have htargetIdx : (fun i =>
      ((E.get η).block.ctors s c).targetIndex ls ps fds i) = h.indices :=
    h.indices_eq _
  have htypeIota : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds h.recursive ≡
        h.projType η ls ps f (.ctor η s c ls ps fds h.recursive) : .sort u := by
    simpa [Inductive.iotaType, htargetIdx] using hresult
  have hlhs : E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds h.recursive :
      (E.get η).block.iotaType η ls ps ms s c fds h.recursive := by
    have ht := Defeq.defeqDF htypeIota.symm hterm
    rw [h.projTerm_eq_recr, ← htargetIdx] at ht
    exact ht
  have hrhsEq : E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds h.recursive ≡ fds f :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f := by
    have happly := Ctx.lam_applyFamily hΓ hfieldsTele
      (fun current => by
        rw [Ctor.ordinaryFieldTele]
        simpa [Ctor.ordinaryFieldExpr, Ctor.fieldType] using hfields current)
      ((hB.ctors s c).boundOrdinary f hps)
    rw [Inductive.iotaRhs, hminsDef, h.projectionCases_self,
      Expr.apps_eq_self_of_zero hnr, Expr.apps_eq_self_of_zero hnr]
    simpa [Expr.boundVars, Ctor.ordinaryFieldExpr, Ctor.fieldType] using happly
  have htypeToOrd := htypeIota.trans (hiotaType hΓ hps hmaj hfields)
  have hiota := Defeq.iota (by simpa using h.largeElim) hps hms hmins
    hfields h.no_recursive.elim htypeToOrd.left hlhs
    (.defeqDF htypeToOrd.symm hrhsEq.left)
  rw [h.projTerm_eq_recr, ← htargetIdx]
  exact .defeqDF htypeIota (hiota.trans (.defeqDF htypeToOrd.symm hrhsEq))
termination_by f.val

theorem projTerm_hasType :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps h.indices →
    E[Γ] ⊢ h.projTerm η ls ps f maj :
      h.projType η ls ps f maj :=
  fun hΓ hps hmaj => (h.projection_spec hB hΓ hps hmaj f).term

theorem projTerm_generic :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ.snoc (.ind η s ls ps h.indices)] ⊢
      h.projTerm η ls (fun p => (ps p).wk) f (.var (Fin.last n)) :
      h.projType η ls (fun p => (ps p).wk) f (.var (Fin.last n)) :=
  fun hΓ hps =>
    h.projTerm_hasType hB f (hΓ.snoc ⟨_, h.indType hps⟩) (h.wkParams hps) (h.varMajor hΓ hps)

theorem projTerm_substCongr {m : Nat} {Δ : Ctx ζ ℓ 0 m}
    {β₁ β₂ : Subst ζ ℓ n m} {maj₁ maj₂ : Expr ζ ℓ m} :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Δ] ⊢ β₁ ≡ β₂ ⊣ Γ →
    E[Δ] ⊢ maj₁ ≡ maj₂ :
      .ind η s ls (fun p => (ps p).subst β₁) h.indices →
    E[Δ] ⊢ h.projTerm η ls (fun p => (ps p).subst β₁) f maj₁ ≡
      h.projTerm η ls (fun p => (ps p).subst β₂) f maj₂ :
      h.projType η ls (fun p => (ps p).subst β₁) f maj₁ := by
  intro hΓ hps hβ hmaj
  have hΓ' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ ok :=
    hΓ.snoc ⟨_, h.indType hps⟩
  have hξ : E[Δ] ⊢ β₁.extend maj₁ ≡ β₂.extend maj₂ ⊣
      Γ.snoc (.ind η s ls ps h.indices) := by
    refine hβ.extend ?_
    rw [Expr.subst, h.indices_eq fun i => Expr.subst β₁ (h.indices i)]
    exact hmaj
  simpa [Expr.wk_subst_extend] using
    Defeq.substitution_congr hΓ' hξ (h.projTerm_generic hB f hΓ hps)

theorem projTerm_congr :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ h.indices →
    E[Γ] ⊢ h.projTerm η ls ps₁ f maj₁ ≡ h.projTerm η ls ps₂ f maj₂ :
      h.projType η ls ps₁ f maj₁ := by
  intro hps hmaj
  have hparams := hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{ls}] ⊢ ok := by
    simpa using hparams.appendCtxWF (Γ := .nil) .nil
  have hgeneric : ∀ p : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ Expr.var p :
        (E.get η).block.paramType ls (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p := by
    intro p
    have hvar := hΓ₀.var p
    rw [← Ctx.get_instL] at hvar
    rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
    exact hvar
  exact h.projTerm_substCongr hB f hΓ₀ hgeneric (Inductive.paramSubstEq hps) hmaj

theorem projType_congr :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ h.indices →
    E[Γ] ⊢ h.projType η ls ps₁ f maj₁ ≡ h.projType η ls ps₂ f maj₂ typ := by
  intro hps hmaj
  rw [projType_eq, projType_eq]
  refine .ofDefEq ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps fun g _ => ?_)
  have hg := h.projTerm_congr hB g hps hmaj
  rwa [projType_eq] at hg

theorem rebuildTerm_hasType (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps h.indices →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is := by
  intro hΓ hps hmaj
  have hindices : ((E.get η).block.ctors s c).targetIndex ls ps
      (h.projTerm η ls ps · maj) = is :=
    funext h.no_indices.elim
  rw [← hindices]
  refine .ctor_congr hB hps (fun g => ?_) h.no_recursive.elim
  have hg := h.projTerm_hasType hB g hΓ hps hmaj
  rwa [projType_eq] at hg

omit hB in
theorem rebuildTerm_eta {is : Fin (ι.nindices s) → Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ maj ≡ h.rebuildTerm η ls ps maj : .ind η s ls ps is := by
  intro hE hΓ hps hmaj
  obtain rfl : is = h.indices := funext h.no_indices.elim
  exact (Defeq.etaStruct h hps hmaj
    (h.rebuildTerm_hasType (hE.entryWF η).block h.indices hΓ hps hmaj)).symm

theorem projTerm_ctor (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ .ctor η s c ls ps fds h.recursive :
      .ind η s ls ps h.indices →
    (∀ current, E[Γ] ⊢ fds current :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds current) →
    E[Γ] ⊢ h.projTerm η ls ps f (.ctor η s c ls ps fds h.recursive) ≡ fds f :
      h.projType η ls ps f (.ctor η s c ls ps fds h.recursive) :=
  fun hΓ hps hmaj => (h.projection_spec hB hΓ hps hmaj f).iota fds rfl

end Metalean.Inductive.IsStructure

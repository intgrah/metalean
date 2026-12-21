/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.SafeFast.Conversion
public import Metalean.Checker.Shared.Source
public import Metalean.Checker.Shared.TypedSubst

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.SafeFast

open Shared Normalisation
open scoped Shared.Cache

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
variable {e t : Expr ζ ℓ n} {ω : Type}

inductive Result (ζ : Sigs) (ℓ n : Nat) where
  | term (t : Expr ζ ℓ n)
  | deferred {ζ₀ : Sigs} {ℓ₀ k : Nat} (source : Source ζ ℓ ζ₀ ℓ₀)
    (args : Subst ζ ℓ k n) (t : Expr ζ₀ ℓ₀ k)

def Result.type : Result ζ ℓ n → Expr ζ ℓ n
  | .term t => t
  | .deferred source args t => source.apply args t

structure Arrow (ζ : Sigs) (ℓ n : Nat) where
  {ζ₀ : Sigs}
  {ℓ₀ k : Nat}
  domain : Expr ζ ℓ n
  source : Source ζ ℓ ζ₀ ℓ₀
  args : Subst ζ ℓ k n
  body : Expr ζ₀ ℓ₀ (k + 1)

def Arrow.range (p : Arrow ζ ℓ n) := (p.source.instantiate p.body).subst p.args.lift

def Arrow.apply (p : Arrow ζ ℓ n) (a : Thunk (Expr ζ ℓ n)) : Result ζ ℓ n :=
  .deferred p.source (fun i => if h : i.val < p.k then p.args ⟨i.val, h⟩ else a.get) p.body

theorem Arrow.apply_type (p : Arrow ζ ℓ n) (a : Thunk (Expr ζ ℓ n)) :
    (p.apply a).type = p.range.inst a.get := by
  rw [apply, Result.type, Source.apply, range, Expr.inst_subst_lift]
  apply congrArg (fun σ => (p.source.instantiate p.body).subst σ)
  funext i
  cases i using Fin.lastCases <;> simp

abbrev Inferred (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) :=
  DecidableExists fun t : Result ζ ℓ n => E[Γ] ⊢ e : t.type

namespace Cache

variable {α : Type}

def instantiate (σ : Subst ζ ℓ m n) :
    {f : Expr ζ ℓ m → Expr ζ ℓ n // f = Expr.subst σ} := by
  let deferred : Unit → {f : Expr ζ ℓ m → Expr ζ ℓ n // f = Expr.subst σ} := fun _ =>
    ⟨Source.localType.apply (Source.slots σ).val, congrArg Expr.subst (Source.slots σ).property⟩
  by_cases h : m = n
  · subst m
    by_cases hσ : σ = Subst.id
    · exact ⟨id, by funext a; simp [hσ]⟩
    · exact deferred ()
  · exact deferred ()

structure Scope (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ m n) where
  terms : Shared.Cache.Table (fun e : Expr ζ ℓ m => Inferred E Γ (e.subst σ)) := ∅
  apply : {f : Expr ζ ℓ m → Expr ζ ℓ n // f = Expr.subst σ} := instantiate σ

variable {σ : Subst ζ ℓ m n}

def Scope.subst (_ : Scope E Γ σ) := Expr.subst σ

@[inline] def Scope.substImpl (s : Scope E Γ σ) := s.apply.val

@[csimp] theorem Scope.subst_eq : @Scope.subst = @Scope.substImpl := by
  funext ζ E ℓ n m Γ σ s
  exact s.apply.property.symm

abbrev CheckM (ω : Type) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ m n) :=
  StateRefT (Scope E Γ σ) (ConvM ω E ℓ)

@[inline] def run (f : ∀ ω, CheckM ω E Γ σ α) : α :=
  runST fun ω => ((f ω).run' {}).run' {}

@[inline] def withScope {n' m' : Nat} {Δ : Ctx ζ ℓ 0 n'} {ρ : Subst ζ ℓ m' n'}
    (f : CheckM ω E Δ ρ α) : CheckM ω E Γ σ α :=
  fun _ => f.run' {}

def withInputs (τ : TypedSubst E Γ m) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ)
    (f : CheckM ω E (Γ ++ Δ) (τ.liftN hΔ).subst α) : CheckM ω E Γ τ.subst α := by
  by_cases h : k = 0
  · subst k
    have he : Δ = .nil := eq_of_heq (Δ.heq_nil le_rfl)
    subst Δ
    exact f
  · exact withScope f

@[inline] def hashArgs {k : Nat} {scope : Fin k → Nat} (seed : UInt64)
    (xs : ∀ i, Expr ζ ℓ (scope i)) : UInt64 :=
  Fin.foldl k (fun h i => mixHash h (keyOf (xs i))) seed

def inferKey : Expr ζ ℓ m → UInt64
  | e@(.ind _ _ _ ps as is) => hashArgs (hashArgs (hashArgs (keyOf e) ps) as) is
  | e@(.ctor _ _ _ _ ps as fs rs) => hashArgs (hashArgs (hashArgs (hashArgs (keyOf e) ps) as) fs) rs
  | e => keyOf e

@[inline] def infer (e : Expr ζ ℓ m) (f : Unit → CheckM ω E Γ σ (Inferred E Γ (e.subst σ))) :
    CheckM ω E Γ σ (Inferred E Γ (e.subst σ)) := do
  let key := inferKey e
  if let some ⟨a, r⟩ := (← get).terms.get? key then
    if let some ⟨h⟩ := same a e then return h ▸ r
  let r ← f ()
  modify fun s => { s with terms := s.terms.insert key ⟨e, r⟩ }
  return r

end Cache

open Cache (CheckM withScope)

variable {σ : Subst ζ ℓ m n} [Shortcuts E]

@[inline] def withHead {α : Type} {P : α → Prop} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (r : CheckM ω E Γ σ (Inferred E Γ e)) (inv : ∀ {a}, P a → ∃ t, E[Γ] ⊢ e : t)
    (f : ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ T whnf → DecidableExists P) :
    CheckM ω E Γ σ (DecidableExists P) :=
  DecidableExists.bindM r (fun h => (inv h).elim fun t ht => ⟨.term t, ht⟩) fun t ht => do
    let ⟨T, hr, hw⟩ ← StateRefT'.lift (typeHead hE hΓ 32 t.type ht.regular)
    return f T (hr.conv ht) hw

def expectSort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : CheckM ω E Γ σ (Inferred E Γ e)) :
    CheckM ω E Γ σ (DecidableExists fun u => E[Γ] ⊢ e : .sort u) :=
  withHead hE hΓ r (fun h => ⟨_, h⟩) fun T ht hw => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) : T = .sort u := by
      have hc := shape hE hΓ hw (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      cases hc
      rfl
    cases T with
    | sort u => exact .isTrue u ht
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu

def expectForall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : CheckM ω E Γ σ (Inferred E Γ e)) :
    CheckM ω E Γ σ (DecidableExists fun p : Arrow ζ ℓ n =>
      E[Γ] ⊢ e : .forallE p.domain p.range) := do
  let d ← r
  if let .isTrue (.deferred source args (.forallE A B)) ht := d then
    return .isTrue ⟨source.apply args A, source, args, B⟩ (by cases source <;> exact ht)
  withHead hE hΓ (pure d) (fun h => ⟨_, h⟩) fun T ht hw => by
    have hs (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (he : E[Γ] ⊢ e : .forallE A B) :
        ∃ d c, T = .forallE d c := by
      have ⟨_, ha⟩ := he.regular
      have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ha
      have ⟨_, _, _, _, _, _, h⟩ := forallE_inv hn
      have hc := shape hE hΓ hw (Defeq.uniqTy hE hΓ ht he) hn
      rw [h] at hc
      cases hc
      exact ⟨_, _, rfl⟩
    cases T with
    | forallE A B => exact .isTrue ⟨A, .localType, .id, B⟩ (by simpa [Arrow.range, Source.instantiate])
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he

def inferProjection (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (idx : Nat)
    (r : CheckM ω E Γ σ (Inferred E Γ e)) : CheckM ω E Γ σ (Inferred E Γ (.proj idx e)) :=
  withHead hE hΓ r (fun ht => by
    have ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := Defeq.proj_typed hE hΓ ht
    exact ⟨_, hm⟩) fun T ht hw =>
      (projectionType hE hΓ idx T ht hw).bind (fun h => ⟨_, h⟩) fun t h => .isTrue (.term t) h

def expectType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n}
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (r : CheckM ω E Γ σ (Inferred E Γ e)) :
    CheckM ω E Γ σ (Decidable (E[Γ] ⊢ e : t)) := do
  match ← r with
  | .isFalse hn => return .isFalse fun he => hn ⟨.term t, he⟩
  | .isTrue v he =>
    let d ← StateRefT'.lift (checkTypeEq hE hΓ v.type t he.regular ht)
    return @decidable_of_decidable_of_iff (E[Γ] ⊢ v.type ≡ t typ) _ d
      ⟨fun h => h.conv he, Defeq.uniqTy hE hΓ he⟩


set_option linter.longDeclaration false in
mutual

def inferSubst (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n} (τ : TypedSubst E Γ m) :
    (e : Expr ζ ℓ m) → CheckM ω E Γ τ.subst (Inferred E Γ (e.subst τ.subst))
  | .var v => Cache.infer _ fun _ => pure (.isTrue (.term (τ.type v)) (τ.typed v))
  | .sort l => pure (.isTrue (.term (.sort (.succ l))) .sortDF)
  | .const η ls => Cache.infer _ fun _ =>
    let d := E.find η
    pure <| .isTrue (.deferred (.constant d.2.2 ls) Fin.elim0 d.2.1.constType) <| by
      change E[Γ] ⊢ .const η ls : Expr.subst Fin.elim0 (constType E η){ls}
      rw [Expr.subst_closed, constType_eq]
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      exact .constDF htype
  | .ind η s ls ps as is => Cache.infer _ fun _ =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    have hB := (hE.entryWF η).block
    DecidableExists.ofDecidable (fun h => Defeq.ind_typed (a := a) hE τ.ok h)
      (fun ⟨hp, ha, hi⟩ => ⟨.term _, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩) <$>
    decideAndM (Fin.decideForallLtM fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAndM (Fin.decideForallM fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      Cache.withInputs τ (hB.inputTele i hp)
        (expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i)))) fun _ =>
    Fin.decideForallLtM fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))
  | .ctor η s c ls ps as fds recFds => Cache.infer _ fun _ =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    have hB := (hE.entryWF η).block
    DecidableExists.ofDecidable (fun h => Defeq.ctor_typed (a := a) hE τ.ok h)
      (fun ⟨hp, ha, hf, hr⟩ => ⟨.term _, .ctor_congr (a₁ := a) (a₂ := a) hE (.id τ.ok) ⟨rfl, rfl, hp, ha⟩ hf hr⟩) <$>
    decideAndM (Fin.decideForallLtM fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAndM (Fin.decideForallM fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      Cache.withInputs τ (hB.inputTele i hp)
        (expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i)))) fun ha =>
    decideAndM (Fin.decideForallLtM fun f hlt =>
      expectType hE τ.ok _ ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp hlt).left⟩
        (inferSubst hE τ (fds f))) fun hf =>
    Fin.decideForallM fun f =>
      expectType hE τ.ok _ ((hB.ctors s c).recursiveFieldExpr (a := a) hE τ.ok f hp ha hf)
        (inferSubst hE τ (recFds f))
  | .proj idx maj => Cache.infer _ fun _ =>
    inferProjection hE τ.ok idx (inferSubst hE τ maj)
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is maj => Cache.infer _ fun _ =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    let xs := fun i => Lifting.mk (a.inputs i) (vs i)
      ((preds i).subst (τ.subst.liftN _).lift) ((secs i).subst (τ.subst.liftN _).lift)
    let b := BlockElim.mk u ms cs qs
    let F := Eliminator.ofLiftings η ls a.params xs (b.subst τ.subst)
    have hB := (hE.entryWF η).block
    DecidableExists.ofDecidable (fun h =>
      have ⟨hp, ha, hP, hh, hr, hm, hc, hq, hi, hx⟩ := Defeq.recr_typed (F := F) hE τ.ok h
      ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩)
      (fun ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩ =>
        ⟨.term _, .recr (F₁ := F) (F₂ := F) ⟨rfl, rfl, hp, ha⟩ rfl hP hh rfl hr hm hc hq hi hx⟩) <$>
    decideAndM (Fin.decideForallLtM fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    let ρ i := τ.liftN (hB.inputTele i hp)
    decideAndM (Fin.decideForallM fun i =>
      withScope (expectType hE (ρ i).ok _ ⟨_, .sortDF⟩ (inferSubst hE (ρ i) (as i)))) fun ha =>
    let υ i := (ρ i).lift ⟨_, ha i⟩
    decideAndM (Fin.decideForallM fun i =>
      withScope (expectType hE (υ i).ok (.sort (vs i)) ⟨_, .sortDF⟩
        (inferSubst hE (υ i) (preds i)))) fun hP =>
    decideAndM (Fin.decideForallM fun i =>
      withScope (expectType hE (υ i).ok _ ⟨_, hP i⟩ (inferSubst hE (υ i) (secs i)))) fun _ =>
    decideAndM (checkBlock hE τ η ls a.params xs b ⟨hp, fun i => ⟨ha i, rfl, hP i⟩⟩) fun _ =>
    decideAndM (Fin.decideForallLtM fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))) fun hi =>
    expectType hE τ.ok (a.ind s (Subst.comp is τ.subst)) ⟨_, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩
      (inferSubst hE τ maj)
  | .quot _ _ α r =>
    DecidableExists.ofDecidable (fun h => h.quot_formation_inv)
      (fun ⟨hα, hr⟩ => ⟨.term _, .quotDF hα hr⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)
  | .quotMk _ _ α r e =>
    DecidableExists.ofDecidable (fun h => h.quotMk_typed)
      (fun ⟨hα, hr, he⟩ => ⟨.term _, .quotMkDF hα hr he⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun _ =>
    expectType hE τ.ok _ ⟨_, hα⟩ (inferSubst hE τ e)
  | .quotLift η _ _ α r β f h a =>
    DecidableExists.ofDecidable (fun he => he.quotLift_typed (hE.eqBlock η))
      (fun ⟨hα, hr, hβ, hf, hh, ha⟩ => ⟨.term _, .quotLiftDF hα hr hβ hf hh ha⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ β)) fun hβ =>
    decideAndM (expectType hE τ.ok _ ⟨_, .forallEDF hα (hβ.wk _) (hβ.wk _)⟩
      (inferSubst hE τ f)) fun hf =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf⟩
      (inferSubst hE τ h)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ a)
  | .quotInd _ _ α r β f e =>
    DecidableExists.ofDecidable (fun h => h.quotInd_typed)
      (fun ⟨hα, hr, hβ, hf, he⟩ => ⟨.term _, .quotIndDF hα hr hβ hf he
        (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAndM (expectType hE τ.ok _ (by typing) (inferSubst hE τ β)) fun hβ =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.minorType_congr hα hr hβ⟩ (inferSubst hE τ f)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ e)
  | .app f a => Cache.infer _ fun _ =>
    DecidableExists.bindM (expectForall hE τ.ok (inferSubst hE τ f))
      (fun h => h.app_inv.elim fun A h => h.elim fun B h =>
        ⟨⟨A, .localType, .id, B⟩, by simpa [Arrow.range, Source.instantiate] using h.1⟩) fun p hf => do
    let apply := (← get).subst
    let A := p.domain
    let B := p.range
    have hinv : E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ B typ :=
      have ⟨_, hpi⟩ := hf.regular
      hpi.forallE_inv
    return DecidableExists.ofDecidable (p := E[Γ] ⊢ a.subst τ.subst : A) (fun h =>
      have ⟨_, _, hf', ha, _⟩ := Defeq.app_inv h
      ((Defeq.uniqTy hE τ.ok hf' hf).forallE_inj hE τ.ok).1.conv ha)
      (fun ha => ⟨p.apply ⟨fun _ => apply a⟩, by
        rw [Arrow.apply_type]
        have ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hinv
        exact .appDF hA hB hf ha (hB.inst_congr ha)⟩)
      (← expectType hE τ.ok A hinv.1 (inferSubst hE τ a))
  | .lam A b => Cache.infer _ fun _ =>
    DecidableExists.bindM (expectSort hE τ.ok (inferSubst hE τ A))
      (fun h => h.lam_inv.elim fun _ h => h.1) fun u hA => do
    let A' := (← get).subst A
    DecidableExists.bindM (withScope (inferSubst hE (τ.lift (A := A') ⟨u, hA⟩) b))
      (fun h => h.lam_inv.elim fun B h => ⟨.term B, h.2.1⟩) fun B hb => do
    return .isTrue (.term (.forallE A' B.type)) <| by
      have ⟨_, hB⟩ := hb.regular
      exact .lamDF hA hB hB hb hb
  | .forallE A B => Cache.infer _ fun _ =>
    DecidableExists.bindM (expectSort hE τ.ok (inferSubst hE τ A))
      (fun h => h.forallE_ty_inv.imp fun _ h => h.elim fun _ h => h.1) fun u hA => do
    let τ' := τ.lift (A := (← get).subst A) ⟨u, hA⟩
    DecidableExists.bindM (withScope (expectSort hE τ'.ok (inferSubst hE τ' B)))
      (fun h => h.forallE_ty_inv.elim fun _ h => h.imp fun _ h => h.2.1) fun v hB =>
    pure (.isTrue (.term (.sort (.imax u v))) (.forallEDF hA hB hB))
  | .letE A v b => Cache.infer _ fun _ =>
    DecidableExists.bindM (expectSort hE τ.ok (inferSubst hE τ A))
      (fun h => h.letE_inv.elim fun _ h => h.1) fun u hA => do
    let A' := (← get).subst A
    match ← expectType hE τ.ok A' ⟨u, hA⟩ (inferSubst hE τ v) with
    | .isFalse hn => return .isFalse fun ⟨_, h⟩ => have ⟨_, _, hv, _⟩ := h.letE_inv; hn hv
    | .isTrue hv =>
      let τ' := τ.extend (A := A') (e := (← get).subst v) hv
      let r ← withScope (inferSubst hE τ' b)
      have hb : Inferred E Γ ((b.subst τ.subst.lift).inst (v.subst τ.subst)) := by
        rw [Expr.inst_subst_lift]
        exact r
      return hb.bind
        (fun h => h.letE_inv.elim fun t h => ⟨.term t, h.2.2.1⟩) fun B hb =>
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
    CheckM ω E Γ τ.subst (Decidable (ChoiceEq E Γ F F (fd{F.args.levels}.subst σ) (fd{F.args.levels}.subst σ)
      (q.subst τ.subst) (q.subst τ.subst)))
  | _, .skip => fun _ => pure (.isTrue .skip)
  | .leaf .., .leaf => fun _ => pure (.isTrue .leaf)
  | .input .., .input => fun _ => pure (.isTrue .input)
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
    exact do
      let r ← withScope d
      return @decidable_of_decidable_of_iff _ _ r ⟨.pi, fun h => by cases h; assumption⟩
  | .nested (κ := κ) η ls qs args _, .nested ⟨u, ms, cs, rs⟩ es => fun hd => do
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
    let d ← decideAndM (Fin.decideForallM (k := κ.nnestables) fun i =>
      withScope <| checkChoice hE (τ.liftN (hB.inputTele i hp'))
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
    return @decidable_of_decidable_of_iff _ _ d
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
    CheckM ω E Γ τ.subst (Decidable (
      (E.get F.args.head).block.RecAllowed E F.level ∧
      (∀ t, E[Γ] ⊢ F.motive t : F.motiveType t E) ∧
      (∀ t c j, ChoiceEq E
        (Γ ++ ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels F.args.params)
        (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _))
        (F.args.recField E t c j) (F.args.recField E t c j) (F.choices t c j) (F.choices t c j)) ∧
      ∀ t c, E[Γ] ⊢ F.minor t c : F.caseFnType E t c))
  | ⟨u, ms, cs, qs⟩ => fun hP =>
    let F := Eliminator.ofLiftings η ls ps xs ((BlockElim.mk u ms cs qs).subst τ.subst)
    have hB := (hE.entryWF η).block
    decideAndM (pure inferInstance) fun _ =>
    decideAndM (Fin.decideForallM fun t =>
      expectType hE τ.ok _ (hB.motiveType τ.ok hP.params fun i => (hP.inputs i).type)
        (inferSubst hE τ (ms t))) fun hm =>
    decideAndM (Fin.decideForallM fun t => Fin.decideForallM fun c =>
      let C := (E.get η).block.ctors t c
      Fin.decideForallM fun j =>
        withScope <| checkChoice hE (τ.liftN ((hB.ctors t c).ordinaryFieldTele hP.params))
          (F.subst (Subst.wkN _)) (F.args.params.liftN _) ((hB.ctors t c).ordinaryCtx hB)
          ((hB.ctors t c).boundOrdinarySubstWF hP.params)
          (by simp)
          hP.wkN (Defeq.motives_wkN hm)
          (C.recursive j) (qs t c j) ((hB.ctors t c).recursive j)) fun hq =>
    Fin.decideForallM fun t => Fin.decideForallM fun c =>
      expectType hE τ.ok _ (Eliminator.caseFnType_congr hE τ.ok t c
        rfl rfl hP.params hP.inputs rfl hm (hq t c)).left (inferSubst hE τ (cs t c))

end

def inferM (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    CheckM ω E Γ Subst.id (Inferred E Γ e) := by
  simpa [TypedSubst.id, TypedSubst.pack] using inferSubst (ω := ω) hE (.id hΓ) e

def infer (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    DecidableExists fun t => E[Γ] ⊢ e : t :=
  (Cache.run fun _ => inferM hE hΓ e).bind (fun h => ⟨.term _, h⟩) fun r h => .isTrue r.type h

def checkIsTypeM (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    CheckM ω E Γ Subst.id (DecidableExists fun u => E[Γ] ⊢ t : .sort u) :=
  expectSort hE hΓ (inferM hE hΓ t)

def checkAgainstM (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    CheckM ω E Γ Subst.id (Decidable (E[Γ] ⊢ e : t)) :=
  expectType hE hΓ t ht (inferM hE hΓ e)

def checkIsType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => E[Γ] ⊢ t : .sort u :=
  Cache.run fun _ => checkIsTypeM hE hΓ t

def checkAgainst (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Decidable (E[Γ] ⊢ e : t) :=
  Cache.run fun _ => checkAgainstM hE hΓ e t ht

def checkValue (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) :
    DecidableExists fun u => (E[Γ] ⊢ t : .sort u) ∧ E[Γ] ⊢ e : t :=
  Cache.run fun _ => do
    match ← checkIsTypeM hE hΓ t with
    | .isFalse hn => return .isFalse fun ⟨u, h⟩ => hn ⟨u, h.1⟩
    | .isTrue u ht =>
      match ← checkAgainstM hE hΓ e t ⟨u, ht⟩ with
      | .isFalse hn => return .isFalse fun ⟨_, h⟩ => hn h.2
      | .isTrue he => return .isTrue u ⟨ht, he⟩

def decideDefeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e₁ e₂ t : Expr ζ ℓ n) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  Cache.run fun _ => do
    match ← checkIsTypeM hE hΓ t with
    | .isFalse hn => return .isFalse fun h => hn h.regular
    | .isTrue u ht =>
      match ← checkAgainstM hE hΓ e₁ t ⟨u, ht⟩ with
      | .isFalse hn => return .isFalse fun h => hn h.left
      | .isTrue h₁ =>
        match ← checkAgainstM hE hΓ e₂ t ⟨u, ht⟩ with
        | .isFalse hn => return .isFalse fun h => hn h.right
        | .isTrue h₂ => StateRefT'.lift (isDefEq hE hΓ t e₁ e₂ h₁ h₂)

end Metalean.Checker.SafeFast

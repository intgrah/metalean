/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Conversion
public import Metalean.Syntax.Expr.Zeta
public import Metalean.Typing.Substitution
public import Metalean.Typing.Telescope
public import Metalean.Injectivity.Inversion
import Metalean.Meta.Typing
import Metalean.Typing.Env
import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean.Checker.Slow

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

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

end Metalean.Checker.Slow

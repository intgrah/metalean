/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Soundness

public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {ζ : Sigs} {ℓ : Nat}
  {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
  {a b : Nat} {reach : Slots a → Prop} {Δsem : SemTele a b}

abbrev Realizes (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) {a b : Nat}
    (reach : Slots a → Prop) :
    Ctx ζ ℓ a b → SemTele a b → Prop :=
  Tele.Forall₂ fun _ Θ A domain => ∀ γ, Reachable reach Θ γ → ε[ν; γ]⟦A⟧ = domain γ

theorem Realizes.denotes_fold_subst {n count : Nat}
    {Δsyn : Ctx ζ ℓ a (a + count)} {Δsem : SemTele a (a + count)}
    (h : Realizes ε ν reach Δsyn Δsem)
    (K : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ (n + 1) → Expr ζ ℓ n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε[ν; γ]⟦K t e⟧ = F ε[ν; γ]⟦t⟧ (fun x => ε[ν; γ.snoc x]⟦e⟧))
    (hF : ∀ A f₁ f₂, (∀ x ∈ A, f₁ x = f₂ x) → F A f₁ = F A f₂)
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : reach δ) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    {e : Expr ζ ℓ (n + count)} {leaf : Dom (a + count)}
    (he : ∀ values : Slots count, Reachable (· = δ) Δsem (Fin.append δ values) →
      ε[ν; Fin.append γ values]⟦e⟧ = leaf (Fin.append δ values)) :
    ε[ν; γ]⟦Tele.foldr K e (Ctx.substN σ count Δsyn)⟧ = Δsem.fold F leaf δ := by
  induction Δsyn using Tele.addInduction with
  | nil =>
    have .nil := h
    simpa [SemTele.fold] using he ![] (.nil (by simp))
  | snoc count Δ t ih =>
    have .snoc Δsem domain := Δsem
    have .snoc hprefix hdomain := h
    apply ih hprefix (e := K (t.subst (σ.liftN count)) e)
      (leaf := fun current => F (domain current) fun x => leaf (current.snoc x))
    intro values hv
    rw [hK, Expr.denote_substLiftN_append, hσ,
      hdomain _ (Reachable.mono hv fun _ h => h ▸ hδ)]
    apply hF
    intro x hx
    simpa [Fin.append_snoc] using he (Fin.snoc values x)
      (.snoc (by simpa [Fin.append_snoc] using hv) (by simpa [Fin.append_snoc] using hx))

theorem Realizes.apps_mem_pi_subst {n count : Nat}
    {Δsyn : Ctx ζ ℓ a (a + count)} {Δsem : SemTele a (a + count)}
    (h : Realizes ε ν reach Δsyn Δsem)
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : reach δ) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    {e : Expr ζ ℓ (n + count)} {fn : ZFSet} {values : Slots count}
    (hv : Reachable reach Δsem (Fin.append δ values))
    (hf : fn ∈ ε[ν; γ]⟦(Ctx.substN σ count Δsyn).pi e⟧) :
    Aczel.apps fn values ∈ ε[ν; Fin.append γ values]⟦e⟧ := by
  have he := h.denotes_fold_subst Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    (fun _ _ _ h => Aczel.pi_congr h) σ γ δ hδ hσ (e := e)
    (leaf := fun final => ε[ν; Fin.append γ (fun f => final (Fin.natAdd a f))]⟦e⟧)
    (fun _ _ => by simp)
  unfold Ctx.pi at hf
  rw [he] at hf
  simpa [SemTele.app_eq_apps] using Reachable.app_mem (Reachable.fixed_append hv) hf

theorem Expr.denote_pi_ofTypes {count : Nat} (types : Fin count → Expr ζ ℓ a)
    (e : Expr ζ ℓ (a + count)) (γ : Slots a) :
    ε[ν; γ]⟦(Ctx.ofTypes types).pi e⟧ =
      Aczel.pis (fun i => ε[ν; γ]⟦types i⟧) (fun values => ε[ν; Fin.append γ values]⟦e⟧) := by
  induction count with
  | zero => simp [Ctx.pi, Ctx.ofTypes, Aczel.pis]
  | succ count ih =>
    change ε[ν; γ]⟦(Ctx.ofTypes fun i : Fin count => types i.castSucc).pi
      (.forallE ((types (Fin.last count)).wkN count) e)⟧ = _
    rw [ih]
    congr 1
    funext values
    simp [Expr.denote, Fin.append_snoc]

theorem Realizes.reachable_subst {n count : Nat} {γ : Slots n}
    {Δsyn : Ctx ζ ℓ a (a + count)} {Δsem : SemTele a (a + count)}
    (h : Realizes ε ν reach Δsyn Δsem)
    (ps : Subst ζ ℓ a n) (args : Fin count → Expr ζ ℓ n)
    (hbase : reach (ε[ν; γ]⟦ps ·⟧))
    (hargs : ∀ f, ε[ν; γ]⟦args f⟧ ∈ ε[ν; γ]⟦(Δsyn.proj f).subst
      (Fin.append ps fun previous => args (previous.castLE f.isLt.le))⟧) :
    Reachable reach Δsem (Fin.append (ε[ν; γ]⟦ps ·⟧) (ε[ν; γ]⟦args ·⟧)) := by
  induction Δsyn using Tele.addInduction with
  | nil =>
    have .nil := h
    exact .nil (by simpa using hbase)
  | snoc count Δ t ih =>
    have .snoc Δsem domain := Δsem
    have .snoc hp hd := h
    have hprefix := ih hp (fun f => args f.castSucc) fun f => by
      have hf := hargs f.castSucc
      rw [Ctx.proj_castSucc] at hf
      exact hf
    have hlast := hargs (Fin.last count)
    rw [Ctx.proj_last, Expr.denote_subst, Fin.append_comp] at hlast
    let values := (ε[ν; γ]⟦args ·⟧)
    change Reachable reach _ (Fin.append _ values)
    rw [← Fin.snoc_init_self values, Fin.append_snoc]
    change Reachable reach Δsem (Fin.append (ε[ν; γ]⟦ps ·⟧) (Fin.init values)) at hprefix
    refine .snoc (by rw [Fin.init_snoc]; exact hprefix) ?_
    rw [Fin.init_snoc, Fin.snoc_last, ← hd _ hprefix]
    exact hlast

theorem Realizes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ε₁ : Atom ζ₁ ℓ → ZFSet} {ε₂ : Atom ζ₂ ℓ → ZFSet}
    {Δsyn : Ctx ζ₁ ℓ a b}
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂) :
    Realizes ε₁ ν reach Δsyn Δsem →
    Realizes ε₂ ν reach (Δsyn.map pre.sigs) Δsem := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ hdomain ih =>
    exact .snoc ih fun s hs => by
      simpa [Expr.denote_map pre.sigs hatoms] using hdomain s hs

theorem Realizes.mapInst {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ℓ₁ n m : Nat} {ε₁ : Atom ζ₁ ℓ → ZFSet} {ε₂ : Atom ζ₂ ℓ → ZFSet}
    {Δ : Ctx ζ₁ ℓ₁ n m} {ls : Param ℓ₁ → Level ℓ}
    {reach : Slots n → Prop} {Δsem : SemTele n m}
    (h : Realizes ε₁ ν reach Δ{ls} Δsem)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂) :
    Realizes ε₂ ν reach (Δ.map pre.sigs){ls} Δsem :=
  (congrArg (fun Δ => Realizes ε₂ ν _ Δ _)
    (Ctx.map_instL pre.sigs ls Δ)).mp (h.map pre hatoms)

variable {E : Env ζ} {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}

theorem Realizes.semCtx {Θ : SemTele n m}
    (h : Realizes ε ν (fun γ => ε[ν] ⊨ γ : Γ) Δ Θ) (δ : Slots m)
    (hδ : Reachable (fun γ => ε[ν] ⊨ γ : Γ) Θ δ) :
    ε[ν] ⊨ δ : (Γ ++ Δ) := by
  induction h with
  | nil =>
    have .nil hγ := hδ
    exact hγ
  | snoc _ hd ih =>
    have .snoc hp hx := hδ
    rw [← hd _ hp] at hx
    simpa using (ih _ hp).snoc hx

open scoped Classical in
noncomputable def Ctx.interpret (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
    (Γ : Ctx ζ ℓ 0 n) : Ctx ζ ℓ n m → SemTele n m :=
  Tele.map fun Θ t γ => if ε[ν] ⊨ γ : (Γ ++ Θ) then ε[ν; γ]⟦t⟧ else ∅

theorem Realizes.interpret (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) :
    Realizes ε ν (fun γ => ε[ν] ⊨ γ : Γ) Δ (Ctx.interpret ε ν Γ Δ) := by
  induction Δ with
  | nil => exact .nil
  | snoc Θ t ih =>
    refine .snoc ih fun γ hγ => ?_
    exact (ite_eq_left (ih.semCtx γ hγ)).symm

theorem TeleWF.domsIn (hdecl : SemDecls E ε ν)
    (hrule : SemDeclRules E ε ν) (hE : EnvWF E)
    {P : Level ℓ → Prop} (hΔ : TeleWF E P Γ Δ) :
    ∃ bound, (∀ k, (∀ l, P l → l.eval ν ≤ k + 1) → bound ≤ k) ∧
      (Ctx.interpret ε ν Γ Δ).DomsIn bound := by
  induction hΔ with
  | nil => exact ⟨0, fun _ _ => Nat.zero_le _, .nil⟩
  | snoc _ hA ih =>
    have ⟨level, hlevel, hdom⟩ := ih
    have ⟨l, hl, ht⟩ := hA
    refine ⟨max level (l.eval ν - 1), fun k hk =>
      max_le (hlevel k hk) (Nat.sub_le_iff_le_add.mpr (hk l hl)),
      .snoc (hdom.mono (Nat.le_max_left _ _)) fun γ => ?_⟩
    dsimp only
    split
    · next hγ => exact mem_type_of_mem_sort (by omega) (soundness hdecl hrule hE ht γ hγ).mem
    · exact empty_mem_type

end Metalean

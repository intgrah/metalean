/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.SetSemantics.Denotation
public import Metalean.SetSemantics.Telescope

@[expose] public section

universe u

namespace Metalean

open ZFSet

section

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n} {e₁ e₂ e₃ t : Expr ζ ℓ n}

def SemCtx (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
    (γ : Slots n) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  ∀ v, γ v ∈ ε[ν; γ]⟦Γ.get v⟧

notation:65 ε:max "[" ν "]" " ⊨ " γ " : " Γ:lead => SemCtx ε ν γ Γ

theorem SemCtx.nil {γ : Slots 0} : ε[ν] ⊨ γ : #t[] := nofun

theorem SemCtx.snoc {t : Expr ζ ℓ n} {x : ZFSet}
    (hΓ : ε[ν] ⊨ γ : Γ) (hx : x ∈ ε[ν; γ]⟦t⟧) :
    ε[ν] ⊨ γ.snoc x : Γ.snoc t := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa using hx
  | cast v => simpa using hΓ v

structure SemDefeq (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) (γ : Slots n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : ε[ν; γ]⟦e₁⟧ = ε[ν; γ]⟦e₂⟧
  mem : ε[ν; γ]⟦e₁⟧ ∈ ε[ν; γ]⟦t⟧

notation:65 ε:max "[" ν "; " γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ν γ e₁ e₂ t
notation:65 ε:max "[" γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ![] γ e₁ e₂ t

namespace SemDefeq

theorem symm :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₁ : t
  | ⟨heq, hmem⟩ => ⟨heq.symm, heq ▸ hmem⟩

theorem trans :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₃ : t →
    ε[ν; γ] ⊨ e₁ ≡ e₃ : t
  | ⟨heq₁, hmem₁⟩, ⟨heq₂, _⟩ => ⟨heq₁.trans heq₂, hmem₁⟩

end SemDefeq

def SemSound (E : Env ζ) (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) : Prop :=
  ∀ {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}, E[Γ] ⊢ e₁ ≡ e₂ : t →
  ∀ γ, ε[ν] ⊨ γ : Γ → ε[ν; γ] ⊨ e₁ ≡ e₂ : t

end

variable {ζ : Sigs} {ℓ : Nat}
  {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
  {a b : Nat} {Γ : Ctx ζ ℓ 0 a}

open scoped Classical in
noncomputable def Ctx.interpret (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
    (Γ : Ctx ζ ℓ 0 a) : Ctx ζ ℓ a b → SemTele a b :=
  Tele.map fun Θ t γ => if ε[ν] ⊨ γ : (Γ ++ Θ) then ε[ν; γ]⟦t⟧ else ∅

theorem Reachable.semCtx {Δ : Ctx ζ ℓ a b} {δ : Slots b}
    (h : Reachable (fun γ => ε[ν] ⊨ γ : Γ) (Ctx.interpret ε ν Γ Δ) δ) :
    ε[ν] ⊨ δ : (Γ ++ Δ) := by
  induction Δ with
  | nil =>
    have .nil hγ := h
    exact hγ
  | snoc Δ t ih =>
    have .snoc hp hx := h
    have hprefix := ih hp
    dsimp only at hx
    rw [ite_eq_left hprefix] at hx
    simpa using hprefix.snoc hx

section

variable {ζ₁ : Sigs} {ℓ₁ : Nat} {ε₁ : Atom ζ₁ ℓ → ZFSet} {pre : ζ₁ ⟶ ζ}
  {Γ₁ : Ctx ζ₁ ℓ 0 a}

open scoped Classical in
theorem Ctx.denotes_fold_subst {n count : Nat}
    (Δ : Ctx ζ₁ ℓ₁ a (a + count)) (ls : Param ℓ₁ → Level ℓ)
    (hatoms : AtomsMap pre ε₁ ε)
    (K : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ (n + 1) → Expr ζ ℓ n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε[ν; γ]⟦K t e⟧ = F ε[ν; γ]⟦t⟧ (fun x => ε[ν; γ.snoc x]⟦e⟧))
    (hF : ∀ A f₁ f₂, (∀ x ∈ A, f₁ x = f₂ x) → F A f₁ = F A f₂)
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : ε₁[ν] ⊨ δ : Γ₁) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    {e : Expr ζ ℓ (n + count)} {leaf : Dom (a + count)}
    (he : ∀ values : Slots count,
      Reachable (· = δ) (Ctx.interpret ε₁ ν Γ₁ Δ{ls}) (Fin.append δ values) →
      ε[ν; Fin.append γ values]⟦e⟧ = leaf (Fin.append δ values)) :
    ε[ν; γ]⟦Tele.foldr K e (Ctx.substN σ count (Δ.map pre){ls})⟧ =
      (Ctx.interpret ε₁ ν Γ₁ Δ{ls}).fold F leaf δ := by
  induction Δ using Tele.addInduction with
  | nil =>
    change ε[ν; γ]⟦e⟧ = leaf δ
    simpa using he ![] (.nil (by simp))
  | snoc count Δ t ih =>
    apply ih (e := K ((t.map pre){ls}.subst (σ.liftN count)) e)
      (leaf := fun current => F
        (if ε₁[ν] ⊨ current : (Γ₁ ++ Δ{ls}) then ε₁[ν; current]⟦t{ls}⟧ else ∅)
        fun x => leaf (current.snoc x))
    intro values hv
    have hp := Reachable.semCtx (Reachable.mono hv (reach₂ := fun γ => ε₁[ν] ⊨ γ : Γ₁)
      fun _ h => h ▸ hδ)
    rw [hK, Expr.denote_substLiftN_append, hσ, ← Expr.map_instL, Expr.denote_map _ hatoms,
      ite_eq_left hp]
    apply hF
    intro x hx
    have hx' : x ∈ (if ε₁[ν] ⊨ Fin.append δ values : (Γ₁ ++ Δ{ls}) then
        ε₁[ν; Fin.append δ values]⟦t{ls}⟧ else ∅) := by rwa [ite_eq_left hp]
    simpa [Fin.append_snoc] using he (Fin.snoc values x)
      (.snoc (by simp [Fin.append_snoc]; exact hv)
        (by simp [Fin.append_snoc, -Expr.denote_instL]; exact hx'))

theorem Ctx.apps_mem_pi_subst {n count : Nat}
    (Δ : Ctx ζ₁ ℓ₁ a (a + count)) (ls : Param ℓ₁ → Level ℓ)
    (hatoms : AtomsMap pre ε₁ ε)
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : ε₁[ν] ⊨ δ : Γ₁) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    {e : Expr ζ ℓ (n + count)} {fn : ZFSet} {values : Slots count}
    (hv : Reachable (· = δ) (Ctx.interpret ε₁ ν Γ₁ Δ{ls}) (Fin.append δ values))
    (hf : fn ∈ ε[ν; γ]⟦(Ctx.substN σ count (Δ.map pre){ls}).pi e⟧) :
    Aczel.apps fn values ∈ ε[ν; Fin.append γ values]⟦e⟧ := by
  have he := Ctx.denotes_fold_subst Δ ls hatoms Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    (fun _ _ _ h => Aczel.pi_congr h) σ γ δ hδ hσ (e := e)
    (leaf := fun final => ε[ν; Fin.append γ (fun f => final (Fin.natAdd a f))]⟦e⟧)
    (fun _ _ => by simp)
  unfold Ctx.pi at hf
  rw [he] at hf
  simpa [SemTele.app_eq_apps] using Reachable.app_mem hv hf

end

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

theorem Ctx.reachable_append {count : Nat}
    (Δ : Ctx ζ ℓ a (a + count)) {ps : Slots a} (values : Slots count)
    (hbase : ε[ν] ⊨ ps : Γ)
    (hargs : ∀ f, values f ∈
      ε[ν; Fin.append ps (fun previous : Fin f.val => values (previous.castLE f.isLt.le))]⟦Δ.proj f⟧) :
    Reachable (fun ξ => ε[ν] ⊨ ξ : Γ) (Ctx.interpret ε ν Γ Δ) (Fin.append ps values) := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil (by simpa using hbase)
  | snoc count Δ t ih =>
    have hprefix := ih (fun f => values f.castSucc) fun f => by
      have hf := hargs f.castSucc
      rw [Ctx.proj_castSucc] at hf
      exact hf
    have hlast := hargs (Fin.last count)
    rw [Ctx.proj_last] at hlast
    rw [← Fin.snoc_init_self values, Fin.append_snoc]
    change Reachable _ (Ctx.interpret ε ν Γ Δ) (Fin.append ps (Fin.init values)) at hprefix
    refine .snoc (by rw [Fin.init_snoc]; exact hprefix) ?_
    dsimp only
    rw [Fin.init_snoc, ite_eq_left hprefix.semCtx]
    simp
    exact hlast

variable {E : Env ζ} {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}

theorem TeleWF.domsIn (hsound : SemSound E ε ν)
    {k : Nat} (hΔ : TeleWF E (fun l => l.eval ν ≤ k + 1) Γ Δ) :
    (Ctx.interpret ε ν Γ Δ).DomsIn k := by
  induction hΔ with
  | nil => exact .nil
  | snoc _ hA ih =>
    have ⟨l, hl, ht⟩ := hA
    refine .snoc ih fun γ => ?_
    dsimp only
    split
    · next hγ => exact mem_type_of_mem_sort hl (hsound ht γ hγ).mem
    · exact empty_mem_type

end Metalean

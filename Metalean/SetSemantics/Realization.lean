/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Denotation
public import Metalean.SetSemantics.Telescope
public import Metalean.Typing.Env.Defs

@[expose] public section

universe u

namespace Metalean

open ZFSet

section

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n} {e₁ e₂ e₃ t : Expr ζ ℓ n}

def SemCtx (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Domains.Fits (fun i xs => ε[ν; xs]⟦Γ.entry (Nat.zero_le i.val) i.isLt⟧) γ

notation:65 ε:max "[" ν "]" " ⊨ " γ " : " Γ:lead => SemCtx ε ν γ Γ

theorem SemCtx.nil {γ : Slots 0} : ε[ν] ⊨ γ : #t[] := nofun

theorem SemCtx.snoc {t : Expr ζ ℓ n} {x : ZFSet}
    (hΓ : ε[ν] ⊨ γ : Γ) (hx : x ∈ ε[ν; γ]⟦t⟧) :
    ε[ν] ⊨ γ.snoc x : Γ.snoc t := by
  apply Domains.Fits.snoc
  · intro i
    simp only [Fin.init, Ctx.entry_snoc_of_lt _ _ _ _ i.isLt]
    exact hΓ i
  · simpa using hx

theorem SemCtx.get (hΓ : ε[ν] ⊨ γ : Γ) (v : Var n) :
    γ v ∈ ε[ν; γ]⟦Γ.get v⟧ := by
  rw [Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl, Expr.denote_rename]
  exact hΓ v

structure SemDefeq (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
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

def SemSound (E : Env ζ) (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) : Prop :=
  ∀ {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}, E[Γ] ⊢ e₁ ≡ e₂ : t →
  ∀ γ, ε[ν] ⊨ γ : Γ → ε[ν; γ] ⊨ e₁ ≡ e₂ : t

end

variable {ζ : Sigs} {ℓ : Nat}
  {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {a k : Nat} {Γ : Ctx ζ ℓ 0 a}

open scoped Classical in
noncomputable def Ctx.domains (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (Γ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots a) : Domains k :=
  fun i xs => if ε[ν] ⊨ γ : Γ then ε[ν; Fin.append γ xs]⟦Δ.proj i⟧ else ∅

open scoped Classical in
theorem Ctx.domains_init (Δ : Ctx ζ ℓ a (a + k)) (t : Expr ζ ℓ (a + k)) (γ : Slots a) :
    Fin.init (Ctx.domains ε ν Γ (Δ.snoc t) γ) = Ctx.domains ε ν Γ Δ γ := by
  funext i xs
  simp [Ctx.domains, Fin.init]

theorem SemCtx.append {Δ : Ctx ζ ℓ a (a + k)} {γ : Slots a} {xs : Slots k}
    (hγ : ε[ν] ⊨ γ : Γ) (h : (Ctx.domains ε ν Γ Δ γ).Fits xs) :
    ε[ν] ⊨ Fin.append γ xs : (Γ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => simpa using hγ
  | snoc k Δ t ih =>
    have hp := h.init
    rw [Ctx.domains_init] at hp
    have hx := h.last
    simp only [Ctx.domains, Ctx.proj_last, ite_eq_left hγ] at hx
    rw [← Fin.snoc_init_self xs, Fin.append_snoc]
    exact (ih hp).snoc hx

section

variable {ζ₁ : Sigs} {ℓ₁ : Nat} {ε₁ : SemEnv ζ₁ ℓ} {pre : Sigs.Prefix ζ₁ ζ}
  {Γ₁ : Ctx ζ₁ ℓ 0 a}

theorem Ctx.denotes_fold_subst {n count : Nat}
    (Δ : Ctx ζ₁ ℓ₁ a (a + count)) (ls : Param ℓ₁ → Level ℓ)
    (hmap : SemEnv.Agrees pre ε₁ ε)
    (K : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ (n + 1) → Expr ζ ℓ n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε[ν; γ]⟦K t e⟧ = F ε[ν; γ]⟦t⟧ (fun x => ε[ν; γ.snoc x]⟦e⟧))
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : ε₁[ν] ⊨ δ : Γ₁) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    {e : Expr ζ ℓ (n + count)} {leaf : Slots count → ZFSet}
    (he : ∀ values : Slots count, ε[ν; Fin.append γ values]⟦e⟧ = leaf values) :
    ε[ν; γ]⟦Tele.foldr K e (Ctx.substN σ count (Δ.map pre){ls})⟧ =
      (Ctx.domains ε₁ ν Γ₁ Δ{ls} δ).fold F leaf := by
  induction Δ using Tele.addInduction with
  | nil =>
    change ε[ν; γ]⟦e⟧ = leaf ![]
    simpa using he ![]
  | snoc count Δ t ih =>
    simp only [Domains.fold, Ctx.inst_snoc, Ctx.domains_init]
    apply ih (e := K ((t.map pre){ls}.subst (σ.liftN count)) e)
    intro values
    rw [hK, Expr.denote_substLiftN_append, hσ, ← Expr.map_instL, Expr.denote_map _ hmap]
    simp only [Ctx.domains, Ctx.proj_last, ite_eq_left hδ]
    congr 1
    funext x
    simpa [Fin.append_snoc, Slots.snoc] using he (Fin.snoc values x)

theorem Ctx.denote_pi_subst {n count : Nat}
    (Δ : Ctx ζ₁ ℓ₁ a (a + count)) (ls : Param ℓ₁ → Level ℓ)
    (hmap : SemEnv.Agrees pre ε₁ ε)
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : ε₁[ν] ⊨ δ : Γ₁) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    (e : Expr ζ ℓ (n + count)) :
    ε[ν; γ]⟦(Ctx.substN σ count (Δ.map pre){ls}).pi e⟧ =
      (Ctx.domains ε₁ ν Γ₁ Δ{ls} δ).fold Aczel.pi fun values => ε[ν; Fin.append γ values]⟦e⟧ :=
  Ctx.denotes_fold_subst Δ ls hmap Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    σ γ δ hδ hσ (e := e) (leaf := fun values => ε[ν; Fin.append γ values]⟦e⟧) (fun _ => rfl)

end

theorem Expr.denote_pi_ofTypes {count : Nat} (types : Fin count → Expr ζ ℓ a)
    (e : Expr ζ ℓ (a + count)) (γ : Slots a) :
    ε[ν; γ]⟦(Ctx.ofTypes types).pi e⟧ =
      Domains.fold Aczel.pi (n := count) (fun i _ => ε[ν; γ]⟦types i⟧)
        (fun values => ε[ν; Fin.append γ values]⟦e⟧) := by
  induction count with
  | zero => simp [Ctx.pi, Ctx.ofTypes, Domains.fold]
  | succ count ih =>
    change ε[ν; γ]⟦(Ctx.ofTypes fun i : Fin count => types i.castSucc).pi
      (.forallE ((types (Fin.last count)).wkN count) e)⟧ = _
    rw [ih, Domains.fold]
    congr 1
    funext values
    simp [Expr.denote, Fin.append_snoc, Slots.snoc]

theorem TeleWF.domsIn {E : Env ζ} {Δ : Ctx ζ ℓ a (a + k)} {level : Nat}
    (hsound : SemSound E ε ν) (hΔ : TeleWF E (fun l => l.eval ν ≤ level + 1) Γ Δ)
    (γ : Slots a) : (Ctx.domains ε ν Γ Δ γ).Bounded (U_ level) := by
  induction Δ using Tele.addInduction with
  | nil => nofun
  | snoc k Δ t ih =>
    have .snoc hp ht := hΔ
    intro i
    cases i using Fin.lastCases with
    | cast i =>
      have hi := ih hp
      rw [← Ctx.domains_init Δ t] at hi
      exact hi i
    | last =>
      intro xs hxs
      change Domains.Fits (Fin.init (Ctx.domains ε ν Γ (Δ.snoc t) γ)) xs at hxs
      rw [Ctx.domains_init] at hxs
      have ⟨l, hl, ht⟩ := ht
      simp only [Ctx.domains, Ctx.proj_last]
      split
      · next hγ => exact mem_type_of_mem_sort hl (hsound ht _ (hγ.append hxs)).mem
      · exact empty_mem_type

end Metalean

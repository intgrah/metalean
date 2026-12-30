/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Template
public import Metalean.Checker.Fast.Acceleration.Check
public import Metalean.Checker.Frontend.Elimination
public import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Fast

section

variable {lps lps' : List Lean.Name}

theorem ReadsLevel.instLevel {l : ELevel} {v : Level lps.length}
    (h : ReadsLevel lps l v) (us : Lean.Name → ELevel)
    (ls : Param lps.length → Level lps'.length)
    (hu : ∀ p i, lps.finIdxOf? p = some i → ReadsLevel lps' (us p) (ls i)) :
    ReadsLevel lps' l{us} v{ls} := by
  rcases h with ⟨v, hv, rfl⟩
  change ReadsLevel lps' (l.inst us) (Level.instRaw ls v)
  induction l generalizing v with
  | zero =>
    cases hv
    exact ⟨.zero, rfl, rfl⟩
  | param p =>
    rcases Option.map_eq_some_iff.mp hv with ⟨i, hi, rfl⟩
    exact hu p i hi
  | succ l ih =>
    rcases Option.map_eq_some_iff.mp hv with ⟨u, hu, rfl⟩
    have ⟨u', hr, he⟩ := ih _ hu
    simpa [ReadsLevel, ELevel.inst, readLevelExpr, hr] using! congrArg Level.succ he
  | max _ _ ih₁ ih₂ | imax _ _ ih₁ ih₂ =>
    simp only [readLevelExpr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at hv
    rcases hv with ⟨u₁, h₁, u₂, h₂, rfl⟩
    have ⟨u₁', hr₁, he₁⟩ := ih₁ _ h₁
    have ⟨u₂', hr₂, he₂⟩ := ih₂ _ h₂
    simp [ReadsLevel, ELevel.inst, readLevelExpr, hr₁, hr₂, Level.instRaw, ← he₁, ← he₂]
    rfl

end

namespace FEnv

open Acceleration

section

variable {ζ : Sigs} {D : Interpretation ζ} {F : FEnv} {ℓ m n k : Nat}
  {lps lps' : List Lean.Name} {x : EExpr} {e : Expr ζ lps.length m}

namespace Generates

private theorem subst_closed
    (R : ∀ {k}, EExpr → Expr ζ lps.length k → Prop)
    (hgen : ∀ {k} {x : EExpr} {e : Expr ζ lps.length k}, R x e → F.Generates D lps x e)
    (last : ∀ k, R (.bvar 0) (.var (Fin.last k)))
    (wk : ∀ {k} {x : EExpr} {e : Expr ζ lps.length k}, R x e → R (x.rename (· + 1)) e.wk)
    {σ : Nat → EExpr} {τ : Metalean.Subst ζ lps.length m n}
    (h : F.Generates D lps x e)
    (hσ : ∀ i : Fin m, R (σ i.rev.val) (τ i)) :
    F.Generates D lps (x.subst σ) (e.subst τ) := by
  have lift {m n} {σ : Nat → EExpr} {τ : Metalean.Subst ζ lps.length m n}
      (hs : ∀ i : Fin m, R (σ i.rev.val) (τ i)) (i : Fin (m + 1)) :
      R ((fun | 0 => .bvar 0 | j + 1 => (σ j).rename (· + 1)) i.rev.val) (τ.lift i) := by
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.rev_last, Metalean.Subst.lift_last]
      exact last n
    | cast i =>
      rw [Fin.rev_castSucc, Metalean.Subst.lift_castSucc]
      exact wk (hs i)
  induction h generalizing n σ with
  | @bvar _ j i h =>
    rw [show j = i.rev.val by simp; omega]
    exact hgen (hσ i)
  | sort h => exact .sort h
  | const hp hc hu =>
    rw [Expr.wkClosed_subst]
    exact .const hp hc hu
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hσ) (ih₂ hσ)
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ hσ) (ih₂ (lift hσ))
  | forallE _ _ ih₁ ih₂ => exact .forallE (ih₁ hσ) (ih₂ (lift hσ))
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE (ih₁ hσ) (ih₂ hσ) (ih₃ (lift hσ))
  | proj hp hd _ ih => exact .proj hp hd (ih hσ)
  | natLit h =>
    rw [Expr.natLit_subst]
    exact .natLit h
  | strLit h₁ h₂ h₃ h₄ h₅ =>
    simp only [Expr.subst, Expr.charList_subst]
    exact .strLit h₁ h₂ h₃ h₄ h₅
  | byteArrayLit h₁ h₂ h₃ h₄ h₅ h₆ =>
    simp only [Expr.byteArrayLit, Expr.byteArrayMk_subst, Expr.byteList_subst]
    exact .byteArrayLit h₁ h₂ h₃ h₄ h₅ h₆

private theorem rename_subst (ρ : Nat → Nat) (x : EExpr) :
    x.rename ρ = x.subst (fun i => .bvar (ρ i)) := by
  induction x generalizing ρ <;> simp only [EExpr.rename, EExpr.subst, *]
  all_goals
    congr 2
    funext i
    cases i <;> rfl

theorem rename {ρ : Nat → Nat} {σ : Metalean.Subst ζ lps.length m n}
    (h : F.Generates D lps x e)
    (hρ : ∀ (x : Fin m) j, x.val + j + 1 = m →
      ∃ y : Fin n, σ x = .var y ∧ y.val + ρ j + 1 = n) :
    F.Generates D lps (x.rename ρ) (e.subst σ) := by
  rw [rename_subst]
  refine subst_closed (fun {k} x t => ∃ (i : Fin k) (j : Nat), x = .bvar j ∧ t = .var i ∧
    i.val + j + 1 = k) ?_ ?_ ?_ h ?_
  · rintro _ _ _ ⟨i, j, rfl, rfl, hi⟩
    exact .bvar i hi
  · exact fun k => ⟨Fin.last k, 0, rfl, rfl, rfl⟩
  · rintro _ _ _ ⟨i, j, rfl, rfl, hi⟩
    exact ⟨i.castSucc, j + 1, rfl, by simp, by simp; omega⟩
  intro i
  have ⟨y, hy, h⟩ := hρ i i.rev.val (by simp; omega)
  exact ⟨y, _, rfl, hy, h⟩

theorem wk (h : F.Generates D lps x e) : F.Generates D lps (x.rename (· + 1)) e.wk := by
  rw [← Expr.subst_wk]
  exact h.rename fun x j hj => ⟨x.castSucc, rfl, by simp; omega⟩

theorem subst (h : F.Generates D lps x e) (σ : Nat → EExpr)
    (τ : Metalean.Subst ζ lps.length m n)
    (hσ : ∀ (x : Fin m) j, x.val + j + 1 = m → F.Generates D lps (σ j) (τ x)) :
    F.Generates D lps (x.subst σ) (e.subst τ) :=
  subst_closed (fun {_} => F.Generates D lps) (fun h => h) (fun _ => .bvar _ rfl)
    (fun h => h.wk) h (fun i => hσ i i.rev.val (by simp; omega))

theorem const_of_levels {name : Lean.Name} {p : Nat} {ls : List ELevel}
    {v : Expr ζ ℓ 0} {us : Param ℓ → Level lps.length} (hp : F.lookup name = some p)
    (hc : D.code p ℓ = some v) (hl : ls.length = ℓ)
    (hu : ∀ j : Fin ℓ, ∃ l, ls[j.val]? = some l ∧ ReadsLevel lps l (us j)) :
    F.Generates D lps (.const name ls) (v{us}.wkClosed : Expr ζ lps.length n) := by
  subst ℓ
  have h (j : Fin ls.length) : ReadsLevel lps ls[j] (us j) := by simpa using hu j
  choose u hh he using h
  rw [show us = fun j => (⟦u j⟧ : Level lps.length) from (funext he).symm]
  exact .const hp hc hh

theorem instLevel (h : F.Generates D lps x e)
    (us : Lean.Name → ELevel) (ls : Param lps.length → Level lps'.length)
    (hu : ∀ p i, lps.finIdxOf? p = some i → ReadsLevel lps' (us p) (ls i)) :
    F.Generates D lps' (x.instLevels us) e{ls} := by
  induction h with
  | bvar x h => exact .bvar x h
  | @sort n l u h =>
    have ⟨u', hu', he⟩ := ReadsLevel.instLevel (lps := lps)
      (v := (⟦u⟧ : Level lps.length)) ⟨u, h, rfl⟩ us ls hu
    rw [Expr.inst_sort, ← he]
    exact .sort hu'
  | @const n name p vs t ws hp hc hv =>
    rw [Expr.instL_wkClosed, Expr.instL_instL]
    apply const_of_levels (ls := vs.map (·{us})) hp hc (by simp)
    intro j
    exact ⟨(vs[j]){us}, by simp,
      ReadsLevel.instLevel ⟨ws j, hv j, rfl⟩ us ls hu⟩
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | proj hp hd _ ih => exact .proj hp hd ih
  | natLit h =>
    rw [Expr.natLit_instL]
    exact .natLit h
  | strLit h₁ h₂ h₃ h₄ h₅ =>
    simp only [Expr.instL_app, Expr.inst_const, InstLevel.inst_vecEmpty, Expr.charList_instL]
    exact .strLit h₁ h₂ h₃ h₄ h₅
  | byteArrayLit h₁ h₂ h₃ h₄ h₅ h₆ =>
    simp only [Expr.byteArrayLit, Expr.byteArrayMk_instL, Expr.byteList_instL]
    exact .byteArrayLit h₁ h₂ h₃ h₄ h₅ h₆

end Generates

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps : List Lean.Name} {n : Nat}

def GeneratesStep (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (e : EExpr) (t : Expr ζ lps.length n) : Prop :=
  ∃ u, F.Generates D lps e u ∧ Step E u t

namespace GeneratesStep

variable {e f : EExpr} {t : Expr ζ lps.length n}

theorem of_generates {u : Expr ζ lps.length n} (h : F.GeneratesStep D E lps e t)
    (hg : F.Generates D lps e u) : Step E u t := by
  have ⟨_, hx, hs⟩ := h
  cases hx.unique hg
  exact hs

theorem forallE {v : Expr ζ lps.length (n + 1)} (ht : F.GeneratesStep D E lps e t)
    (hb : F.GeneratesStep D E lps f v) :
    F.GeneratesStep D E lps (.forallE e f) (.forallE t v) := by
  have ⟨_, h₁, s₁⟩ := ht
  have ⟨_, h₂, s₂⟩ := hb
  exact ⟨_, .forallE h₁ h₂, s₁.forallE s₂⟩

theorem typed {b : EExpr} {Γ : Ctx ζ lps.length 0 n}
    {e t : Expr ζ lps.length n} {u : Expr ζ lps.length 0}
    (hg : F.GeneratesStep D E lps b (Γ.pi t))
    (he : ∀ t, F.Generates D lps b t → u = t)
    (hu : E[.nil] ⊢ u typ) (ht : E[Γ] ⊢ ok → E[Γ] ⊢ e : t) :
    E[.nil] ⊢ Γ.lam e : u := by
  have ⟨v, hv, hs⟩ := hg
  have ⟨_, hu⟩ := hu
  rw [he _ hv] at hu ⊢
  have hπ := hs.eq .nil hu
  have ⟨hΓ, _⟩ := Ctx.pi_isType_inv Γ .nil hπ.right
  have hΓ : E[Γ] ⊢ ok := by simpa using hΓ
  apply (TypeEq.ofDefEq hπ).symm.conv
  exact Ctx.lam_congr hΓ.teleWF (by simpa using ht hΓ)

end GeneratesStep

end

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F : FEnv} {ℓ m n k : Nat}
  {lps : List Lean.Name} {x y : EExpr} {e t : Expr ζ lps.length m}

def GeneratesUniform (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (x : EExpr) (e : Expr ζ lps.length m) : Prop :=
  ∃ u, F.Generates D lps x u ∧ ∀ {n : Nat} (σ : Metalean.Subst ζ lps.length m n),
    Step E (u.subst σ) (e.subst σ)

namespace GeneratesUniform

theorem step (h : F.GeneratesUniform D E lps x e) : F.GeneratesStep D E lps x e := by
  have ⟨u, hu, hs⟩ := h
  exact ⟨u, hu, by simpa using hs Metalean.Subst.id⟩

theorem refl (h : F.Generates D lps x e) : F.GeneratesUniform D E lps x e :=
  ⟨_, h, fun _ => .refl⟩

theorem bvar {j : Nat} (i : Fin m) (hi : i.val + j + 1 = m) :
    F.GeneratesUniform D E lps (.bvar j) (.var i) :=
  .refl (.bvar i hi)

theorem sort {l : ELevel} {u : Level lps.length} (hl : ReadsLevel lps l u) :
    F.GeneratesUniform D E lps (.sort l) (.sort u : Expr ζ lps.length m) := by
  rcases hl with ⟨v, h, rfl⟩
  exact .refl (.sort h)

theorem app (hf : F.GeneratesUniform D E lps x e) (ha : F.GeneratesUniform D E lps y t) :
    F.GeneratesUniform D E lps (.app x y) (.app e t) := by
  have ⟨_, hf, hf'⟩ := hf
  have ⟨_, ha, ha'⟩ := ha
  exact ⟨_, .app hf ha, fun σ => (hf' σ).app (ha' σ)⟩

theorem lam {b : Expr ζ lps.length (m + 1)} (ha : F.GeneratesUniform D E lps x t)
    (hb : F.GeneratesUniform D E lps y b) :
    F.GeneratesUniform D E lps (.lam x y) (.lam t b) := by
  have ⟨_, ha, ha'⟩ := ha
  have ⟨_, hb, hb'⟩ := hb
  exact ⟨_, .lam ha hb, fun σ => (ha' σ).lam (hb' σ.lift)⟩

theorem forallE {b : Expr ζ lps.length (m + 1)} (ha : F.GeneratesUniform D E lps x t)
    (hb : F.GeneratesUniform D E lps y b) :
    F.GeneratesUniform D E lps (.forallE x y) (.forallE t b) := by
  have ⟨_, ha, ha'⟩ := ha
  have ⟨_, hb, hb'⟩ := hb
  exact ⟨_, .forallE ha hb, fun σ => (ha' σ).forallE (hb' σ.lift)⟩

theorem apps (h : F.GeneratesUniform D E lps x e) {xs : Fin k → EExpr}
    {ys : Fin k → Expr ζ lps.length m}
    (ha : ∀ j, F.GeneratesUniform D E lps (xs j) (ys j)) :
    F.GeneratesUniform D E lps (Frontend.applyArgs x (List.ofFn xs)) (e.apps ys) := by
  induction k with
  | zero => simpa [Frontend.applyArgs] using h
  | succ k ih =>
    rw [List.ofFn_succ_last, Expr.apps_last]
    simpa [Frontend.applyArgs] using
      (ih (fun i => ha i.castSucc)).app (ha (Fin.last k))

theorem const {name : Lean.Name} {p : Nat} {ls : List ELevel}
    {v : Expr ζ ℓ k} {us : Param ℓ → Level lps.length} {xs : Fin k → EExpr}
    {ys : Fin k → Expr ζ lps.length m} (hE : E ⊢ ok) (hp : F.lookup name = some p)
    (hc : D.Declares p v) (hl : ls.length = ℓ)
    (hu : ∀ j : Fin ℓ, ∃ l, ls[j.val]? = some l ∧ ReadsLevel lps l (us j))
    (ha : ∀ j, F.GeneratesUniform D E lps (xs j) (ys j)) :
    F.GeneratesUniform D E lps (Frontend.applyArgs (.const name ls) (List.ofFn xs))
      (v{us}.subst ys) := by
  have ⟨w, hw⟩ := hc
  have h : F.GeneratesUniform D E lps (.const name ls)
      ((w.lam v){us}.wkClosed : Expr ζ lps.length m) :=
    .refl (.const_of_levels hp hw hl hu)
  have ⟨u, hg, hs⟩ := h.apps ha
  refine ⟨u, hg, ?_⟩
  intro n σ
  refine (hs σ).trans ?_
  rw [Expr.subst_apps, Expr.wkClosed_subst, Ctx.lam_instL, Expr.subst_subst]
  exact Step.lam_apps hE _ _ _

theorem rename {x : EExpr} {e : Expr ζ lps.length n} {r : Nat}
    {ρ : Nat → Nat} {σ : Metalean.Subst ζ lps.length n r}
    (h : F.GeneratesUniform D E lps x e)
    (hρ : ∀ (i : Fin n) j, i.val + j + 1 = n →
      ∃ y : Fin r, σ i = .var y ∧ y.val + ρ j + 1 = r) :
    F.GeneratesUniform D E lps (x.rename ρ) (e.subst σ) := by
  have ⟨u, hu, hs⟩ := h
  refine ⟨_, hu.rename hρ, ?_⟩
  intro k τ
  rw [Expr.subst_subst, Expr.subst_subst]
  exact hs _

theorem wkN (h : F.GeneratesUniform D E lps x e) (k : Nat) :
    F.GeneratesUniform D E lps (x.rename (· + k)) (e.wkN k) := by
  rw [Expr.wkN_eq_subst]
  exact h.rename fun i j hj => ⟨i.castAdd k, rfl, by simp; omega⟩

theorem wk (h : F.GeneratesUniform D E lps x e) :
    F.GeneratesUniform D E lps (x.rename (· + 1)) e.wk :=
  h.wkN 1

theorem mono {G : FEnv} {D' : Interpretation ζ} (h : F.GeneratesUniform D E lps x e)
    (hd : D'.Extends le_rfl D) (hf : G.Extends F) :
    G.GeneratesUniform D' E lps x e := by
  have ⟨u, hu, hs⟩ := h
  exact ⟨u, by simpa using hu.map hd hf, hs⟩

private def Steps (E : Env ζ) (σ τ : Metalean.Subst ζ ℓ m n) : Prop :=
  ∀ i {k : Nat} (υ : Metalean.Subst ζ ℓ n k), Step E ((σ i).subst υ) ((τ i).subst υ)

private theorem Steps.extend {σ τ : Metalean.Subst ζ ℓ m n} {v w : Expr ζ ℓ n}
    (h : Steps E σ τ)
    (hv : ∀ {k} (ρ : Metalean.Subst ζ ℓ n k), Step E (v.subst ρ) (w.subst ρ)) :
    Steps E (σ.extend v) (τ.extend w) := by
  intro i k ρ
  cases i using Fin.lastCases with
  | last => simpa using hv ρ
  | cast i => simpa using h i ρ

private theorem Steps.lift {σ τ : Metalean.Subst ζ ℓ m n} (h : Steps E σ τ) :
    Steps E σ.lift τ.lift := by
  rw [← Metalean.Subst.extend_comp_wk σ, ← Metalean.Subst.extend_comp_wk τ]
  refine Steps.extend ?_ (fun _ => .refl)
  intro i k ρ
  simp only [Metalean.Subst.comp, Expr.subst_subst]
  exact h i (Metalean.Subst.wk.comp ρ)

private theorem subst_step {σ τ : Metalean.Subst ζ lps.length m n}
    (hE : E ⊢ ok) (h : F.Generates D lps x e) (hσ : Steps E σ τ)
    (ρ : Metalean.Subst ζ lps.length n k) :
    Step E ((e.subst σ).subst ρ) ((e.subst τ).subst ρ) := by
  induction h generalizing n k with
  | bvar x _ => exact hσ x ρ
  | sort => exact .refl
  | const =>
    simp only [Expr.wkClosed_subst]
    exact .refl
  | app _ _ ih₁ ih₂ => exact (ih₁ hσ ρ).app (ih₂ hσ ρ)
  | lam _ _ ih₁ ih₂ => exact (ih₁ hσ ρ).lam (ih₂ hσ.lift ρ.lift)
  | forallE _ _ ih₁ ih₂ => exact (ih₁ hσ ρ).forallE (ih₂ hσ.lift ρ.lift)
  | letE _ _ _ iht ihv ihb =>
    simp only [Expr.subst]
    constructor
    intro Γ t hΓ ht
    have ⟨_, ⟨_, hd⟩, hv, hb, he⟩ := ht.letE_inv
    have hd' := (iht hσ ρ).eq hΓ hd
    have hv' := (ihv hσ ρ).eq hΓ hv
    have ⟨_, hr⟩ := hb.regular
    have hi := ihb (hσ.extend (ihv hσ)) ρ
    rw [← Expr.inst_subst_lift, ← Expr.inst_subst_lift, Expr.inst_subst, Expr.inst_subst] at hi
    have hb' := hi.eq hΓ hb
    exact he.symm.conv ((Defeq.zeta hd hv hr hb).trans (hb'.trans
      (Defeq.zeta hd'.right ((TypeEq.ofDefEq hd').conv hv'.right) hr hb'.right).symm))
  | proj _ _ _ ih => exact (ih hσ ρ).frame hE (.proj _)
  | natLit =>
    simp only [Expr.natLit_subst]
    exact .refl
  | strLit =>
    simp only [Expr.subst, Expr.charList_subst]
    exact .refl
  | byteArrayLit =>
    simp only [Expr.byteArrayLit, Expr.byteArrayMk_subst, Expr.byteList_subst]
    exact .refl

theorem subst (h : F.GeneratesUniform D E lps x e) (hE : E ⊢ ok) (σ : Nat → EExpr)
    (τ : Metalean.Subst ζ lps.length m n)
    (hσ : ∀ (i : Fin m) j, i.val + j + 1 = m → F.GeneratesUniform D E lps (σ j) (τ i)) :
    F.GeneratesUniform D E lps (x.subst σ) (e.subst τ) := by
  have ⟨u, hu, hs⟩ := h
  choose υ hυ ht using fun i : Fin m => hσ i i.rev.val (by simp [Fin.rev]; omega)
  have hτ : Steps E υ τ := fun i _ ρ => ht i ρ
  refine ⟨_, hu.subst σ υ ?_, ?_⟩
  · intro i j hj
    rw [show j = i.rev.val by simp [Fin.rev]; omega]
    exact hυ i
  intro k ρ
  refine (subst_step hE hu hτ ρ).trans ?_
  rw [Expr.subst_subst, Expr.subst_subst]
  exact hs _

end GeneratesUniform

end FEnv

end Metalean.Checker.Fast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rewrite
public import Metalean.Injectivity.Inversion
public import Metalean.SubjectReduction
public import Metalean.Typing.InstLevel
public import Metalean.Typing.Map
public import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Acceleration

variable {ζ : Sigs} (E : Env ζ) {ℓ k m : Nat}

structure Step (x y : Expr ζ ℓ m) : Prop where
  eq : ∀ {Γ : Ctx ζ ℓ 0 m} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ x ≡ y : t

/-- An equation `lhs ≡ rhs : ty` over the well-formed telescope `Γ₀` -/
structure Rule (Γ₀ : Ctx ζ ℓ 0 k) (lhs rhs ty : Expr ζ ℓ k) : Prop where
  ctx : E[Γ₀] ⊢ ok
  defeq : E[Γ₀] ⊢ lhs ≡ rhs : ty

abbrev Rule.Check (m : Type → Type*) :=
  ∀ {ℓ k : Nat} {Γ : Ctx ζ ℓ 0 k}, E[Γ] ⊢ ok →
    (x y t : Expr ζ ℓ k) → m (PLift (Rule E Γ x y t))

variable {E} {Γ₀ : Ctx ζ ℓ 0 k} {lhs rhs ty : Expr ζ ℓ k}
  {x y z f g : Expr ζ ℓ m}

theorem Step.refl : Step E x x := ⟨fun _ h => h⟩

theorem Step.frame (hE : E ⊢ ok) (K : Frame ζ ℓ m) (r : Step E x y) :
    Step E (K.plug x) (K.plug y) :=
  ⟨fun hΓ => K.plug_defeq hE hΓ (r.eq hΓ)⟩

theorem Step.red (hE : E ⊢ ok) (r : E ⊢ x ⤳* y) : Step E x y :=
  ⟨fun hΓ => r.defeq hE hΓ⟩

theorem Step.trans (h : Step E x y) (g : Step E y z) : Step E x z :=
  ⟨fun hΓ hx => have hxy := h.eq hΓ hx; hxy.trans (g.eq hΓ hxy.right)⟩

theorem Step.app (hf : Step E f g) (hx : Step E x y) : Step E (.app f x) (.app g y) := by
  constructor
  intro Γ t hΓ h
  have ⟨_, _, h₁, h₂, ht⟩ := h.app_inv
  exact ht.symm.conv (.app (hf.eq hΓ h₁) (hx.eq hΓ h₂))

theorem Step.appList (hE : E ⊢ ok) (args : List (Expr ζ ℓ m)) (h : Step E x y) :
    Step E (x.appList args) (y.appList args) := by
  induction args generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (h.frame hE (.app a))

theorem Step.lam {e₁ e₂ : Expr ζ ℓ (m + 1)} (h : Step E x y) (hb : Step E e₁ e₂) :
    Step E (.lam x e₁) (.lam y e₂) := by
  constructor
  intro Γ t hΓ ht
  have ⟨_, ⟨u, hx⟩, he, hπ⟩ := ht.lam_inv
  exact hπ.symm.conv (TypeEq.lam_congr (.ofDefEq (h.eq hΓ hx)) (hb.eq (hΓ.snoc ⟨u, hx⟩) he))

theorem Step.forallE {e₁ e₂ : Expr ζ ℓ (m + 1)} (h : Step E x y) (hb : Step E e₁ e₂) :
    Step E (.forallE x e₁) (.forallE y e₂) := by
  constructor
  intro Γ t hΓ ht
  have ⟨u, _, hx, he, hπ⟩ := ht.forallE_ty_inv
  have hd := h.eq hΓ hx
  have hc := hb.eq (hΓ.snoc ⟨u, hx⟩) he
  exact hπ.symm.conv (.forallEDF hd hc (hd.snocConv hc))

theorem Step.ctor {κ : IndSig} {η : Head ζ (.inductive κ)} {s : Fin κ.nsorts}
    {c : Fin (κ.nctors s)} {us : Fin κ.nlevels → Level ℓ}
    {qs : Fin κ.nparams → Expr ζ ℓ m}
    {args₁ args₂ : (i : Fin κ.nnestables) → Expr ζ ℓ (m + κ.arity i)}
    {fs₁ fs₂ : Fin (κ.ctors s c).nfields → Expr ζ ℓ m}
    {xs₁ xs₂ : Fin (κ.ctors s c).nposFields → Expr ζ ℓ m}
    (hE : E ⊢ ok) (h : ∀ i, Step E (args₁ i) (args₂ i))
    (hf : ∀ i, Step E (fs₁ i) (fs₂ i)) (hx : ∀ i, Step E (xs₁ i) (xs₂ i)) :
    Step E (.ctor η s c us qs args₁ fs₁ xs₁) (.ctor η s c us qs args₂ fs₂ xs₂) := by
  constructor
  intro Γ t hΓ ht
  let a : IndArgs ζ ℓ m κ := ⟨η, us, qs, args₁⟩
  have ⟨hp, ha, hf₁, hx₁⟩ := Defeq.ctor_typed (a := a) hE hΓ ht
  refine Defeq.retype hE hΓ
    (Defeq.ctor_congr (a₁ := a) (a₂ := { a with inputs := args₂ }) hE (.id hΓ)
      ⟨rfl, rfl, hp, ?_⟩ (fun i => (hf i).eq hΓ (hf₁ i)) (fun i => (hx i).eq hΓ (hx₁ i))) ht
  intro i
  exact (h i).eq (((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ) (ha i)

theorem Step.lam_apps (hE : E ⊢ ok) (Γ : Ctx ζ ℓ 0 k) (e : Expr ζ ℓ k)
    (xs : Subst ζ ℓ k m) :
    Step E ((Γ.lam e).wkClosed.apps xs) (e.subst xs) := by
  induction Γ with
  | nil =>
    rw [Expr.subst_closed]
    exact .refl
  | snoc Γ t ih =>
    rw [Ctx.lam, Expr.apps_last]
    have h := ih (.lam t e) (Fin.init xs)
    rw [Expr.subst] at h
    apply (h.app .refl).trans
    have hb : Step E (.app (.lam (t.subst (Fin.init xs))
        (e.subst (Subst.lift (Fin.init xs)))) (xs (Fin.last _)))
        ((e.subst (Subst.lift (Fin.init xs))).inst (xs (Fin.last _))) :=
      ⟨fun hΓ => WHRed.beta_defeq hE hΓ⟩
    simpa [Subst.extend] using hb

theorem Rule.map {ζ' : Sigs} {E' : Env ζ'} (pre : Env.Prefix E E')
    (h : Rule E Γ₀ lhs rhs ty) :
    Rule E' (Γ₀.map pre.sigs) (lhs.map pre.sigs) (rhs.map pre.sigs) (ty.map pre.sigs) :=
  ⟨h.ctx.map pre, h.defeq.map pre⟩

theorem Rule.instLevel {ℓ' : Nat} (ls : Param ℓ → Level ℓ') (h : Rule E Γ₀ lhs rhs ty) :
    Rule E Γ₀{ls} lhs{ls} rhs{ls} ty{ls} :=
  ⟨h.ctx.instLevel ls, h.defeq.instLevel ls⟩

theorem Rule.inst (h : Rule E Γ₀ lhs rhs ty) {Γ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ k m} :
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ →
    E[Γ] ⊢ lhs.subst σ₁ ≡ rhs.subst σ₂ : ty.subst σ₁ :=
  fun hσ => h.defeq.substitution_congr (.ofEq h.ctx hσ)

structure Match (E : Env ζ) (Γ₀ : Ctx ζ ℓ 0 k) (lhs : Expr ζ ℓ k)
    (e : Expr ζ ℓ m) (σ : Subst ζ ℓ k m) : Prop where
  lhs_eq : lhs.subst σ = e
  typed : ∀ {Γ : Ctx ζ ℓ 0 m} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ e : t → E[Γ] ⊢ σ ⊣ Γ₀

def Rule.rewrite (hE : E ⊢ ok) (h : Rule E Γ₀ lhs rhs ty)
    (σ : Subst ζ ℓ k m) (hσ : Match E Γ₀ lhs x σ) : {y // Step E x y} :=
  ⟨rhs.subst σ, ⟨fun hΓ he => by
    have d := h.inst (hσ.typed hΓ he)
    rw [hσ.lhs_eq] at d
    exact Defeq.retype hE hΓ d he⟩⟩

syntax "rule_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| rule_simp $[[$ls,*]]? $[$loc]?) => do
    let ls := (ls.map (·.getElems)).getD #[]
    `(tactic| simp [Subst.extend, Subst.lift, Fin.snoc, Expr.wk, Expr.wkFrom, $ls,*] $[$loc]?)

/-- Instantiate a rule at closed arguments, one defeq per telescope entry, in order -/
syntax "rule_have " ident " := " term " using " term,* : tactic

macro_rules
  | `(tactic| rule_have $c := $h using $hs,*) => do
    let hs := hs.getElems
    let hole (s : String) (i : Nat) : Lean.MacroM Lean.Ident :=
      return Lean.mkIdent (← Lean.Macro.addMacroScope (.mkSimple s!"rule_{s}{i}"))
    let holes ← (List.range hs.size).toArray.mapM (hole "arg")
    let mut σ ← `(SubstEq.nil (σ₁ := Fin.elim0) (σ₂ := Fin.elim0))
    for i in List.range hs.size do
      σ ← `(SubstEq.extend (e₁ := ?$(← hole "lhs" i)) (e₂ := ?$(← hole "rhs" i)) ?$(holes[i]!) $σ)
    let mut tac ← `(tactic| have $c := Rule.inst (Γ := #t[]) $h $σ)
    for (x, h') in holes.zip hs do
      tac ← `(tactic| ($tac; case $x:ident =>
        have h := $h'
        simpa [Subst.extend, Subst.lift, Fin.snoc, Expr.wk, Expr.wkFrom] using h))
    `(tactic| ($tac; rule_simp at $c:ident))

end Metalean.Checker.Acceleration

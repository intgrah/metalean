/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.NormalForm
public import Metalean.NormalForm.Denotation
public import Metalean.NormalForm.Determinism
public import Metalean.NormalForm.Normal
public import Metalean.NormalForm.Syntax
public import Metalean.Typing.Structure
public import Metalean.Typing.Telescope

import Metalean.Meta.Judgement
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Env
import Metalean.Typing.Inductive.Basic
import Metalean.Typing.Inductive.Motive

@[expose] public section

namespace Metalean.Normalisation

section World

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m p}
  {A : Expr ζ ℓ n}

/-- `Δ` is well formed and `σ` is a well-typed injective variable substitution into `Γ`. -/
structure Extension (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) where
  index (i : Var n) : Var m
  inj : Function.Injective index
  var : ∀ i, σ i = .var (index i)
  typed : E[Δ] ⊢ σ ⊣ Γ
  target : E[Δ] ⊢ ok

namespace Extension

instance : Subsingleton (Extension E Γ Δ σ) where
  allEq := fun ⟨_, _, h₁, _, _⟩ ⟨_, _, h₂, _, _⟩ => by
    congr 1
    exact funext fun i => Expr.var.inj ((h₁ i).symm.trans (h₂ i))

def id (hΓ : E[Γ] ⊢ ok) : Extension E Γ Γ Subst.id :=
  ⟨Ren.id, Function.injective_id, fun _ => rfl, .id hΓ, hΓ⟩

@[simp] theorem rename_id {Δ : Ctx ζ ℓ 0 n} {k} (h : Extension E Γ Δ Subst.id)
    (x : Form E ℓ n k) : x.rename h.index = x := by
  have hi : h.index = Ren.id := funext fun i => Expr.var.inj (h.var i).symm
  simp [hi]

def wk (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A typ) : Extension E Γ (Γ.snoc A) Subst.wk :=
  ⟨Fin.castSucc, Fin.castSucc_injective _, fun _ => rfl, .wk A hΓ, .snoc hΓ hA⟩

def comp (hσ : Extension E Γ Δ σ) (hτ : Extension E Δ Θ τ) :
    Extension E Γ Θ (σ.comp τ) where
  index := Ren.comp hτ.index hσ.index
  inj := hτ.inj.comp hσ.inj
  var := fun i => by rw [Subst.comp, hσ.var]; exact hτ.var _
  typed := SubstWF.comp hσ.typed hτ.typed
  target := hτ.target

@[simp] theorem rename_comp {k} (hσ : Extension E Γ Δ σ) (hτ : Extension E Δ Θ τ)
    (x : Form E ℓ n k) :
    x.rename (hσ.comp hτ).index = (x.rename hσ.index).rename hτ.index :=
  (x.rename_rename hτ.index hσ.index).symm

def snoc {D : Expr ζ ℓ m} (hσ : Extension E Γ Δ σ)
    (h : E[Δ] ⊢ A.subst σ ≡ D typ) :
    Extension E (Γ.snoc A) (Δ.snoc D) σ.lift where
  index := Ren.lift hσ.index
  inj := lift_injective hσ.inj
  var := fun i => by
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [hσ.var]
  typed := .snocConv h fun i => by
    cases i using Fin.lastCases with
    | last => simpa using CtxWF.varLast (hσ.target.snoc h.left)
    | cast i => simpa using (hσ.typed i).wk (A.subst σ)
  target := .snoc hσ.target h.right

def liftN {k : Nat} (hσ : Extension E Γ Δ σ) (Ξ : Ctx ζ ℓ n (n + k))
    (hΞ : E[Δ ++ Ξ.substN σ k] ⊢ ok) :
    Extension E (Γ ++ Ξ) (Δ ++ Ξ.substN σ k) (σ.liftN k) where
  index := Ren.liftN hσ.index k
  inj := liftN_injective hσ.inj k
  var := fun i => congrFun ((congrArg (Subst.liftN · k) (funext hσ.var)).trans
    (Subst.liftN_vars hσ.index k)) i
  typed := by
    induction Ξ using Tele.addInduction with
    | nil => exact hσ.typed
    | snoc k Ξ t ih =>
      have .snoc hΔ ht := hΞ
      intro v
      cases v using Fin.lastCases with
      | last => simpa [Subst.liftN, Ctx.substN] using! CtxWF.varLast hΞ
      | cast v => simpa [Subst.liftN, Ctx.substN] using! (ih hΔ v).wk (t.subst (σ.liftN k))
  target := hΞ

def conv {Δ' : Ctx ζ ℓ 0 m} (hσ : Extension E Γ Δ σ)
    (hΔ : E[Δ'] ⊢ ok) (h : E[Δ'] ⊢ Subst.id ⊣ Δ) : Extension E Γ Δ' σ where
  index := hσ.index
  inj := hσ.inj
  var := hσ.var
  typed := by simpa using hσ.typed.comp h
  target := hΔ

end Extension

/-- An extension that preserves declared types literally after renaming. -/
structure Embedding (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) extends Extension E Γ Δ σ where
  get : ∀ i, Δ.get (index i) = (Γ.get i).subst σ

namespace Embedding

theorem renames (hσ : Embedding E Γ Δ σ) : Subst.Renames Γ Δ σ :=
  fun i => ⟨hσ.index i, hσ.var i, hσ.get i⟩

instance : Subsingleton (Embedding E Γ Δ σ) where
  allEq := fun ⟨h₁, _⟩ ⟨h₂, _⟩ => by
    congr 1
    exact Subsingleton.elim h₁ h₂

def id (hΓ : E[Γ] ⊢ ok) : Embedding E Γ Γ Subst.id :=
  ⟨.id hΓ, fun i => by simp [Extension.id, Ren.id]⟩

def comp (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    Embedding E Γ Θ (σ.comp τ) :=
  ⟨hσ.toExtension.comp hτ.toExtension, fun i => by
    simp [Extension.comp, Ren.comp, hτ.get, hσ.get]⟩

@[simp] theorem toExtension_comp (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    (hσ.comp hτ).toExtension = hσ.toExtension.comp hτ.toExtension :=
  rfl

def wk (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A typ) :
    Embedding E Γ (Γ.snoc A) Subst.wk :=
  ⟨.wk hΓ hA, fun i => by simp [Extension.wk, Expr.subst_wk]⟩

def wkN {k : Nat} {Ξ : Ctx ζ ℓ n (n + k)} (h : E[Γ ++ Ξ] ⊢ ok) :
    Embedding E Γ (Γ ++ Ξ) (Subst.wkN k) where
  index := Fin.castAdd k
  inj := Fin.castAdd_injective n k
  var _ := rfl
  typed := fun i => by
    have hv := h.var (i.castAdd k)
    rw [Ctx.get_append, Expr.wkN_eq_subst] at hv
    exact hv
  target := h
  get := fun i => (Ctx.get_append Γ Ξ i).trans ((Γ.get i).wkN_eq_subst k)

def snoc (hσ : Embedding E Γ Δ σ) (hA : E[Γ] ⊢ A typ) :
    Embedding E (Γ.snoc A) (Δ.snoc (A.subst σ)) σ.lift := by
  refine ⟨hσ.toExtension.snoc (hA.substitution hσ.typed).typeEq, fun i => ?_⟩
  cases i using Fin.lastCases <;> simp [Extension.snoc, hσ.get]

def liftN {k : Nat} {Ξ : Ctx ζ ℓ n (n + k)} (hσ : Embedding E Γ Δ σ)
    (h : E[Γ ++ Ξ] ⊢ ok) :
    Embedding E (Γ ++ Ξ) (Δ ++ Ξ.substN σ k) (σ.liftN k) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Ξ t ih => exact (ih h.init).snoc h.last

end Embedding

end World

section Renaming

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A : Expr ζ ℓ n} {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {x : Nf E ℓ n} {z : Neu E ℓ n}
  {ρ : Ren n m}

local macro "ren% " r:term:max env:term:max : term => `($r
  (E := $env)
  (motive_1 := fun {n} Γ a b _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    Step $env Δ (a.subst σ) (b.subst σ))
  (motive_2 := fun {n} Γ a _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    WHNF $env Δ (a.subst σ))
  (motive_3 := fun {n} Γ a _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    WHNE $env Δ (a.subst σ))
  (motive_4 := fun {n} Γ a b T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    HeadReduces $env Δ (a.subst σ) (b.subst σ) (T.subst σ))
  (motive_5 := fun {n} Γ a x T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    Normalises $env Δ (a.subst σ) (x.rename ρ) (T.subst σ))
  (motive_6 := fun {n} Γ a z T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    Neutral $env Δ (a.subst σ) (z.rename ρ) (T.subst σ))
  (motive_7 := fun {n} Γ a x T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    Canonical $env Δ (a.subst σ) (x.rename ρ) (T.subst σ))
  (motive_8 := fun {n} Γ {_} F {_} fd q q' _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} {ρ : Ren n m},
    Subst.Renames Γ Δ σ → Function.Injective ρ → (∀ i, σ i = .var (ρ i)) →
    ChoiceNormalises $env Δ (F.subst σ) (fd.subst σ) (q.subst σ) (q'.rename ρ)))

private theorem mapStep {h : E[Γ] ⊢ a ↝ b} (ih : (ren% Step.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ ↝ b.subst σ := by
  cases ih with
  | beta =>
    rw [Expr.inst_subst]
    exact .beta
  | zeta =>
    rw [Expr.inst_subst]
    exact .zeta
  | delta =>
    rw [Expr.wkClosed_subst]
    exact .delta
  | app _ _ ih => exact .app (ih hσ hρ hv)
  | quotLift _ _ ih => exact .quotLift (ih hσ hρ hv)
  | quotIota => exact .quotIota
  | proj _ _ ih => exact .proj (ih hσ hρ hv)
  | @projCtor _ _ _ _ _ _ f _ _ _ _ _ _ hf => cases f <;> exact .projCtor hf
  | recr hz _ _ ih => exact .recr hz (ih hσ hρ hv)
  | iota hz =>
    rw [Eliminator.iotaRhs_subst]
    exact .iota hz
  | eta hs hz _ _ ih =>
    rw [Eliminator.iotaRhs_subst]
    exact .eta hs hz (ih hσ hρ hv)
  | proofStruct hs hz =>
    rw [Eliminator.iotaRhs_subst]
    exact .proofStruct hs hz
  | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs _ js is' hz hc _ _ he _ ih₁ _ ih₂ =>
    subst js
    rw [Eliminator.iotaRhs_subst]
    exact .transport hz hc
      (fun i => by simpa using ih₁ i hσ hρ hv)
      (fun i => by simpa using ih₂ i hσ hρ hv) rfl

private theorem mapWHNF {h : E[Γ] ⊢ a whnf} (ih : (ren% WHNF.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ whnf := by
  cases ih with
  | sort => exact .sort
  | pi => exact .pi
  | lam => exact .lam
  | ind => exact .ind
  | ctor => exact .ctor
  | quot => exact .quot
  | quotMk => exact .quotMk
  | ne _ _ ih => exact .ne (ih hσ hρ hv)

private theorem mapWHNE {h : E[Γ] ⊢ a whne} (ih : (ren% WHNE.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ whne := by
  cases ih with
  | var =>
    rw [Expr.subst, hv]
    exact .var
  | const hn => exact .const hn
  | app _ _ ih => exact .app (ih hσ hρ hv)
  | quotLift _ _ ih => exact .quotLift (ih hσ hρ hv)
  | proj _ _ ih => exact .proj (ih hσ hρ hv)
  | recr hz _ hn _ ih => exact .recr hz (ih hσ hρ hv) hn
  | empty hz he => exact .empty hz he
  | @mismatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs js is' js' hz hc _ _ he hn _ ih₁ _ ih₂ =>
    subst js
    exact .mismatch hz hc
      (fun i => by simpa using ih₁ i hσ hρ hv)
      (fun i => by simpa using ih₂ i hσ hρ hv) rfl
      (fun h => hn (funext fun i => Form.rename_injective hρ (congrFun h i)))

private theorem mapHead {h : E[Γ] ⊢ a ↠ b : A} (ih : (ren% HeadReduces.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ ↠ b.subst σ : A.subst σ := by
  cases ih with
  | refl _ ht _ ih => exact .refl (ih hσ hρ hv) (ht.subst_renames hσ)
  | step _ he _ _ ih₁ _ ih₂ => exact .step (ih₁ hσ hρ hv) (he.subst_renames hσ) (ih₂ hσ hρ hv)

private theorem mapNormal {h : E[Γ] ⊢ a ⇓ x : A} (ih : (ren% Normalises.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ ⇓ x.rename ρ : A.subst σ := by
  cases ih with
  | proof ht _ _ _ ih₁ _ ih₂ => exact .proof (ht.subst_renames hσ) (ih₁ hσ hρ hv) (ih₂ hσ hρ hv)
  | term hu _ _ _ _ _ iht _ ihc _ iha _ ihn => exact .term hu (iht hσ hρ hv) (ihc hσ hρ hv) (iha hσ hρ hv) (ihn hσ hρ hv)

private theorem mapNeutral {h : E[Γ] ⊢ a ⇓ₙₑ z : A} (ih : (ren% Neutral.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ ⇓ₙₑ z.rename ρ : A.subst σ := by
  have hvl k (i : Var (n + k)) : σ.liftN k i = .var (ρ.liftN k i) := by
    rw [funext hv, Subst.liftN_vars]
  have hvls k (i : Var (n + k + 1)) : (σ.liftN k).lift i = .var ((ρ.liftN k).lift i) := by
    rw [funext hv, Subst.liftN_vars, Subst.lift_vars]
  have hty {B C : Expr ζ ℓ n} (h : E[Γ] ⊢ B ≡ C typ) : E[Δ] ⊢ B.subst σ ≡ C.subst σ typ :=
    Relation.TransGen.lift (Expr.subst σ) (fun _ _ ⟨u, he⟩ => ⟨u, he.subst_renames hσ⟩) _ _ h
  cases ih with
  | @var _ _ i ht =>
    have ⟨j, hj, hg⟩ := hσ i
    have e : j = ρ i := Expr.var.inj (hj.symm.trans (hv i))
    rw [e] at hg
    rw [Expr.subst, hv, ← hg]
    exact .var (hg ▸ ht.subst_renames hσ)
  | const hn ht =>
    have ht := ht.subst_renames hσ
    rw [Expr.wkClosed_subst] at ht ⊢
    exact .const hn ht
  | app _ _ _ ht _ ihf _ iht _ iha =>
    have ht := ht.subst_renames hσ
    rw [Expr.inst_subst] at ht ⊢
    exact .app (ihf hσ hρ hv) (iht hσ hρ hv) (iha hσ hρ hv) ht
  | quotLift _ _ _ _ _ _ ht _ ihα _ ihr _ ihβ _ ihf _ ihp _ iha =>
    exact .quotLift (ihα hσ hρ hv)
      (by simpa [Expr.subst] using ihr hσ hρ hv) (ihβ hσ hρ hv)
      (by simpa [Expr.subst] using ihf hσ hρ hv)
      (by
        have h := ihp hσ hρ hv
        rw [Quot.compatType_subst] at h
        exact h)
      (iha hσ hρ hv) (hty ht)
  | proj h hf _ _ hd _ iha _ iht =>
    have hd := hd.subst_renames hσ
    rw [Projectible.projectionType_subst] at hd ⊢
    exact .proj h hf (iha hσ hρ hv) (iht hσ hρ hv) hd
  | @recr _ _ ι η s ls u ps as vs preds sections ms cs qs is a _ _ _ _ _ _ _ _ _
      _ hl hu hs _ _ _ _ _ _ _ _ _ ht _ ihw _ ihp _ ihas _ ihP _ ihsec _ ihm _ ihc _ ihq _ ihi _ iha =>
    have ht := ht.subst_renames hσ
    rw [Inductive.motiveResult_subst] at ht ⊢
    exact .recr (ihw hσ hρ hv) hl hu hs
      (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i)) (liftN_injective hρ _) (hvl _))
      (fun i => by
        simpa using ihP i ((hσ.liftN ((E.get η).block.inputTele ls ps i)).lift)
          (lift_injective (liftN_injective hρ _)) (hvls _))
      (fun i => by
        simpa using ihsec i ((hσ.liftN ((E.get η).block.inputTele ls ps i)).lift)
          (lift_injective (liftN_injective hρ _)) (hvls _))
      (fun t => by simpa using ihm t hσ hρ hv)
      (fun t c => by simpa using ihc t c hσ hρ hv)
      (fun t c j => by
        have h := ihq t c j (hσ.liftN (((E.get η).block.ctors t c).ordinaryFieldTele ls ps))
          (liftN_injective hρ _) (hvl _)
        rw [Eliminator.wkN_subst, IndArgs.posField_subst, Ctor.ordinaryFieldTeleAux_subst] at h
        exact h)
      (fun i => by simpa using ihi i hσ hρ hv) (iha hσ hρ hv) ht

private theorem mapCanonical {h : E[Γ] ⊢ a ⇓ᵥ x : A} (ih : (ren% Canonical.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    E[Δ] ⊢ a.subst σ ⇓ᵥ x.rename ρ : A.subst σ := by
  have hvl k (i : Var (n + k)) : σ.liftN k i = .var (ρ.liftN k i) := by
    rw [funext hv, Subst.liftN_vars]
  cases ih with
  | sort => exact .sort
  | pi _ _ _ ihd _ ihc =>
    exact .pi (ihd hσ hρ hv) (ihc hσ.lift (lift_injective hρ) (hvl 1))
  | lam he _ _ _ _ ihw _ ihd _ ihb =>
    exact .lam (he.subst_renames hσ) (ihw hσ hρ hv) (ihd hσ hρ hv)
      (by simpa [Expr.subst, Expr.wk_subst_lift] using ihb hσ.lift (lift_injective hρ) (hvl 1))
  | quot _ _ _ ihα _ ihr =>
    exact .quot (ihα hσ hρ hv) (by simpa [Expr.subst] using ihr hσ hρ hv)
  | quotMk _ _ _ he _ ihα _ ihr _ iha =>
    exact .quotMk (ihα hσ hρ hv) (by simpa [Expr.subst] using ihr hσ hρ hv) (iha hσ hρ hv) (he.subst_renames hσ)
  | @ind _ _ _ η _ ls ps _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihi =>
    exact .ind (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i)) (liftN_injective hρ _) (hvl _))
      (fun i => by simpa using ihi i hσ hρ hv)
  | @ctor _ _ _ η _ _ ls ps _ _ _ _ _ _ _ _ _ _ hz hs he _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
    exact .ctor hz hs (he.subst_renames hσ) (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i)) (liftN_injective hρ _) (hvl _))
      (fun f => by simpa using ihf f hσ hρ hv)
      (fun r => by simpa using ihr r hσ hρ hv)
  | @eta _ _ _ η _ _ ls ps _ _ _ _ _ _ _ hs hz he _ _ _ _ _ _ ihw _ ihp _ ihas _ ihf _ ihr =>
    exact .eta hs hz (he.subst_renames hσ) (ihw hσ hρ hv)
      (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i)) (liftN_injective hρ _) (hvl _))
      (fun f => by simpa using ihf f hσ hρ hv)
      (fun j => by simpa using ihr j hσ hρ hv)
  | @ne _ _ A _ _ _ _ hp hs _ _ ht _ _ ihw _ ihn _ iha _ ihl =>
    exact .ne (ihw hσ hρ hv)
      (fun D C e => by
        cases A <;> simp [Expr.subst, hv] at e
        exact hp _ _ rfl)
      (fun η s ls ps as is c e h => by
        cases A <;> simp only [Expr.subst, hv] at e <;> cases e
        exact hs _ _ _ _ _ _ _ rfl h)
      (ihn hσ hρ hv) (iha hσ hρ hv)
      (Relation.TransGen.lift (Expr.subst σ) (fun _ _ ⟨u, he⟩ => ⟨u, he.subst_renames hσ⟩) _ _ ht)
      (fun u e => ihl u (Expr.subst_injective hρ hv e) hσ hρ hv)

private theorem mapChoice {ι : IndSig} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
    {q' : Form.Choice E ℓ n d} {h : ChoiceNormalises E Γ F fd q q'}
    (ih : (ren% ChoiceNormalises.below E) h)
    (hσ : Subst.Renames Γ Δ σ) (hρ : Function.Injective ρ) (hv : ∀ i, σ i = .var (ρ i)) :
    ChoiceNormalises E Δ (F.subst σ) (fd.subst σ) (q.subst σ) (q'.rename ρ) := by
  have hvl k (i : Var (n + k)) : σ.liftN k i = .var (ρ.liftN k i) := by
    rw [funext hv, Subst.liftN_vars]
  cases ih with
  | skip => exact .skip
  | leaf => exact .leaf
  | input => exact .input
  | pi _ _ ih => exact .pi (by simpa using ih hσ.lift (lift_injective hρ) (hvl 1))
  | nested hr _ _ _ _ _ ihm _ ihc _ ihq _ ihe =>
    exact .nested hr
      (fun s => by simpa using! ihm s hσ hρ hv)
      (fun s c => by simpa using! ihc s c hσ hρ hv)
      (fun s c j => by
        have h := ihq s c j (hσ.liftN _) (liftN_injective hρ _) (hvl _)
        rw [Eliminator.wkN_subst, IndArgs.posField_subst, Ctor.ordinaryFieldTeleAux_subst] at h
        simpa using! h)
      (fun i => by
        have h := ihe i (hσ.liftN _) (liftN_injective hρ _) (hvl _)
        rw [Inductive.inputTele_subst] at h
        simpa using! h)

local macro "renaming% " r:term:max env:term:max h:term:max : term =>
  `((ren% $r $env) $h
    (fun {_} _ _ _ _ ih {_ _ _ _} => mapStep ih)
    (fun {_} _ _ _ ih {_ _ _ _} => mapWHNF ih)
    (fun {_} _ _ _ ih {_ _ _ _} => mapWHNE ih)
    (fun {_} _ _ _ _ _ ih {_ _ _ _} => mapHead ih)
    (fun {_} _ _ _ _ _ ih {_ _ _ _} => mapNormal ih)
    (fun {_} _ _ _ _ _ ih {_ _ _ _} => mapNeutral ih)
    (fun {_} _ _ _ _ _ ih {_ _ _ _} => mapCanonical ih)
    (fun {_} _ {_} _ {_} _ _ _ _ ih {_ _ _ _} => mapChoice ih))

theorem Step.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ↝ b) :
    E[Δ] ⊢ a.subst σ ↝ b.subst σ :=
  (renaming% Step.brecOn E h) hσ.renames hσ.inj hσ.var

theorem WHNF.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a whnf) :
    E[Δ] ⊢ a.subst σ whnf :=
  (renaming% WHNF.brecOn E h) hσ.renames hσ.inj hσ.var

theorem WHNE.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a whne) :
    E[Δ] ⊢ a.subst σ whne :=
  (renaming% WHNE.brecOn E h) hσ.renames hσ.inj hσ.var

theorem HeadReduces.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ↠ b : A) :
    E[Δ] ⊢ a.subst σ ↠ b.subst σ : A.subst σ :=
  (renaming% HeadReduces.brecOn E h) hσ.renames hσ.inj hσ.var

theorem Normalises.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ⇓ x : A) :
    E[Δ] ⊢ a.subst σ ⇓ x.rename hσ.index : A.subst σ :=
  (renaming% Normalises.brecOn E h) hσ.renames hσ.inj hσ.var

theorem Normalises.map_liftN {k : Nat} {Ξ : Ctx ζ ℓ n (n + k)}
    {a A : Expr ζ ℓ (n + k)} {x : Nf E ℓ (n + k)}
    (hσ : Embedding E Γ Δ σ) (h : E[Γ ++ Ξ] ⊢ a ⇓ x : A) :
    E[Δ ++ Ξ.substN σ k] ⊢ a.subst (σ.liftN k) ⇓ x.rename (Ren.liftN hσ.index k) : A.subst (σ.liftN k) :=
  (renaming% Normalises.brecOn E h) (hσ.renames.liftN Ξ) (liftN_injective hσ.inj k)
    fun i => congrFun ((congrArg (Subst.liftN · k) (funext hσ.var)).trans
      (Subst.liftN_vars hσ.index k)) i

theorem Neutral.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Δ] ⊢ a.subst σ ⇓ₙₑ z.rename hσ.index : A.subst σ :=
  (renaming% Neutral.brecOn E h) hσ.renames hσ.inj hσ.var

theorem Canonical.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ⇓ᵥ x : A) :
    E[Δ] ⊢ a.subst σ ⇓ᵥ x.rename hσ.index : A.subst σ :=
  (renaming% Canonical.brecOn E h) hσ.renames hσ.inj hσ.var

theorem ChoiceNormalises.map {ι : IndSig} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
    {q' : Form.Choice E ℓ n d} (hσ : Embedding E Γ Δ σ) (h : ChoiceNormalises E Γ F fd q q') :
    ChoiceNormalises E Δ (F.subst σ) (fd.subst σ) (q.subst σ) (q'.rename hσ.index) :=
  (renaming% ChoiceNormalises.brecOn E h) hσ.renames hσ.inj hσ.var

end Renaming

section Read

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {a b A B : Expr ζ ℓ n} {u v : Level ℓ}
  {k : Kind} {x : Form E ℓ n k} {d : Nf E ℓ n} {c : Nf E ℓ (n + 1)}

/--
In every extension, the renaming of `x` is normal and represents the renamed term `a`
at its renamed type `A`.
-/
structure Read (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) (x : Form E ℓ n k) : Prop where
  atExt : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Extension E Γ Δ σ),
    E[Δ] ⊢ x.rename hσ.index nf ∧ Represents Δ (a.subst σ) (A.subst σ) (x.rename hσ.index)

namespace Read

theorem here (hΓ : E[Γ] ⊢ ok) (h : Read Γ a A x) :
    E[Γ] ⊢ x nf ∧ Represents Γ a A x := by
  simpa using h.atExt (.id hΓ)

theorem map (hσ : Extension E Γ Δ σ) (h : Read Γ a A x) :
    Read Δ (a.subst σ) (A.subst σ) (x.rename hσ.index) := by
  refine ⟨fun hτ => ?_⟩
  simpa using h.atExt (hσ.comp hτ)

theorem conv (ht : E[Γ] ⊢ A ≡ B typ) (ha : Read Γ a A x) : Read Γ a B x :=
  ⟨fun hσ => ⟨(ha.atExt hσ).1, (ha.atExt hσ).2.conv (ht.substitution hσ.typed)⟩⟩

theorem expand (h : E[Γ] ⊢ a ≡ b : A) (hb : Read Γ b A x) : Read Γ a A x :=
  ⟨fun hσ => ⟨(hb.atExt hσ).1, (hb.atExt hσ).2.expand (h.substitution hσ.typed)⟩⟩

theorem ne {y : Neu E ℓ n}
    (hu : u ≠ .zero) (hd : Rigid d ∨ ∃ v, d = .sort v)
    (ht : Read Γ A (.sort u) d) (h : Read Γ a A y) : Read Γ a A (.ne y) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨hn, he⟩ := h.atExt hσ
  have ⟨nd, hd'⟩ := ht.atExt hσ
  have eq := hd'.sound (.id hσ.target)
  refine ⟨.ne hn nd ?_ hu eq.right (.defeqDF eq (he.sound (.id hσ.target)).right),
    ⟨fun hτ => he.sound hτ⟩⟩
  rcases hd with hd | ⟨_, rfl⟩
  · cases hd with
    | ne => exact .inl .ne
    | ind hs => exact .inl (.ind hs)
    | quot => exact .inl .quot
  exact .inr ⟨_, rfl⟩

theorem var (i : Var n) :
    Read Γ (.var i) (Γ.get i) (Form.var (E := E) i) := by
  refine ⟨fun hσ => ⟨.var, ⟨fun hτ => ?_⟩⟩⟩
  have h := (hσ.typed i).substitution hτ
  simp only [Expr.subst_id, hσ.var] at h
  rw [Expr.subst, hσ.var]
  exact h

theorem app {f : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)} {y : Neu E ℓ n}
    (hf : Read Γ f (.forallE A C) y) (ha : Read Γ a A d) :
    Read Γ (.app f a) (C.inst a) (.app y d) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nfn, hf⟩ := hf.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  rw [Expr.subst] at hf
  rw [Expr.inst_subst]
  exact ⟨.app nfn na, ⟨fun hτ => (hf.sound hτ).app (ha.sound hτ)⟩⟩

theorem sort (u : Level ℓ) :
    Read Γ (.sort u) (.sort (.succ u)) (Form.sort (E := E) u) :=
  ⟨fun _ => ⟨.sort, ⟨fun _ => .sortDF⟩⟩⟩

theorem proof (hp : Read Γ A .prop d) (ha : E[Γ] ⊢ a : A) : Read Γ a A d.proof := by
  refine ⟨fun hσ => ?_⟩
  have ⟨np, hp⟩ := hp.atExt hσ
  have h := hp.sound (.id hσ.target)
  exact ⟨.proof np h.right ⟨_, .defeqDF h (ha.substitution hσ.typed)⟩,
    hp.proof (ha.substitution hσ.typed)⟩

private theorem binder {e C : Expr ζ ℓ (n + 1)} {d : Nf E ℓ m}
    (hσ : Extension E Γ Δ σ)
    (hd : Represents Δ (A.subst σ) (.sort u) d) (hc : Read (Γ.snoc A) e C c) :
    E[Δ.snoc (d.denote Δ)] ⊢ c.rename (Ren.lift hσ.index) nf ∧
    ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
      E[Θ.snoc (A.subst σ)] ⊢ e.subst σ.lift ≡
        (c.rename (Ren.lift hσ.index)).denote (Θ.snoc (d.denote Θ)) : C.subst σ.lift := by
  have h := hd.sound (.id hσ.target)
  refine ⟨(hc.atExt (hσ.snoc (.ofDefEq h))).1, ?_⟩
  have hb := (hc.atExt (hσ.snoc (.ofDefEq h.left))).2
  intro Θ hτ
  have hw : E[Θ.snoc (A.subst σ)] ⊢ Subst.id ⊣ Δ.snoc (A.subst σ) := by
    simpa [SubstWF] using SubstEq.lift ⟨u, h.left⟩ hτ
  have he := hd.sound hτ
  exact he.symm.snocConv (hb.sound (.snocConv (.ofDefEq he) hw))

theorem forallE {C : Expr ζ ℓ (n + 1)}
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) C (.sort v) c) :
    Read Γ (.forallE A C) (.sort (.imax u v)) (.forallE d c) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nd, hd⟩ := hd.atExt hσ
  have ⟨nc, hc⟩ := binder hσ hd hc
  refine ⟨.forallE nd nc, ⟨fun hτ => ?_⟩⟩
  have h := hd.sound hτ
  exact .forallEDF h (hc hτ) (h.snocConv (hc hτ))

theorem lam {C e : Expr ζ ℓ (n + 1)}
    (hv : v ≠ .zero) (ht : E[Γ] ⊢ .forallE A C : .sort v)
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) e C c) :
    Read Γ (.lam A e) (.forallE A C) (.lam d c) := by
  refine ⟨fun {m Δ σ} hσ => ?_⟩
  have ⟨nd, hd⟩ := hd.atExt hσ
  have ⟨nc, hc⟩ := binder hσ hd hc
  have hr := fun {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) =>
    TypeEq.lam_congr (.ofDefEq (hd.sound hτ)) (hc hτ)
  exact ⟨.lam nd nc hv (ht.substitution hσ.typed) (hr (.id hσ.target)).right, ⟨hr⟩⟩

theorem eta {C : Expr ζ ℓ (n + 1)}
    (hv : v ≠ .zero) (ht : E[Γ] ⊢ .forallE A C : .sort v)
    (ha : E[Γ] ⊢ a : .forallE A C) (hd : Read Γ A (.sort u) d)
    (hc : Read (Γ.snoc A) (.app a.wk (.var (Fin.last n))) C c) :
    Read Γ a (.forallE A C) (.lam d c) := by
  have ⟨⟨_, hA⟩, ⟨_, hC⟩⟩ := ht.forallE_inv
  have hw := ha.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  exact (lam hv ht hd hc).expand (Defeq.eta hA hC (hA.wk A) hw ha).symm

end Read

end

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ .init_quot} {u v : Level ℓ} {α r β f p a : Expr ζ ℓ n}
  {α' r' β' f' p' x : Nf E ℓ n} {y : Neu E ℓ n}

theorem Read.quot (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r') :
    Read Γ (.quot η u α r) (.sort (.max .one u)) (.quot η u α' r') := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr
  exact ⟨.quot nα nr, ⟨fun hτ => .quotDF (hα.sound hτ) (hr.sound hτ)⟩⟩

theorem Read.quotMk (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r')
    (ha : Read Γ a α x) :
    Read Γ (.quotMk η u α r a) (.quot η u α r) (.quotMk η u α' r' x) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr
  exact ⟨.quotMk nα nr na, ⟨fun hτ => .quotMkDF (hα.sound hτ) (hr.sound hτ) (ha.sound hτ)⟩⟩

theorem Read.quotLift (hv : v ≠ .zero)
    (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r')
    (hβ : Read Γ β (.sort v) β') (hf : Read Γ f (.forallE α β.wk) f')
    (hp : Read Γ p (Quot.compatType (E.get η).eqHead v α r β f) p')
    (ha : Read Γ a (.quot η u α r) y) :
    Read Γ (.quotLift η u v α r β f p a) β (.quotLift η u v α' r' β' f' p' y) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  have ⟨nβ, hβ⟩ := hβ.atExt hσ
  have ⟨nfn, hf⟩ := hf.atExt hσ
  have ⟨np, hp⟩ := hp.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr hf ha
  refine ⟨.quotLift hv nα nr nβ nfn np na, ⟨fun hτ =>
    .quotLiftDF (hα.sound hτ) (hr.sound hτ) (hβ.sound hτ) (hf.sound hτ) ?_ (ha.sound hτ)⟩⟩
  have h := hp.sound hτ
  rw [Quot.compatType_subst] at h
  exact h

end

/-- The normal choice reads back the elimination choice under the binders of the field. -/
judgement ChoiceRead {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → PosField ζ ℓ n d → FieldElim ζ ℓ n d → Form.Choice E ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d}
  ChoiceRead E Γ F fd .skip .skip

  ChoiceRead E (Γ.snoc t) (F.subst Subst.wk) fd q q'
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t u} {fd : PosField ζ ℓ (n + 1) d} {q q'}
  ChoiceRead E Γ F (.pi t u fd) (.pi q) (.pi q')

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {t} {is : Subst ζ ℓ (ι.nindices t) n}
  ChoiceRead E Γ F (.leaf is) .leaf .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {i} {xs : Subst ζ ℓ (ι.arity i) n}
  ChoiceRead E Γ F (.input xs) .input .input

  (E.get η).block.RecAllowed E u
  ∀ s,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    Read Γ (ms s) (G.motiveType s E) (ms' s)
  ∀ s c,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    Read Γ (cs s c) (G.caseFnType E s c) (cs' s c)
  ∀ s c j,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    ChoiceRead E (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps)
      (G.subst (Subst.wkN _)) (G.args.posField E s c j) (qs s c j) (qs' s c j)
  ∀ i, ChoiceRead E (Γ ++ (E.get η).block.inputTele ls ps i) (F.subst (Subst.wkN _))
    (args i) (es i) (es' i)
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es ms' cs' qs' es'}
  ChoiceRead E Γ F (.nested η ls ps args is) (.nested ⟨u, ms, cs, qs⟩ es)
    (.nested ⟨u, ms', cs', qs'⟩ es')

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {ps : Fin ι.nparams → Nf E ℓ n}
  {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
  {is : Subst ζ ℓ (ι.nindices s) n} {is' : Fin (ι.nindices s) → Nf E ℓ n}
  {a : Expr ζ ℓ n} {x : Nf E ℓ n} {y : Neu E ℓ n}

theorem Read.params (hσ : Extension E Γ Δ σ)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) (p : Fin ι.nparams) :
    E[Θ] ⊢ (b.subst σ).params p ≡ ((ps p).rename hσ.index).denote Θ :
      (E.get b.head).block.paramType b.levels (b.subst σ).params p := by
  simpa using ((hp p).atExt hσ).2.sound hτ

theorem Read.input (hE : EnvWF E)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hσ : Extension E Γ Δ σ) (i : Fin ι.nnestables) :
    let I := (E.get b.head).block
    let x := (as i).rename (Ren.liftN hσ.index _)
    let Ξ := I.inputTele b.levels (b.subst σ).params i
    let Ω := fun Θ => I.inputTele b.levels (fun p => ((ps p).rename hσ.index).denote Θ) i
    (E[Δ ++ Ω Δ] ⊢ x nf ∧
      ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
        E[Θ ++ Ξ] ⊢ (b.subst σ).inputs i ≡ x.denote (Θ ++ Ω Θ) : .sort (I.inputLevels i){b.levels}) ∧
    ∀ {e t : Expr ζ ℓ (n + ι.arity i + 1)} {y : Nf E ℓ (n + ι.arity i + 1)},
    Read ((Γ ++ I.inputTele b.levels b.params i).snoc (b.inputs i)) e t y →
    let z := y.rename (Ren.lift (Ren.liftN hσ.index _))
    E[(Δ ++ Ω Δ).snoc (x.denote (Δ ++ Ω Δ))] ⊢ z nf ∧
    ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
      E[(Θ ++ Ξ).snoc ((b.subst σ).inputs i)] ⊢ e.subst (σ.liftN _).lift ≡
        z.denote ((Θ ++ Ω Θ).snoc (x.denote (Θ ++ Ω Θ))) : t.subst (σ.liftN _).lift := by
  intro I x Ξ Ω
  have hB := (hE.entryWF b.head).block
  have hΞ' : TeleWF E (fun _ => True) Δ Ξ :=
    hB.inputTele i fun p => (Read.params hσ hp (.id hσ.target) p).left
  have hv {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :=
    hB.inputTele_congr i hτ.id_of_id (Inductive.paramSubstEq (Read.params hσ hp hτ))
  let hw := hσ.liftN ((E.get b.head).block.inputTele b.levels b.params i) (by
    rw [Inductive.inputTele_subst]
    exact hΞ'.appendCtxWF hσ.target)
  have hid : E[Δ ++ Ω Δ] ⊢ Subst.id ⊣ Δ ++
      ((E.get b.head).block.inputTele b.levels b.params i).substN σ (ι.arity i) := by
    rw [Inductive.inputTele_subst]
    exact (hv (.id hσ.target)).2
  have hΩ : TeleWF E (fun _ => True) Δ (Ω Δ) :=
    hB.inputTele i fun p => Inductive.paramType_conv hB p (Read.params hσ hp (.id hσ.target))
  let hw' := hw.conv (hΩ.appendCtxWF hσ.target) hid
  have ⟨hn, hd⟩ := (ha i).atExt hw'
  have hΩ' {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :
      E[Θ ++ Ω Θ] ⊢ Subst.id ⊣ Δ ++ Ω Δ := by
    simpa using ((hv (.id hσ.target)).1.comp (hτ.append_id hΞ')).comp (hv hτ).2
  refine ⟨⟨hn, fun hτ => ?_⟩, ?_⟩
  · simpa using! (hd.sound (hΩ' hτ)).substitution (hv hτ).1
  · intro e t y hy z
    have ⟨hn', hy'⟩ := Read.binder hw' hd hy
    refine ⟨hn', fun hτ => ?_⟩
    have he := hd.sound (hΩ' hτ)
    simpa using! (hy' (hΩ' hτ)).substitution ((hv hτ).1.snoc_id ⟨_, he.left⟩)

theorem Read.ind (hE : EnvWF E)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hi : ∀ i, Read Γ (is i) ((E.get b.head).block.indexType b.levels s b.params is i) (is' i)) :
    Read Γ (b.ind s is) (.sort (E.get b.head).block.level{b.levels}) (.ind b.head s b.levels ps as is') := by
  refine ⟨fun hσ => ⟨.ind (fun p => ((hp p).atExt hσ).1)
    (fun i => (Read.input hE hp ha hσ i).1.1) (fun i => ((hi i).atExt hσ).1),
    ⟨fun hτ => Defeq.indDF (a₁ := b.subst _) (a₂ := ⟨b.head, b.levels, _, _⟩)
      rfl rfl (Read.params hσ hp hτ)
      (fun i => (Read.input hE hp ha hσ i).1.2 hτ) (fun i => ?_)⟩⟩⟩
  simpa using ((hi i).atExt hσ).2.sound hτ

theorem Read.ctor (hE : EnvWF E)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nposFields n}
    {fs' : Fin (ι.ctors s c).nfields → Nf E ℓ n}
    {rs' : Fin (ι.ctors s c).nposFields → Nf E ℓ n}
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hf : ∀ f, Read Γ (fs f)
      (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f) (fs' f))
    (hr : ∀ j, Read Γ (rs j)
      (((E.get b.head).block.ctors s c).positiveFieldExpr b fs j) (rs' j)) :
    Read Γ (b.ctor s c fs rs)
      (b.ind s (((E.get b.head).block.ctors s c).targetIndex b.levels b.params fs))
      (.ctor b.head s c b.levels ps as fs' rs') := by
  refine ⟨fun hσ => ⟨.ctor hz (fun p => ((hp p).atExt hσ).1)
    (fun i => (Read.input hE hp ha hσ i).1.1) (fun f => ((hf f).atExt hσ).1)
    (fun j => ((hr j).atExt hσ).1), ?_⟩⟩
  rw [IndArgs.ctor_subst, IndArgs.ind_subst, Ctor.targetIndex_tuple_subst]
  refine ⟨fun hτ => Defeq.ctor_congr (a₂ := ⟨b.head, b.levels, _, _⟩)
    hE hτ.id_of_id ⟨rfl, rfl, Read.params hσ hp hτ,
      fun i => (Read.input hE hp ha hσ i).1.2 hτ⟩ (fun f => ?_) (fun j => ?_)⟩
  · simpa using! ((hf f).atExt hσ).2.sound hτ
  · have he := ((hr j).atExt hσ).2.sound hτ
    rw [Ctor.positiveFieldExpr_subst] at he
    exact he

theorem Read.proj (h : Projectible ι s c) (hE : EnvWF E)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero) (f : (ι.ctors s c).Field)
    (ht : E[Γ] ⊢ b.ind s h.indices : .sort (E.get b.head).block.level{b.levels})
    (hm : Read Γ a (b.ind s h.indices) y) :
    Read Γ (.proj f.index a) (h.projectionType E b f a) (.proj f.index y) := by
  refine ⟨fun {_ Δ σ} w => ?_⟩
  have ⟨hn, hm⟩ := hm.atExt w
  have hA : E[Δ] ⊢ (b.subst σ).ind s h.indices : .sort (E.get b.head).block.level{b.levels} := by
    simpa using ht.substitution w.typed
  have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := b.subst σ) hE w.target hA
  refine ⟨.proj hn hz (ht.substitution w.typed) (hm.sound (.id w.target)).right, ⟨fun {Θ} hτ => ?_⟩⟩
  have he : E[Θ] ⊢ a.subst σ ≡ (y.rename w.index).denote Θ : (b.subst σ).ind s h.indices := by
    simpa using! hm.sound hτ
  have hp' p := (hp p).substitution hτ
  have ha' i := (ha i).substitution
    (SubstEq.liftN ((hE.entryWF b.head).block.inputTele i hp) hτ)
  simpa using! h.projection_congr (a₁ := b.subst σ) (a₂ := b.subst σ)
    hE hτ.id_of_id f ⟨rfl, rfl, fun p => by simpa using hp' p, fun i => by simpa using! ha' i⟩ he

theorem Read.etaStruct (h : IsStructure ι s c) (hE : EnvWF E)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hm : E[Γ] ⊢ a : b.ind s is)
    {fs : Fin (ι.ctors s c).nfields → Nf E ℓ n}
    {rs : Fin (ι.ctors s c).nposFields → Nf E ℓ n}
    (hf : ∀ f, Read Γ (.proj f.val a) (h.projType E b f a) (fs f))
    (hr : ∀ j, Read Γ (.proj ((ι.ctors s c).nfields + j.val) a) (h.projPositiveType E b j a) (rs j)) :
    Read Γ a (b.ind s is) (.ctor b.head s c b.levels ps as fs rs) := by
  have hc := Read.ctor
    hE hz hp ha hf hr
  have hb : Read Γ (h.rebuildTerm b a) (b.ind s is) (.ctor b.head s c b.levels ps as fs rs) := by
    rwa [(h.indices_eq is).trans (h.indices_eq _).symm]
  refine ⟨fun hσ => ?_⟩
  have ⟨hn, he⟩ := hb.atExt hσ
  rw [h.rebuildTerm_subst, IndArgs.ind_subst] at he
  have hτ := (Extension.id hσ.target).typed
  have ht := hm.substitution hσ.typed
  rw [IndArgs.ind_subst] at ht
  exact ⟨hn, he.expand (h.rebuildTerm_eta hE hτ
    (fun p => (Read.params hσ hp hτ p).left)
    (fun i => ((Read.input hE hp ha hσ i).1.2 hτ).left) ht)⟩

end Read

section Choice

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ Θ₁ Θ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {I : Inductive ζ ι} {d : FieldSig ι.toIndArity}
  {Ξ : Ctx ζ ι.nlevels 0 p} {ps : Subst ζ ι.nlevels ι.nparams p} {fd : PosField ζ ι.nlevels p d}
  {ls : Fin ι.nlevels → Level ℓ} {ρ : Subst ζ ℓ p n} {τ : Subst ζ ℓ p m}
  {fd₀ : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d} {x : Form.Choice E ℓ n d}

theorem ChoiceRead.sound (G : Eliminator ζ ℓ m ι) (hE : EnvWF E)
    (hσ : Extension E Γ Δ σ) (hΞ : E[Ξ] ⊢ ok) (hd : E[Ξ] ⊢[I; ps] fd pos)
    (he : fd{ls}.subst ρ = fd₀)
    (hρ : E[Δ] ⊢ ρ.comp σ ⊣ Ξ{ls})
    (hτ : E[Θ₁] ⊢ ρ.comp σ ≡ τ ⊣ Ξ{ls})
    (h₁ : E[Θ₁] ⊢ Subst.id ⊣ Δ)
    (h₁₂ : E[Θ₂] ⊢ Subst.id ⊣ Θ₁) (h₂₁ : E[Θ₁] ⊢ Subst.id ⊣ Θ₂)
    (h : ChoiceRead E Γ F fd₀ q x) :
    ChoiceEq E Θ₁ (F.subst σ) G (fd₀.subst σ) (fd{ls}.subst τ)
      (q.subst σ) ((x.rename hσ.index).denote Θ₂ (fd{ls}.subst τ)) ∧
    (E[Θ₂] ⊢ ok → ChoiceNormal Θ₂ (fd{ls}.subst τ) (x.rename hσ.index)) := by
  induction h generalizing m p with
  | skip => exact ⟨.skip, fun _ => .skip⟩
  | leaf =>
    cases hd with
    | leaf =>
      cases he
      exact ⟨.leaf, fun _ => .leaf⟩
  | input =>
    cases hd with
    | input =>
      cases he
      exact ⟨.input, fun _ => .input⟩
  | @pi n Γ ι F d t u b q x _ ih =>
    cases hd with
    | @pi _ _ _ t₀ _ _ b₀ ht hb =>
      cases he
      have hti := ht.instLevel ls
      have hdom := hti.substitution_congr (.ofEq (hΞ.instLevel ls) hτ)
      have hdom' : E[Δ] ⊢ ((t₀{ls}.subst ρ).subst σ) ≡ t₀{ls}.subst (ρ.comp σ) typ := by
        rw [Expr.subst_subst]
        exact .ofDefEq (hti.substitution hρ)
      let hσ' := hσ.snoc hdom'
      have hρ' := SubstEq.lift ⟨_, hti⟩ hρ
      have hτ' := SubstEq.lift ⟨_, hti⟩ hτ
      have h₁' := h₁.snoc_id ⟨_, hti.substitution hρ⟩
      have ⟨h₂₁', h₁₂'⟩ := h₂₁.snoc_congr_id h₁₂ hdom
      have hq := ih (G.subst Subst.wk) hσ' (hΞ.snoc ⟨_, ht⟩) hb rfl
        (by simpa [SubstWF] using hρ') (by simpa using hτ') h₁' h₁₂' h₂₁'
      exact ⟨.pi (by simpa [hσ', Extension.snoc] using! hq.1),
        fun h₂ => .pi (hq.2 (.snoc h₂ ⟨_, by simpa using hdom.right.substitution h₁₂⟩))⟩
  | @nested n Γ ι F κ fields t η ds args₀ lv ps₀ is u ms cs qs es ms' cs' qs' es'
      hr hm hc _ _ ihq ihe =>
    cases hd with
    | @nested _ _ _ _ _ _ _ _ args lv₀ ps₁ _ hps hargs _ _ =>
      cases he
      let B := (E.get η).block
      let lv₁ := lv₀{ls}
      let ps₀ := Subst.comp ps₁{ls} ρ
      let ps₂ := ps₀.comp σ
      let ps₃ := Subst.comp ps₁{ls} τ
      let r₀ := Eliminator.ofLiftings η lv₁ ps₀
        (fun i => ((args i){ls}.subst (ρ.liftN _)).interpret E (F.subst (Subst.wkN _)) (es i))
        ⟨u, ms, cs, qs⟩
      let r₁ := r₀.subst σ
      let r₂ := Eliminator.ofLiftings η lv₁ ps₃
        (fun i => ((args i){ls}.subst (τ.liftN _)).interpret E (G.subst (Subst.wkN _))
          (((es' i).rename (Ren.liftN hσ.index _)).denote
            (Θ₂ ++ B.inputTele lv₁ ps₃ i) ((args i){ls}.subst (τ.liftN _))))
        (Form.BlockElim.denote Θ₂ B lv₁ ps₃ ((Form.BlockElim.mk u ms' cs' qs').rename hσ.index))
      have hB := (hE.entryWF η).block
      have hps₂ (p) : E[Δ] ⊢ ps₂ p : B.paramType lv₁ ps₂ p := by
        simpa [ps₂, ps₀, Subst.comp_assoc, B, lv₁] using!
          ((hps p).instLevel ls).substitution hρ
      have hps₃ (p) : E[Θ₁] ⊢ ps₂ p ≡ ps₃ p : B.paramType lv₁ ps₂ p := by
        simpa [ps₂, ps₀, ps₃, Subst.comp_assoc, B, lv₁] using!
          ((hps p).instLevel ls).substitution_congr (.ofEq (hΞ.instLevel ls) hτ)
      have hlift (i : Fin κ.nnestables) := by
        let k := κ.arity i
        let Θ := B.inputTele lv₁ ps₀ i
        have hΔ' := hB.inputTele i hps₂
        let hσ' := hσ.liftN Θ (by
          rw [Inductive.inputTele_subst]
          exact hΔ'.appendCtxWF hσ.target)
        have hΞ' := (hB.inputTele i hps).appendCtxWF hΞ
        have hρ' := hB.liftInput i hps hρ
        have hτ' := hB.liftInput i hps hτ
        have hΩ := (hB.inputs i).instLevel (Q := fun _ => True) lv₁ fun _ => trivial
        have he := hΩ.substN_congr (hB.paramClosedWF lv₁) (Inductive.paramSubstEq hps₃)
        have ⟨h₂₁', h₁₂'⟩ := he.append_id h₂₁ h₁₂
        have hq := ihe i (G.subst (Subst.wkN k)) hσ' hΞ' (hargs i) rfl
          (by simpa [B, Θ, Inductive.inputTele, ps₂, ps₀, lv₁, Subst.comp_assoc, SubstWF] using! hρ')
          (by simpa [ps₂, ps₀, Subst.comp_assoc] using! hτ')
          (by simpa [B, Θ, Inductive.inputTele] using h₁.append_id hΔ') h₁₂' h₂₁'
        rw [Eliminator.wkN_subst] at hq
        simpa [B, Θ, hσ', Extension.liftN] using! hq
      have hcases (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) (j : Fin (κ.ctors s c).nposFields) := by
        let k := (κ.ctors s c).nfields
        let Θ := (B.ctors s c).ordinaryFieldTele lv₁ ps₀
        have hC := hB.ctors s c
        have hΔ' := hC.ordinaryFieldTele hps₂
        let hσ' := hσ.liftN Θ (by
          rw [Ctor.ordinaryFieldTeleAux_subst]
          exact hΔ'.appendCtxWF hσ.target)
        have hΩ := hC.ordinaryTele lv₁
        have hρ' := (Inductive.paramSubstEq hps₂).liftN hΩ
        have hτ' := (Inductive.paramSubstEq hps₃).liftN hΩ
        rw [← Ctx.instL_append] at hρ' hτ'
        have he := hΩ.substN_congr (hB.paramClosedWF lv₁) (Inductive.paramSubstEq hps₃)
        have ⟨h₂₁', h₁₂'⟩ := he.append_id h₂₁ h₁₂
        have hq := ihq s c j (r₂.subst (Subst.wkN k)) hσ' (hC.ordinaryCtx hB)
          (hC.positive j) rfl
          (by simpa [B, Θ, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, ps₂, SubstWF, k] using! hρ')
          (by simpa [ps₂, k] using! hτ')
          (by simpa [B, Θ, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] using h₁.append_id hΔ')
          h₁₂' h₂₁'
        rw [Eliminator.wkN_subst, IndArgs.posField_subst] at hq
        simp only [hσ', Extension.liftN] at hq
        have h : ChoiceEq E (Θ₁ ++ (B.ctors s c).ordinaryFieldTele lv₁ ps₂)
            (r₁.subst (Subst.wkN _)) (r₂.subst (Subst.wkN _))
            (r₁.args.posField E s c j) (r₂.args.posField E s c j)
            ((qs s c j).subst (σ.liftN _)) (r₂.choices s c j) := hq.1
        exact And.intro h hq.2
      have hm' (s : Fin κ.nsorts) :=
        (((hm s).atExt hσ).2.sound (by simpa using h₁.comp h₁₂)).substitution h₂₁
      have hc' (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) :=
        (((hc s c).atExt hσ).2.sound (by simpa using h₁.comp h₁₂)).substitution h₂₁
      have hp : E[Θ₂] ⊢ ps₃ ⊣ B.params{lv₁} := by
        have hp := ((Inductive.paramSubstEq hps₃).symm (hB.paramClosedWF lv₁)).left
        simpa using hp.comp h₁₂
      refine ⟨.nested (fun i => by simpa using! (hlift i).1) hr
        (fun s => by simpa [r₀] using! hm' s)
        (fun s c => by simpa [r₀] using! hc' s c)
        (fun s c j => by simpa [r₀, r₁, r₂, Subst.wkN_comp_liftN] using! (hcases s c j).1), ?_⟩
      intro h₂
      let w := hσ.conv h₂ (by simpa using h₁.comp h₁₂)
      apply ChoiceNormal.nested (fun s => ((hm s).atExt w).1) (fun s c => ((hc s c).atExt w).1)
      · intro s c j
        exact (hcases s c j).2 (((hB.ctors s c).ordinaryTele lv₁).substitution hp |>.appendCtxWF h₂)
      · intro i
        have hΩ := (hB.inputs i).instLevel (Q := fun _ => True) lv₁ fun _ => trivial
        exact (hlift i).2 ((hΩ.substitution hp).appendCtxWF h₂)

end Choice

section Eliminator

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {ps : Fin ι.nparams → Nf E ℓ n}
  {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
  {is : Subst ζ ℓ (ι.nindices s) n} {is' : Fin (ι.nindices s) → Nf E ℓ n}
  {a : Expr ζ ℓ n} {x : Nf E ℓ n} {y : Neu E ℓ n}

private theorem Read.choice {F : Eliminator ζ ℓ n ι}
    {j : Fin (ι.ctors s c).nposFields} {q : Form.Choice E ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (hE : EnvWF E) (hσ : Extension E Γ Δ σ)
    (hp : ∀ p, Read Γ (F.args.params p)
      ((E.get F.args.head).block.paramType F.args.levels F.args.params p) (ps p))
    (hq : ChoiceRead E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.posField E s c j) (F.choices s c j) q) :
    let C := (E.get F.args.head).block.ctors s c
    let qs := fun Θ p => ((ps p).rename hσ.index).denote Θ
    let y := q.rename (Ren.liftN hσ.index _)
    let Ω := fun Θ => C.ordinaryFieldTele F.args.levels (qs Θ)
    let d := fun Θ => (C.positive j){F.args.levels}.subst (Subst.liftN (qs Θ) _)
    ChoiceNormal (Δ ++ Ω Δ) (d Δ) y ∧
    ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
    ∀ G : Eliminator ζ ℓ (m + (ι.ctors s c).nfields) ι,
    ChoiceEq E (Θ ++ C.ordinaryFieldTele F.args.levels (F.args.params.comp σ))
      ((F.subst σ).subst (Subst.wkN _)) G
      ((F.args.subst σ).posField E s c j) (d Θ)
      ((F.subst σ).choices s c j) (y.denote (Θ ++ Ω Θ) (d Θ)) := by
  intro C qs y Ω d
  have hB := (hE.entryWF F.args.head).block
  have hC := hB.ctors s c
  have h₀ := hB.paramClosedWF F.args.levels
  have hΞ := hC.ordinaryCtx hB
  have hΦ := hC.ordinaryTele F.args.levels
  have hp' {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :
      E[Θ] ⊢ F.args.params.comp σ ≡ qs Θ ⊣ (E.get F.args.head).block.params{F.args.levels} :=
    Inductive.paramSubstEq (Read.params hσ hp hτ)
  let Ψ := C.ordinaryFieldTele F.args.levels (F.args.params.comp σ)
  have hΨ : TeleWF E (fun _ => True) Δ Ψ := hΦ.substitution (hp' (.id hσ.target)).left
  let w := hσ.liftN (C.ordinaryFieldTele F.args.levels F.args.params) (by
    rw [Ctor.ordinaryFieldTeleAux_subst]
    exact hΨ.appendCtxWF hσ.target)
  have hΩ : TeleWF E (fun _ => True) Δ (Ω Δ) :=
    hΦ.substitution ((hp' (.id hσ.target)).symm h₀).left
  have hv {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :=
    (hΦ.substN_congr h₀ (hp' hτ)).append_id hτ.id_of_id hτ.id_of_id
  have read {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ)
      (G : Eliminator ζ ℓ (m + (ι.ctors s c).nfields) ι) := by
    have he := hq.sound G
      hE w hΞ (hC.positive j) rfl
      (by
        rw [Ctx.instL_append, Subst.liftN_comp, Ctor.ordinaryFieldTeleAux_subst]
        exact (hp' (.id hσ.target)).left.liftN hΦ)
      (by rw [Ctx.instL_append, Subst.liftN_comp]; exact (hp' hτ).liftN hΦ)
      (by rw [Ctor.ordinaryFieldTeleAux_subst]; exact hτ.append_id hΨ)
      (hv hτ).2 (hv hτ).1
    rw [Eliminator.wkN_subst, PosField.subst_subst, Subst.liftN_comp] at he
    exact he
  exact ⟨(read (.id hσ.target) ((F.subst σ).subst (Subst.wkN _))).2 (hΩ.appendCtxWF hσ.target),
    fun hτ G => (read hτ G).1⟩

theorem Read.recr {F : Eliminator ζ ℓ n ι}
    {preds sections : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i + 1)}
    {ms : Fin ι.nsorts → Nf E ℓ n}
    {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Nf E ℓ n}
    {qs : (t : Fin ι.nsorts) → (c : Fin (ι.nctors t)) → (j : Fin (ι.ctors t c).nposFields) →
      Form.Choice E ℓ (n + (ι.ctors t c).nfields) (ι.fields t c j)}
    (hE : EnvWF E) (hu : F.level ≠ .zero) (hl : (E.get F.args.head).block.LargeElim E)
    (hp : ∀ p, Read Γ (F.args.params p)
      ((E.get F.args.head).block.paramType F.args.levels F.args.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i)
      (F.args.inputs i) (.sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) (as i))
    (hP : ∀ i, Read ((Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)) (F.predicates i) (.sort (F.predLevels i)) (preds i))
    (hh : ∀ i, Read ((Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)) (F.sections i) (F.predicates i) (sections i))
    (hm : ∀ t, Read Γ (F.motive t) (F.motiveType t E) (ms t))
    (hc : ∀ t c, Read Γ (F.minor t c) (F.caseFnType E t c) (cs t c))
    (hq : ∀ t c j, ChoiceRead E
      (Γ ++ ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.posField E t c j) (F.choices t c j) (qs t c j))
    (hi : ∀ i, Read Γ (is i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params is i) (is' i))
    (hx : Read Γ a (F.args.ind s is) x)
    (hs : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ} (hσ : Extension E Γ Δ σ),
      Scrutinee Δ F.args.head s F.args.levels (fun p => (ps p).rename hσ.index)
        (fun i => (as i).rename (Ren.liftN hσ.index _))
        (fun i => (is' i).rename hσ.index) (x.rename hσ.index)) :
    Read Γ (F.apply s is a) (Inductive.motiveResult (F.motive s) is a)
      (.recr F.args.head s F.args.levels ps as F.predLevels preds sections ⟨F.level, ms, cs, qs⟩ is' x) := by
  refine ⟨fun {m Δ σ} hσ => ?_⟩
  have ha' := Read.input hE hp ha hσ
  have hq' t c j := Read.choice hE hσ hp (hq t c j)
  refine ⟨.recr hu hl (fun p => ((hp p).atExt hσ).1) (fun i => (ha' i).1.1)
    (fun i => ((ha' i).2 (hP i)).1) (fun i => ((ha' i).2 (hh i)).1)
    (fun t => ((hm t).atExt hσ).1) (fun t c => ((hc t c).atExt hσ).1)
    (fun t c j => (hq' t c j).1) (fun i => ((hi i).atExt hσ).1) (hx.atExt hσ).1 (hs hσ),
    ⟨fun {Θ} hτ => ?_⟩⟩
  let qs₀ := fun p => ((ps p).rename hσ.index).denote Θ
  let Ξ i := Θ ++ (E.get F.args.head).block.inputTele F.args.levels qs₀ i
  let bs i := ((as i).rename (Ren.liftN hσ.index _)).denote (Ξ i)
  let G : Eliminator ζ ℓ m ι :=
    ⟨⟨F.args.head, F.args.levels, qs₀, bs⟩, F.predLevels,
      (fun i => ((preds i).rename (Ren.lift (Ren.liftN hσ.index _))).denote ((Ξ i).snoc (bs i))),
      (fun i => ((sections i).rename (Ren.lift (Ren.liftN hσ.index _))).denote ((Ξ i).snoc (bs i))),
      F.level, (fun t => ((ms t).rename hσ.index).denote Θ),
      (fun t c => ((cs t c).rename hσ.index).denote Θ),
      fun t c j =>
        let C := (E.get F.args.head).block.ctors t c
        ((qs t c j).rename (Ren.liftN hσ.index _)).denote (Θ ++ C.ordinaryFieldTele F.args.levels qs₀)
          ((C.positive j){F.args.levels}.subst (Subst.liftN qs₀ _))⟩
  rw [Inductive.motiveResult_subst]
  refine Defeq.recr (F₁ := F.subst σ) (F₂ := G)
    ⟨rfl, rfl, Read.params hσ hp hτ, fun i => (ha' i).1.2 hτ⟩
    rfl (fun i => ((ha' i).2 (hP i)).2 hτ)
    (fun i => ((ha' i).2 (hh i)).2 hτ) rfl (.inl hl) (fun t => ?_) (fun t c => ?_)
    (fun t c j => (hq' t c j).2 hτ _) (fun i => ?_) ((hx.atExt hσ).2.sound hτ)
  · simpa using! ((hm t).atExt hσ).2.sound hτ
  · simpa using! ((hc t c).atExt hσ).2.sound hτ
  · simpa using! ((hi i).atExt hσ).2.sound hτ

end Eliminator

section Coherence

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Nf E ℓ n}
  {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {as' : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Nf E ℓ n}
  {a A : Expr ζ ℓ n} {z : Neu E ℓ n} {x : Nf E ℓ n}

theorem Scrutinee.of_not_typeEq {c : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hI : InductiveWF E (E.get η).block)
    (hz : (E.get η).block.level{ls} = .zero)
    (hf : IsEmpty (Fin (ι.ctors s c).nfields)) (hunique : ∀ j, j = c)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ (ps' p).denote Γ : (E.get η).block.paramType ls ps p)
    (ha : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ≡
      (as' i).denote (Γ ++ (E.get η).block.inputTele ls (fun p => (ps' p).denote Γ) i) :
        .sort ((E.get η).block.inputLevels i){ls})
    (hi : ∀ i, E[Γ] ⊢ is i ≡ (is' i).denote Γ : (E.get η).block.indexType ls s ps is i)
    (hne : ¬E[Γ] ⊢ .ind η s ls ps as is ≡
      .ind η s ls ps as (((E.get η).block.ctors s c).targetIndex ls ps fs) typ) :
    Scrutinee Γ η s ls ps' as' is' (.proof (.ind η s ls ps' as' is')) := by
  apply Scrutinee.proof hz
  intro j fs' rs' hj
  obtain rfl := hunique j
  let b₁ : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
  let qs := fun p => (ps' p).denote Γ
  let b₂ : IndArgs ζ ℓ n ι :=
    ⟨η, ls, qs, fun i => (as' i).denote (Γ ++ (E.get η).block.inputTele ls qs i)⟩
  have he := Defeq.indDF (a₁ := b₁) (a₂ := b₂) rfl rfl hp ha hi
  have ht := Defeq.indDF (a₁ := b₁) (a₂ := b₂) rfl rfl hp ha
    (is₁ := ((E.get η).block.ctors s _).targetIndex ls ps fs)
    (is₂ := ((E.get η).block.ctors s _).targetIndex ls (fun p => (ps' p).denote Γ) fs')
    (fun i => (hI.ctors s _).targetIndex_congr hI.params i hp hf.elim)
  exact hne (((TypeEq.ofDefEq he).trans hj.ctor_result).trans (.ofDefEq ht.symm))

theorem Read.eq_of_defeq {b B : Expr ζ ℓ n} {y : Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A)
    (ha : Read Γ a A x) (hb : Read Γ b B y) : x = y := by
  have ⟨hx, ra⟩ := ha.here hΓ
  have ⟨hy, rb⟩ := hb.here hΓ
  exact hx.denote_inj hE hΓ hy (((ra.sound (.id hΓ)).symm.trans he).trans
    ((rb.sound (.id hΓ)).retype hE hΓ he.right))

/--
For a recursor on a proof, the readbacks of the parameters and indices rule out
a constructor application at the scrutinee type in every extension.
-/
private structure Stuck (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Prop where
  proof : ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {s ls ps as vs preds sections b is a}
    {ps' : Fin ι.nparams → Nf E ℓ n}
    {as' : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
    {is' : Fin (ι.nindices s) → Nf E ℓ n},
    e = .recr η s ls ps as vs preds sections b is a →
    (E.get η).block.level{ls} = .zero →
    (∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p)) →
    (∀ i, Read (Γ ++ (E.get η).block.inputTele ls ps i) (as i)
      (.sort ((E.get η).block.inputLevels i){ls}) (as' i)) →
    (∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i)) →
    ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ} (w : Extension E Γ Δ σ),
    let qs := fun p => (ps' p).rename w.index
    let bs := fun i => (as' i).rename (Ren.liftN w.index _)
    let js := fun i => (is' i).rename w.index
    Scrutinee Δ η s ls qs bs js (.proof (.ind η s ls qs bs js))

private theorem Stuck.mismatch {c : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {js : Fin (ι.nindices s) → Expr ζ ℓ n} {js' : Fin (ι.nindices s) → Nf E ℓ n}
    {vs : Fin ι.nnestables → Level ℓ}
    {preds sections : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i + 1)}
    {b : BlockElim ζ ℓ n ι}
    (hE : EnvWF E) (hc : SingletonCase E η c)
    (eq : js = ((E.get η).block.ctors s c).targetIndex ls ps fs)
    (hne : is' ≠ js')
    (hi : ∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i))
    (hj : ∀ i, Read Γ (js i) ((E.get η).block.indexType ls s ps js i) (js' i)) :
    Stuck E Γ (.recr η s ls ps as vs preds sections b is a) := by
  constructor
  intro ι η s ls qs bs vs preds sections b ks a qs' bs' ks' h
  cases h
  intro hz hp ha hi' m Δ σ w
  subst js
  refine .of_not_typeEq (fs := Subst.comp fs σ) (ps := Subst.comp ps σ)
    (as := fun i => (as i).subst (σ.liftN _)) (is := Subst.comp is σ)
    (hE.entryWF _).block hz hc.fields hc.unique (Read.params (b := ⟨η, ls, ps, as⟩) w hp (.id w.target))
    (fun i => (Read.input (b := ⟨η, ls, ps, as⟩) hE hp ha w i).1.2 (.id w.target)) (fun i => ?_) ?_
  · simpa using ((hi' i).atExt w).2.sound (.id w.target)
  intro he
  have ⟨_, _, _, eq⟩ := he.ind_inj hE w.target
  refine hne (funext fun i => Form.rename_injective w.inj ?_)
  have e := eq i
  simp only [Subst.comp, ← Ctor.targetIndex_subst, ← Inductive.indexType_subst] at e
  exact Read.eq_of_defeq hE w.target e ((hi i).map w) ((hj i).map w)

theorem ChoiceNormalises.typed {ι : IndSig} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
    {y : Form.Choice E ℓ n d} (h : ChoiceNormalises E Γ F fd q y) :
    ChoiceEq E Γ F F fd fd q q := by
  apply ChoiceNormalises.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun {_} Γ {_} F {_} fd q _ _ => ChoiceEq E Γ F F fd fd q q)
    (t := h) <;> try ((repeat intro _); exact True.intro)
  next => exact .skip
  next => exact fun _ ih => .pi ih
  next => exact .leaf
  next => exact .input
  next =>
    exact fun hr hm hc _ _ _ _ ihq ihe =>
      .nested ihe hr (fun t => (hm t).typed) (fun t c => (hc t c).typed) ihq

theorem Neutral.typed_subst {m : Nat} {Δ : Ctx ζ ℓ 0 m}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    ∀ σ : Subst ζ ℓ n m, E[Δ] ⊢ σ ⊣ Γ →
    E[Δ] ⊢ a.subst σ : A.subst σ := by
  apply Neutral.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun {n} Γ a _ A _ => ∀ σ : Subst ζ ℓ n m,
      E[Δ] ⊢ σ ⊣ Γ → E[Δ] ⊢ a.subst σ : A.subst σ)
    (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun {_} _ {_} _ {_} _ _ _ _ => True)
    (t := h) <;> try ((repeat intro _); exact True.intro)
  next =>
    intro n Γ i ht
    have ⟨_, ht⟩ := ht
    exact fun _ hσ => (Defeq.var ht).substitution hσ
  next =>
    intro n k kind Γ η ls h ht
    have ⟨_, ht⟩ := ht
    exact fun _ hσ => (Defeq.constDF ht).substitution hσ
  next =>
    intro n Γ f f' a a' F A B u _ hr ha _ ih _ _
    exact fun σ hσ => by
      simpa [Expr.inst_subst] using
        (Defeq.defeqDF (hr.defeq.substitution hσ) (ih σ hσ)).app (ha.typed.substitution hσ)
  next =>
    intro n Γ η u v α r β f h a α' r' β' f' h' a' A hα hr hβ hf hp _ he _ _ _ _ _ ih
    exact fun σ hσ =>
      .quotLiftDF (hα.typed.substitution hσ) (by simpa [Quot.relType] using hr.typed.substitution hσ)
        (hβ.typed.substitution hσ) (by simpa using hf.typed.substitution hσ)
        (by rw [← Quot.compatType_subst]; exact hp.typed.substitution hσ)
        ((he.substitution hσ).conv (ih σ hσ))
  next =>
    intro n Γ ι η s c f idx ls ps as is a _ A u hs hidx _ ht _ ih _ σ hσ
    let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
    rw [hs.indices_eq is] at ht
    have hd : E[Δ] ⊢ A.subst σ ≡ (b.subst σ).ind s hs.indices : .sort u := by
      have he : E[Δ] ⊢ A.subst σ ≡ (b.ind s hs.indices).subst σ : .sort u := ht.defeq.substitution hσ
      simpa using he
    have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := b.subst σ) hE hΔ hd.right
    rw [← hidx]
    simpa using hs.projection_congr hE (.id hΔ) f ⟨rfl, rfl, hp, ha⟩ (.defeqDF hd (ih σ hσ))
  next =>
    intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a _ _ _ _ _ _ _ _ _
      _ hl _ _ hp ha hP hh hm hc hq hi hj _ _ _ _ _ _ _ _ _ _ _ σ hσ
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    exact (Defeq.recr (F₁ := F) (F₂ := F) ⟨rfl, rfl, fun p => (hp p).typed, fun i => (ha i).typed⟩ rfl
      (fun i => (hP i).typed) (fun i => (hh i).typed) rfl (.inl hl)
      (fun t => (hm t).typed) (fun t c => (hc t c).typed) (fun t c j => (hq t c j).typed)
      (fun i => (hi i).typed) hj.typed).substitution hσ

theorem Neutral.typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ a : A := by
  simpa using h.typed_subst hE hΓ Subst.id (.id hΓ)

theorem projectionType_prop {b : IndArgs ζ ℓ n ι} {c : Fin (ι.nctors s)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Projectible ι s c) (f : (ι.ctors s c).Field)
    (ht : E[Γ] ⊢ b.ind s h.indices : .prop) (hm : E[Γ] ⊢ a : b.ind s h.indices) :
    E[Γ] ⊢ h.projectionType E b f a : .prop := by
  have hz := (Defeq.ind_result (a₂ := b) ht).sort_inj hE hΓ
  have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := b) hE hΓ ht
  have hargs : IndArgsEq E Γ b b := ⟨rfl, rfl, hp, ha⟩
  have hB := (hE.entryWF b.head).block
  have hl {v : Level ι.nlevels} (hv : v ≤ (E.get b.head).block.level) :=
    inst_eq_zero_of_le hv b.levels hz.symm
  cases f with
  | inl f =>
    have he := h.projection_spec hE f hargs hm
    simpa [Projectible.projectionType, hl (hB.projection_field_level h f)] using he.left
  | inr j =>
    have he := h.positive_projection_spec hE (.id hΓ) j hargs hm
    simpa [Projectible.projectionType, hl (hB.projection_positive_level h j)] using he.left

attribute [local irreducible] Env.find in
theorem Normalises.read (hE : EnvWF E) (h : E[Γ] ⊢ a ⇓ x : A) : Read Γ a A x := by
  apply Normalises.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun Γ a _ => Stuck E Γ a)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun Γ a x A _ => Read Γ a A x)
    (motive_6 := fun Γ a z A _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} (_ : Extension E Γ Δ σ) {u},
      u ≠ Level.zero → E[Δ] ⊢ A.subst σ : .sort u → Read Γ a A z)
    (motive_7 := fun Γ a x A _ => ∀ {u d}, u ≠ Level.zero → E[Γ] ⊢ A : .sort u →
      E[Γ] ⊢ A ⇓ᵥ d : .sort u → Read Γ A (.sort u) d → Read Γ a A x)
    (motive_8 := fun {_} Γ {_} F {_} fd q x _ => ChoiceRead E Γ F fd q x)
    (t := h) <;> try ((repeat intro _); exact True.intro)
  next => exact ⟨fun h => nomatch h⟩
  next => exact fun _ => ⟨fun h => nomatch h⟩
  next => exact fun _ _ => ⟨fun h => nomatch h⟩
  next => exact fun _ _ => ⟨fun h => nomatch h⟩
  next => exact fun _ _ => ⟨fun h => nomatch h⟩
  next =>
    exact fun hz _ _ _ => ⟨fun h => by
      cases h
      exact fun e => (hz e).elim⟩
  next =>
    exact fun _ hn => ⟨fun h => by
      cases h
      intro hz _ _ _ m Δ σ w
      exact .proof hz fun c => hn.elim c⟩
  next => exact fun _ hc _ _ he hn ihi ihj => .mismatch hE hc he hn ihi ihj
  next =>
    exact fun ha ht _ _ ih =>
      ((ih (Level.succ_ne_zero _) .sortDF .sort (.sort _)).expand ht.defeq).proof ha
  next =>
    intro n Γ a a₀ A A₀ u A' a' hu ht hc ha _ _ iht _ ih
    have hr := ih hu ht.defeq.right hc (iht (Level.succ_ne_zero _) .sortDF .sort (.sort _))
    exact (hr.expand ha.defeq).conv (.ofDefEq ht.defeq.symm)
  next =>
    intro n Γ i _ m Δ σ w u hu hA
    exact .var i
  next =>
    intro n k kind Γ η ls hn ht m Δ σ w u hu hA
    have ⟨_, ht⟩ := ht
    exact ⟨fun w => ⟨.const, ⟨fun h => by
      rw [Expr.wkClosed_subst]
      exact .constDF (by simpa using (ht.substitution w.typed).substitution h)⟩⟩⟩
  next =>
    intro n Γ f f' a a' F A B v _ hr ha _ ihf _ iha m Δ σ w u hu hA
    have ⟨v, v', _, hc, he⟩ := hr.defeq.right.forallE_ty_inv
    have hB := hc.substitution (SubstEq.extend (e₁ := a.subst σ) (by simpa using ha.typed.substitution w.typed)
      w.typed)
    rw [Expr.inst_subst, Expr.inst_subst_lift] at hA
    have eq := (Defeq.uniqTy hE w.target hB hA).sort_inj hE w.target
    have hv : v.imax v' ≠ .zero := by
      intro h
      have he : v' = .zero := Level.ext fun ν => by simpa using congrArg (Level.eval ν) h
      exact hu (eq.symm.trans he)
    have hs := (he.substitution w.typed).sort_inj hE w.target
    have rf := ihf w (fun e => hv (hs.symm.trans e)) (hr.defeq.left.substitution w.typed)
    exact (rf.conv (.ofDefEq hr.defeq)).app iha
  next =>
    intro n Γ η v₁ v₂ α r β f h a α' r' β' f' h' a' A hα hr hβ _ _ _ he iα ir iβ ifn ip ia
      m Δ σ w u hu hA
    have eq := (Defeq.uniqTy hE w.target (hβ.typed.substitution w.typed) hA).sort_inj hE w.target
    have hz {v : Level ℓ} : Level.max .one v ≠ .zero := by
      intro h
      have he := congrArg (Level.eval fun _ => 1) h
      simp at he
    have ra := ia w hz ((he.substitution w.typed).symm.sortEq hE w.target
      ((Defeq.quotDF hα.typed hr.typed).substitution w.typed)).right
    exact .quotLift (fun e => hu (eq.symm.trans e)) iα ir iβ ifn ip (ra.conv he)
  next =>
    intro n Γ ι η s c f idx ls ps as is a _ A _ hs hidx hm ht _ ih _ m Δ σ w v hv hvtype
    let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
    rw [hs.indices_eq is] at ht
    have hb := (Defeq.ind_result (a₂ := b) ht.defeq.right).conv ht.defeq.right
    have he := TypeEq.ofDefEq ht.defeq
    have hz : (E.get b.head).block.level{b.levels} ≠ .zero := by
      intro hz
      have hm' := (he.substitution w.typed).conv (hm.typed_subst hE w.target σ w.typed)
      have hb₀ : E[Γ] ⊢ b.ind s hs.indices : .sort (E.get b.head).block.level{b.levels} := hb
      rw [hz] at hb₀
      have hm₀ : E[Δ] ⊢ a.subst σ : (b.ind s hs.indices).subst σ := hm'
      have hb' := projectionType_prop (b := b.subst σ) hE w.target hs f
        (by simpa using hb₀.substitution w.typed) (by simpa using hm₀)
      exact hv ((Defeq.uniqTy hE w.target hvtype (by simpa using! hb')).sort_inj hE w.target)
    have ra := ih w hz ((he.symm.substitution w.typed).sortEq hE w.target (hb.substitution w.typed)).right
    rw [← hidx]
    exact Read.proj (b := b) hs hE hz f hb (ra.conv he)
  next =>
    intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a ps' as' _ _ _ _ _ is' _
      hw hl hu hs hp ha _ _ _ _ _ hi hx _ ihw ip ia iP ih im ic iq ii ix _ _ _ _ _ _ _
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    apply Read.recr (F := F) hE hu hl ip ia iP ih im ic iq ii ix
    intro m Δ σ w
    cases hw with
    | recr hz hn _ =>
      obtain ⟨_, rfl⟩ := hx.ind_ne hz hs hn
      exact .neutral hz hs
    | empty hz | mismatch hz =>
      rw [hx.unique (.of_proof hx.typed (hz ▸ normal_ind hp ha hi))]
      exact ihw.proof rfl hz ip ia ii w
  next => exact fun _ _ _ _ => .sort _
  next => exact fun _ _ id ic _ _ _ _ _ _ => .forallE id ic
  next => exact fun hf _ _ _ _ id ib _ _ hu ht _ _ => .eta hu ht hf id ib
  next => exact fun _ _ iα ir _ _ _ _ _ _ => .quot iα ir
  next => exact fun _ _ _ he iα ir ia _ _ _ _ _ _ => (Read.quotMk iα ir ia).conv he.quotMk_inv.symm
  next =>
    intro n Γ ι η s ls ps as is ps' as' is' _ _ _ ip ia ii _ _ _ _ _ _
    exact Read.ind (b := ⟨η, ls, ps, as⟩) hE ip ia ii
  next =>
    intro n Γ ι η s c ls ps as fs rs _ _ _ _ _ _ _ hz _ he _ _ _ _ ip ia ifs ir _ _ _ _ _ _
    let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
    exact (Read.ctor (b := b) hE hz ip ia ifs ir).conv (Defeq.ctor_result (a₂ := b) he).symm
  next =>
    exact fun hs hz he _ _ _ _ _ _ ip ia ifs ir _ _ _ _ _ _ => .etaStruct hs hE hz ip ia he ifs ir
  next =>
    intro n Γ A T a a' _ hp hs _ _ ht _ _ _ ih _ u d hu hA hc hd
    constructor
    intro m Δ σ w
    have hr := ih w hu ((ht.substitution w.typed).symm.sortEq hE w.target
      (hA.substitution w.typed)).right
    have hrigid : Rigid d ∨ ∃ v, d = .sort v := by
      cases hc with
      | sort => exact .inr ⟨_, rfl⟩
      | pi => exact (hp _ _ rfl).elim
      | ind => exact .inl (.ind fun c => hs _ _ _ _ _ _ c rfl)
      | quot => exact .inl .quot
      | ne => exact .inl .ne
    exact (Read.ne hu hrigid hd (hr.conv ht)).atExt w
  next => exact .skip
  next => exact fun _ ih => .pi ih
  next => exact .leaf
  next => exact .input
  next => exact fun hr _ _ _ _ hm hc hq he => .nested hr hm hc hq he

theorem Normalises.represents (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ x : A) :
    Represents Γ a A x :=
  ((h.read hE).here hΓ).2

theorem Normalises.defeq {b B : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a ⇓ x : A) (hb : E[Γ] ⊢ b ⇓ x : B) : E[Γ] ⊢ a ≡ b : A := by
  have ra := ha.represents hE hΓ
  have rb := hb.represents hE hΓ
  have ht := Defeq.uniqTy hE hΓ (rb.sound (.id hΓ)).right (ra.sound (.id hΓ)).right
  exact ra.defeq hΓ (rb.conv ht)

theorem Normalises.eq_of_defeq {b B : Expr ζ ℓ n} {y : Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A)
    (ha : E[Γ] ⊢ a ⇓ x : A) (hb : E[Γ] ⊢ b ⇓ y : B) : x = y :=
  Read.eq_of_defeq hE hΓ he (ha.read hE) (hb.read hE)

theorem Normalises.defeq_iff {b : Expr ζ ℓ n} {y : Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a ⇓ x : A) (hb : E[Γ] ⊢ b ⇓ y : A) :
    E[Γ] ⊢ a ≡ b : A ↔ x = y :=
  ⟨fun he => ha.eq_of_defeq hE hΓ he hb, fun h => ha.defeq hE hΓ (h.symm ▸ hb)⟩

theorem Normalises.typeEq_iff {B : Expr ζ ℓ n} {y : Nf E ℓ n} {v : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ A ⇓ x : .sort u) (hb : E[Γ] ⊢ B ⇓ y : .sort v) :
    E[Γ] ⊢ A ≡ B typ ↔ x = y :=
  ⟨fun he => ha.eq_of_defeq hE hΓ (he.sortEq hE hΓ ha.typed) hb,
    fun h => .ofDefEq (ha.defeq hE hΓ (h.symm ▸ hb))⟩

theorem Normalises.of_typeEq {B : Expr ζ ℓ n} {v : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (ha : E[Γ] ⊢ A ⇓ x : .sort u) (hb : ∃ y, E[Γ] ⊢ B ⇓ y : .sort v) :
    u = v ∧ E[Γ] ⊢ B ⇓ x : .sort v := by
  have ⟨y, hy⟩ := hb
  obtain rfl := ha.eq_of_defeq hE hΓ (he.sortEq hE hΓ ha.typed) hy
  exact ⟨he.level_eq hE hΓ ha.typed hy.typed, hy⟩

end Coherence

end Metalean.Normalisation

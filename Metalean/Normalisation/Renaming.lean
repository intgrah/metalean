/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Determinism
public import Metalean.Normalisation.World

import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inductive.Basic
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A : Expr ζ ℓ n} {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {x : Form E ℓ n .normal} {z : Form E ℓ n .neutral}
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
  | recr hz _ _ ih => exact .recr hz (ih hσ hρ hv)
  | iota hz =>
    rw [Eliminator.iotaRhs_subst]
    exact .iota hz
  | eta hs hz _ hn hj _ ih =>
    rw [Eliminator.iotaRhs_subst]
    unfold Subst.comp
    simp only [Inductive.IsStructure.projTerm_subst, Inductive.IsStructure.projRecursive_subst]
    exact .eta hs hz (ih hσ hρ hv)
      (fun f he => hn f (Expr.subst_injective hρ hv (by simpa using! he)))
      (fun j he => hj j (Expr.subst_injective hρ hv (by simpa using! he)))
  | proofStruct hs hz =>
    rw [Eliminator.iotaRhs_subst]
    unfold Subst.comp
    simp only [Inductive.IsStructure.projTerm_subst, Inductive.IsStructure.projRecursive_subst]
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
  | recr hz _ hn _ ih =>
    exact .recr hz (ih hσ hρ hv) fun c hs =>
      (hn c hs).elim
        (fun ⟨f, he⟩ => .inl ⟨f, by simpa using! congrArg (Expr.subst σ) he⟩)
        (fun ⟨j, he⟩ => .inr ⟨j, by simpa using! congrArg (Expr.subst σ) he⟩)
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
  | @proj _ _ ι η s c ls _ ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
      hz _ _ _ ht hd he _ ihp _ ihas _ iha =>
    have hd := hd.subst_renames hσ
    rw [Inductive.IsStructure.projType_subst] at hd ⊢
    have ht := hty ht
    have hi : (fun i => (hs.indices i : Expr ζ ℓ n).subst σ) = hs.indices :=
      funext hs.no_indices.elim
    rw [Expr.subst, hi] at ht
    exact .proj hs hz (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i))
          (liftN_injective hρ _) (hvl _))
      (iha hσ hρ hv) ht hd (by simpa using! congrArg (Expr.subst σ) he)
  | @projRecursive _ _ ι η s c ls _ ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
      hz _ _ _ ht hd he _ ihp _ ihas _ iha =>
    have hd := hd.subst_renames hσ
    rw [Inductive.IsStructure.projRecursiveType_subst] at hd ⊢
    have ht := hty ht
    have hi : (fun i => (hs.indices i : Expr ζ ℓ n).subst σ) = hs.indices :=
      funext hs.no_indices.elim
    rw [Expr.subst, hi] at ht
    exact .projRecursive hs hz (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i))
          (liftN_injective hρ _) (hvl _))
      (iha hσ hρ hv) ht hd (by simpa using! congrArg (Expr.subst σ) he)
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
      (fun t => by simpa [Eliminator.subst, IndArgs.subst, Subst.comp] using ihm t hσ hρ hv)
      (fun t c => by
        simpa [Eliminator.subst, IndArgs.subst, Subst.comp] using ihc t c hσ hρ hv)
      (fun t c j => by
        have h := ihq t c j (hσ.liftN (((E.get η).block.ctors t c).ordinaryFieldTele ls ps))
          (liftN_injective hρ _) (hvl _)
        rw [Eliminator.wkN_subst, IndArgs.recField_subst, Ctor.ordinaryFieldTele_subst] at h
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
      (fun r => by simpa [IndArgs.subst, Subst.comp] using ihr r hσ hρ hv)
  | @eta _ _ _ η _ _ ls ps _ _ _ _ _ _ _ hs hz he _ _ _ _ _ _ ihw _ ihp _ ihas _ ihf _ ihr =>
    exact .eta hs hz (he.subst_renames hσ) (ihw hσ hρ hv)
      (fun p => by simpa using ihp p hσ hρ hv)
      (fun i => by
        simpa using ihas i (hσ.liftN ((E.get η).block.inputTele ls ps i)) (liftN_injective hρ _) (hvl _))
      (fun f => by simpa [IndArgs.subst, Subst.comp] using ihf f hσ hρ hv)
      (fun j => by simpa [IndArgs.subst, Subst.comp] using ihr j hσ hρ hv)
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
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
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
        rw [Eliminator.wkN_subst, IndArgs.recField_subst, Ctor.ordinaryFieldTele_subst] at h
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
    {a A : Expr ζ ℓ (n + k)} {x : Form E ℓ (n + k) .normal}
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
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
    {q' : Form.Choice E ℓ n d} (hσ : Embedding E Γ Δ σ) (h : ChoiceNormalises E Γ F fd q q') :
    ChoiceNormalises E Δ (F.subst σ) (fd.subst σ) (q.subst σ) (q'.rename hσ.index) :=
  (renaming% ChoiceNormalises.brecOn E h) hσ.renames hσ.inj hσ.var

end Metalean.Normalisation

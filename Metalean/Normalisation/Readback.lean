/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Iota
public import Metalean.Normalisation.Join

import Metalean.Meta.Judgement
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inversion
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A T f f₀ : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u v : Level ℓ}
  {d : Form E ℓ n .normal} {c f' : Form E ℓ (n + 1) .normal}

theorem Heads.readback {a b : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ d : .sort u)
    (ha : E[Γ] ⊢ a : A) (hh : E[Γ] ⊢ a ↠ b)
    (hc : E[Γ] ⊢ b : T → ∃ y, E[Γ] ⊢ b ⇓ᵥ y : T) :
    ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have hb := (hh.here hE hΓ ha).conv (.ofDefEq et.defeq)
  have ⟨_, hy⟩ := hc hb.defeq.right
  exact ⟨_, .term hu et ct hb hy⟩

theorem Normalises.eta {w : Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ T ↠ .forallE A B : .sort u)
    (ct : E[Γ] ⊢ .forallE A B ⇓ᵥ .forallE d c : .sort u)
    (hd : E[Γ] ⊢ A ⇓ d : .sort w)
    (hf : E[Γ] ⊢ f : T) (hf₀ : E[Γ] ⊢ f ↠ f₀)
    (hb : E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ⇓ f' : B) :
    E[Γ] ⊢ f ⇓ .lam d f' : T := by
  have hA : E[Γ] ⊢ A typ := ⟨w, hd.typed⟩
  have ef := (hf₀.here hE hΓ hf).conv (.ofDefEq et.defeq)
  have hw := ef.defeq.right.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  have ha := hw.app (CtxWF.varLast (hΓ.snoc hA))
  rw [Expr.inst_wkFrom_last] at ha
  have hs := (hf₀.map (.wk hΓ hA)).reduct.1
  simp only [Expr.subst_wk] at hs
  refine .term hu et ct ef (.lam ef.defeq.right ef.reduct.2 hd (hb.tail ?_ ha))
  exact hs.lift (fun g => Expr.app g (.var (Fin.last n))) (fun _ _ => Step.app)

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {as' : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
  {ps' : Fin ι.nparams → Form E ℓ n .normal} {a : Expr ζ ℓ n} {z : Form E ℓ n .neutral}

theorem Neutral.projection (h : (E.get η).block.IsStructure E s c)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (f : Fin (ι.ctors s c).nfields)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (hi : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
      .sort ((E.get η).block.inputLevels i){ls})
    (ht : E[Γ] ⊢ A ≡ .ind η s ls ps as h.indices typ)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ h.projTerm ⟨η, ls, ps, as⟩ f a ⇓ₙₑ .proj η h ls ps' as' f z :
      h.projType ⟨η, ls, ps, as⟩ f a := by
  have hd := h.projTerm_hasType (a := ⟨η, ls, ps, as⟩) hE (.id hΓ) f
    (fun p => (hp p).typed) (fun i => (hi i).typed) (ht.conv (ha.typed hE hΓ))
  have he := h.projTerm_eq_recr ⟨η, ls, ps, as⟩ f a
  rw [he]
  exact .proj h hz hp hi ha ht hd.regular he.symm

theorem Neutral.projectionRecursive (h : (E.get η).block.IsStructure E s c)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (j : Fin (ι.ctors s c).nrecFields)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (hi : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
      .sort ((E.get η).block.inputLevels i){ls})
    (ht : E[Γ] ⊢ A ≡ .ind η s ls ps as h.indices typ)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ h.projRecursive ⟨η, ls, ps, as⟩ j a ⇓ₙₑ .projRecursive η h ls ps' as' j z :
      h.projRecursiveType ⟨η, ls, ps, as⟩ j a := by
  have hd := h.projRecursive_hasType (a := ⟨η, ls, ps, as⟩) hE (.id hΓ) j
    (fun p => (hp p).typed) (fun i => (hi i).typed) (ht.conv (ha.typed hE hΓ))
  exact .projRecursive h hz hp hi ha ht hd.regular rfl

structure Readback (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (P : Candidates ζ ℓ n) : Prop where
  reify : ∀ {a}, P a → ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A
  reflect : ∀ {a z}, E[Γ] ⊢ a ⇓ₙₑ z : A → P a

theorem Layer.expandSteps {k : Nat} {S T : Candidates ζ ℓ n} {b B : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hs : Layer E k (Normalisation.below E k) Γ u A S)
    (ht : Layer E k (Normalisation.below E k) Γ u B T)
    (h : Relation.TransGen (TypedStep E Γ A) a b) (hb : T b) : S a := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    rw [ht.unique hE hΓ (Defeq.uniqTy hE hΓ (ht.typed hb) h.defeq.right) hs] at hb
    exact hs.expand h.step h.defeq hb
  | head h _ ih => exact hs.expand h.step h.defeq ih

end Metalean.Normalisation

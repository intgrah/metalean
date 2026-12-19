/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Abstraction

import Metalean.Syntax.Substitution
import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ m ι}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields m} {gs : Subst ζ ℓ (ι.ctors s c).nrecFields m}
  {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {us : Subst ζ ℓ (ι.ctors s c).nrecFields n}

theorem TeleJudgment.ofTypes {k : Nat} {ts : Subst ζ ℓ k m}
    (ht : ∀ i, ∃ u, Judgment E Δ Γ (ts i) (ts i) (.sort u)) :
    TeleJudgment E Δ Γ (Ctx.ofTypes ts) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ⟨u, h⟩ := ht (Fin.last k)
    exact .snoc (ih fun i => ht i.castSucc) ⟨u, by
      simpa [Ctx.ofTypes] using h.wkN⟩

theorem Block.fieldTele (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get a.head).block)
    (hp : ∀ p, Judgment E Δ Γ (a.params p) (a.params p)
      ((E.get a.head).block.paramType a.levels a.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a.head).block.inputTele a.levels a.params i)
      (a.inputs i) (a.inputs i) (.sort ((E.get a.head).block.inputLevels i){a.levels}))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let χ := ι.ctors s c
    let C := (E.get a.head).block.ctors s c
    let Ξ := C.ordinaryFieldTele a.levels a.params
    let Φ := C.recursiveFieldTele (a.subst (Subst.wkN χ.nfields)) (Expr.boundVars m χ.nfields 0)
    TeleJudgment E Δ Γ Ξ ∧ TeleJudgment E Δ (Γ ++ Ξ) Φ := by
  intro χ C Ξ Φ
  have ⟨_, _, _, _, jo, _, _⟩ := j
  have h := jo a.levels s c
  rw [Ctx.instL_append] at h
  have hp₀ := ((E.get a.head).block.forall_paramSubst a.levels (Judgment E Δ Γ)).mpr hp
  have hΞ : TeleJudgment E Δ Γ Ξ := by
    simpa [Ξ, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] using h.substN hp₀
  have hΦ : TeleJudgment E Δ (Γ ++ Ξ) Φ := by
    apply TeleJudgment.ofTypes
    intro f
    have ht := j.recField hE hΓ rfl rfl hp ha c f
    rw [IndArgs.recField_type] at ht
    exact ⟨_, ht⟩
  exact ⟨hΞ, hΦ⟩

theorem Related.fields (w : Admissible E Δ Γ σ ρ)
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f)
      (((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f))
    (hg : ∀ j, Judgment E Δ Γ (gs j) (gs j)
      (((E.get a.head).block.ctors s c).recursiveFieldExpr a fs j))
    (ef : ∀ f, E[Δ] ⊢ (fs f).subst σ ≡ ts f :
      ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels (a.params.comp σ) (fs.comp σ) f)
    (eg : ∀ j, E[Δ] ⊢ (gs j).subst σ ≡ us j :
      ((E.get a.head).block.ctors s c).recursiveFieldExpr (a.subst σ) (fs.comp σ) j)
    (hΞ : TeleJudgment E Δ Γ (((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params))
    (hΦ : TeleJudgment E Δ (Γ ++ ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params)
      (((E.get a.head).block.ctors s c).recursiveFieldTele (a.subst (Subst.wkN _))
        (Expr.boundVars m (ι.ctors s c).nfields 0))) :
    let χ := ι.ctors s c
    let C := (E.get a.head).block.ctors s c
    let Ξ := C.ordinaryFieldTele a.levels a.params
    let Φ := C.recursiveFieldTele (a.subst (Subst.wkN χ.nfields)) (Expr.boundVars m χ.nfields 0)
    let xs := fun i => eval E Δ (fs i) σ ρ
    let ys := fun i => eval E Δ (gs i) σ ρ
    Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs) ∧
    Related E Δ ((Γ ++ Ξ) ++ Φ)
      (Fin.append (Fin.append σ (fs.comp σ)) (gs.comp σ))
      (Fin.append (Fin.append σ ts) us)
      (Fin.append (Fin.append ρ xs) ys) := by
  intro χ C Ξ Φ xs ys
  have v := w.ordinaryFields hΞ hf ef
  have hrec {p : Nat} (τ : Subst ζ ℓ m p) (as : Subst ζ ℓ χ.nfields p) (i : Fin χ.nrecFields)
      (bs : Subst ζ ℓ i.val p) :
      (Φ.entry (by omega)
        (Nat.add_lt_add_left i.isLt (m + χ.nfields))).subst
        (Fin.append (Fin.append τ as) bs) = C.recursiveFieldExpr (a.subst τ) as i := by
    simp [Φ, Ctor.recursiveFieldTeleAux]
    exact congrArg (fun xs => C.recursiveFieldExpr (a.subst τ) xs i) (funext (Fin.append_right τ as))
  refine ⟨v.right, hΦ.related ?_ ?_ (by simpa using v)⟩
  · have hv := w.comp (ψ := Fin.append (Fin.append Subst.id fs) gs)
      (hΦ.wf.appendCtxWF (hΞ.wf.appendCtxWF w.source))
      (Judgment.extendFamily (Judgment.extendFamily (Judgment.id w.source) fun i => by simpa using hf i)
        fun i => by
          rw [hrec]
          simpa using hg i)
    simpa [Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] using hv
  · exact SubstEq.extendFamily v.eq fun i => by
      rw [hrec]
      exact eg i

theorem TeleJudgment.admissible {k : Nat} {Ξ : Ctx ζ ℓ m (m + k)}
    {ts : Subst ζ ℓ k n} {xs : Val ζ ℓ n k}
    (h : TeleJudgment E Δ Γ Ξ) (v : Admissible E Δ Γ σ ρ)
    (ht : ∀ i, let A := Ξ.entry (by omega) (by omega)
      let τ := Fin.append σ (fun j : Fin i.val => ts (j.castLE i.isLt.le))
      let y := Fin.append ρ (fun j : Fin i.val => xs (j.castLE i.isLt.le))
      E[Δ] ⊢ ts i : A.subst τ ∧
        project E Δ (name E Δ (A.subst τ) (ts i)) (eval E Δ A τ y, xs i) = xs i) :
    Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs) := by
  induction Ξ using Tele.addInduction with
  | nil => simpa
  | snoc k Ξ A ih =>
    have .snoc h ⟨u, hA⟩ := h
    have ⟨ha, hx⟩ := ht (Fin.last k)
    have e (j : Fin k) (h : k ≤ k + 1) : j.castLE h = j.castSucc := rfl
    simp [e] at ha hx
    have w := ih h (ts := Fin.init ts) (xs := Fin.init xs)
      fun i => by simpa [Fin.init] using ht i.castSucc
    simpa [Subst.extend, ← Fin.append_snoc] using w.extend ⟨u, hA.eq⟩ ha hx

end Metalean

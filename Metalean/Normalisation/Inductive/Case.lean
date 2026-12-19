/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Constructor
public import Metalean.Syntax.Inductive.Iota.Substitution

import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nrecFields n}

theorem Computable.iotaRhs (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : DataType E Γ (F.caseFnType E s c))
    (hc : E[Γ] ⊩ F.minor s c : F.caseFnType E s c)
    (hf : ∀ f, E[Γ] ⊩ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f)
    (hr : ∀ j, E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j)
    (hi : ∀ j, E[Γ] ⊩ F.iotaIH E s c fs rs j :
      ((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (rs j)) :
    E[Γ] ⊩ F.iotaRhs E s c fs rs : F.iotaType E s c fs rs := by
  let Θ := Lifting.tele (F.field E s c)
  let σ : Subst ζ ℓ (n + (ι.ctors s c).nfields) n := Fin.append Subst.id fs
  let ihs := F.iotaIH E s c fs rs
  let ws := Fin.interleave rs ihs
  have hrs (j : Fin (ι.ctors s c).nrecFields) : E[Γ] ⊩ rs j : ((F.field E s c j).subst σ).type := by
    rw [Eliminator.field_subst_type]
    exact hr j
  have hargs (p : Fin (2 * (ι.ctors s c).nrecFields)) : E[Γ] ⊩ ws p :
      (Θ.entry (p := n + (ι.ctors s c).nfields + p.val) (by omega) (by omega)).subst
        (Fin.append σ fun q => ws (q.castLE p.isLt.le)) := by
    have hp := Eliminator.forall_caseSubst (F := F) (Γ := Γ)
      (motive := fun v e t => n ≤ v.val → E[Γ] ⊩ e : t)
      (fun v hv => (Nat.not_le_of_lt v.isLt hv).elim)
      (fun f _ => hf f) (fun j _ => hrs j) (fun j _ => hi j)
      (p.natAdd (n + (ι.ctors s c).nfields)) (by simp; omega)
    rw [CtorSig.caseSubst, Fin.append_right, Eliminator.caseTele, ← Tele.append_assoc,
      Ctx.get_subst_append_right] at hp
    exact hp
  rw [Eliminator.caseFnType, Eliminator.caseTele, Ctx.pi, Tele.foldr_append] at ht hc
  rw [← Expr.subst_id (Tele.foldr Expr.forallE _ _)] at ht
  have ⟨ht', hc'⟩ := DataType.apps (xs := fs) hE hΓ ht (by simpa using hf)
  have ⟨_, ha⟩ := DataType.apps hE hΓ ht' hargs
  rw [← Eliminator.caseType_subst_case E F s c fs rs ihs]
  exact ha (hc' (by simpa using hc))

end Metalean.Normalisation

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.ComputableEliminator
public import Metalean.Normalisation.Inductive.Iota

import Metalean.Injectivity.Inversion
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {F : Eliminator ζ ℓ n ι}
  {is : Subst ζ ℓ (ι.nindices s) n} {x y : Expr ζ ℓ n}
  {qs : Subst ζ ℓ ι.nparams n} {bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nrecFields n}

namespace ComputableEliminator

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : ComputableEliminator E Γ F)
  (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
  (hz : (E.get F.args.head).block.level{F.args.levels} ≠ .zero)

include hE hΓ h hi hz

theorem ofHeads (hx : E[Γ] ⊩ x : F.args.ind s is) (hh : E[Γ] ⊢ x ↠ y)
    (hy : E[Γ] ⊩ y : F.args.ind s is →
      E[Γ] ⊩ F.apply s is y : motiveResult (F.motive s) is y) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  have hxy := (hh.here hE hΓ hx.typed).defeq
  have hy' : E[Γ] ⊩ y : F.args.ind s is := by
    have .intro ht hx' := hx
    have ⟨_, _, _, _, _, hp⟩ := Layer.ind_inv hz ht
    rw [hp] at hx'
    exact .intro ht (hp.symm ▸ ⟨hxy.right, Accessible.heads hh hx'.rel⟩)
  have hm {a b : Expr ζ ℓ n} (he : E[Γ] ⊢ a ≡ b : F.args.ind s is) :=
    motiveResult_congr (F := F) (h.motives s).typed (fun i => (hi i).typed) he
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  apply Computable.expandHeads hE hΓ (F.apply s is) hh hx.typed
  · intro a b hs hab hby
    have he := Defeq.recr (F₁ := F) (F₂ := F) rfl rfl (fun p => (h.args.params p).typed)
      (fun i => (h.args.input hE hΓ h.block i).typed) rfl (fun i => (h.sections i).1.typed)
      (fun i => (h.sections i).2.typed) rfl h.allowed (fun t => (h.motives t).typed)
      (fun t c => (h.minors t c).typed) (fun t c j => (h.choices t c j).1)
      (fun i => (hi i).typed) hab
    exact ⟨.recr hz hs, (TypeEq.ofDefEq (hm (hab.trans (hby.trans hxy.symm)))).conv he⟩
  exact (hy hy').conv hE hΓ ht ((TypeEq.ofDefEq (hm hxy).symm).conv (hy hy').typed)

theorem ctor (hu : F.level ≠ .zero)
    (hx : E[Γ] ⊩ .ctor F.args.head s c F.args.levels qs bs fs rs : F.args.ind s is)
    (hp : ∀ p, E[Γ] ⊢ F.args.params p ≡ qs p :
      (E.get F.args.head).block.paramType F.args.levels F.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i ≡ bs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels})
    (hf : ∀ f, E[Γ] ⊩ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f)
    (hr : ∀ j, E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j)
    (hih : ∀ j, E[Γ] ⊩ F.iotaIH E s c fs rs j :
      ((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (rs j)) :
    let x := Expr.ctor F.args.head s c F.args.levels qs bs fs rs
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  dsimp
  have he := Defeq.ctor_congr (a₁ := F.args) (a₂ := ⟨F.args.head, F.args.levels, qs, bs⟩)
    (s := s) (c := c) (fds₁ := fs) (fds₂ := fs) (recFds₁ := rs) (recFds₂ := rs)
    hE (.id hΓ) rfl rfl hp ha (fun f => (hf f).typed) (fun j => (hr j).typed)
  have hd := iota (F := F) (s := s) (c := c) (fs := fs) (rs := rs)
    hE hΓ (h.typed hE hΓ hi hx) (he.symm.retype hE hΓ hx.typed)
  have hb := Computable.iotaRhs (F := F) (s := s) (c := c) (fs := fs) (rs := rs)
    hE hΓ (h.minorType hu s c) (h.minors s c) hf hr hih
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  exact (hb.conv hE hΓ ht hd.right).expand (.iota hz) hd

end ComputableEliminator

end Metalean.Normalisation

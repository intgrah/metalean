/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Record

import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}
  {x : V ζ ℓ n} {t : Expr ζ ℓ n}

theorem Projectible.name_major (h : Projectible ι s c)
    (w : Admissible E Δ Γ σ ρ)
    {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices) :
    E[Δ] ⊢ maj.subst σ ≡ name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ) :
      (b.subst σ).ind s h.indices := by
  have ht := eq_name (w.refl.sub hm)
  simpa using ht

theorem projection_names (hE : EnvWF E)
    (h : (E.get b.head).block.Projection E s c)
    (w : Admissible E Δ Γ σ ρ)
    {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices) :
    let t := name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)
    let a := indArgsName E Δ (b.subst σ)
    (∀ f, name E Δ ((h.projType E b f maj).subst σ) ((Expr.proj f.val maj).subst σ) =
      name E Δ (h.projType E a f t) (.proj f.val t)) ∧
    ∀ j, name E Δ ((h.projRecursiveType E b j maj).subst σ)
      ((Expr.proj ((ι.ctors s c).nfields + j.val) maj).subst σ) =
      name E Δ (h.projRecursiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t) := by
  intro t a
  let B := b.subst σ
  have hn := h.toProjectible.name_major w hm
  have ⟨_, hT⟩ := hn.regular
  have ⟨hp, ha, _⟩ := hT.ind_typed hE w.target
  have ep p : E[Δ] ⊢ B.params p ≡ a.params p : (E.get B.head).block.paramType B.levels B.params p :=
    eq_name (hp p)
  have ea := inputs_eq_indArgsName hE w.target hp ha
  exact ⟨fun f => by
    rw [h.projType_subst, Expr.subst]
    exact name_eq (h.projType_congr (a₁ := B) (a₂ := a) hE (.id w.target) f rfl rfl ep ea hn)
      (h.projTerm_congr (a₁ := B) (a₂ := a) hE (.id w.target) f rfl rfl ep ea hn), fun i => by
    rw [h.projRecursiveType_subst, Expr.subst]
    exact name_eq (h.projRecursiveType_congr (a₁ := B) (a₂ := a) hE (.id w.target) i rfl rfl ep ea hn)
      (h.projRecursive_congr (a₁ := B) (a₂ := a) hE (.id w.target) i rfl rfl ep ea hn)⟩

theorem projectionValue_of_components {a : IndArgs ζ ℓ n ι} {ts us xs ys}
    (h : pack (.ctor a s c ts us xs ys) = (unpack x).components) (f : (ι.ctors s c).Field) :
    projectionValue f.index x = Sum.elim xs ys f := by
  rw [projectionValue, ← h, unpack_pack, Layer.projection_ctor]

theorem Block.projection_arguments {maj : Expr ζ ℓ m}
    (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : (E.get b.head).block.Projection E s c)
    (hl : (E.get b.head).block.level{b.levels}.rel)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ p, Judgment E Δ Γ (b.params p) (b.params p)
      ((E.get b.head).block.paramType b.levels b.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}))
    (ht : E[Δ] ⊢ maj.subst σ ≡ t : (b.subst σ).ind s h.indices)
    (hx : project E Δ t (eval E Δ (b.ind s h.indices) σ ρ, x) = x) :
    let B := b.subst σ
    let a := indArgsName E Δ B
    let ts := fun f => name E Δ (h.projType E a f t) (.proj f.val t)
    let us := fun j => name E Δ (h.projRecursiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t)
    let y := (unpack x).components
    pack (.ctor a s c ts us (field y) (Metalean.recField y)) = y ∧
    (∀ f, (∀ i < f, eval E Δ (.proj i.val maj) σ ρ = field y i) →
      project E Δ (ts f) (eval E Δ (h.projType E b f maj) σ ρ, field y f) = field y f) ∧
    ∀ j, (∀ i : Fin (ι.ctors s c).nfields, eval E Δ (.proj i.val maj) σ ρ = field y i) →
      project E Δ (us j) (eval E Δ (h.projRecursiveType E b j maj) σ ρ,
        Metalean.recField y j) = Metalean.recField y j := by
  intro B a ts us y
  let fs := fun (f : Fin (ι.ctors s c).nfields) => Expr.proj f.val (maj.subst σ)
  let C := (E.get b.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele b.levels b.params
  let qs := fun (i : Fin (ι.ctors s c).nfields) => Expr.proj i.val t
  let A := fun i => (b.recField E s c i).type (b.subst (Subst.wkN _))
  have ⟨_, hT⟩ := ht.regular
  have ⟨hp', ha', _⟩ := hT.ind_typed hE w.target
  have ep p : E[Δ] ⊢ B.params p ≡ a.params p : (E.get B.head).block.paramType B.levels B.params p :=
    eq_name (hp' p)
  have ea := inputs_eq_indArgsName hE w.target hp' ha'
  have ef f := h.projTerm_congr (a₁ := B) (a₂ := a) hE (.id w.target) f rfl rfl ep ea ht
  have et f := h.projType_congr (a₁ := B) (a₂ := a) hE (.id w.target) f rfl rfl ep ea ht
  have eq f : E[Δ] ⊢ qs f ≡ fs f : C.ordinaryFieldExpr b.levels a.params qs f :=
    (et f).conv (ef f).symm
  have ⟨jp, _, _, _, _, _, jo⟩ := j
  have wp := w.comp (jp b.levels).wf (((E.get b.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp)
  have v := ((jp b.levels).related wp (paramSubstEq ep)).symm
  have ⟨hΞ, _⟩ := j.fieldTele hE w.source hp ha s c
  rw [IndArgs.ind, eval_eq, evaluate] at hx
  have ⟨ex, q, r⟩ := record_components (B := B) h hl hx
  have ⟨vt, ho⟩ := j.ordinary_arguments (fs := qs)
    hE w hΞ v (fun i => (eq i).left) q
  have ed f : E[Δ] ⊢ fs f ≡ ts f : C.ordinaryFieldExpr B.levels B.params fs f :=
    (ef f).trans ((et f).symm.conv (eq_name (eq f).left))
  have ew : E[Δ] ⊢ Fin.append σ fs ≡ Fin.append σ ts ⊣ Γ ++ Ξ :=
    SubstEq.extendFamily w.typed fun i => by simpa [Ξ] using! ed i
  have vt' := hΞ.related vt (ew.symm (hΞ.wf.appendCtxWF w.source)) (by simpa using w.refl)
  have hz i : project E Δ (us i) (eval E Δ (A i) (Fin.append σ ts) (Fin.append ρ (field y)),
      Metalean.recField y i) = Metalean.recField y i :=
    (congrArg (fun v => project E Δ (us i) (v, Metalean.recField y i))
      (ho (A i)).2.symm).trans (r i)
  constructor
  · exact ex
  constructor
  · intro f ih
    have d := (jo b.levels f).2.agrees (j.fields v eq q f.val f.isLt.le)
    rw [Projectible.projType, Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst, Subst.append_comp]
    simp only [funext (Subst.comp.eq_def _ σ), Fin.append_comp _ _ (fun e => eval E Δ e σ ρ),
      fun k : Fin f.val => ih (k.castLE f.isLt.le) k.isLt, Expr.subst]
    exact (congrArg (fun v => project E Δ (ts f) (v, field y f)) d.symm).trans (q f)
  · intro i ih
    rw [eval_projRecursiveType h.toProjectible maj i ih,
      ← (j.recField hE w.source rfl rfl hp ha c i).agrees vt']
    exact hz i

end Metalean

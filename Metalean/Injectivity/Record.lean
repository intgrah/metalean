/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Computation
public import Metalean.Injectivity.Structure

import Metalean.Syntax.Inductive.Iota.Substitution
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}
  {x : V ζ ℓ n} {t : Expr ζ ℓ n}

theorem apps_lam_ofTypes
    (A : Subst ζ ℓ k m) (ts : Subst ζ ℓ k n) (xs : Val ζ ℓ n k)
    (ht : ∀ i, E[Δ] ⊢ ts i : (A i).subst σ)
    (hn : ∀ i, name E Δ ((A i).subst σ) (ts i) = ts i)
    (hx : ∀ i, project E Δ (ts i) (eval E Δ (A i) σ ρ, xs i) = xs i)
    (e : Expr ζ ℓ (m + k)) :
    apps (eval E Δ ((Ctx.ofTypes A).lam e) σ ρ) ts xs =
      eval E Δ e (Fin.append σ ts) (Fin.append ρ xs) := by
  apply apps_lam (Ctx.ofTypes A) e ts ts xs
  intro i
  dsimp
  rw [Ctx.entry_ofTypes, Expr.wkN_subst_append, eval_wkN]
  exact ⟨ht i, hn i, hx i⟩

theorem apps_lam_const
    (A : Subst ζ ℓ k m) (ts : Subst ζ ℓ k n) (xs : Val ζ ℓ n k)
    (ht : ∀ i, E[Δ] ⊢ ts i : (A i).subst σ)
    (hn : ∀ i, name E Δ ((A i).subst σ) (ts i) = ts i)
    (hx : ∀ i, project E Δ (ts i) (eval E Δ (A i) σ ρ, xs i) = xs i)
    (ls : Fin k → Level ℓ) (e : Expr ζ ℓ (m + 2 * k)) :
    apps (eval E Δ ((Lifting.tele fun i => Lifting.const (A i) (ls i)).lam e) σ ρ)
        (Fin.interleave ts ts) (Fin.interleave xs xs) =
      eval E Δ e (Fin.append σ (Fin.interleave ts ts)) (Fin.append ρ (Fin.interleave xs xs)) := by
  rw [Lifting.tele_const]
  exact apps_lam_ofTypes _ _ _
    (fun i => by cases i using Fin.interleaveCases <;> simp [ht])
    (fun i => by cases i using Fin.interleaveCases <;> simp [hn])
    (fun i => by cases i using Fin.interleaveCases <;> simp [hx]) e

theorem record_components {B : IndArgs ζ ℓ n ι}
    (h : (E.get B.head).block.IsStructure E s c)
    (hl : (E.get B.head).block.level{B.levels}.rel)
    {is : Subst ζ ℓ (ι.nindices s) n} {ps : Val ζ ℓ n ι.nparams}
    {ds : (d : Fin (ι.nctors s)) → Fin (ι.ctors s d).nrecFields → V ζ ℓ n}
    (hx : project E Δ t (inductiveCode E Δ B s is (fun _ => eval E Δ) ps ds, x) = x) :
    let a := indArgsName E Δ B
    let C := (E.get B.head).block.ctors s c
    let fs := fun f => h.projTerm a f t
    let ts := fun f => name E Δ (h.projType a f t) (fs f)
    let us := fun j => name E Δ (h.projRecursiveType a j t) (h.projRecursive a j t)
    pack (.ctor a s c ts us (field x) (recField x)) = x ∧
    (∀ f, project E Δ (ts f) (eval E Δ (C.ordinary f).type{B.levels}
      (Fin.append a.params fun i : Fin f.val => fs (i.castLE f.isLt.le))
      (Fin.append ps fun i : Fin f.val => field x (i.castLE f.isLt.le)), field x f) = field x f) ∧
    ∀ j, project E Δ (us j) (apps (ds c j) fs (field x), recField x j) = recField x j := by
  intro a C fs ts us
  let ys (i : Fin (ι.ctors s c).nfields) :=
    (unpack x).field i fun z => pack (.ne (.proj a s c i z))
  let zs (j : Fin (ι.ctors s c).nrecFields) :=
    (unpack x).recField j fun z => pack (.ne (.projRecursive a s c j z))
  let d (i : Fin (ι.ctors s c).nfields) : (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n :=
    .ofFun fun ws => eval E Δ (C.ordinary i).type{B.levels}
      (Fin.append a.params fun j => fs (j.castLE i.isLt.le)) (Fin.append ps ws)
  let vs := projectField (project E Δ) ts d ys
  let ws := fun j => project E Δ (us j) (apps (ds c j) fs vs, zs j)
  have eq : pack (.ctor a s c ts us vs ws) = x :=
    (project_record h hl is ps ds t x).symm.trans hx
  have hf : vs = field x := funext fun i => by
    simpa using congrArg (fun v => field v i) eq
  have hg : ws = recField x := funext fun j => by
    simpa using congrArg (fun v => recField v j) eq
  have hctor : pack (.ctor a s c ts us (field x) (recField x)) = x := by
    rw [← hf, ← hg]
    exact eq
  have hv : projectField (project E Δ) ts d vs = vs :=
    projectField_idempotent (project E Δ) (project_idempotent E Δ) ts d ys
  rw [hf] at hv
  exact ⟨hctor, (projectField_eq_self_iff (project E Δ) ts d (field x)).mp hv, fun j => by
    have hj : project E Δ (us j) (apps (ds c j) fs (field x), zs j) = recField x j := by
      rw [← hf]
      exact congrFun hg j
    rw [← hj, project_idempotent]⟩

variable {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}

theorem Block.fields (j : Block E Δ (E.get η).block)
    {ps qs : Fin ι.nparams → Expr ζ ℓ n} {xs : Val ζ ℓ n ι.nparams}
    {fs gs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {ys : Val ζ ℓ n (ι.ctors s c).nfields}
    (v : Related E Δ (E.get η).block.params{ls} ps qs xs)
    (hf : ∀ i, E[Δ] ⊢ fs i ≡ gs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    (hx : ∀ i, let C := (E.get η).block.ctors s c
      project E Δ (name E Δ (C.ordinaryFieldExpr ls ps fs i) (fs i))
        (eval E Δ (C.ordinary i).type{ls}
          (Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le))
          (Fin.append xs fun k : Fin i.val => ys (k.castLE i.isLt.le)), ys i) = ys i)
    (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) :
    Related E Δ ((E.get η).block.params ++
        ((E.get η).block.ctors s c).ordinaryTeleAux k hk){ls}
      (Fin.append ps fun i : Fin k => fs (i.castLE hk))
      (Fin.append qs fun i : Fin k => gs (i.castLE hk))
      (Fin.append xs fun i : Fin k => ys (i.castLE hk)) := by
  induction k with
  | zero => simpa [Ctor.ordinaryTeleAux]
  | succ k ih =>
    let i : Fin (ι.ctors s c).nfields := ⟨k, hk⟩
    have ⟨_, _, _, _, _, _, ho⟩ := j
    have e := (ih i.isLt.le).extend (ho ls i).2 (hf i) (hx i)
    have a {α : Type} (f : Fin (ι.ctors s c).nfields → α) :
        (fun b : Fin (k + 1) => f (b.castLE hk)) =
          Fin.snoc (fun b : Fin k => f (b.castLE i.isLt.le)) (f i) := by
      funext b
      cases b using Fin.lastCases <;> simp [i]
      rfl
    rw [a fs, a gs, a ys, Fin.append_snoc, Fin.append_snoc, Fin.append_snoc]
    exact e

theorem Block.ordinary_arguments (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    {ps : Subst ζ ℓ ι.nparams n} {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    {xs : Val ζ ℓ n (ι.ctors s c).nfields}
    (w : Admissible E Δ Γ σ ρ)
    (hΞ : TeleJudgment E Δ Γ (((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params))
    (v : Related E Δ (E.get b.head).block.params{b.levels} ps (b.params.comp σ)
      (fun p => eval E Δ (b.params p) σ ρ))
    (hf : ∀ i, E[Δ] ⊢ fs i : ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels ps fs i)
    (hx : ∀ i, let C := (E.get b.head).block.ctors s c
      project E Δ (name E Δ (C.ordinaryFieldExpr b.levels ps fs i) (fs i))
        (eval E Δ (C.ordinary i).type{b.levels}
          (Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le))
          (Fin.append (fun p => eval E Δ (b.params p) σ ρ)
            fun k : Fin i.val => xs (k.castLE i.isLt.le)), xs i) = xs i) :
    let C := (E.get b.head).block.ctors s c
    let Ξ := C.ordinaryFieldTele b.levels b.params
    let ts := fun i => name E Δ (C.ordinaryFieldExpr b.levels ps fs i) (fs i)
    Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs) ∧
    ∀ z, apps (eval E Δ (Ξ.lam z) σ ρ) ts xs = eval E Δ z (Fin.append σ ts) (Fin.append ρ xs) ∧
      apps (eval E Δ (Ξ.lam z) σ ρ) fs xs = eval E Δ z (Fin.append σ ts) (Fin.append ρ xs) := by
  intro C Ξ ts
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have hI := (hE.entryWF b.head).block
  have hp := ((E.get b.head).block.forall_paramSubst b.levels (Defeq E Δ)).mp v.eq
  have hstep (i : Fin (ι.ctors s c).nfields) :
      let A := Ξ.entry (by omega) (by omega)
      let τ := Fin.append σ (fun j : Fin i.val => ts (j.castLE i.isLt.le))
      let y := Fin.append ρ (fun j : Fin i.val => xs (j.castLE i.isLt.le))
      E[Δ] ⊢ fs i ≡ ts i : A.subst τ ∧
      name E Δ (A.subst τ) (fs i) = ts i ∧ name E Δ (A.subst τ) (ts i) = ts i ∧
      project E Δ (ts i) (eval E Δ A τ y, xs i) = xs i := by
    have vi := j.fields v (fun i => eq_name (hf i)) hx i.val i.isLt.le
    have he := (ho b.levels i).2.agrees vi
    have ht := TypeEq.ofDefEq ((hI.ctors s c).ordinaryFieldExpr_congr hI.params i hp
      (fun f _ => eq_name (hf f)))
    have hA : Ξ.entry (by omega) (by omega) =
        (C.ordinary i).type{b.levels}.subst (b.params.liftN i.val) :=
      C.ordinaryFieldTeleAux_entry b.levels b.params _ le_rfl i
    dsimp only
    rw [hA, Expr.subst_subst, Subst.liftN_comp_append, eval_liftN, ← he]
    exact ⟨ht.conv (eq_name (hf i)), (name_eq ht (hf i)).symm,
      (name_eq ht (eq_name (hf i))).symm, hx i⟩
  have hv := hΞ.admissible w fun i => by
    have ⟨ht, _, hn, hx⟩ := hstep i
    exact ⟨ht.right, hn.symm ▸ hx⟩
  exact ⟨hv, fun z => ⟨apps_lam Ξ z ts ts xs fun i => by
    have ⟨ht, _, hn, hx⟩ := hstep i
    exact ⟨ht.right, hn, hx⟩, apps_lam Ξ z fs ts xs fun i => by
    have ⟨ht, hn, _, hx⟩ := hstep i
    exact ⟨ht.left, hn, hx⟩⟩⟩

theorem eval_projRecursiveType (h : (E.get b.head).block.IsStructure E s c)
    (j : Fin (ι.ctors s c).nrecFields)
    (ih : ∀ i : Fin (ι.ctors s c).nfields,
      eval E Δ (h.projTerm (b.subst Subst.wk) i (.var (Fin.last m))) (σ.extend t) (Fin.snoc ρ x) =
        field x i) :
    eval E Δ (h.projRecursiveType (b.subst Subst.wk) j (.var (Fin.last m))) (σ.extend t) (Fin.snoc ρ x) =
      eval E Δ ((b.recField E s c j).type (b.subst (Subst.wkN _)))
        (Fin.append σ fun f => h.projTerm (b.subst σ) f t) (Fin.append ρ (field x)) := by
  let fs : Subst ζ ℓ (ι.ctors s c).nfields (m + 1) :=
    fun i => h.projTerm (b.subst Subst.wk) i (.var (Fin.last m))
  let τ : Subst ζ ℓ (m + (ι.ctors s c).nfields) (m + 1) := Fin.append Subst.wk fs
  have he : ((b.recField E s c j).type (b.subst (Subst.wkN _))).subst τ =
      h.projRecursiveType (b.subst Subst.wk) j (.var (Fin.last m)) := by
    have hw : (Subst.wkN (ι.ctors s c).nfields).comp τ = Subst.wk :=
      Subst.wkN_comp_append _ _
    rw [RecField.type_subst, IndArgs.subst_subst, hw]
    simp [IndArgs.recField, IsStructure.projRecursiveType, Ctor.recursiveFieldExpr,
      RecField.instantiatedType, τ, IndArgs.subst, fs]
  have hσ : τ.comp (σ.extend t) = Fin.append σ (fun f => h.projTerm (b.subst σ) f t) := by
    have hf i : (fs i).subst (σ.extend t) = h.projTerm (b.subst σ) i t := by
      simp [fs, h.projTerm_subst]
    exact (Subst.append_comp Subst.wk fs (σ.extend t)).trans
      congr(Fin.append $(Subst.wk_comp_extend σ t) $(funext hf))
  have hρ : (fun i => eval E Δ (τ i) (σ.extend t) (Fin.snoc ρ x)) =
      Fin.append ρ (field x) := by
    have h₁ : (fun i => eval E Δ (Subst.wk i) (σ.extend t) (Fin.snoc ρ x)) = ρ := by
      funext i
      rw [eval_eq, Subst.wk, evaluate, Fin.snoc_castSucc]
    calc
      _ = Fin.append (fun i => eval E Δ (Subst.wk i) (σ.extend t) (Fin.snoc ρ x))
          (fun i => eval E Δ (fs i) (σ.extend t) (Fin.snoc ρ x)) :=
        Fin.append_comp Subst.wk fs (fun e => eval E Δ e (σ.extend t) (Fin.snoc ρ x))
      _ = _ := congr(Fin.append $h₁ $(funext ih))
  rw [← he, eval_subst, hσ, hρ]

end Metalean

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.ComputableEliminator

public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {F : Eliminator ζ ℓ n ι}
  {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

theorem proofCases (_ : EnvWF E) (hl : (E.get η).block.LargeElim E)
    (hz : (E.get η).block.level{ls} = .zero) (s : Fin ι.nsorts) :
    IsEmpty (Fin (ι.nctors s)) ∨ (∃ c, (E.get η).block.IsStructure E s c) ∨
    (E.get η).block.level = .zero ∧ ∃ c : Fin (ι.nctors s), SingletonCase E η c := by
  rcases isEmpty_or_nonempty (Fin (ι.nctors s)) with he | hc
  · exact .inl he
  have ⟨c⟩ := hc
  have h := hl.subsingleton (ls := ls) (ν := fun _ => 0) (by simp [hz])
  by_cases hs : (E.get η).block.IsStructure E s c
  · exact .inr (.inl ⟨c, hs⟩)
  rcases h.shape s c with hi | ⟨h₀, hf, hr⟩
  · have hi' : IsEmpty (Fin (ι.nindices s)) := by
      rw [hi]
      infer_instance
    have hc (t : Fin ι.nsorts) : t = s := by
      have h₁ := h.single
      exact Fin.ext (by omega)
    exact .inr (.inl ⟨c, ⟨⟨fun j => h.unique s j c, hi'⟩, hl⟩, hc, h.no_recursive s c⟩)
  have hf' : IsEmpty (Fin (ι.ctors s c).nfields) := by
    rw [hf]
    infer_instance
  have hr' : IsEmpty (Fin (ι.ctors s c).nrecFields) := by
    rw [hr]
    infer_instance
  exact .inr (.inr ⟨h₀, c, fun j => h.unique s j c, hf', hr', hs⟩)

namespace ComputableEliminator

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : ComputableEliminator E Γ F)
  (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
  (hx : E[Γ] ⊩ x : F.args.ind s is)

include hE hΓ h hi hx

theorem singleton (hl : (E.get F.args.head).block.LargeElim E) (hu : F.level ≠ .zero)
    (hz : (E.get F.args.head).block.level{F.args.levels} = .zero)
    (hs : SingletonCase E F.args.head c) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := hs.fields.elim
  let rs : Subst ζ ℓ (ι.ctors s c).nrecFields n := hs.recursive.elim
  have hj := h.block.target (fs := fs) hΓ h.args.params hs.fields.elim
  have ⟨xs, hi'⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
  have ⟨ys, hj'⟩ := Fin.exists_forall fun i => (hj i).reify hE hΓ
  by_cases he : xs = ys
  · subst ys
    have hc := Computable.ctor (fs := fs) (rs := rs)
      hE hΓ h.block h.args hs.fields.elim hs.recursive.elim
    have hd := transport
      hE hΓ hz (h.typed hE hΓ hi hx) (fun i => (hi' i).represents hE hΓ)
      (fun i => (hj' i).represents hE hΓ) hc.typed
    have hb := Computable.iotaRhs (fs := fs) (rs := rs)
      hE hΓ (h.minorType hu s c) (h.minors s c) hs.fields.elim hs.recursive.elim hs.recursive.elim
    have ht := Computable.motiveResult hE hΓ (h.motives s) hi hx
    exact (hb.conv hE hΓ ht hd.right).expand (.transport hz hs hi' hj' rfl) hd
  exact h.neutral hE hΓ hi hx hl hu (fun j => by rw [hs.unique j]; exact hs.nonstruct)
    (.mismatch hz hs hi' hj' rfl he)

omit hi in
theorem projections (hs : (E.get F.args.head).block.IsStructure E s c)
    (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne) :
    (∀ f, E[Γ] ⊩ .proj f.val x : hs.projType E F.args f x) ∧
    ∀ j, E[Γ] ⊩ .proj ((ι.ctors s c).nfields + j.val) x : hs.projRecursiveType E F.args j x ∧
      Reflected E Γ (hs.projRecursiveType E F.args j x) (.proj ((ι.ctors s c).nfields + j.val) x) := by
  let C := (E.get F.args.head).block.ctors s c
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := fun f => .proj f.val x
  have hx' : E[Γ] ⊩ x : F.args.ind s hs.indices := hs.indices_eq is ▸ hx
  have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊩ fs f : hs.projType E F.args f x := by
    induction f using WellFoundedLT.induction with
    | ind f ih =>
      exact Computable.projection hE hΓ h.block h.args hs.toProjection (.inl f) hx'
        (h.block.fieldTypeAt hΓ h.args.params f ih)
  refine ⟨hf, fun j => ?_⟩
  have ht := h.block.recursive hE hΓ h.args hf j
  refine ⟨Computable.projection hE hΓ h.block h.args hs.toProjection (.inr j) hx' ht, ?_⟩
  by_cases hz : (E.get F.args.head).block.level{F.args.levels} = .zero
  · have hl := (hE.entryWF F.args.head).block.projection_recursive_level hs.toProjection j
    have he : ((C.recursive j).level E (E.get F.args.head).block Level.param){F.args.levels} =
        .zero := Level.ext fun ν => by
      apply Nat.eq_zero_of_le_zero
      rw [← Level.eval_zero ν, ← hz, Level.eval_inst, Level.eval_inst]
      exact hl _
    dsimp only at ht
    rw [he] at ht
    exact .proof ht
  exact .neutral (.proj (hn hz))

theorem record (hu : F.level ≠ .zero) (hs : (E.get F.args.head).block.IsStructure E s c)
    (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne)
    (hr : ∀ j, Reflects E Γ ((F.field E s c j).subst
      (Fin.append Subst.id fun f : Fin (ι.ctors s c).nfields => .proj f.val x))) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  have ⟨hf, hj⟩ := h.projections hE hΓ hx hs hn
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := fun f => .proj f.val x
  let rs : Subst ζ ℓ (ι.ctors s c).nrecFields n := fun j => .proj ((ι.ctors s c).nfields + j.val) x
  have ht := Computable.motiveResult hE hΓ (h.motives s) hi hx
  have ht' := h.typed hE hΓ hi hx
  have hb := Computable.iotaRhs
    hE hΓ (h.minorType hu s c) (h.minors s c) hf (fun j => (hj j).1) fun j =>
      ((hr j).apply (rs j) (by rw [Eliminator.field_subst_type]; exact (hj j).1)
        (by rw [Eliminator.field_subst_type]; exact (hj j).2)).2
  have he := hs.rebuildTerm_eta hE (.id hΓ) (fun p => (h.args.params p).typed)
    (fun i => (h.args.input hE hΓ h.block i).typed) hx.typed
  have hd := iota hE hΓ ht' he
  apply (hb.conv hE hΓ ht hd.right).expand _ hd
  by_cases hz : (E.get F.args.head).block.level{F.args.levels} = .zero
  · exact .proofStruct hs hz
  exact .eta hs hz (hn hz)

theorem reflected (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne)
    (hr : ∀ c, (E.get F.args.head).block.IsStructure E s c → ∀ j,
      Reflects E Γ ((F.field E s c j).subst
        (Fin.append Subst.id fun f : Fin (ι.ctors s c).nfields => .proj f.val x))) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  by_cases hu : F.level = .zero
  · have ht := Computable.motiveResult hE hΓ (h.motives s) hi hx
    rw [hu] at ht
    exact .of_proof hE hΓ ht (h.typed hE hΓ hi hx)
  have hl := h.allowed.resolve_right hu
  by_cases hz : (E.get F.args.head).block.level{F.args.levels} = .zero
  · rcases proofCases hE hl hz s with he | ⟨c, hs⟩ | ⟨_, c, hs⟩
    · exact h.neutral hE hΓ hi hx hl hu he.elim (.empty hz he)
    · exact h.record hE hΓ hi hx hu hs hn (hr c hs)
    · exact h.singleton hE hΓ hi hx hl hu hz hs
  by_cases hs : ∃ c, (E.get F.args.head).block.IsStructure E s c
  · have ⟨c, hs⟩ := hs
    exact h.record hE hΓ hi hx hu hs hn (hr c hs)
  exact h.neutral hE hΓ hi hx hl hu (not_exists.mp hs)
    (.recr hz (hn hz) fun c h => (hs ⟨c, h⟩).elim)

end ComputableEliminator

end Metalean.Normalisation

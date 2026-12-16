/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Transport
public import Metalean.Normalisation.Inductive.Prefix
public import Metalean.Normalisation.Reflection
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}
  {a : Expr ζ ℓ n}

private theorem proofCase (hl : (E.get η).block.LargeElim)
    (hz : (E.get η).block.level{ls} = .zero) (c : Fin (ι.nctors s)) :
    (E.get η).block.IsStructure s c ∨
    (E.get η).block.level = .zero ∧ SingletonCase (E := E) η (s := s) c := by
  have h := hl.subsingleton (ls := ls) (ν := fun _ => 0) (by simp [hz])
  have hr : IsEmpty (Fin (ι.ctors s c).nrecFields) := by
    rw [h.no_recursive]
    infer_instance
  rcases h.shape s c with hi | ⟨h₀, hf⟩
  · have hs := h.single
    refine .inl ⟨fun t => ?_, fun j => h.unique s j c, ?_, hr, hl⟩
    · exact Fin.ext (by omega)
    · rw [hi]
      infer_instance
  by_cases hs : (E.get η).block.IsStructure s c
  · exact .inl hs
  refine .inr ⟨h₀, fun j => h.unique s j c, ?_, hr, hs⟩
  rw [hf]
  infer_instance

theorem proofCases (hl : (E.get η).block.LargeElim)
    (hz : (E.get η).block.level{ls} = .zero) (s : Fin ι.nsorts) :
    IsEmpty (Fin (ι.nctors s)) ∨ (∃ c, (E.get η).block.IsStructure s c) ∨
    (E.get η).block.level = .zero ∧ ∃ c, SingletonCase (E := E) η (s := s) c := by
  rcases isEmpty_or_nonempty (Fin (ι.nctors s)) with he | hc
  · exact .inl he
  have ⟨c⟩ := hc
  rcases proofCase hl hz c with h | ⟨h₀, h⟩
  · exact .inr (.inl ⟨c, h⟩)
  · exact .inr (.inr ⟨h₀, c, h⟩)

section

variable {Γ : Ctx ζ ℓ 0 n}
  (w : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
    (Inductive.recrSubst ps ms cs is a))

include w

theorem ComputableSubst.recrArgs :
    let D := (E.get η).block
    (∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p) ∧
    (∀ t, E[Γ] ⊩ ms t : D.motiveType η ls ps u t) ∧
    (∀ t c, E[Γ] ⊩ cs t c : D.caseFnType η ls ps ms t c) ∧
    (∀ i, E[Γ] ⊩ is i : D.indexType ls s ps is i) ∧
    E[Γ] ⊩ a : .ind η s ls ps is := by
  have hw (b : IndSig.RecrBinder ι s) := w.var b.resolve
  simp only [Inductive.recrTele_get_subst] at hw
  refine ⟨fun p => ?_, fun t => ?_, fun t c => ?_, fun i => ?_, ?_⟩
  · simpa! using hw (.param p)
  · simpa! using hw (.motive t)
  · simpa! using hw (.case t c)
  · simpa! using hw (.index i)
  · simpa! using hw .major

variable (hE : EnvWF E)
include hE

theorem ComputableSubst.recrResult :
    E[Γ] ⊩ Inductive.motiveResult (ms s) is a : .sort u := by
  have ⟨_, hm, _, hj, ha⟩ := w.recrArgs
  exact .motiveResult hE w.target (hm s) hj ha

theorem ComputableSubst.recrTyped (hl : (E.get η).block.RecAllowed u) :
    E[Γ] ⊢ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  have ⟨hp, hm, hc, hj, ha⟩ := w.recrArgs
  exact .recrDF hl (fun p => (hp p).typed) (fun t => (hm t).typed)
    (fun t c => (hc t c).typed) (fun i => (hj i).typed) ha.typed (w.recrResult hE).typed

omit w in
theorem Valid.recrBody :
    E[(E.get η).block.recrTele η s ls u] ⊨ ι.recrBody s : .sort u := by
  constructor
  intro m Δ σ w
  rw [← Subst.id_comp σ, ← Inductive.recrSubst_vars (s := s), Inductive.recrSubst_comp] at w ⊢
  rw [IndSig.recrBody_subst]
  exact w.recrResult hE

variable (hu : u ≠ .zero) (hl : (E.get η).block.LargeElim)

include hu hl

theorem Computable.recrNeutral (hs : ∀ c, ¬(E.get η).block.IsStructure s c)
    (hw : E[Γ] ⊢ .recr η s ls u ps ms cs is a whne) :
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  have ⟨hp, hm, hc, hj, ha⟩ := w.recrArgs
  choose ps' hp' using fun p => (hp p).reify hE w.target
  choose ms' hm' using fun t => (hm t).reify hE w.target
  choose cs' hc' using fun t c => (hc t c).reify hE w.target
  choose is' hj' using fun i => (hj i).reify hE w.target
  have ⟨_, ha'⟩ := ha.reify hE w.target
  exact ((w.recrResult hE).decode hE w.target).reflect hE w.target
    (.recr hw hl hu hs hp' hm' hc' hj' ha' ⟨_, (w.recrResult hE).typed⟩)

theorem Computable.recrEmpty (hz : (E.get η).block.level{ls} = .zero)
    (he : IsEmpty (Fin (ι.nctors s))) :
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a :=
  .recrNeutral w hE hu hl he.elim (.empty hz he)

end

end Metalean.Normalisation

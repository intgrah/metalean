/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Case
public import Metalean.Normalisation.Inductive.Iota
public import Metalean.Normalisation.Inductive.Structure
import Metalean.Injectivity.Inversion
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inductive
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps qs : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {a b : Expr ζ ℓ n}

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

theorem Computable.expandRecr (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (hl : (E.get η).block.LargeElim)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hm : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hc : ∀ t j, E[Γ] ⊢ cs t j : (E.get η).block.caseFnType η ls ps ms t j)
    (hj : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hs : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : .ind η s ls ps is)
    (h : E[Γ] ⊩ .recr η s ls u ps ms cs is b : Inductive.motiveResult (ms s) is b) :
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is b := by
  refine h.expandHeads hE hΓ (Expr.recr η s ls u ps ms cs is) hs ha ?_
  intro d e hs he hb
  exact ⟨.recr hz hs, .defeqDF
    (Inductive.motiveResult_congr (hm s) hj (he.trans hb)) (.recr (.inl hl) hp hm hc hj he)⟩

theorem Computable.heads (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (ha : E[Γ] ⊩ a : .ind η s ls ps is)
    (hh : E[Γ] ⊢ a ↠ b) :
    E[Γ] ⊩ b : .ind η s ls ps is := by
  have .intro hr ha := ha
  obtain ⟨_, _, _, _, rfl⟩ := hr.ind_inv hz
  exact .intro hr ⟨(hh.here hE hΓ ha.typed).defeq.right, ha.rel.heads hh⟩

section

variable (w : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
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

theorem ComputableSubst.recrAt {t : Fin ι.nsorts} {js : Fin (ι.nindices t) → Expr ζ ℓ n}
    (hj : ∀ i, let D := (E.get η).block
      E[Γ] ⊩ js i : D.indexType ls t ps js i)
    (hb : E[Γ] ⊩ b : .ind η t ls ps js) :
    ComputableSubst E ((E.get η).block.recrTele η t ls u) Γ
      (Inductive.recrSubst ps ms cs js b) := by
  have ⟨hp, hm, hc, _, _⟩ := w.recrArgs
  exact ⟨w.target, Inductive.forall_recrSubst (motive := fun _ a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (ms₂ := ms) (mins₂ := cs) (is₂ := js) (maj₂ := b) hp hm hc hj hb⟩

theorem ComputableSubst.recrMapAt {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    {t : Fin ι.nsorts} {js : Fin (ι.nindices t) → Expr ζ ℓ m} {b : Expr ζ ℓ m}
    (hσ : Embedding E Γ Δ σ)
    (hj : ∀ i, let D := (E.get η).block
      E[Δ] ⊩ js i : D.indexType ls t (fun p => (ps p).subst σ) js i)
    (hb : E[Δ] ⊩ b : .ind η t ls (fun p => (ps p).subst σ) js) :
    ComputableSubst E ((E.get η).block.recrTele η t ls u) Δ
      (Inductive.recrSubst (fun p => (ps p).subst σ) (fun s => (ms s).subst σ)
        (fun s c => (cs s c).subst σ) js b) := by
  have w := w.map hσ
  rw [Inductive.recrSubst_comp] at w
  exact w.recrAt hj hb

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

theorem Computable.recrOfHeads
    (hl : (E.get η).block.LargeElim) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hh : E[Γ] ⊢ a ↠ b)
    (h : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
      (Inductive.recrSubst ps ms cs is b) →
      E[Γ] ⊩ .recr η s ls u ps ms cs is b : Inductive.motiveResult (ms s) is b) :
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  have hΓ := w.target
  have ⟨hp, hm, hc, hj, ha⟩ := w.recrArgs
  have he := h (w.recrAt hj (ha.heads hE hΓ hz hh))
  exact (he.expandRecr hE hΓ hl hz (fun p => (hp p).typed) (fun t => (hm t).typed)
    (fun t c => (hc t c).typed) (fun i => (hj i).typed) hh ha.typed).conv hE hΓ
    (w.recrResult hE) (w.recrTyped hE (.inl hl))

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

variable {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem Computable.recrCtor (hE : EnvWF E)
    (w : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
      (Inductive.recrSubst ps ms cs is (.ctor η s c ls qs fs rs)))
    (hq : ∀ p, E[Γ] ⊢ ps p ≡ qs p : (E.get η).block.paramType ls ps p)
    (hl : (E.get η).block.LargeElim) (hz : (E.get η).block.level{ls} ≠ .zero)
    (ht : DataType E Γ ((E.get η).block.caseFnType η ls ps ms s c))
    (hf : ∀ f, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ fs f : C.ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ rs r : C.recursiveFieldExpr η ls ps fs r)
    (hih : ∀ r, let D := (E.get η).block
      let C := D.ctors s c
      E[Γ] ⊩ D.iotaIHs η ls u ps ms cs s c fs rs r : C.ihTypeWith ls ms ps fs rs r) :
    let a := Expr.ctor η s c ls qs fs rs
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  have hΓ := w.target
  have hI := (hE.entryWF η).block
  have ⟨hp, hm, hc, _, ha⟩ := w.recrArgs
  have hb := Computable.iotaRhs (u := u) (cs := cs) hE hΓ ht (hc s c) hf hr hih
  have hf := fun f => (hf f).typed
  have hr := fun r => (hr r).typed
  have eq := Defeq.ctor_congr (s := s) (c := c) hI hq hf hr
  have et := Defeq.uniqTy hE hΓ ha.typed eq.right
  have ⟨_, _, ei⟩ := et.ind_inj hE hΓ
  have he := iota hΓ hI hl (fun p => (hp p).typed) (fun t => (hm t).typed)
    (fun t j => (hc t j).typed) hf hr ei (et.symm.conv eq.symm)
  exact (hb.conv hE hΓ (w.recrResult hE) he.right).expand (.iota hz) he

theorem Computable.recrRecordProjections (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hc : IndFormation E ℓ (η.map pre.sigs)) (hu : u ≠ .zero)
    (h : (E.get (η.map pre.sigs)).block.IsStructure s c)
    (w : let ρ := Inductive.recrSubst ps ms cs h.indices a
      ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ ρ)
    (hw : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero → E[Γ] ⊢ a whne)
    (hg : ∀ f, E[Γ] ⊩ h.projTerm (η.map pre.sigs) ls ps f a :
      h.projType (η.map pre.sigs) ls ps f a) :
    let A := Inductive.motiveResult (ms s) h.indices a
    let b := Expr.recr (η.map pre.sigs) s ls u ps ms cs h.indices a
    E[Γ] ⊩ b : A := by
  let η' := η.map pre.sigs
  let fs := fun f => h.projTerm η' ls ps f a
  have hΓ := w.target
  have hI := (hE.entryWF η').block
  have ⟨hp, hm, hcs, _, ha⟩ := w.recrArgs
  have ep := fun p => (hp p).typed
  have hf := hg
  simp only [Inductive.IsStructure.projType_eq] at hf
  by_cases hpj : ∃ f, Expr.recr η' s ls u ps ms cs h.indices a = fs f
  · have ⟨f, hpj⟩ := hpj
    have hb : E[Γ] ⊩ fs f : _ := hg f
    rw [← hpj] at hb
    exact hb.conv hE hΓ (w.recrResult hE) (w.recrTyped hE (.inl h.largeElim))
  have hb := Computable.iotaRhs (u := u) (cs := cs)
    (rs := h.recursive) hE hΓ (he.caseFnAt hE h₀ η s c hc hu w) (hcs s c) hf
    h.no_recursive.elim h.no_recursive.elim
  have hη := Defeq.etaStruct h ep ha.typed (h.rebuildTerm_hasType hI h.indices hΓ ep ha.typed)
  have heq := iota hΓ hI h.largeElim ep (fun t => (hm t).typed)
    (fun t j => (hcs t j).typed) (fun f => (hf f).typed) h.no_recursive.elim h.no_indices.elim
    hη.symm
  refine (hb.conv hE hΓ (w.recrResult hE) heq.right).expand ?_ heq
  by_cases hz : (E.get η').block.level{ls} = .zero
  · exact .proofStruct h hz
  exact .eta h hz (hw hz) fun f e => hpj ⟨f, e⟩

theorem Computable.recrSingleton
    (hE : EnvWF E) (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hd : IndFormation E ℓ (η.map pre.sigs))
    (hl : (E.get (η.map pre.sigs)).block.LargeElim) (hu : u ≠ .zero)
    (w : ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a))
    (hz : (E.get (η.map pre.sigs)).block.level{ls} = .zero)
    (h : SingletonCase (E := E) (η.map pre.sigs) (s := s) c) :
    E[Γ] ⊩ .recr (η.map pre.sigs) s ls u ps ms cs is a :
      Inductive.motiveResult (ms s) is a := by
  have hI := (hE.entryWF (η.map pre.sigs)).block
  have ⟨hp, hm, hc, hi, ha⟩ := w.recrArgs
  have hj := he.target h₀ η ls s c (fs := h.fields.elim) w.target hp h.fields.elim
  choose xs hi' using fun i => (hi i).reify hE w.target
  choose ys hj' using fun i => (hj i).reify hE w.target
  by_cases hs : xs = ys
  · subst ys
    have ht := he.caseFnAt hE h₀ η s c hd hu w
    have he := transport (s := s) (c := c) (rs := h.recursive.elim) w.target hI hl hz
      (fun p => (hp p).typed) (fun t => (hm t).typed) (fun t j => (hc t j).typed)
      (fun i => (hi' i).represents hE w.target)
      (fun i => (hj' i).represents hE w.target)
      ha.typed h.fields.elim h.recursive.elim
    have hb := Computable.iotaRhs (u := u) (cs := cs) (fs := h.fields.elim) (rs := h.recursive.elim)
      hE w.target ht (hc s c) h.fields.elim h.recursive.elim h.recursive.elim
    exact (hb.conv hE w.target (w.recrResult hE) he.right).expand (.transport hz h hi' hj' rfl) he
  refine .recrNeutral w hE hu hl ?_ (.mismatch hz h hi' hj' rfl hs)
  intro j
  rw [h.unique j]
  exact h.nonstruct

theorem Computable.recrProof (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hc : IndFormation E ℓ (η.map pre.sigs))
    (hl : (E.get (η.map pre.sigs)).block.LargeElim) (hu : u ≠ .zero)
    (w : ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a))
    (hz : (E.get (η.map pre.sigs)).block.level{ls} = .zero) :
    E[Γ] ⊩ .recr (η.map pre.sigs) s ls u ps ms cs is a :
      Inductive.motiveResult (ms s) is a := by
  rcases proofCases hl hz s with h | ⟨c, h⟩ | ⟨_, c, h⟩
  · exact .recrEmpty w hE hu hl hz h
  · obtain rfl := h.indices_eq is
    have ⟨hp, _, _, _, ha⟩ := w.recrArgs
    refine .recrRecordProjections hE h₀ he η hc hu h w (fun hn => (hn hz).elim) ?_
    refine he.projections h₀ η h w.target hp ?_
    intro f t ht
    have hs := h.largeElim.subsingleton (ls := ls) (ν := fun _ => 0) (by simp [hz])
    simp only [hs.field_zero hz] at ht
    exact .of_proof hE w.target ht (h.projTerm_hasType (hE.entryWF _).block f w.target
      (fun p => (hp p).typed) ha.typed)
  · exact .recrSingleton hE h₀ he η hc hl hu w hz h

end Metalean.Normalisation

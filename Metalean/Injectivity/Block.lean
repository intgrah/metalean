/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Judgment

import Metalean.Meta.Judgement
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public noncomputable section

namespace Metalean

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}

def Interprets (Δ : Ctx ζ ℓ 0 n) (pre : Env.Prefix E₀ E) : Prop :=
  ∀ {m} {Γ : Ctx ζ₀ ℓ 0 m} {a b A : Expr ζ₀ ℓ m}, E₀[Γ] ⊢ a ≡ b : A →
    Judgment E Δ (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs)

theorem Interprets.context {pre : Env.Prefix E₀ E} (j : Interprets Δ pre)
    {m} {Γ : Ctx ζ₀ ℓ 0 m} (h : E₀[Γ] ⊢ ok) :
    Context E Δ (Γ.map pre.sigs) :=
  Tele.Forall.map _ (fun _ _ ⟨u, ht⟩ => ⟨u, j ht⟩) h

mutual

judgement Block (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) : {ι : IndSig} → Inductive ζ ι → Prop where

  ∀ ls : Fin ι.nlevels → Level ℓ, Context E Δ I.params{ls}
  ∀ (ls : Fin ι.nlevels → Level ℓ) i, Context E Δ (I.params{ls} ++ (I.inputs i){ls})
  ∀ (ls : Fin ι.nlevels → Level ℓ) s, Context E Δ (I.params{ls} ++ (I.indices s){ls})
  ∀ (ls : Fin ι.nlevels → Level ℓ) s c i,
    let C := I.ctors s c
    Judgment E Δ (I.params ++ C.ordinaryTele){ls} (C.targetIndices i){ls} (C.targetIndices i){ls}
      (I.indexType ls s (Subst.wkN _) C.targetIndices{ls} i)
  ∀ (ls : Fin ι.nlevels → Level ℓ) s c, Context E Δ (I.params ++ (I.ctors s c).ordinaryTele){ls}
  ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nrecFields),
    FieldJudgment E Δ I ls (I.params ++ (I.ctors s c).ordinaryTele){ls}
      (Subst.wkN _) ((I.ctors s c).recursive f){ls}
  ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nfields),
    let C := I.ctors s c
    let F := C.ordinary f
    let Θ := (I.params ++ C.ordinaryTeleAux f.val f.isLt.le){ls}
    Context E Δ Θ ∧ Judgment E Δ Θ F.type{ls} F.type{ls} (.sort F.level{ls})
  ──────────────────── intro {ι} {I : Inductive ζ ι}
  Block E Δ I

judgement FieldJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) :
    {ι : IndSig} → Inductive ζ ι → (Fin ι.nlevels → Level ℓ) →
    {m : Nat} → Ctx ζ ℓ 0 m → Subst ζ ℓ ι.nparams m →
    {d : FieldSig ι.toIndArity} → RecField ζ ℓ m d → Prop where

  Judgment E Δ Γ t t (.sort u)
  ──────────────────── const {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps t u}
  FieldJudgment E Δ I ls Γ ps (.const t u)

  Judgment E Δ Γ t t (.sort u)
  FieldJudgment E Δ I ls (Γ.snoc t) (ps.comp Subst.wk) b
  ──────────────────── pi {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m}
    {ps : Subst ζ ℓ ι.nparams m} {d : FieldSig ι.toIndArity} {t u} {b : RecField ζ ℓ (m + 1) d}
  FieldJudgment E Δ I ls Γ ps (.pi t u b)

  ∀ i, Judgment E Δ Γ (is i) (is i) (I.indexType ls t ps is i)
  ──────────────────── leaf {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps}
    {t : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices t) m}
  FieldJudgment E Δ I ls Γ ps (.leaf is)

  ∀ j, Judgment E Δ Γ (xs j) (xs j) (I.inputType ls ps i xs j)
  ──────────────────── input {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps}
    {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) m}
  FieldJudgment E Δ I ls Γ ps (.input xs)

  Block E Δ (E.get η).block
  ∀ p, Judgment E Δ Γ (qs p) (qs p) ((E.get η).block.paramType us qs p)
  ∀ i, FieldJudgment E Δ I ls (Γ ++ (E.get η).block.inputTele us qs i)
    (ps.comp (Subst.wkN _)) (args i)
  ∀ i, (args i).level E I ls = ((E.get η).block.inputLevels i){us}
  ∀ i, Judgment E Δ Γ (is i) (is i) ((E.get η).block.indexType us t qs is i)
  ──────────────────── nested {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m}
    {ps : Subst ζ ℓ ι.nparams m} {κ : IndArity} {fields} {t : Fin κ.nsorts}
    {η : Head ζ (.inductive ⟨κ, fields⟩)} {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → RecField ζ ℓ (m + κ.arity i) (ds i)}
    {us qs} {is : Subst ζ ℓ (κ.nindices t) m}
  FieldJudgment E Δ I ls Γ ps (.nested η us qs args is)

end

variable {ι : IndSig}

theorem FieldJudgment.ofMap {I : Inductive ζ₀ ι} {pre : Env.Prefix E₀ E}
    {m : Nat} {Γ : Ctx ζ₀ ι.nlevels 0 m} {ps : Subst ζ₀ ι.nlevels ι.nparams m}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ₀ ι.nlevels m d}
    (j : Interprets Δ pre)
    (blocks : ∀ {κ} (η : Head ζ₀ (.inductive κ)), Block E Δ (E.get (η.map pre.sigs)).block)
    (ls : Fin ι.nlevels → Level ℓ) (h : RecFieldWF E₀ I Γ ps fd) :
    FieldJudgment E Δ (I.map pre.sigs) ls (Γ{ls}.map pre.sigs) (Subst.map pre.sigs ps{ls})
      (fd{ls}.map pre.sigs) := by
  have hcomp {r s k : Nat} (ρ : Subst ζ₀ ι.nlevels r s) (σ : Subst ζ₀ ι.nlevels s k) :
      Subst.map pre.sigs (ρ.comp σ){ls} =
        (Subst.map pre.sigs ρ{ls}).comp (Subst.map pre.sigs σ{ls}) := by
    funext i
    simp [Subst.comp, Subst.map]
  induction h with
  | const ht => exact .const (j (ht.instLevel ls))
  | pi ht _ ih =>
    rw [hcomp] at ih
    exact .pi (j (ht.instLevel ls)) ih
  | leaf hi =>
    exact .leaf fun i => by simpa [-Expr.map_instL] using! j ((hi i).instLevel ls)
  | input hx =>
    exact .input fun i => by simpa [Subst.map, -Expr.map_instL] using j ((hx i).instLevel ls)
  | @nested m Γ ps κ fields t η ds args vs qs is hp _ hl hi ih =>
    exact .nested (blocks η) (fun p => by
      simpa [Env.get_map, -Expr.map_instL] using! j ((hp p).instLevel ls))
      (fun i => by
        have h := ih i
        rw [Ctx.instL_append, Inductive.inputTele_instL, hcomp] at h
        simpa [Env.get_map, -RecField.map_instL] using! h)
      (fun i => by
        have h := congrArg (fun u : Level ι.nlevels => u{ls}) (hl i)
        simpa [Env.get_map pre, -RecField.map_instL] using! h)
      (fun i => by simpa [Env.get_map, -Expr.map_instL] using! j ((hi i).instLevel ls))

theorem Block.ofMap {I : Inductive ζ₀ ι} {pre : Env.Prefix E₀ E}
    (j : Interprets Δ pre)
    (blocks : ∀ {κ} (η : Head ζ₀ (.inductive κ)), Block E Δ (E.get (η.map pre.sigs)).block)
    (h : InductiveWF E₀ I) : Block E Δ (I.map pre.sigs) := by
  have hp := h.params.ctxWF
  exact .intro (fun ls => by simpa [Inductive.map] using j.context (hp.instLevel ls))
    (fun ls i => by
      simpa [Inductive.map] using j.context (((h.inputs i).appendCtxWF hp).instLevel ls))
    (fun ls s => by
      simpa [Inductive.map] using j.context (((h.indices s).appendCtxWF hp).instLevel ls))
    (fun ls s c i => by
      simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele, Field.map, Subst.wkN] using!
        j ((((h.ctors s c).targetIndices i).instLevel ls)))
    (fun ls s c => by
      have hw := ((h.ctors s c).ordinaryTeleAux _ le_rfl).appendCtxWF hp
      simpa [Inductive.map, Ctor.map, Field.map] using j.context (hw.instLevel ls))
    (fun {s c} ls f => by
      simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele, Field.map] using
        FieldJudgment.ofMap j blocks ls ((h.ctors s c).recursive f))
    (fun {s c} ls f => by
      have hc := h.ctors s c
      have hw := ((hc.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hp).instLevel ls
      simpa [Inductive.map, Ctor.map, Field.map] using
        And.intro (j.context hw) (j ((hc.ordinary f).typeExact.instLevel ls)))

end Metalean

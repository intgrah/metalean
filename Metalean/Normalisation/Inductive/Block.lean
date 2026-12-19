/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Telescope
public import Metalean.Typing.Env

import Metalean.Meta.Judgement
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs}

mutual

judgement ValidBlock (E : Env ζ) (ℓ : Nat) : {ι : IndSig} → Inductive ζ ι → Prop where

  ∀ ls : Fin ι.nlevels → Level ℓ, E[I.params{ls}] ⊨ ok
  ∀ (ls : Fin ι.nlevels → Level ℓ) i, E[I.params{ls} ++ (I.inputs i){ls}] ⊨ ok
  ∀ (ls : Fin ι.nlevels → Level ℓ) s, E[(I.argTele s){ls}] ⊨ ok
  ∀ (ls : Fin ι.nlevels → Level ℓ) s c i,
    let C := I.ctors s c
    E[(I.params ++ C.ordinaryTele){ls}] ⊨ (C.targetIndices i){ls} :
      I.indexType ls s (Subst.wkN _) C.targetIndices{ls} i
  ∀ (ls : Fin ι.nlevels → Level ℓ) s c, E[(I.params ++ (I.ctors s c).ordinaryTele){ls}] ⊨ ok
  ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nrecFields),
    ValidField E ℓ I ls (I.params ++ (I.ctors s c).ordinaryTele){ls}
      (Subst.wkN _) ((I.ctors s c).recursive f){ls}
  ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nfields),
    let C := I.ctors s c
    let F := C.ordinary f
    E[(I.params ++ C.ordinaryTeleAux f.val f.isLt.le){ls}] ⊨ F.type{ls} : .sort F.level{ls}
  ──────────────────── intro {ι} {I : Inductive ζ ι}
  ValidBlock E ℓ I

judgement ValidField (E : Env ζ) (ℓ : Nat) :
    {ι : IndSig} → Inductive ζ ι → (Fin ι.nlevels → Level ℓ) →
    {m : Nat} → Ctx ζ ℓ 0 m → Subst ζ ℓ ι.nparams m →
    {d : FieldSig ι.toIndArity} → RecField ζ ℓ m d → Prop where

  E[Γ] ⊨ t : .sort u
  ──────────────────── const {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps t u}
  ValidField E ℓ I ls Γ ps (.const t u)

  E[Γ] ⊨ t : .sort u
  ValidField E ℓ I ls (Γ.snoc t) (ps.comp Subst.wk) b
  ──────────────────── pi {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m}
    {ps : Subst ζ ℓ ι.nparams m} {d : FieldSig ι.toIndArity} {t u} {b : RecField ζ ℓ (m + 1) d}
  ValidField E ℓ I ls Γ ps (.pi t u b)

  ∀ i, E[Γ] ⊨ is i : I.indexType ls s ps is i
  ──────────────────── leaf {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
  ValidField E ℓ I ls Γ ps (.leaf is)

  ∀ j, E[Γ] ⊨ xs j : I.inputType ls ps i xs j
  ──────────────────── input {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps}
    {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) m}
  ValidField E ℓ I ls Γ ps (.input xs)

  ValidBlock E ℓ (E.get η).block
  ∀ p, E[Γ] ⊨ qs p : (E.get η).block.paramType us qs p
  ∀ i, ValidField E ℓ I ls (Γ ++ (E.get η).block.inputTele us qs i)
    (ps.comp (Subst.wkN _)) (args i)
  ∀ i, (args i).level E I ls = ((E.get η).block.inputLevels i){us}
  ∀ i, E[Γ] ⊨ is i : (E.get η).block.indexType us t qs is i
  ──────────────────── nested {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m}
    {ps : Subst ζ ℓ ι.nparams m} {κ : IndArity} {fields} {t : Fin κ.nsorts}
    {η : Head ζ (.inductive ⟨κ, fields⟩)} {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → RecField ζ ℓ (m + κ.arity i) (ds i)}
    {us qs} {is : Subst ζ ℓ (κ.nindices t) m}
  ValidField E ℓ I ls Γ ps (.nested η us qs args is)

end

variable {ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat} {ι : IndSig}
  {pre : Env.Prefix E₀ E} {Γ : Ctx ζ₀ ℓ 0 n}

structure ValidPrefix (ℓ : Nat) (pre : Env.Prefix E₀ E) : Prop where
  valid : ∀ {n} {Γ : Ctx ζ₀ ℓ 0 n} {a A}, E₀[Γ] ⊢ ok → E₀[Γ] ⊢ a : A →
    E[Γ.map pre.sigs] ⊨ a.map pre.sigs : A.map pre.sigs
  block : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)), ValidBlock E ℓ (E.get (η.map pre.sigs)).block

theorem ValidPrefix.ctx (h : ValidPrefix ℓ pre) (hΓ : E₀[Γ] ⊢ ok) :
    E[Γ.map pre.sigs] ⊨ ok := by
  unfold ValidCtx Ctx.map
  refine Tele.Forall.map _ ?_ hΓ
  exact fun hΓ _ ⟨u, ha⟩ => ⟨u, h.valid hΓ ha⟩

theorem ValidField.ofMap {I : Inductive ζ₀ ι}
    {m : Nat} {Γ : Ctx ζ₀ ι.nlevels 0 m} {ps : Subst ζ₀ ι.nlevels ι.nparams m}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ₀ ι.nlevels m d}
    (j : ValidPrefix ℓ pre) (hE : EnvWF E₀) (hΓ : E₀[Γ] ⊢ ok)
    (ls : Fin ι.nlevels → Level ℓ) (h : RecFieldWF E₀ I Γ ps fd) :
    ValidField E ℓ (I.map pre.sigs) ls (Γ{ls}.map pre.sigs) (Subst.map pre.sigs ps{ls})
      (fd{ls}.map pre.sigs) := by
  have hcomp {r s k : Nat} (ρ : Subst ζ₀ ι.nlevels r s) (σ : Subst ζ₀ ι.nlevels s k) :
      Subst.map pre.sigs (ρ.comp σ){ls} =
        (Subst.map pre.sigs ρ{ls}).comp (Subst.map pre.sigs σ{ls}) := by
    funext i
    simp [Subst.comp, Subst.map]
  induction h with
  | const ht => exact .const (j.valid (hΓ.instLevel ls) (ht.instLevel ls))
  | pi ht _ ih =>
    have hb := ih (.snoc hΓ ⟨_, ht⟩)
    rw [hcomp] at hb
    exact .pi (j.valid (hΓ.instLevel ls) (ht.instLevel ls)) hb
  | leaf hi =>
    exact .leaf fun i => by simpa [-Expr.map_instL] using! j.valid (hΓ.instLevel ls) ((hi i).instLevel ls)
  | input hx =>
    exact .input fun i => by simpa [Subst.map, -Expr.map_instL] using j.valid (hΓ.instLevel ls) ((hx i).instLevel ls)
  | @nested m Γ ps κ fields t η ds args us qs is hp _ hl hi ih =>
    have hB := (hE.entryWF η).block
    exact .nested (j.block η)
      (fun p => by simpa [Env.get_map, -Expr.map_instL] using! j.valid (hΓ.instLevel ls) ((hp p).instLevel ls))
      (fun i => by
        have h := ih i ((hB.inputTele i hp).appendCtxWF hΓ)
        rw [Ctx.instL_append, Inductive.inputTele_instL, hcomp] at h
        simpa [Env.get_map, -RecField.map_instL] using! h)
      (fun i => by
        have h := congrArg (fun u : Level ι.nlevels => u{ls}) (hl i)
        simpa [Env.get_map pre, -RecField.map_instL] using! h)
      (fun i => by simpa [Env.get_map, -Expr.map_instL] using! j.valid (hΓ.instLevel ls) ((hi i).instLevel ls))

theorem ValidBlock.ofMap {I : Inductive ζ₀ ι}
    (j : ValidPrefix ℓ pre) (hE : EnvWF E₀) (h : InductiveWF E₀ I) :
    ValidBlock E ℓ (I.map pre.sigs) := by
  have hp := h.params.ctxWF
  have hw s c := (h.ctors s c).ordinaryCtx h
  exact .intro
    (fun ls => by simpa [Inductive.map] using j.ctx (hp.instLevel ls))
    (fun ls i => by
      simpa [Inductive.map] using j.ctx (((h.inputs i).appendCtxWF hp).instLevel ls))
    (fun ls s => by
      simpa [Inductive.argTele, Inductive.map] using j.ctx (((h.indices s).appendCtxWF hp).instLevel ls))
    (fun ls s c i => by
      simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele, Field.map, Subst.wkN] using!
        j.valid ((hw s c).instLevel ls) (((h.ctors s c).targetIndices i).instLevel ls))
    (fun ls s c => by
      simpa [Inductive.map, Ctor.map, Field.map] using j.ctx ((hw s c).instLevel ls))
    (fun {s c} ls f => by
      simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele, Field.map] using
        ValidField.ofMap j hE (hw s c) ls ((h.ctors s c).recursive f))
    (fun {s c} ls f => by
      have hc := h.ctors s c
      have hΓ := ((hc.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hp).instLevel ls
      simpa [Inductive.map, Ctor.map, Field.map] using j.valid hΓ ((hc.ordinary f).typeExact.instLevel ls))

end Metalean.Normalisation

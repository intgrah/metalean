/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env

import Metalean.Meta.Judgement
import Metalean.Meta.Projections

@[expose] public section

namespace Metalean.Interpretation

variable {ζ : Sigs} {ℓ : Nat}

abbrev Typing (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Prop

/-- Each declaration has a sort under `T` in the preceding context. -/
def Context (T : Typing ζ ℓ) {n} (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Γ.Forall fun Δ A => ∃ u, T Δ A (.sort u)

mutual

/--
At every universe instantiation, the block's telescopes, constructor fields and target
indices satisfy the typing judgement `T`.
-/
judgement Block (E : Env ζ) (T : Typing ζ ℓ) : {ι : IndSig} → Inductive ζ ι → Prop where

  ∀ ls : Fin ι.nlevels → Level ℓ, Context T I.params{ls}
  ∀ (ls : Fin ι.nlevels → Level ℓ) i, Context T (I.params{ls} ++ (I.inputs i){ls})
  ∀ (ls : Fin ι.nlevels → Level ℓ) s, Context T (I.argTele s){ls}
  ∀ (ls : Fin ι.nlevels → Level ℓ) s c i,
    let C := I.ctors s c
    T (I.params ++ C.ordinaryTele){ls} (C.targetIndices i){ls}
      (I.indexType ls s (Subst.wkN _) C.targetIndices{ls} i)
  ∀ (ls : Fin ι.nlevels → Level ℓ) s c, Context T (I.params ++ (I.ctors s c).ordinaryTele){ls}
  ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nposFields),
    FieldJudgment E T I ls (I.params ++ (I.ctors s c).ordinaryTele){ls}
      (Subst.wkN _) ((I.ctors s c).positive f){ls}
  ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nfields),
    let C := I.ctors s c
    let F := C.ordinary f
    let Θ := (I.params ++ C.ordinaryTeleAux f.val){ls}
    Context T Θ ∧ T Θ F.type{ls} (.sort F.level{ls})
  ──────────────────── intro {ι} {I : Inductive ζ ι}
  Block E T I

/-- The positive field is well formed with its typing premises interpreted by `T`. -/
judgement FieldJudgment (E : Env ζ) (T : Typing ζ ℓ) :
    {ι : IndSig} → Inductive ζ ι → (Fin ι.nlevels → Level ℓ) →
    {m : Nat} → Ctx ζ ℓ 0 m → Subst ζ ℓ ι.nparams m →
    {d : FieldSig ι.toIndArity} → PosField ζ ℓ m d → Prop where

  T Γ t (.sort u)
  ──────────────────── const {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps t u}
  FieldJudgment E T I ls Γ ps (.const t u)

  T Γ t (.sort u)
  FieldJudgment E T I ls (Γ.snoc t) (ps.comp Subst.wk) b
  ──────────────────── pi {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m}
    {ps : Subst ζ ℓ ι.nparams m} {d : FieldSig ι.toIndArity} {t u} {b : PosField ζ ℓ (m + 1) d}
  FieldJudgment E T I ls Γ ps (.pi t u b)

  ∀ i, T Γ (is i) (I.indexType ls s ps is i)
  ──────────────────── leaf {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
  FieldJudgment E T I ls Γ ps (.leaf is)

  ∀ j, T Γ (xs j) (I.inputType ls ps i xs j)
  ──────────────────── input {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m} {ps}
    {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) m}
  FieldJudgment E T I ls Γ ps (.input xs)

  Block E T (E.get η).block
  ∀ p, T Γ (qs p) ((E.get η).block.paramType us qs p)
  ∀ i, FieldJudgment E T I ls (Γ ++ (E.get η).block.inputTele us qs i)
    (ps.comp (Subst.wkN _)) (args i)
  ∀ i, (args i).level E I ls = ((E.get η).block.inputLevels i){us}
  ∀ i, T Γ (is i) ((E.get η).block.indexType us t qs is i)
  ──────────────────── nested {ι} {I : Inductive ζ ι} {ls m} {Γ : Ctx ζ ℓ 0 m}
    {ps : Subst ζ ℓ ι.nparams m} {κ : IndArity} {fields} {t : Fin κ.nsorts}
    {η : Head ζ (.inductive ⟨κ, fields⟩)} {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (m + κ.arity i) (ds i)}
    {us qs} {is : Subst ζ ℓ (κ.nindices t) m}
  FieldJudgment E T I ls Γ ps (.nested η us qs args is)

end

variable {ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {n : Nat} {ι : IndSig}
  {T : Typing ζ ℓ} {pre : Env.Prefix E₀ E} {Γ : Ctx ζ₀ ℓ 0 n}

generate_projections Block params inputs indices targets ordinary positive field

/--
Typing judgements in well-formed contexts and inductive blocks of the prefix
remain valid under `T` in the larger environment.
-/
structure Prefix (T : Typing ζ ℓ) (pre : Env.Prefix E₀ E) : Prop where
  valid : ∀ {n} {Γ : Ctx ζ₀ ℓ 0 n} {a A}, E₀[Γ] ⊢ ok → E₀[Γ] ⊢ a : A →
    T (Γ.map pre.sigs) (a.map pre.sigs) (A.map pre.sigs)
  block : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)), Block E T (E.get (η.map pre.sigs)).block

theorem Prefix.ctx (h : Prefix T pre) (hΓ : E₀[Γ] ⊢ ok) :
    Context T (Γ.map pre.sigs) :=
  Tele.Forall.map _ (fun hΓ _ ⟨u, ha⟩ => ⟨u, h.valid hΓ ha⟩) hΓ

theorem FieldJudgment.ofMap {I : Inductive ζ₀ ι}
    {m : Nat} {Γ : Ctx ζ₀ ι.nlevels 0 m} {ps : Subst ζ₀ ι.nlevels ι.nparams m}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ₀ ι.nlevels m d}
    (j : Prefix T pre) (hE : E₀ ⊢ ok) (hΓ : E₀[Γ] ⊢ ok)
    (ls : Fin ι.nlevels → Level ℓ) (h : E₀[Γ] ⊢[I; ps] fd pos) :
    FieldJudgment E T (I.map pre.sigs) ls (Γ{ls}.map pre.sigs) (Subst.map pre.sigs ps{ls})
      (fd{ls}.map pre.sigs) := by
  induction h with
  | const ht => exact .const (j.valid (hΓ.instLevel ls) (ht.instLevel ls))
  | pi ht _ ih =>
    exact .pi (j.valid (hΓ.instLevel ls) (ht.instLevel ls))
      (by simpa [← PosField.inst_eq] using ih (.snoc hΓ ⟨_, ht⟩))
  | leaf hi =>
    exact .leaf fun i => by
      simpa [-Expr.map_instL] using! j.valid (hΓ.instLevel ls) ((hi i).instLevel ls)
  | input hx =>
    exact .input fun i => by
      simpa [Subst.map, -Expr.map_instL] using j.valid (hΓ.instLevel ls) ((hx i).instLevel ls)
  | @nested m Γ ps κ fields t η ds args us qs is hp _ hl hi ih =>
    have hB := (hE.entryWF η).block
    exact .nested (j.block η)
      (fun p => by
        simpa [Env.get_map pre, -Expr.map_instL] using!
          j.valid (hΓ.instLevel ls) ((hp p).instLevel ls))
      (fun i => by
        have h := ih i ((hB.inputTele i hp).appendCtxWF hΓ)
        rw [Ctx.instL_append, Inductive.inputTele_instL] at h
        simpa [Env.get_map pre, ← PosField.inst_eq] using h)
      (fun i => by
        have h := congrArg (fun u : Level ι.nlevels => u{ls}) (hl i)
        simpa [Env.get_map pre, PosField.level_map pre, -PosField.map_instL] using! h)
      (fun i => by
        simpa [Env.get_map pre, -Expr.map_instL] using!
          j.valid (hΓ.instLevel ls) ((hi i).instLevel ls))

theorem Block.ofMap {I : Inductive ζ₀ ι}
    (j : Prefix T pre) (hE : E₀ ⊢ ok) (h : InductiveWF E₀ I) :
    Block E T (I.map pre.sigs) :=
  have hp := h.params.ctxWF
  have hw s c := (h.ctors s c).ordinaryCtx h
  ⟨fun ls => by simpa [Inductive.map] using j.ctx (hp.instLevel ls),
    fun ls i => by
      simpa [Inductive.map] using j.ctx (((h.inputs i).appendCtxWF hp).instLevel ls),
    fun ls s => by
      simpa [Inductive.argTele, Inductive.map] using
        j.ctx (((h.indices s).appendCtxWF hp).instLevel ls),
    fun ls s c i => by
      simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele, Field.map, Subst.wkN] using!
        j.valid ((hw s c).instLevel ls) (((h.ctors s c).targetIndices i).instLevel ls),
    fun ls s c => by
      simpa [Inductive.map, Ctor.map, Field.map] using j.ctx ((hw s c).instLevel ls),
    fun {s c} ls f => by
      simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele, Field.map] using
        FieldJudgment.ofMap j hE (hw s c) ls ((h.ctors s c).positive f),
    fun {s c} ls f => by
      have hc := h.ctors s c
      have hΓ := ((hc.ordinaryTeleAux f.val).appendCtxWF hp).instLevel ls
      constructor
      · simpa [Inductive.map, Ctor.map, Field.map] using j.ctx hΓ
      simpa [Inductive.map, Ctor.map, Field.map] using
        j.valid hΓ ((hc.ordinary f).typeExact.instLevel ls)⟩

/-- Every strict prefix of `E₀` satisfies the prefix judgement for `T` in `E`. -/
structure Earlier (T : Typing ζ ℓ) (pre : Env.Prefix E₀ E) : Prop where
  valid : ∀ {ζ₁} {E₁ : Env ζ₁} (p : Env.Prefix E₁ E₀), ζ₁.length < ζ₀.length →
    Prefix T (p.trans pre)

namespace Earlier

variable (h : Earlier T pre) (hE : E₀ ⊢ ok)

include h hE

theorem value {k : Nat} (η : Head ζ₀ (.const .def k)) (ls : Fin k → Level ℓ) :
    T .nil (E.get (η.map pre.sigs)).defValue{ls}
      (E.get (η.map pre.sigs)).constType{ls} := by
  have ⟨_, _, p, _, _, hp, he, heq⟩ := hE.def_spec pre η
  rw [heq]
  simpa [Entry.map, Entry.defValue, Entry.constType] using
    (h.valid p hp).valid .nil (he.instLevel ls)

theorem block {ι : IndSig} (η : Head ζ₀ (.inductive ι)) :
    Block E T (E.get (η.map pre.sigs)).block := by
  have ⟨_, _, p, _, hp, hd, heq⟩ := hE.block_spec pre η
  rw [heq]
  exact .ofMap (h.valid p hp) (hE.comap p) hd

end Earlier

theorem Prefix.of_earlier (hE : E ⊢ ok)
    (step : ∀ {ζ₀} {E₀ : Env ζ₀} (pre : Env.Prefix E₀ E),
      E₀ ⊢ ok → Earlier T pre → Prefix T pre) {ζ₀ : Sigs} {E₀ : Env ζ₀} (pre : Env.Prefix E₀ E) :
    Prefix T pre :=
  step pre (hE.comap pre) ⟨fun p _ => of_earlier hE step (p.trans pre)⟩
termination_by ζ₀.length

end Metalean.Interpretation

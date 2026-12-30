/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Recursor.Header
public import Metalean.Typing.Inductive.Interpret

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Typing.Env
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Metalean.Checker.Fast.FRecursor

open Std.WP
open Frontend (Declaration Specialization FieldShape Scope Traversal)

set_option experimental.vcgen true

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {lps lps' : List Lean.Name}
  {n m k j : Nat} {ι : IndSig} {δ : Scope k}
  {us : Param lps'.length → Level lps.length} {ls : Lean.Name → ELevel}
  {τ : Metalean.Subst ζ lps.length k m} {xs : Fin k → EExpr}

theorem specialize_spec {x : EExpr} {e : Expr ζ lps'.length k}
    (h : F.Generates D lps' (reorder δ x) e)
    (hu : ∀ p i, lps'.finIdxOf? p = some i → ReadsLevel lps (ls p) (us i))
    (hx : ∀ i, F.Generates D lps (xs i) (τ i)) :
    F.Generates D lps (specialize ls δ xs x) (e{us}.subst τ) :=
  (h.instLevel ls us hu).subst _ _ (Template.generates_image hx)

theorem specialize_args_spec {ds : List EExpr} {es : Metalean.Subst ζ lps'.length j k}
    (h : F.GeneratesArgs D lps' (ds.map (reorder δ)) es)
    (hu : ∀ p i, lps'.finIdxOf? p = some i → ReadsLevel lps (ls p) (us i))
    (hx : ∀ i, F.Generates D lps (xs i) (τ i)) :
    F.GeneratesArgs D lps (ds.map (specialize ls δ xs)) (Metalean.Subst.comp es{us} τ) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro i
  have ⟨x, he, hg⟩ := h.2 i
  rw [List.getElem?_map] at he
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨_, by simp [hy], specialize_spec hg hu hx⟩

theorem specialize_levels_spec {vs : List ELevel} {ws : Fin j → Level lps'.length}
    (h : ReadsLevels lps' vs ws)
    (hu : ∀ p i, lps'.finIdxOf? p = some i → ReadsLevel lps (ls p) (us i)) :
    ReadsLevels lps (vs.map (fun u => u{ls})) ws{us} := by
  refine ⟨by simpa using h.1, ?_⟩
  intro i
  have ⟨u, he, hr⟩ := h.2 i
  exact ⟨_, by simp [he], hr.instLevel ls us hu⟩

variable {r : Assignment ζ lps.length n} {σ : Metalean.Subst ζ lps.length n m}

theorem Input.Denotes.arguments {d : Input} {a : Lifting ζ lps.length (m + k)}
    {ys : List EExpr} {js : Metalean.Subst ζ lps.length k m}
    (h : d.Denotes F D lps r (σ.comp (.wkN k)) a) (hg : F.GeneratesArgs D lps ys js) :
    (d.subst (arguments m ys)).Denotes F D lps r σ (a.subst (Fin.append Metalean.Subst.id js)) := by
  rcases hg with ⟨rfl, ha⟩
  have hx (i : Fin (m + ys.length)) :
      F.Generates D lps (arguments m ys i) ((Fin.append Metalean.Subst.id js) i) := by
    cases i using Fin.addCases with
    | left i =>
      rw [arguments, Fin.append_left, Fin.append_left]
      exact .bvar i (by simp; omega)
    | right i =>
      rw [arguments, Fin.append_right, Fin.append_right]
      simpa using ha i
  simpa [Metalean.Subst.comp_assoc] using h.subst hx

@[simp] theorem Input.type_subst (d : Input) (xs : Fin k → EExpr) :
    (d.subst xs).type = d.type.subst xs := by
  induction d generalizing k <;> simp [Input.subst, Input.type, Domain.subst, *]

theorem fieldDomain_spec {d : FieldShape ι.toIndArity}
    {fd : PosField ζ lps'.length k d.sig} {p : Parameters} {R : Eliminator ζ lps.length m ι}
    {a : Domain} (hdesc : F.Describes D lps' δ d fd) (hp : p.Denotes F D lps r σ R)
    (hu : ∀ x j, lps'.finIdxOf? x = some j → ReadsLevel lps (ls x) (us j))
    (hx : ∀ i, F.Generates D lps (xs i) (τ i))
    (he : fieldDomain m p ls δ xs d = some a) :
    a.Denotes F D lps ((fd{us}.subst τ).type R.args) := by
  induction hdesc generalizing m p a with
  | const hg =>
    cases he
    exact .raw (specialize_spec hg hu hx)
  | pi hg _ ih =>
    rw [fieldDomain] at he
    have ⟨b, hb, ha⟩ := Option.bind_eq_some_iff.mp he
    cases ha
    exact .pi (specialize_spec hg hu hx)
      (ih (hp.subst (generates_vars m 1)) (Template.generates_under hx 1) hb)
  | leaf hi =>
    cases he
    exact hp.ind (specialize_args_spec hi hu hx)
  | @input _ _ i _ _ hi =>
    have ⟨ds, hd, hds⟩ := hp.inputs
    rw [fieldDomain, hd, List.getElem?_ofFn, dite_eq_left i.isLt] at he
    cases he
    rw [← Input.type_subst]
    exact ((hds i).arguments (specialize_args_spec hi hu hx)).type
  | @nested _ _ _ κ _ _ _ _ _ _ _ _ _ _ hη hl hv hq _ hi ih =>
    rw [fieldDomain] at he
    have ⟨as, has, ha⟩ := Option.bind_eq_some_iff.mp he
    cases ha
    refine .ind hη rfl (specialize_levels_spec ⟨hl, hv⟩ hu) (specialize_args_spec hq hu hx)
      (by simpa [Function.comp_def] using
        Domains.toList_fold (List.ofFn fun i => (κ.arity i, as i)) id)
      ?_ (specialize_args_spec hi hu hx)
    exact fun i => ih i (hp.subst (generates_vars m (κ.arity i)))
      (Template.generates_under hx _) (mapM_some has i)

end

section

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {R : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}

structure FieldWF (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (R : Eliminator ζ ℓ n ι)
    (fd : PosField ζ ℓ n d) : Prop where
  ctx : E[Γ] ⊢ ok
  predicates : PredicatesWF E Γ R
  motives : ∀ s, E[Γ] ⊢ R.motive s : R.motiveType s E
  field : ∃ (m : Nat) (Δ : Ctx ζ ι.nlevels 0 m) (ps : Metalean.Subst ζ ι.nlevels ι.nparams m)
    (σ : Metalean.Subst ζ ℓ m n) (f : PosField ζ ι.nlevels m d),
    E[Δ] ⊢ ok ∧ E[Γ] ⊢ σ ⊣ Δ{R.args.levels} ∧ Metalean.Subst.comp ps{R.args.levels} σ =
      R.args.params ∧ E[Δ] ⊢[(E.get R.args.head).block; ps] f pos ∧
    fd = f{R.args.levels}.subst σ

namespace FieldWF

theorem of (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hp : PredicatesWF E Γ R)
    (hm : ∀ s, E[Γ] ⊢ R.motive s : R.motiveType s E) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    FieldWF E (Γ ++ ((E.get R.args.head).block.ctors s c).ordinaryFieldTele R.args.levels
      R.args.params) (R.subst (.wkN _)) (R.args.posField E s c j) := by
  have hB := (hE.entryWF R.args.head).block
  have hC := hB.ctors s c
  exact ⟨(hC.ordinaryFieldTele hp.params).appendCtxWF hΓ, hp.wkN,
    Defeq.motives_wkN (F₁ := R) (F₂ := R) hm, _, _, _, _, _,
    hC.ordinaryCtx hB, hC.boundOrdinarySubstWF hp.params, by simp, hC.positive j, rfl⟩

theorem pi {t u} {fd : PosField ζ ℓ (n + 1) d}
    (h : FieldWF E Γ R (.pi t u fd)) :
    FieldWF E (Γ.snoc t) (R.subst .wk) fd := by
  have ⟨m, Δ, ps, σ, f, hΔ, hσ, he, hf, hd⟩ := h.field
  cases hf with
  | @pi _ _ _ t₀ u₀ _ b ht hb =>
    cases hd
    let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t₀{R.args.levels}.subst σ)
    have ht' := ht.instLevel R.args.levels
    exact ⟨h.ctx.snoc ⟨_, ht'.substitution hσ⟩, h.predicates.wkN (Θ := Θ),
      Defeq.motives_wkN (Θ := Θ) (F₁ := R) (F₂ := R) h.motives, _, _, _, _, _,
      hΔ.snoc ⟨_, ht⟩, SubstEq.lift ⟨_, ht'⟩ hσ, params_lift he, hb, rfl⟩

variable {κ : IndArity}
  {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) →
    Fin (κ.ctors s c).nposFields → FieldSig κ}
  {t : Fin κ.nsorts} {η : Head ζ (.inductive ⟨κ, fields⟩)}
  {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
  {ls : Fin κ.nlevels → Level ℓ} {ps : Metalean.Subst ζ ℓ κ.nparams n}
  {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
  {is : Metalean.Subst ζ ℓ (κ.nindices t) n}
  (h : FieldWF E Γ R (.nested η ls ps args is))

include h

private theorem arguments (hE : E ⊢ ok) :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    ∀ i : Fin κ.nnestables,
      let Γ' := Γ ++ (E.get η).block.inputTele ls ps i
      let R' := R.subst (.wkN (κ.arity i))
      FieldWF E Γ' R' (args i) ∧
      ∀ e, E[Γ'] ⊢ [R'; args i] e ≡ [R'; args i] e →
        PredicateEq E Γ' ((E.get η).block.inputLevels i){ls}
          ((args i).interpret E R' e) ((args i).interpret E R' e) := by
  have ⟨m, Δ, ps₀, σ, f, hΔ, hσ, he, hf, hd⟩ := h.field
  cases hf with
  | @nested _ _ _ _ _ _ _ _ _ ls₀ qs _ hqs ha hl _ =>
    cases hd
    have hB := (hE.entryWF η).block
    let qs' := Metalean.Subst.comp qs{R.args.levels} σ
    have hp (p) : E[Γ] ⊢ qs' p : (E.get η).block.paramType ls₀{R.args.levels} qs' p := by
      simpa [qs'] using! ((hqs p).instLevel R.args.levels).substitution hσ
    refine ⟨hp, fun i => ?_⟩
    have hΔ' := (hB.inputTele i hqs).appendCtxWF hΔ
    have hΓ' := (hB.inputTele i hp).appendCtxWF h.ctx
    have hσ' := hB.liftInput i hqs hσ
    have hp' := h.predicates.wkN (Θ := (E.get η).block.inputTele ls₀{R.args.levels} qs' i)
    have hm := Defeq.motives_wkN (F₁ := R) (F₂ := R)
      (Θ := (E.get η).block.inputTele ls₀{R.args.levels} qs' i) h.motives
    refine ⟨⟨hΓ', hp', hm, _, _, _, _, _, hΔ', hσ', params_lift he, ha i, rfl⟩, ?_⟩
    intro e hq
    have ⟨hp, _⟩ := (ha i).interpret hq hE rfl hΔ' hΓ'
      (params_lift he) (params_lift he) rfl rfl hp'.params hp'.inputs rfl hm hσ'
    rw [hl i, Level.inst_inst] at hp
    exact hp

theorem nested (hE : E ⊢ ok) (i : Fin κ.nnestables) :
    FieldWF E (Γ ++ (E.get η).block.inputTele ls ps i)
      (R.subst (.wkN (κ.arity i))) (args i) :=
  ((h.arguments hE).2 i).1

theorem ofLiftings (hE : E ⊢ ok) (b : BlockElim ζ ℓ n ⟨κ, fields⟩)
    (es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i))
    (he : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢
      [R.subst (.wkN _); args i] es i ≡ [R.subst (.wkN _); args i] es i) :
    PredicatesWF E Γ (Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (R.subst (.wkN _)) (es i)) b) := by
  cases b
  have ⟨hp, ha⟩ := h.arguments hE
  exact ⟨hp, fun i => (ha i).2 _ (he i)⟩

end FieldWF

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps : List Lean.Name} {n : Nat}

structure Registry (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (Γ : Ctx ζ lps.length 0 n) (b : Elimination ζ lps.length n)
    (ps : List (Nat × Parameters)) (r : Assignment ζ lps.length n) : Prop where
  lookup : ∀ i p, ps.lookup i = some p →
    ∃ (ι : IndSig) (R : Eliminator ζ lps.length n ι),
      r i = some ⟨ι, R⟩ ∧ Header F D E lps Γ b r i p R
  complete : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
    ∃ p, ps.lookup i = some p ∧ Header F D E lps Γ b r i p R
  distinct : ∀ i p, (i, p) ∈ ps → ps.lookup i = some p
  typed : (∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
      (∀ j, E[(Γ ++ (E.get R.args.head).block.inputTele R.args.levels
        R.args.params j).snoc (R.args.inputs j)] ⊢ R.sections j : R.predicates j) → Typed E Γ R) →
    ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ → Typed E Γ R

section

variable {Γ : Ctx ζ lps.length 0 n} {b : Elimination ζ lps.length n}
  {r r' : Assignment ζ lps.length n} {ps : List (Nat × Parameters)}
  {i : Nat} {p : Parameters} {ι : IndSig} {R : Eliminator ζ lps.length n ι}

private theorem Header.mono (h : Header F D E lps Γ b r i p R)
    (hr : ∀ j v, r j = some v → r' j = some v) :
    Header F D E lps Γ b r' i p R :=
  { h with denotes := h.denotes.mono hr }

theorem Registry.assigned (h : Registry F D E lps Γ b ps r) :
    Assigned F D lps ps r := by
  intro i p hp
  have ⟨_, _, hj, hh⟩ := h.lookup i p hp
  exact ⟨_, _, hj, hh.denotes⟩

theorem Registry.motivated (h : Registry F D E lps Γ b ps r)
    (i : Nat) {ι} (R : Eliminator ζ lps.length n ι) (hr : r i = some ⟨ι, R⟩) :
    Motivated E Γ R := by
  have ⟨_, _, hh⟩ := h.complete i R hr
  exact hh.motivated

private theorem Registry.cons (h : Registry F D E lps Γ b ps r) (hE : E ⊢ ok)
    (hΓ : E[Γ] ⊢ ok) (hn : ps.lookup i = none) (hh : Header F D E lps Γ b r i p R) :
    ∃ r', Registry F D E lps Γ b ((i, p) :: ps) r' := by
  let r' : Assignment ζ lps.length n := fun j => if j = i then some ⟨ι, R⟩ else r j
  have fresh {j q} (hq : ps.lookup j = some q) : j ≠ i := by
    rintro rfl
    cases hn.symm.trans hq
  have hr (j v) (hj : r j = some v) : r' j = some v := by
    have ⟨_, hl, _⟩ := h.complete j v.snd hj
    exact (ite_eq_right (fresh hl)).trans hj
  have hri : r' i = some ⟨ι, R⟩ := ite_eq_left rfl
  have hl (j q) (hq : ps.lookup j = some q) : ((i, p) :: ps).lookup j = some q := by
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (fresh hq), hq]
  have classify {j κ} (Q : Eliminator ζ lps.length n κ) (hj : r' j = some ⟨κ, Q⟩) :
      (j = i ∧ κ = ι ∧ HEq Q R) ∨ r j = some ⟨κ, Q⟩ := by
    by_cases hji : j = i
    · subst j
      exact .inl ⟨rfl, Sigma.mk.inj (Option.some.inj (hj.symm.trans hri))⟩
    exact .inr (by simpa [r', hji] using hj)
  refine ⟨r', ?_, ?_, ?_, ?_⟩
  · intro j q hq
    by_cases hji : j = i
    · subst j
      cases Option.some.inj (List.lookup_cons_self.symm.trans hq)
      exact ⟨ι, R, hri, hh.mono hr⟩
    have ⟨κ, Q, hj, h⟩ := h.lookup j q (by
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hji] using hq)
    exact ⟨κ, Q, hr _ _ hj, h.mono hr⟩
  · intro j κ Q hj
    rcases classify Q hj with ⟨rfl, rfl, rfl⟩ | hj
    · exact ⟨_, List.lookup_cons_self, hh.mono hr⟩
    have ⟨q, hq, h⟩ := h.complete j Q hj
    exact ⟨q, hl _ _ hq, h.mono hr⟩
  · intro j q hq
    rcases List.mem_cons.mp hq with he | hm
    · cases he
      exact List.lookup_cons_self
    exact hl _ _ (h.distinct j q hm)
  intro ht
  have ht' := h.typed fun j _ Q hj => ht j Q (hr j _ hj)
  intro j κ Q hj
  rcases classify Q hj with ⟨rfl, rfl, rfl⟩ | hj
  · exact ht _ _ hj (hh.denotes.sections hE hΓ hh.motivated.args ht')
  exact ht' j Q hj

end

def headers (F : FEnv) (lps : List Lean.Name) (G : FCtx)
    (blocks : Array Frontend.Specialization) (elim : Frontend.Elimination) (u : ELevel) :
    List (Nat × Parameters) → CheckM Unit
  | [] => pure ()
  | (i, p) :: ps => do
    headers F lps G blocks elim u ps
    guard (ps.lookup i).isNone
    header F lps G blocks elim u ps i p

variable {P : Caches → Prop} {blocks : Array Frontend.Specialization}
  {elim : Frontend.Elimination} {u : ELevel}
  {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
  {b : Elimination ζ lps.length elim.common.toArray.size}

theorem headers_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (h : Inference F D E P) (hctx : Context F D E lps blocks elim u Γ b)
    (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64) (ps : List (Nat × Parameters))
    (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
        (∃ r, Registry F D E lps Γ b ps r) → post () t' ⦄
    headers F lps G blocks elim u ps
    ⦃ post; fun _ _ => True ⦄ := by
  induction ps generalizing post with
  | nil =>
    vcgen [headers]
    next ht _ hp =>
      refine hp _ ht (.refl _) ⟨fun _ => none, ?_⟩
      constructor <;> simp
  | cons pair ps ih =>
    cases pair with
    | mk i p =>
      constructor
      intro t ⟨ht, hg, hp⟩
      rw [headers, MonadicWP.wp_bind_eq]
      refine (ih _).le_wp t ⟨ht, hg, ?_⟩
      intro t₁ ht₁ he₁ hreg
      have ⟨r, hreg⟩ := hreg
      have hh := header_spec hv hr h hctx hreg.assigned hreg.motivated G ρ used i p
      vcgen [hh]
      · exact ht₁
      · exact hg.mono he₁
      next hn _ ht₂ _ hh =>
        have ⟨_, _, hh⟩ := hh
        exact hp _ ht₂ (by arena_mono) (hreg.cons hv.wf.env hctx.ctx
          (Option.isNone_iff_eq_none.mp hn) hh)

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {m n : Nat}
  {P : Caches → Prop}

def Need.Valid (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (v : Need n) : Prop :=
  ∃ q, ps.lookup v.index = some q ∧ (q.subst v.xs).Agrees F D lps v.params

def Needs (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name) (S : Declaration m)
    (index : Nat) (p : Parameters) (B : Specialization) (elim : Frontend.Elimination)
    (ps : List (Nat × Parameters)) : Prop :=
  ∀ s c j, ∃ d ns, field S index p B elim s c j = some (d, ns) ∧
    ∀ v ∈ ns, v.Valid F D lps ps

def checkNeed (F : FEnv) (lps : List Lean.Name) (ps : List (Nat × Parameters))
    (v : Need n) : CheckM Unit := do
  let q ← ps.lookup v.index
  Parameters.agreeWith F lps (q.subst v.xs) v.params

theorem checkNeed_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (v : Need n) (post : Unit → Caches → Prop) :
    ⦃ fun a => ∀ b, b.Extends a → v.Valid F D lps ps → post () b ⦄
    checkNeed F lps ps v
    ⦃ post; fun _ _ => True ⦄ := by
  suffices Validates (checkNeed F lps ps v) (v.Valid F D lps ps) from this post
  unfold checkNeed
  exact Validates.ofOption fun q hq =>
    Validates.map (Parameters.agreeWith_spec D F lps _ _) fun hv => ⟨q, hq, hv⟩

def checkNeeds (F : FEnv) (lps : List Lean.Name) (S : Declaration m) (index : Nat)
    (p : Parameters) (B : Specialization) (elim : Frontend.Elimination)
    (ps : List (Nat × Parameters)) : CheckM Unit :=
  Template.checkAll fun s => Template.checkAll fun c => Template.checkAll fun j => do
    let (_, ns) ← field S index p B elim s c j
    for v in ns do checkNeed F lps ps v

theorem checkNeeds_spec (h : Inference F D E P) (lps : List Lean.Name)
    (S : Declaration m) (index : Nat) (p : Parameters) (B : Specialization)
    (elim : Frontend.Elimination) (ps : List (Nat × Parameters))
    (post : Unit → Caches → Prop) :
    ⦃ fun a => P a ∧ ∀ b, P b → b.arena.Extends a.arena →
      Needs F D lps S index p B elim ps → post () b ⦄
    checkNeeds F lps S index p B elim ps
    ⦃ post; fun _ _ => True ⦄ := by
  unfold checkNeeds Needs
  apply Template.checkAll_spec
  intro s post
  apply Template.checkAll_spec
  intro c post
  apply Template.checkAll_spec
  intro j post
  constructor
  intro a ⟨ha, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp a
  intro ⟨d, ns⟩ hf
  refine (Validates.forIn ns (f := checkNeed F lps ps) (R := Need.Valid F D lps ps)
    (checkNeed_spec D F lps ps) post).le_wp a ?_
  intro b he hv
  exact hp b (h.mono ha he) he.arena ⟨d, ns, hf, hv⟩

def Inspected (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (Γ : Ctx ζ lps.length 0 n) (r : Assignment ζ lps.length n)
    (ps : List (Nat × Parameters)) (blocks : Array Specialization)
    (elim : Frontend.Elimination) (generated : Array ERecursor) : Prop :=
  ∀ i p, ps.lookup i = some p → ∀ I, F.inductive? p.pos = some I →
    ∀ B, blocks[i]? = some B → ∀ (R : Eliminator ζ lps.length n I.shape.sig),
      r i = some ⟨I.shape.sig, R⟩ →
      Needs F D lps I.shape i p B elim ps ∧
      ((∀ s c ls, lifts F lps I.shape i p blocks elim generated B s c = some ls →
        ∀ j, (ls j).Generates F D E lps (R.field E s c j)) →
          ∀ s c, E[Γ] ⊢ R.minor s c : R.caseFnType E s c)

def Finished (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (Γ : Ctx ζ lps.length 0 n) (r : Assignment ζ lps.length n)
    (ps : List (Nat × Parameters)) (blocks : Array Specialization)
    (elim : Frontend.Elimination) (generated : Array ERecursor) : Prop :=
  ∀ i p, ps.lookup i = some p → ∀ I, F.inductive? p.pos = some I →
    ∀ B, blocks[i]? = some B → ∀ (R : Eliminator ζ lps.length n I.shape.sig),
      r i = some ⟨I.shape.sig, R⟩ →
      Typed E Γ R ∧
      ∀ s c ls, lifts F lps I.shape i p blocks elim generated B s c = some ls →
        ∀ j, (ls j).Generates F D E lps (R.field E s c j) ∧
          ∀ {G D'}, G.Extends F → D'.Extends le_rfl D → Declared G D' r blocks generated →
            G.GeneratesUniform D' E lps (ls j).value (R.field E s c j).value

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {n m idx : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : Ctx ζ lps.length 0 m}
  {σ : Metalean.Subst ζ lps.length n m} {ι : IndSig} {Q : Eliminator ζ lps.length m ι}
  {b : Elimination ζ lps.length n} {ps : List (Nat × Parameters)}
  {r : Assignment ζ lps.length n} {p : Parameters} {vs : Fin n → EExpr}

theorem target (hE : E ⊢ ok) (hΔ : E[Δ] ⊢ ok) (hr : Registry F D E lps Γ b ps r)
    (ha : Raised E Γ Δ σ) (hready : Slots E Γ r ι)
    (hv : ∀ i, F.Generates D lps (vs i) (σ i))
    (hneed : (Need.mk idx m vs p).Valid F D lps ps)
    (hb : b.Block σ idx Q.blockElim) (hp : p.Denotes F D lps r σ Q)
    (hq : PredicatesWF E Δ Q) :
    Cases E Δ Q ∧ ∃ R : Eliminator ζ lps.length n ι, r idx = some ⟨ι, R⟩ ∧ Q = R.subst σ := by
  have ⟨q, hl, hg⟩ := hneed
  have ⟨κ, R, hR, hh⟩ := hr.lookup idx q hl
  have hx := hh.denotes.subst hv
  rw [Metalean.Subst.id_comp] at hx
  have hx := hg hx
  have ⟨hκ, _⟩ := hx.head.unique hp.head
  subst κ
  have hblock := hh.block.subst σ
  rw [Metalean.Subst.id_comp] at hblock
  have he := hp.unique hE hΔ hx (hb.unique hblock) hq (ha.predicates hh.predicates)
  subst Q
  exact ⟨ha.cases (hready idx R hR), R, hR, rfl⟩

end

section

inductive PreparedField (P : IndSig → Prop) : {α : IndArity} → FieldSig α → Prop where
  | const {α} : PreparedField P (α := α) .const
  | pi {α d} : PreparedField P (α := α) d → PreparedField P (.pi d)
  | leaf {α s} : PreparedField P (α := α) (.leaf s)
  | input {α i} : PreparedField P (α := α) (.input i)
  | nested {α κ fields t args} :
    P ⟨κ, fields⟩ →
    (∀ j, PreparedField P (α := α) (args j)) →
    PreparedField P (.nested κ fields t args)

theorem PreparedField.all {P : IndSig → Prop} {α : IndArity}
    (h : ∀ ι : IndSig, (∀ s c j, PreparedField P (ι.fields s c j)) → P ι)
    (d : FieldSig α) : PreparedField P d := by
  induction d with
  | const => exact .const
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested κ fields _ _ ih₁ ih₂ => exact .nested (h ⟨κ, fields⟩ ih₁) ih₂

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {lps lps' : List Lean.Name} {n m k : Nat} {ι : IndSig}
  {Γ : Ctx ζ lps.length 0 n} {Δ : Ctx ζ lps.length 0 m}
  {r : Assignment ζ lps.length n} {σ : Metalean.Subst ζ lps.length n m}
  {δ : Scope k} {us : Param lps'.length → Level lps.length} {ls : Lean.Name → ELevel}
  {τ : Metalean.Subst ζ lps.length k m} {xs : Fin k → EExpr}
  {i : Nat} {vs : Fin n → EExpr} {p : Parameters} {R : Eliminator ζ lps.length m ι}
  {d : FieldShape ι.toIndArity} {fd : PosField ζ lps'.length k d.sig}
  {a : Input} {ns : List (Need n)}

private theorem process_skip
    (hd : F.Describes D lps' δ d fd) (hp : p.Denotes F D lps r σ R)
    (hu : ∀ x j, lps'.finIdxOf? x = some j → ReadsLevel lps (ls x) (us j))
    (hx : ∀ j, F.Generates D lps (xs j) (τ j))
    (he : process i m vs p ls δ xs d .skip = some (a, ns)) :
    a.Denotes F D lps r σ ((fd{us}.subst τ).interpret E R .skip) := by
  rw [process] at he
  have ⟨b, hb, ha⟩ := Option.bind_eq_some_iff.mp he
  cases ha
  rw [PosField.interpret_skip]
  exact .skip (fieldDomain_spec hd hp hu hx hb)

private theorem process_call {id : Nat} {S : Eliminator ζ lps.length n ι}
    {s : Fin ι.nsorts} {is : List EExpr} {js : Metalean.Subst ζ lps.length (ι.nindices s) m}
    (hr : r id = some ⟨ι, S⟩) (he : R = S.subst σ)
    (hp : p.Denotes F D lps r σ R) (hi : F.GeneratesArgs D lps is js) :
    Input.Denotes F D lps r σ (.call id s.val is (p.ind s.val is))
      (.ofEliminator R s js) := by
  subst R
  exact .call hr rfl hi (hp.ind hi)

theorem process_spec {q : Traversal} {e : FieldElim ζ lps.length m d.sig}
    {ps : List (Nat × Parameters)} {b : Elimination ζ lps.length n}
    {S : Eliminator ζ lps.length n ι}
    (hE : E ⊢ ok) (hr : Registry F D E lps Γ b ps r) (hi : r i = some ⟨ι, S⟩)
    (hd : F.Describes D lps' δ d fd) (hprep : PreparedField (Slots E Γ r) d.sig)
    (hu : ∀ x j, lps'.finIdxOf? x = some j → ReadsLevel lps (ls x) (us j))
    (hR : R = S.subst σ) (ha : Raised E Γ Δ σ)
    (hv : ∀ j, F.Generates D lps (vs j) (σ j)) (hp : p.Denotes F D lps r σ R)
    (hx : ∀ j, F.Generates D lps (xs j) (τ j))
    (hw : FieldWF E Δ R (fd{us}.subst τ)) (hq : b.Choice σ q e)
    (he : process i m vs p ls δ xs d q = some (a, ns))
    (hn : ∀ v ∈ ns, v.Valid F D lps ps) :
    (E[Δ] ⊢ [R; fd{us}.subst τ] e ≡ [R; fd{us}.subst τ] e) ∧
    a.Denotes F D lps r σ ((fd{us}.subst τ).interpret E R e) := by
  induction hd generalizing m p a vs ns q with
  | const hg =>
    cases hq with
    | skip => exact ⟨.skip, process_skip (.const hg) hp hu hx he⟩
  | @pi _ _ _ t u _ _ hg hd ih =>
    cases hq with
    | skip => exact ⟨.skip, process_skip (.pi hg hd) hp hu hx he⟩
    | pi hq =>
      cases hprep with
      | pi hprep =>
        rw [process] at he
        have ⟨⟨a', ns'⟩, he, he'⟩ := Option.bind_eq_some_iff.mp he
        cases he'
        have ⟨hc, hh⟩ := ih hprep (by rw [hR, Eliminator.subst_subst])
          (ha.wkN (Tele.nil.snoc (t{us}.subst τ))) (fun j => Template.generates_wkN (hv j) 1)
          (hp.subst (generates_vars m 1)) (Template.generates_under hx 1) hw.pi hq he hn
        exact ⟨.pi hc, .pi (v := u{us}) (specialize_spec hg hu hx) hh⟩
  | leaf hj =>
    cases hq with
    | skip => exact ⟨.skip, process_skip (.leaf hj) hp hu hx he⟩
    | leaf =>
      cases he
      exact ⟨.leaf, process_call hi hR hp (specialize_args_spec hj hu hx)⟩
  | @input _ _ j _ _ hj =>
    cases hq with
    | skip => exact ⟨.skip, process_skip (.input hj) hp hu hx he⟩
    | input =>
      have ⟨ds, hd, hds⟩ := hp.inputs
      rw [process, hd, List.getElem?_ofFn, dite_eq_left j.isLt] at he
      cases he
      exact ⟨.input, (hds j).arguments (specialize_args_spec hj hu hx)⟩
  | @nested _ δ pos κ s levels params _ _ η ws qs fds _ hη hl hls hparams hd hj ih =>
    cases hq with
    | skip => exact ⟨.skip, process_skip (.nested hη hl hls hparams hd hj) hp hu hx he⟩
    | @nested _ _ _ _ _ _ _ idx _ block es _ hb hqs hq =>
      cases hprep with
      | nested hslots hprep =>
        rw [process] at he
        have ⟨as, has, he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        rw [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_ofFn_iff,
          List.forall_mem_singleton] at hn
        have child (j : Fin κ.nnestables) := ih j (hprep j)
          (by rw [hR, Eliminator.subst_subst])
          (ha.wkN ((E.get η).block.inputTele ws{us} (Metalean.Subst.comp qs{us} τ) j))
          (fun l => Template.generates_wkN (hv l) (κ.arity j))
          (hp.subst (generates_vars m (κ.arity j))) (Template.generates_under hx _)
          (hw.nested hE j) (hq j) (by simpa [hqs j] using! mapM_some has j) (hn.1 j)
        let p' : Parameters := ⟨pos, levels.map (fun u => u{ls}),
          params.map (specialize ls δ xs), List.ofFn fun j => (κ.arity j, (as j).1)⟩
        cases block with
        | mk u ms mins cs =>
          let Q := Eliminator.ofLiftings η ws{us} (Metalean.Subst.comp qs{us} τ)
            (fun j => ((fds j){us}.subst (τ.liftN _)).interpret E (R.subst (.wkN _)) (es j))
            ⟨u, ms, mins, cs⟩
          have hp' : p'.Denotes F D lps r σ Q :=
            ⟨hη, specialize_levels_spec ⟨hl, hls⟩ hu, specialize_args_spec hparams hu hx,
              fun j => (as j).1, rfl, fun j => (child j).2⟩
          have hw' : PredicatesWF E Δ Q :=
            hw.ofLiftings hE ⟨u, ms, mins, cs⟩ es (fun j => (child j).1)
          have ⟨hc, _, hslot, heq⟩ := target (Q := Q) hE hw.ctx hr ha hslots hv hn.2 hb hp' hw'
          exact ⟨.nested (fun j => (child j).1) hc.allowed hc.motives hc.minors hc.choices,
            process_call hslot heq hp' (specialize_args_spec hj hu hx)⟩

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {m start i : Nat} {S : Declaration m} {blocks : Array Specialization}
  {elim : Frontend.Elimination} {u : ELevel} {B : Specialization}
  {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
  {b : Elimination ζ lps.length elim.common.toArray.size}
  {r : Assignment ζ lps.length elim.common.toArray.size}
  {R : Eliminator ζ lps.length elim.common.toArray.size S.sig}
  {p : Parameters} {ps : List (Nat × Parameters)} {generated : Array ERecursor}

private theorem field_spec (hE : E ⊢ ok) (hctx : Context F D E lps blocks elim u Γ b)
    (hregistry : Registry F D E lps Γ b ps r) (hb : F.DeclaresBlock D E start S R.args.head)
    (hh : Header F D E lps Γ b r i p R) (hi : r i = some ⟨S.sig, R⟩)
    (hB : blocks[i]? = some B) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (j : Fin (S.sig.ctors s c).nposFields)
    (hprep : PreparedField (Slots E Γ r) (S.sig.fields s c j))
    {d : Input} {ns : List (Need elim.common.toArray.size)}
    (he : field S i p B elim s c j = some (d, ns)) (hn : ∀ v ∈ ns, v.Valid F D lps ps) :
    (E[Γ ++ ((E.get R.args.head).block.ctors s c).ordinaryFieldTele
      R.args.levels R.args.params] ⊢
      [R.subst (.wkN _); R.args.posField E s c j] R.choices s c j ≡
      [R.subst (.wkN _); R.args.posField E s c j] R.choices s c j) ∧
    d.Denotes F D lps r (.wkN _) (R.field E s c j) := by
  have ⟨q, hq, hc⟩ := hh.block.choice (S := B) (by rw [hctx.blocks]; exact hB) s c j
  rw [hctx.elim] at hq
  rw [Metalean.Subst.id_comp] at hc
  unfold field at he
  have ⟨minor, hm, he⟩ := Option.bind_eq_some_iff.mp he
  have ⟨q', hq', he⟩ := Option.bind_eq_some_iff.mp he
  rw [hm, Option.bind_some, hq'] at hq
  cases hq
  have ⟨⟨hlen⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
  let xs := fun j : Fin S.sig.nparams => p.params[j.val]'(hlen.symm ▸ j.isLt)
  let k := (S.sig.ctors s c).nfields
  have hx (i : Fin S.sig.nparams) : F.Generates D lps (xs i) (R.args.params i) := by
    have hi : i.val < p.params.length := hlen.symm ▸ i.isLt
    simpa [xs, hi] using hh.denotes.params.2 i
  have hu (x j) (h : S.levelParams.finIdxOf? x = some j) :
      ReadsLevel lps (Template.levelMap S.levelParams p.levels x) (R.args.levels j) := by
    have ⟨l, hl, hr⟩ := hh.denotes.levels.2 j
    rw [Template.levelMap, h, Option.bind_some, hl]
    exact hr
  have hp := hh.denotes.subst (generates_vars _ k)
  rw [Metalean.Subst.id_comp] at hp
  have hw := FieldWF.of hE hctx.ctx hh.predicates hh.motivated.motives s c j
  have ha := Raised.id (E := E) (Γ := Γ) |>.wkN
    (((E.get R.args.head).block.ctors s c).ordinaryFieldTele R.args.levels R.args.params)
  rw [Metalean.Subst.id_comp] at ha
  exact process_spec hE hregistry hi (hb.templates.positive s c j) hprep hu rfl ha
    (generates_vars _ k) hp (Template.generates_under hx k) hw hc he hn

theorem lifts_spec (hv : F.Valid D E) (hr : F.Registrations D E) (hn : lps.Nodup)
    (hctx : Context F D E lps blocks elim u Γ b) (hregistry : Registry F D E lps Γ b ps r)
    (hb : F.DeclaresBlock D E start S R.args.head)
    (hh : Header F D E lps Γ b r i p R) (hi : r i = some ⟨S.sig, R⟩)
    (hB : blocks[i]? = some B) (hneds : Needs F D lps S i p B elim ps)
    (hprep : ∀ s c j, PreparedField (Slots E Γ r) (S.sig.fields s c j)) :
    (∀ s c j,
      E[Γ ++ ((E.get R.args.head).block.ctors s c).ordinaryFieldTele
        R.args.levels R.args.params] ⊢
      [R.subst (.wkN _); R.args.posField E s c j] R.choices s c j ≡
      [R.subst (.wkN _); R.args.posField E s c j] R.choices s c j) ∧
    ∀ s c ls, lifts F lps S i p blocks elim generated B s c = some ls →
      ∀ j, (ls j).Generates F D E lps (R.field E s c j) ∧
        ∀ {G D'}, G.Extends F → D'.Extends le_rfl D → Declared G D' r blocks generated →
          G.GeneratesUniform D' E lps (ls j).value (R.field E s c j).value := by
  choose ds ns he hneed using hneds
  have hfield (s c j) := field_spec hv.wf.env hctx hregistry hb hh hi hB s c j
    (hprep s c j) (he s c j) (hneed s c j)
  refine ⟨fun s c j => (hfield s c j).1, ?_⟩
  intro s c ls hl j
  have hj := mapM_some hl j
  rw [he s c j, Option.bind_eq_bind, Option.bind_some] at hj
  apply (hfield s c j).2.render hv hr hv.wf.env hn hctx.blocks hctx.elim _ (generates_vars _ _) hj
  intro k ι Q hQ
  have ⟨_, _, hh⟩ := hregistry.complete k Q hQ
  exact hh.block

theorem finish (hv : F.Valid D E) (hr : F.Registrations D E) (hn : lps.Nodup)
    (hctx : Context F D E lps blocks elim u Γ b) (hreg : Registry F D E lps Γ b ps r)
    (generated : Array ERecursor) :
    Inspected F D E lps Γ r ps blocks elim generated →
    Finished F D E lps Γ r ps blocks elim generated := by
  intro h
  have step (ι : IndSig) (hprep : ∀ s c j, PreparedField (Slots E Γ r) (ι.fields s c j)) :
      Slots E Γ r ι := by
    intro i R hi
    have ⟨p, hp, hh⟩ := hreg.complete i R hi
    have ⟨I, _, hI, _⟩ := hh.denotes.head
    have ⟨η, hb, hη⟩ := hr.declaration hv hI
    obtain ⟨rfl, rfl⟩ := hh.denotes.head.unique hη
    have ⟨B, hB⟩ := hh.block.source
    rw [hctx.blocks] at hB
    have ⟨hneeds, hm⟩ := h i p hp I hI B hB R hi
    have ⟨hc, hl⟩ := lifts_spec (generated := generated) hv hr hn hctx hreg hb hh hi hB hneeds hprep
    exact ⟨hh.allowed, hh.motivated.motives, hm fun s c ls he j => (hl s c ls he j).1, hc⟩
  have ready (ι : IndSig) (s c j) := PreparedField.all step (ι.fields s c j)
  have ht := hreg.typed (by
    intro i ι R hi hs
    have ⟨_, _, hh⟩ := hreg.complete i R hi
    have hc := step ι (ready ι) i R hi
    exact ⟨hc, hh.motivated.args, fun i => (hh.predicates.inputs i).predicate, hs⟩)
  intro i p hp I hI B hB R hi
  have ⟨_, hp', hh⟩ := hreg.complete i R hi
  cases Option.some.inj (hp.symm.trans hp')
  have ⟨η, hb, hη⟩ := hr.declaration hv hI
  cases (eq_of_heq (hh.denotes.head.unique hη).2)
  have ⟨hneeds, _⟩ := h i p hp I hI B hB R hi
  exact ⟨ht i R hi, (lifts_spec hv hr hn hctx hreg hb hh hi hB hneeds (ready I.shape.sig)).2⟩

end Metalean.Checker.Fast.FRecursor

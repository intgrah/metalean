/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Formation
public import Metalean.Syntax.Inductive.Iota.Substitution

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

section Case

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nposFields n}

theorem Computable.iotaRhs (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : DataType E Γ (F.caseFnType E s c))
    (hc : E[Γ] ⊩ F.minor s c : F.caseFnType E s c)
    (hf : ∀ f, E[Γ] ⊩ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f)
    (hr : ∀ j, E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j)
    (hi : ∀ j, E[Γ] ⊩ F.iotaIH E s c fs rs j :
      ((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (rs j)) :
    E[Γ] ⊩ F.iotaRhs E s c fs rs : F.iotaType E s c fs rs := by
  let Θ := Lifting.tele (F.field E s c)
  let σ : Subst ζ ℓ (n + (ι.ctors s c).nfields) n := Fin.append Subst.id fs
  let ihs := F.iotaIH E s c fs rs
  let ws := Fin.interleave rs ihs
  have hrs (j : Fin (ι.ctors s c).nposFields) : E[Γ] ⊩ rs j : ((F.field E s c j).subst σ).type := by
    rw [Eliminator.field_subst_type]
    exact hr j
  have hargs (p : Fin (2 * (ι.ctors s c).nposFields)) : E[Γ] ⊩ ws p :
      (Θ.proj p).subst
        (Fin.append σ fun q => ws (q.castLE p.isLt.le)) := by
    have hp := Eliminator.forall_caseSubst (F := F) (Γ := Γ)
      (motive := fun v e t => n ≤ v.val → E[Γ] ⊩ e : t)
      (fun v hv => (Nat.not_le_of_lt v.isLt hv).elim)
      (fun f _ => hf f) (fun j _ => hrs j) (fun j _ => hi j)
      (p.natAdd (n + (ι.ctors s c).nfields)) (by simp; omega)
    rw [CtorSig.caseSubst, Fin.append_right, Eliminator.caseTele, ← Tele.append_assoc,
      Ctx.get_subst_append_right] at hp
    exact hp
  rw [Eliminator.caseFnType, Eliminator.caseTele, Ctx.pi, Tele.foldr_append] at ht hc
  rw [← Expr.subst_id (Tele.foldr Expr.forallE _ _)] at ht
  have ⟨ht', hc'⟩ := DataType.apps (xs := fs) hE hΓ ht (by simpa using hf)
  have ⟨_, ha⟩ := DataType.apps hE hΓ ht' hargs
  rw [← Eliminator.caseType_subst_case E F s c fs rs ihs]
  exact ha (hc' (by simpa using hc))

end Case

section Motive

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {Θ : Ctx ζ ℓ n (n + k)} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  {F : Eliminator ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

/-- The block and its ordinary and nestable arguments are valid in the normalisation model. -/
structure ValidArgs (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) : Prop where
  block : ValidBlock E ℓ (E.get a.head).block
  params : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p
  inputs : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
    .sort ((E.get a.head).block.inputLevels i){a.levels}

/-- The arguments, input predicates and motives of `F` are valid at their declared types. -/
structure ValidMotives (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  args : ValidArgs E Γ F.args
  predicates : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
    (F.args.inputs i)] ⊨ F.predicates i : .sort (F.predLevels i)
  motives : ∀ s, E[Γ] ⊨ F.motive s : F.motiveType s E

theorem ValidSubst.wkN : ValidSubst E Γ (Γ ++ Θ) (Subst.wkN k) := by
  apply ValidSubst.of_valid
  intro i
  have h := Valid.var (E := E) (Γ := Γ ++ Θ) (i.castAdd k)
  rw [Ctx.get_append, Expr.wkN_eq_subst] at h
  exact h

theorem ValidArgs.substitution (h : ValidArgs E Γ a) (w : ValidSubst E Γ Δ σ) :
    ValidArgs E Δ (a.subst σ) := by
  constructor
  · exact h.block
  · intro p
    have hp := (h.params p).substitution w
    rw [Inductive.paramType_subst] at hp
    exact hp
  · intro i
    have ha := (h.inputs i).substitution
      (w.liftN ((E.get a.head).block.inputTele a.levels a.params i))
    rw [Inductive.inputTele_subst] at ha
    exact ha

theorem ValidMotives.substitution (h : ValidMotives E Γ F) (w : ValidSubst E Γ Δ σ) :
    ValidMotives E Δ (F.subst σ) := by
  constructor
  · exact h.args.substitution w
  · intro i
    have hp := (h.predicates i).substitution
      ((w.liftN ((E.get F.args.head).block.inputTele F.args.levels F.args.params i)).lift
        (F.args.inputs i))
    rw [Inductive.inputTele_subst] at hp
    exact hp
  · intro s
    have hm := (h.motives s).substitution w
    rw [Eliminator.motiveType_subst] at hm
    exact hm

theorem ValidArgs.inputCtx (hΓ : E[Γ] ⊨ ok) (h : ValidArgs E Γ a) (i : Fin ι.nnestables) :
    E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ ok := by
  have ⟨_, ha, _, _, _, _, _⟩ := h.block
  exact ValidCtx.substN (ha a.levels i) hΓ (.params h.params)

theorem ValidArgs.ordinaryCtx (hΓ : E[Γ] ⊨ ok) (h : ValidArgs E Γ a)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[Γ ++ ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params] ⊨ ok := by
  have ⟨_, _, _, _, hf, _, _⟩ := h.block
  have hΔ := hf a.levels s c
  rw [Ctx.instL_append] at hΔ
  exact ValidCtx.substN hΔ hΓ (.params h.params)

theorem ValidArgs.motiveType (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidArgs E Γ F.args)
    (s : Fin ι.nsorts) :
    ∃ u, E[Γ] ⊨ F.motiveType s E : .sort u := by
  let I := (E.get F.args.head).block
  let Ξ := I.indexTele F.args.levels s F.args.params
  let a := F.args.subst (Subst.wkN (ι.nindices s))
  let is : Subst ζ ℓ (ι.nindices s) (n + ι.nindices s) := Expr.boundVars n (ι.nindices s) 0
  have ⟨_, _, hj, _, _, _, _⟩ := h.block
  have hΞ : E[Γ ++ Ξ] ⊨ ok := by
    have h₀ := hj F.args.levels s
    rw [Inductive.argTele, Ctx.instL_append] at h₀
    exact ValidCtx.substN h₀ hΓ (.params h.params)
  have ha : ValidArgs E (Γ ++ Ξ) a := h.substitution .wkN
  have hi i : E[Γ ++ Ξ] ⊨ is i : I.indexType a.levels s a.params is i := by
    have hv := Valid.var (E := E) (Γ := Γ ++ I.indexTele F.args.levels s F.args.params) (i.natAdd n)
    have hp : a.params = fun p => (F.args.params p).wkN (ι.nindices s) :=
      funext fun p => ((F.args.params p).wkN_eq_subst _).symm
    rw [hp]
    rw [Inductive.indexTele_get] at hv
    exact hv
  have hmaj := Valid.ind (s := s) (a := a) hE ha.block ha.params ha.inputs hi
  exact Valid.piTele hE (.snoc hΞ ⟨_, hmaj⟩) (.sort F.level)

theorem Computable.motiveResult (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hm : E[Γ] ⊩ F.motive s : F.motiveType s E)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊩ x : F.args.ind s is) :
    E[Γ] ⊩ motiveResult (F.motive s) is x : .sort F.level := by
  let Ξ := (E.get F.args.head).block.indexTele F.args.levels s F.args.params
  let A := (F.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars n (ι.nindices s) 0)
  have hd := hm.dataType fun ht => Normalises.pi_ne_zero (Δ := Ξ.snoc A) (B := .sort F.level)
    (fun he => he.level_unique (normal_sort _ _ _) ▸ Level.succ_ne_zero _) ht
  rw [Eliminator.motiveType, Ctx.pi, Tele.foldr_snoc] at hd hm
  have ⟨hπ, hap⟩ := DataType.apps (Δ := Ξ) (σ := Subst.id) (xs := is)
    (B := .forallE A (.sort F.level)) hE hΓ (by simpa using hd) (fun i => by simpa [Ξ] using hi i)
  have hf := hap (by simpa using hm)
  have hA : A.subst (Fin.append Subst.id is) = F.args.ind s is := by
    simp [A]
    congr 1
    funext i
    simp [Expr.boundVars, Expr.subst]
  simp [Expr.subst, hA] at hπ hf
  exact (hπ.app hE hΓ hx).2 hf

theorem Valid.motiveResult (hE : EnvWF E)
    (hm : E[Γ] ⊨ F.motive s : F.motiveType s E)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊨ x : F.args.ind s is) :
    E[Γ] ⊨ motiveResult (F.motive s) is x : .sort F.level := by
  constructor
  intro m Δ σ w
  rw [Inductive.motiveResult_subst]
  have h := hm.subst w
  rw [Eliminator.motiveType_subst] at h
  exact Computable.motiveResult (F := F.subst σ) (s := s) (is := is.comp σ) hE w.target h
    (fun i => by
      have hi := (hi i).subst w
      rw [Inductive.indexType_subst] at hi
      exact hi) (hx.subst w)

end Motive

section Lifting

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {t f : Expr ζ ℓ n} {u v : Level ℓ} {b : Lifting ζ ℓ (n + 1)}

/-- The carrier is valid at level `u` and the predicate is valid over the carrier. -/
structure ValidPredicate (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) (a : Lifting ζ ℓ n) : Prop where
  type : E[Γ] ⊨ a.type : .sort u
  predicate : E[Γ.snoc a.type] ⊨ a.predicate : .sort a.level

theorem ValidPredicate.pi (hE : EnvWF E) (ht : E[Γ] ⊨ t : .sort u)
    (h : ValidPredicate E (Γ.snoc t) v b) :
    ValidPredicate E Γ (.imax u v) (.pi t u b) := by
  let T := Expr.forallE t b.type
  let Ω := Γ.snoc T
  let Ξ := Ω.snoc (t.subst Subst.wk)
  let x : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  let y : Expr ζ ℓ (n + 2) := .var (Fin.last (n + 1))
  have hσ : ValidSubst E Γ Ω Subst.wk := .wkN (Θ := .snoc .nil T)
  have hτ : ValidSubst E Ω Ξ Subst.wk := .wkN (Θ := .snoc .nil (t.subst Subst.wk))
  have hx : E[Ω] ⊨ x : T.subst Subst.wk := by
    simpa [Expr.subst_wk, Ω, x] using Valid.var (E := E) (Γ := Ω) (Fin.last n)
  have hy : E[Ξ] ⊨ y : (t.subst Subst.wk).subst Subst.wk := by
    simpa [Expr.subst_wk, Ξ, y] using Valid.var (E := E) (Γ := Ξ) (Fin.last (n + 1))
  have hB := (h.type.substitution (hσ.lift t)).substitution (hτ.lift (t.subst Subst.wk))
  have hz : E[Ξ] ⊨ x.applyBound 1 : b.type.subst Subst.wk.lift := by
    have ha := Valid.app hE ((ht.substitution hσ).substitution hτ) hB (hx.substitution hτ) hy
    rw [Expr.inst_subst_lift, Subst.extend_wk, Expr.subst_id] at ha
    simpa [Expr.applyBound, Expr.subst_wk] using ha
  have hψ : ValidSubst E ((Γ.snoc t).snoc b.type) Ξ (Subst.wk.lift.extend (x.applyBound 1)) := by
    refine ⟨fun {p Ξ' ρ} w => ?_⟩
    have he : (Subst.wk.lift.extend (x.applyBound 1)).comp ρ =
        (Subst.wk.lift.comp ρ).extend ((x.applyBound 1).subst ρ) :=
      Fin.comp_snoc (Expr.subst ρ) Subst.wk.lift (x.applyBound 1)
    rw [he]
    exact ((hσ.lift t).comp w).snoc (by simpa using hz.subst w)
  refine ⟨ht.forallE hE h.type, ?_⟩
  simpa [Lifting.pi, Expr.subst_wk] using
    (ht.substitution hσ).forallE hE (h.predicate.substitution hψ)

theorem Computable.piValue (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ t : .sort u)
    (h : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ x, E[Δ] ⊩ x : t.subst σ →
      let a := b.subst (σ.extend x)
      let y := (f.subst σ).app x
      E[Δ] ⊩ a.predicate.inst y : .sort b.level ∧ E[Δ] ⊩ a.value.inst y : a.predicate.inst y) :
    E[Γ] ⊩ (Lifting.pi t u b).predicate.inst f : .sort (Lifting.pi t u b).level ∧
    E[Γ] ⊩ (Lifting.pi t u b).value.inst f : (Lifting.pi t u b).predicate.inst f := by
  let ψ : Subst ζ ℓ (n + 2) (n + 2) := Subst.wk.lift.extend ((Expr.var (Fin.last n)).applyBound 1)
  let P := (b.predicate.subst ψ).subst (Subst.id.extend f).lift
  let V := (b.value.subst ψ).subst (Subst.id.extend f).lift
  have hp := Computable.lam (B := P) (e := V) hE hΓ ht (fun {_ _ σ} hσ x hx => by
    have hρ : (Subst.id.extend f).comp σ = σ.extend (f.subst σ) :=
      Fin.comp_snoc (Expr.subst σ) Subst.id f
    have he : (ψ.comp (Subst.id.extend f).lift).comp (σ.extend x) =
        (σ.extend x).extend ((f.subst σ).app x) := by
      rw [Subst.comp_assoc, Subst.lift_comp_extend, hρ]
      funext i
      cases i using Fin.lastCases with
      | last => simp [ψ, Expr.applyBound, Expr.subst]
      | cast i =>
        have e := congrFun (Subst.lift_comp_extend Subst.wk (σ.extend (f.subst σ)) x) i
        rw [Subst.wk_comp_extend] at e
        simpa [ψ] using e
    simpa [P, V, he] using h hσ x hx)
  simpa [Lifting.pi, Expr.inst, Expr.subst, Expr.wk_subst_extend, P, V, ψ] using hp

end Lifting

section Choice

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}
  {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d} {σ : Subst ζ ℓ n m}

mutual

/--
The motives, methods and choices are valid and the block permits elimination into
the target sort.
-/
judgement ValidEliminator (E : Env ζ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι → Prop where

  ValidMotives E Γ F
  (E.get F.args.head).block.RecAllowed E F.level
  ∀ s c, E[Γ] ⊨ F.minor s c : F.caseFnType E s c
  ∀ s c j, ValidChoice E
    (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
    (F.subst (Subst.wkN _)) (F.args.posField E s c j) (F.choices s c j)
  ──────────────────── intro {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
  ValidEliminator E Γ F

/--
The choice is valid for the positive field, recursively checking the elimination data
of nested occurrences.
-/
judgement ValidChoice (E : Env ζ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → PosField ζ ℓ n d → FieldElim ζ ℓ n d → Prop where

  E[Γ] ⊨ fd.type F.args : .sort (fd.level E (E.get F.args.head).block F.args.levels)
  ──────────────────── skip {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d}
  ValidChoice E Γ F fd .skip

  E[Γ] ⊨ t : .sort u
  ValidChoice E (Γ.snoc t) (F.subst Subst.wk) b q
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t u} {b : PosField ζ ℓ (n + 1) d} {q}
  ValidChoice E Γ F (.pi t u b) (.pi q)

  ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i
  ──────────────────── leaf {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
  ValidChoice E Γ F (.leaf is) .leaf

  ∀ j, E[Γ] ⊨ xs j : (E.get F.args.head).block.inputType F.args.levels F.args.params i xs j
  ──────────────────── input {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) n}
  ValidChoice E Γ F (.input xs) .input

  ∀ i, ValidChoice E (Γ ++ (E.get η).block.inputTele ls ps i)
    (F.subst (Subst.wkN _)) (args i) (es i)
  ValidEliminator E Γ (Eliminator.ofLiftings η ls ps
    (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩)
  ∀ i, E[Γ] ⊨ is i : (E.get η).block.indexType ls t ps is i
  ──────────────────── nested {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields} {t : Fin κ.nsorts} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls : Fin κ.nlevels → Level ℓ} {ps : Subst ζ ℓ κ.nparams n}
    {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es}
  ValidChoice E Γ F (.nested η ls ps args is) (.nested ⟨u, ms, cs, qs⟩ es)

end

theorem ValidChoice.normal (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (h : ValidChoice E Γ F fd q) (w : ComputableSubst E Γ Δ σ) :
    ChoiceEq E Δ (F.subst σ) (F.subst σ) (fd.subst σ) (fd.subst σ) (q.subst σ) (q.subst σ) ∧
    ∃ q', ChoiceNormalises E Δ (F.subst σ) (fd.subst σ) (q.subst σ) q' := by
  suffices ∃ y, ChoiceNormalises E Δ (F.subst σ) (fd.subst σ) (q.subst σ) y from
    ⟨this.choose_spec.typed, this⟩
  induction h using ValidChoice.rec
    (motive_1 := fun {n} Γ {ι} G _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, E[Γ] ⊨ ok → ComputableSubst E Γ Δ σ →
      let K := G.subst σ
      (∀ s, ∃ y, E[Δ] ⊢ K.motive s ⇓ y : K.motiveType s E) ∧
      (∀ s c, ∃ y, E[Δ] ⊢ K.minor s c ⇓ y : K.caseFnType E s c) ∧
      ∀ s c j,
        let Θ := ((E.get K.args.head).block.ctors s c).ordinaryFieldTele K.args.levels K.args.params
        let H := K.subst (Subst.wkN _)
        let fd := K.args.posField E s c j
        let q := K.choices s c j
        ∃ y, ChoiceNormalises E (Δ ++ Θ) H fd q y)
    generalizing m with
  | intro hM _ hc _ ih hΓ w =>
    exact ⟨fun s => by simpa using! ((hM.motives s).subst w).reify hE w.target,
      fun s c => by simpa using! ((hc s c).subst w).reify hE w.target,
      fun s c j => by
        have hΘ := hM.args.ordinaryCtx hΓ s c
        have h := ih s c j hΘ (w.liftN hE hΘ)
        rw [Ctor.ordinaryFieldTeleAux_subst, IndArgs.posField_subst, Eliminator.wkN_subst] at h
        exact h⟩
  | skip => exact ⟨.skip, .skip⟩
  | pi ht _ ih =>
    have ⟨q', hq⟩ := ih (.snoc hΓ ⟨_, ht⟩) (w.lift hE (ht.subst w))
    exact ⟨.pi q', .pi (by simpa using hq)⟩
  | leaf => exact ⟨.leaf, .leaf⟩
  | input => exact ⟨.input, .input⟩
  | nested _ hG _ ihe ihG =>
    have ⟨hM, hr, _, _⟩ := hG
    have hargs i := by
      have hΘ := hM.args.inputCtx hΓ i
      have h := ihe i hΘ (w.liftN hE hΘ)
      rw [Inductive.inputTele_subst, Eliminator.wkN_subst] at h
      exact h
    have h := ihG hΓ w
    dsimp only at h
    rw [Eliminator.ofLiftings_subst] at h
    simp only [PosField.interpret_subst, Eliminator.wkN_subst] at h
    have ⟨hm, hc, hq⟩ := h
    have ⟨_, hm⟩ := Fin.exists_forall hm
    have ⟨_, hc⟩ := Fin.exists_forall fun s => Fin.exists_forall (hc s)
    have ⟨_, hn⟩ := Fin.exists_forall fun s =>
      Fin.exists_forall fun c => Fin.exists_forall (hq s c)
    have ⟨_, he⟩ := Fin.exists_forall hargs
    exact ⟨_, .nested hr hm hc hn he⟩

end Choice

section Predicate

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

theorem ValidMotives.ofEliminator (hE : EnvWF E) (hF : ValidMotives E Γ F)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) :
    ValidPredicate E Γ (E.get F.args.head).block.level{F.args.levels}
      (.ofEliminator F s is) := by
  let T := F.args.ind s is
  refine ⟨Valid.ind hE hF.args.block hF.args.params hF.args.inputs hi, ?_⟩
  have hw : ValidSubst E Γ (Γ.snoc T) Subst.wk :=
    ValidSubst.wkN (Θ := .snoc .nil T)
  have hi' i : E[Γ.snoc T] ⊨ (is.comp Subst.wk) i :
      (E.get F.args.head).block.indexType F.args.levels s (F.args.subst Subst.wk).params
        (is.comp Subst.wk) i := by
    have hj := (hi i).substitution hw
    rw [Inductive.indexType_subst] at hj
    exact hj
  have hx : E[Γ.snoc T] ⊨ .var (Fin.last n) :
      (F.args.subst Subst.wk).ind s (is.comp Subst.wk) := by
    rw [← IndArgs.ind_subst, Expr.subst_wk]
    simpa [T] using Valid.var (E := E) (Γ := Γ.snoc T) (Fin.last n)
  have hp := Valid.motiveResult hE ((hF.substitution hw).motives s) hi' hx
  rw [show is.comp Subst.wk = (fun i => (is i).wk) from funext fun i => (is i).subst_wk] at hp
  simpa [Lifting.ofEliminator, Expr.subst_wk, T] using hp

theorem ValidChoice.predicate (hE : EnvWF E) (hF : ValidMotives E Γ F)
    (h : ValidChoice E Γ F fd q) :
    ValidPredicate E Γ (fd.level E (E.get F.args.head).block F.args.levels)
      (fd.interpret E F q) := by
  induction h using ValidChoice.rec
    (motive_1 := fun {_} Γ {_} F _ => ValidMotives E Γ F) with
  | intro hm _ _ _ _ => exact hm
  | skip ht =>
    rw [PosField.interpret_skip]
    exact ⟨ht, ht.wk _⟩
  | @pi n Γ ι F d t u b q ht _ ih =>
    have hw : ValidSubst E Γ (Γ.snoc t) Subst.wk :=
      ValidSubst.wkN (Θ := .snoc .nil t)
    exact ValidPredicate.pi hE ht (ih (hF.substitution hw))
  | leaf hi => exact ValidMotives.ofEliminator hE hF hi
  | @input n Γ ι F i xs hx =>
    let Ξ := (E.get F.args.head).block.inputTele F.args.levels F.args.params i
    have hτ : ValidSubst E (Γ ++ Ξ) Γ (Fin.append Subst.id xs) := by
      refine ⟨fun w => ?_⟩
      rw [Subst.append_comp, Subst.id_comp]
      exact w.extendFamily fun j => by simpa [Ξ] using (hx j).subst w
    exact ⟨(hF.args.inputs i).substitution hτ, (hF.predicates i).substitution (hτ.lift _)⟩
  | nested _ _ hi _ ih => exact ValidMotives.ofEliminator hE ih hi

theorem ValidPredicate.tele {as : Fin k → Lifting ζ ℓ n} {us : Fin k → Level ℓ}
    (hΓ : E[Γ] ⊨ ok) (has : ∀ j, ValidPredicate E Γ (us j) (as j)) :
    E[Γ ++ Lifting.tele as] ⊨ ok := by
  induction k with
  | zero => exact hΓ
  | succ k ih =>
    have hw := ValidSubst.wkN (E := E) (Γ := Γ)
      (Θ := Lifting.tele fun i : Fin k => as i.castSucc)
    have ⟨ht, hp⟩ := has (Fin.last k)
    exact .snoc (.snoc (ih fun i => has i.castSucc) ⟨_, ht.substitution hw⟩)
      ⟨_, hp.substitution (hw.lift _)⟩

end Predicate

section Minor

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem caseFields (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) :
    letI χ := ι.ctors s c
    letI C := (E.get F.args.head).block.ctors s c
    letI b := F.args.subst ((Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nposFields)))
    (∀ f, E[Γ ++ F.caseTele E s c] ⊨ χ.caseOrdinary f :
      C.ordinaryFieldExpr b.levels b.params χ.caseOrdinary f) ∧
    (∀ j, E[Γ ++ F.caseTele E s c] ⊨ χ.casePositive j :
      C.positiveFieldExpr b χ.caseOrdinary j) := by
  let χ := ι.ctors s c
  let Ξ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Φ := Lifting.tele (F.field E s c)
  rw [Eliminator.caseTele, ← Tele.append_assoc]
  constructor
  · intro f
    have hv := Valid.var (E := E) (Γ := (Γ ++ Ξ) ++ Φ) ((f.natAdd n).castAdd (2 * χ.nposFields))
    rw [Ctx.get_append, Ctor.ordinaryFieldTele_get, Expr.wkN_eq_subst, Ctor.fieldType_subst] at hv
    simpa [Subst.comp_assoc] using! hv
  · intro j
    have hv := Valid.var (E := E) (Γ := (Γ ++ Ξ) ++ Φ)
      ((⟨2 * j.val, by omega⟩ : Fin (2 * (ι.ctors s c).nposFields)).natAdd (n + χ.nfields))
    rw [Lifting.get_field _ j] at hv
    simpa [Eliminator.field_type] using! hv

theorem ValidMotives.caseFnType (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidMotives E Γ F)
    (hq : ∀ j, ValidChoice E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.posField E s c j) (F.choices s c j)) :
    ∃ u, (u = Level.zero ↔ F.level = .zero) ∧ E[Γ] ⊨ F.caseFnType E s c : .sort u := by
  let I := (E.get F.args.head).block
  let χ := ι.ctors s c
  let Ξ := (I.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Φ := Lifting.tele (F.field E s c)
  let σ₁ : Subst ζ ℓ n (n + χ.nfields) := Subst.wkN χ.nfields
  let σ₂ : Subst ζ ℓ (n + χ.nfields) (n + χ.nfields + 2 * χ.nposFields) := Subst.wkN (2 * χ.nposFields)
  let G := (F.subst σ₁).subst σ₂
  let fs : Subst ζ ℓ χ.nfields (n + χ.nfields + 2 * χ.nposFields) := χ.caseOrdinary
  have hΞ : E[Γ ++ Ξ] ⊨ ok := h.args.ordinaryCtx hΓ s c
  have hF : ValidMotives E (Γ ++ Ξ) (F.subst σ₁) := h.substitution .wkN
  have hcase : E[Γ ++ F.caseTele E s c] ⊨ ok := by
    rw [Eliminator.caseTele, ← Tele.append_assoc]
    exact ValidPredicate.tele hΞ (fun j => (hq j).predicate hE hF)
  have hG : ValidMotives E (Γ ++ F.caseTele E s c) G := by
    rw [Eliminator.caseTele, ← Tele.append_assoc]
    exact hF.substitution .wkN
  have hfields := caseFields (Γ := Γ) (E := E) (F := F) s c
  rw [← IndArgs.subst_subst] at hfields
  have ⟨hf, hr⟩ := hfields
  have hx := Valid.ctor hE hG.args.block hG.args.params hG.args.inputs hf hr
  have hi (i : Fin (ι.nindices s)) :
      E[Γ ++ F.caseTele E s c] ⊨ G.targetIndices E s c fs i :
        I.indexType G.args.levels s G.args.params (G.targetIndices E s c fs) i := by
    constructor
    intro m Δ σ w
    simp only [Eliminator.targetIndices, Inductive.indexType_subst, Ctor.targetIndex_subst]
    exact hG.args.block.target w.target
      (fun p => by
        have ht := (hG.args.params p).subst w
        rw [Inductive.paramType_subst] at ht
        exact ht)
      (fun f => by simpa using! (hf f).subst w) i
  have hbody : E[Γ ++ F.caseTele E s c] ⊨ F.caseType E s c : .sort F.level := by
    rw [Eliminator.caseType]
    dsimp only
    rw [← Eliminator.subst_subst]
    exact Valid.motiveResult hE (hG.motives s) hi hx
  exact Valid.piTeleLevel hE hcase hbody

end Minor

section Substitution

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
  {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {A B x : Expr ζ ℓ n} {u : Level ℓ}

theorem Valid.changeCtx (hE : EnvWF E) (hΓ : E[Γ₁] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (h : E[Γ₁] ⊨ x : A) :
    E[Γ₂] ⊨ x : A := by
  constructor
  intro m Θ σ w
  exact h.subst (hΓ.relatedOfTypes w.target fun i {_} hi => by
    have ht := (hw i).substitution w.typed
    rw [Expr.subst_id] at ht
    exact (w.var i).conv hE w.target hi ht)

theorem Valid.changeType (hE : EnvWF E) (hΓ : E[Γ₁] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (h : E[Γ₁] ⊨ x : A)
    (ht : E[Γ₂] ⊨ B : .sort u) (hx : E[Γ₂] ⊢ x : B) :
    E[Γ₂] ⊨ x : B :=
  (h.changeCtx hE hΓ hw).conv hE ht hx

end Substitution

section FieldSubstitution

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ m n}
  {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Subst ζ ℓ ι.nparams m}

theorem ValidField.substitution {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ m d}
    (h : ValidField E ℓ I ls Δ ps fd) (w : ValidSubst E Δ Γ σ) :
    ValidField E ℓ I ls Γ (ps.comp σ) (fd.subst σ) := by
  induction h using Interpretation.FieldJudgment.rec (motive_1 := fun _ _ => True) generalizing n with
  | intro => trivial
  | const ht => exact .const (ht.substitution w)
  | pi ht _ ih =>
    exact .pi (ht.substitution w) (by simpa [Subst.comp_assoc] using ih (w.lift _))
  | leaf hi => exact .leaf fun i => by simpa using (hi i).substitution w
  | input hx => exact .input fun j => by simpa using (hx j).substitution w
  | @nested _ _ _ _ _ _ _ _ _ η _ _ us qs _ hb hp _ hl hi _ ih =>
    refine .nested hb (fun p => by simpa using (hp p).substitution w) ?_
      (fun i => by simpa using hl i) (fun i => by simpa using (hi i).substitution w)
    intro i
    have h := ih i (w.liftN ((E.get η).block.inputTele us qs i))
    rw [Inductive.inputTele_subst, Subst.comp_wkN_liftN rfl] at h
    exact h

theorem ValidArgs.posField {a : IndArgs ζ ℓ n ι} (h : ValidArgs E Γ a)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    ValidField E ℓ (E.get a.head).block a.levels
      (Γ ++ ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params)
      (a.params.comp (Subst.wkN _)) (a.posField E s c j) := by
  have ⟨_, _, _, _, _, hf, _⟩ := h.block
  have hd := hf a.levels j
  rw [Ctx.instL_append] at hd
  have w := (ValidSubst.params h.params).liftN (((E.get a.head).block.ctors s c).ordinaryTele){a.levels}
  have hd := ValidField.substitution hd w
  rw [Subst.wkN_comp_liftN] at hd
  exact hd

theorem ValidField.type {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ m d}
    {a : IndArgs ζ ℓ n ι} (hE : EnvWF E)
    (h : ValidField E ℓ I ls Δ ps fd)
    (w : ValidSubst E Δ Γ σ) (he : (E.get a.head).block = I)
    (hl : a.levels = ls) (hp : ps.comp σ = a.params) (ha : ValidArgs E Γ a) :
    E[Γ] ⊨ (fd.subst σ).type a : .sort (fd.level E I ls) := by
  constructor
  intro k Θ τ hτ
  rw [PosField.type_subst, PosField.subst_subst]
  exact h.computable hE (w.comp hτ) he hl (by simp [Subst.comp_assoc, ← hp])
    (.of_valid hτ ha.params ha.inputs)
    fun _ {_ _ b _ _} hb hΓ hB hi => by
      rw [← hb] at hi ⊢
      exact Computable.ind hE hΓ (hb.symm ▸ he ▸ ha.block) hB hi

end FieldSubstitution

section Parameters

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ n ι} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem ValidEq.indArgs (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (hb : ValidBlock E ℓ (E.get a₁.head).block)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, ValidEq E Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i,
      let Ξ := Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i
      E[Ξ] ⊨ ok → ValidEq E Ξ (a₁.inputs i) (a₂.inputs i)
        (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels})) :
    ValidArgs E Γ a₁ ∧ ValidArgs E Γ a₂ := by
  have ⟨hp₀, hi₀, _, _, _, _, _⟩ := hb
  have hp₁ p := (hp p).left
  have hp₂ := ValidEq.params hE (hp₀ a₁.levels) hp
  have hΞ i := ValidCtx.substN (hi₀ a₁.levels i) hΓ (.params hp₁)
  have h₁ : ValidArgs E Γ a₁ := ⟨hb, hp₁, fun i => (ha i (hΞ i)).left⟩
  have hB := (hE.entryWF a₁.head).block
  have ha₂ (i : Fin ι.nnestables) :
      E[Γ ++ (E.get a₂.head).block.inputTele a₂.levels a₂.params i] ⊨ a₂.inputs i :
        .sort ((E.get a₂.head).block.inputLevels i){a₂.levels} := by
    have hσ := hB.inputTele_congr i (.id (hΓ.identity hE).target)
      (Inductive.paramSubstEq fun p => (hp p).defeq)
    rw [← hη, ← hl]
    exact (ha i (hΞ i)).right.changeCtx hE (hΞ i) hσ.2
  exact ⟨h₁, ⟨hη ▸ hb, fun p => by simpa [← hη, ← hl] using hp₂ p, ha₂⟩⟩

theorem ValidEq.sections (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (h₁ : ValidArgs E Γ F₁.args)
    (hargs : IndArgsEq E Γ F₁.args F₂.args)
    (hv : F₁.predLevels = F₂.predLevels)
    (hP : ∀ i, ValidEq E
      ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
      (F₁.predicates i) (F₂.predicates i) (.sort (F₁.predLevels i)))
    (hs : ∀ i, ValidEq E
      ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
      (F₁.sections i) (F₂.sections i) (F₁.predicates i)) (i : Fin ι.nnestables) :
    let Ξ := (Γ ++ (E.get F₂.args.head).block.inputTele F₂.args.levels F₂.args.params i).snoc (F₂.args.inputs i)
    E[Ξ] ⊨ F₂.predicates i : .sort (F₂.predLevels i) ∧ E[Ξ] ⊨ F₂.sections i : F₂.predicates i := by
  let Δ₁ := Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i
  have hΔ₁ := h₁.inputCtx hΓ i
  have hB := (hE.entryWF F₁.args.head).block
  have ⟨e₁, e₂⟩ := hB.inputTele_congr i (.id (hΓ.identity hE).target) (Inductive.paramSubstEq hargs.params)
  have hτ := (e₁.snoc_congr_id e₂ (hargs.inputs i)).2
  have hΞ : E[Δ₁.snoc (F₁.args.inputs i)] ⊨ ok := .snoc hΔ₁ ⟨_, h₁.inputs i⟩
  have hP₂ := (hP i).right.changeCtx hE hΞ hτ
  have hs₂ := ((hs i).conv hE (hP i)).changeCtx hE hΞ hτ
  simpa [← hargs.head, ← hargs.levels, ← hv] using show _ ∧ _ from ⟨hP₂, hs₂⟩

end Parameters

section ChoiceValidity

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem ValidEliminator.of_rel (hE : EnvWF E)
    (hΓ₁ : E[Γ₁] ⊨ ok) (hΓ₂ : E[Γ₂] ⊨ ok) (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁)
    (hA₁ : ValidArgs E Γ₁ F₁.args) (hA₂ : ValidArgs E Γ₂ F₂.args)
    (hP₁ : ∀ i, E[(Γ₁ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)] ⊨ F₁.predicates i : .sort (F₁.predLevels i))
    (hP₂ : ∀ i, E[(Γ₂ ++ (E.get F₂.args.head).block.inputTele F₂.args.levels F₂.args.params i).snoc
      (F₂.args.inputs i)] ⊨ F₂.predicates i : .sort (F₂.predLevels i))
    (hr₁ : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hr₂ : (E.get F₂.args.head).block.RecAllowed E F₂.level)
    (hm : ∀ s, ValidEq E Γ₁ (F₁.motive s) (F₂.motive s) (F₁.motiveType s E))
    (hm₂ : ∀ s, E[Γ₂] ⊢ F₂.motive s : F₂.motiveType s E)
    (hc : ∀ s c, ValidEq E Γ₁ (F₁.minor s c) (F₂.minor s c) (F₁.caseFnType E s c))
    (hc₂ : ∀ s c, E[Γ₂] ⊢ F₂.minor s c : F₂.caseFnType E s c)
    (hq : ∀ s c j,
      let Ξ₁ := Γ₁ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params
      let Ξ₂ := Γ₂ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params
      let G₁ := F₁.subst (Subst.wkN _)
      let G₂ := F₂.subst (Subst.wkN _)
      E[Ξ₁] ⊨ ok → E[Ξ₂] ⊨ ok →
      ValidMotives E Ξ₁ G₁ → ValidMotives E Ξ₂ G₂ →
      ValidField E ℓ (E.get G₁.args.head).block G₁.args.levels Ξ₁ G₁.args.params (F₁.args.posField E s c j) →
      ValidField E ℓ (E.get G₂.args.head).block G₂.args.levels Ξ₂ G₂.args.params (F₂.args.posField E s c j) →
      ValidChoice E Ξ₁ G₁ (F₁.args.posField E s c j) (F₁.choices s c j) ∧
      ValidChoice E Ξ₂ G₂ (F₂.args.posField E s c j) (F₂.choices s c j)) :
    ValidEliminator E Γ₁ F₁ ∧ ValidEliminator E Γ₂ F₂ := by
  have hM₁ : ValidMotives E Γ₁ F₁ := ⟨hA₁, hP₁, fun s => (hm s).left⟩
  have hM₂ : ValidMotives E Γ₂ F₂ := ⟨hA₂, hP₂, fun s => by
    have ⟨_, ht⟩ := hA₂.motiveType hE hΓ₂ s
    exact (hm s).right.changeType hE hΓ₁ hw ht (hm₂ s)⟩
  have h s c j := hq s c j (hA₁.ordinaryCtx hΓ₁ s c) (hA₂.ordinaryCtx hΓ₂ s c)
    (hM₁.substitution .wkN) (hM₂.substitution .wkN) (hA₁.posField s c j) (hA₂.posField s c j)
  exact ⟨⟨hM₁, hr₁, fun s c => (hc s c).left, fun s c j => (h s c j).1⟩,
    hM₂, hr₂, fun s c => by
      have ⟨_, _, ht⟩ := hM₂.caseFnType hE hΓ₂ fun j => (h s c j).2
      exact (hc s c).right.changeType hE hΓ₁ hw ht (hc₂ s c),
    fun s c j => (h s c j).2⟩

theorem ValidChoice.of_rel (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : IndArgsEq E Γ F₁.args F₂.args)
    (hP : ∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i))
    (hu : F₁.level = F₂.level)
    (hm : ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E)
    (hq : ∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.posField E s c j) (F₂.args.posField E s c j)
      (F₁.choices s c j) (F₂.choices s c j))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    let Ξ₁ := Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params
    let Ξ₂ := Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params
    let G₁ := F₁.subst (Subst.wkN _)
    let G₂ := F₂.subst (Subst.wkN _)
    FieldElim.Rel E (fun {_} Γ a b A => E[Γ] ⊨ ok → ValidEq E Γ a b A) Ξ₁ G₁ G₂
      (F₁.args.posField E s c j) (F₂.args.posField E s c j) (F₁.choices s c j) (F₂.choices s c j) →
    E[Ξ₁] ⊨ ok → E[Ξ₂] ⊨ ok →
    ValidMotives E Ξ₁ G₁ → ValidMotives E Ξ₂ G₂ →
    ValidField E ℓ (E.get G₁.args.head).block G₁.args.levels Ξ₁ G₁.args.params (F₁.args.posField E s c j) →
    ValidField E ℓ (E.get G₂.args.head).block G₂.args.levels Ξ₂ G₂.args.params (F₂.args.posField E s c j) →
    ValidChoice E Ξ₁ G₁ (F₁.args.posField E s c j) (F₁.choices s c j) ∧
    ValidChoice E Ξ₂ G₂ (F₂.args.posField E s c j) (F₂.choices s c j) := by
  refine Eliminator.choices_induction hE
    (fun {_} Γ₁ Γ₂ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ =>
      FieldElim.Rel E (fun {_} Γ a b A => E[Γ] ⊨ ok → ValidEq E Γ a b A) Γ₁ F₁ F₂ fd₁ fd₂ q₁ q₂ →
      E[Γ₁] ⊨ ok → E[Γ₂] ⊨ ok →
      ValidMotives E Γ₁ F₁ → ValidMotives E Γ₂ F₂ →
      ValidField E ℓ (E.get F₁.args.head).block F₁.args.levels Γ₁ F₁.args.params fd₁ →
      ValidField E ℓ (E.get F₂.args.head).block F₂.args.levels Γ₂ F₂.args.params fd₂ →
      ValidChoice E Γ₁ F₁ fd₁ q₁ ∧ ValidChoice E Γ₂ F₂ fd₂ q₂)
    ?_ ?_ ?_ ?_ ?_ hΓ ha.head ha.levels ha.params hP hu hm hq s c j
  · intro n Γ₁ Γ₂ ι F₁ F₂ d fd₁ fd₂ _ _ _ hF₁ hF₂ hd₁ hd₂
    have wid (Γ : Ctx ζ ℓ 0 n) : ValidSubst E Γ Γ Subst.id :=
      ⟨fun w => by simpa using w⟩
    exact ⟨.skip (by simpa using ValidField.type hE hd₁ (wid _) rfl rfl (by simp) hF₁.args),
      .skip (by simpa using ValidField.type hE hd₂ (wid _) rfl rfl (by simp) hF₂.args)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd₁ hd₂
    have .leaf h₁ := hd₁
    have .leaf h₂ := hd₂
    exact ⟨.leaf h₁, .leaf h₂⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd₁ hd₂
    have .input h₁ := hd₁
    have .input h₂ := hd₂
    exact ⟨.input h₁, .input h₂⟩
  · intro n Γ₁ Γ₂ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ ih h hΓ₁ hΓ₂ hF₁ hF₂ hd₁ hd₂
    have .pi h := h
    have .pi ht₁ hb₁ := hd₁
    have .pi ht₂ hb₂ := hd₂
    have ⟨h₁, h₂⟩ := ih h (.snoc hΓ₁ ⟨_, ht₁⟩) (.snoc hΓ₂ ⟨_, ht₂⟩)
      (hF₁.substitution (ValidSubst.wkN (Θ := .snoc .nil t₁)))
      (hF₂.substitution (ValidSubst.wkN (Θ := .snoc .nil t₂))) hb₁ hb₂
    exact ⟨.pi ht₁ h₁, .pi ht₂ h₂⟩
  · intro n Γ₁ Γ₂ ι F₁ F₂ κ fields t η ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ cs₁ cs₂ qs₁ qs₂
      es₁ es₂ G₁ G₂ _ e₂ ie hal htm em htc ec iq h hΓ₁ hΓ₂ hF₁ hF₂ hd₁ hd₂
    have .nested he _ hm hc hq := h
    have .nested hb₁ hp₁ ha₁ hu₁ hi₁ := hd₁
    have .nested hb₂ hp₂ ha₂ hu₂ hi₂ := hd₂
    have ⟨_, ht₁, _, _, _, _, _⟩ := hb₁
    have ⟨_, ht₂, _, _, _, _, _⟩ := hb₂
    have hv i := ie i (he i) (ValidCtx.substN (ht₁ ls i) hΓ₁ (.params hp₁))
      (ValidCtx.substN (ht₂ ls i) hΓ₂ (.params hp₂))
      (hF₁.substitution .wkN) (hF₂.substitution .wkN) (ha₁ i) (ha₂ i)
    have hv₁ i := (hv i).1.predicate hE (hF₁.substitution .wkN)
    have hv₂ i := (hv i).2.predicate hE (hF₂.substitution .wkN)
    have hA₁ : ValidArgs E Γ₁ G₁.args := ⟨hb₁, hp₁, fun i => hu₁ i ▸ (hv₁ i).type⟩
    have hA₂ : ValidArgs E Γ₂ G₂.args := ⟨hb₂, hp₂, fun i => hu₂ i ▸ (hv₂ i).type⟩
    have ⟨hg₁, hg₂⟩ := ValidEliminator.of_rel (F₁ := G₁) (F₂ := G₂) hE hΓ₁ hΓ₂ e₂ hA₁ hA₂
      (fun i => (hv₁ i).predicate) (fun i => (hv₂ i).predicate) hal hal
      (fun s => hm s hΓ₁) (fun s => by simpa using! ((htm s).conv (em s).right).substitution e₂)
      (fun s c => hc s c hΓ₁) (fun s c => by simpa using! ((htc s c).conv (ec s c).right).substitution e₂)
      (fun s c j => iq s c j (hq s c j))
    exact ⟨.nested (fun i => (hv i).1) hg₁ hi₁, .nested (fun i => (hv i).2) hg₂ hi₂⟩

end ChoiceValidity

section Reflection

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {A x : Expr ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι}

/-- `x` is weak-head neutral or `A` is a computable proposition. -/
judgement Reflected (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A x : Expr ζ ℓ n) : Prop where

  E[Γ] ⊢ x whne
  ──────────────────── neutral
  Reflected E Γ A x

  E[Γ] ⊩ A : .prop
  ──────────────────── proof
  Reflected E Γ A x

/-- The predicate and its section are computable at every reflected computable argument. -/
structure Reflects (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : Lifting ζ ℓ n) : Prop where
  apply : ∀ x, E[Γ] ⊩ x : a.type → Reflected E Γ a.type x →
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x

/-- In every extension, the input liftings satisfy `P` at all computable input tuples. -/
structure InputSections (E : Env ζ) (P : ∀ {m}, Ctx ζ ℓ 0 m → Lifting ζ ℓ m → Prop)
    (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  input : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get F.args.head).block.inputType F.args.levels (F.args.params.comp σ) i xs j) →
    P Δ ((inputLifting F i).subst (Fin.append σ xs))

variable {P : ∀ {m}, Ctx ζ ℓ 0 m → Lifting ζ ℓ m → Prop}

theorem InputSections.map (hσ : Embedding E Γ Δ σ) (h : InputSections E P Γ F) :
    InputSections E P Δ (F.subst σ) := by
  constructor
  intro i k Θ τ hτ xs hx
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact h.input i (hσ.comp hτ) xs (fun j => by
    simpa [Subst.comp_assoc] using hx j)

theorem InputSections.of_subst (w : ComputableSubst E Γ Δ σ)
    (h : ∀ i, ∀ {k} {Θ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ m k}, Embedding E Δ Θ τ →
      ∀ xs : Subst ζ ℓ (ι.arity i) k,
      ComputableSubst E (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i)
        Θ (Fin.append (σ.comp τ) xs) →
      P Θ ((inputLifting F i).subst (Fin.append (σ.comp τ) xs))) :
    InputSections E P Δ (F.subst σ) := by
  constructor
  intro i k Θ τ hτ xs hx
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact h i hτ xs (w.extendInput hτ hx)

theorem InputSections.sectionAt (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get F.args.head).block) (ha : ComputableArgs E Γ F.args)
    (h : InputSections E (Reflects E) Γ F) (i : Fin ι.nnestables) :
    let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)
    E[Ξ] ⊩ F.predicates i : .sort (F.predLevels i) ∧ E[Ξ] ⊩ F.sections i : F.predicates i := by
  let k := ι.arity i
  let xs : Subst ζ ℓ k (n + k) := Expr.boundVars n k 0
  have ⟨hΔ, hx⟩ := hb.inputArgs hE hΓ ha.params i
  have ht := ha.input hE hΓ hb i
  have hw := Embedding.wk hΔ ⟨_, ht.typed⟩
  have hr := h.input i ((Embedding.wkN hΔ).comp hw) (xs.comp Subst.wk) fun j => by
    have hj := (hx j).map hw
    rw [Inductive.inputType_subst] at hj
    simpa [Subst.comp_assoc] using hj
  have he' : Fin.append ((Subst.wkN k).comp Subst.wk) (xs.comp Subst.wk) = Subst.wk := by
    rw [← Subst.append_comp, Subst.append_wkN_boundVars, Subst.id_comp]
  rw [he'] at hr
  have hy := Computable.last hE hΔ ht
  rw [← Expr.subst_wk] at hy
  let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)
  have hh := hr.apply _ hy (.neutral .var)
  simpa [inputLifting] using hh

theorem Reflects.const {u : Level ℓ} (ht : E[Γ] ⊩ A : .sort u) :
    Reflects E Γ (.const A u) := by
  constructor
  intro x hx _
  simpa [Lifting.const, Expr.inst, Expr.wk_subst_extend] using show _ ∧ _ from ⟨ht, hx⟩

theorem Reflects.pi {t : Expr ζ ℓ n} {u v : Level ℓ} {b : Lifting ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ t : .sort u)
    (hb : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ x, E[Δ] ⊩ x : t.subst σ → E[Δ] ⊩ b.type.subst (σ.extend x) : .sort v)
    (h : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ x, E[Δ] ⊩ x : t.subst σ → Reflects E Δ (b.subst (σ.extend x))) :
    Reflects E Γ (.pi t u b) := by
  have hπ := Computable.forallE (B := b.type) hE hΓ ht hb
  constructor
  intro f hf hr
  apply Computable.piValue hE hΓ ht
  intro m Δ σ hσ x hx
  have hc := hb hσ x hx
  have hc' := hc
  rw [← Expr.inst_subst_lift] at hc'
  have hp := hπ.map hσ
  rw [Expr.subst] at hp
  have hy := Computable.app hE hσ.target hp hc' (hf.map hσ) hx
  rw [Expr.inst_subst_lift] at hy
  apply (h hσ x hx).apply _ hy
  cases hr with
  | neutral hn => exact .neutral (.app (hn.map hσ))
  | proof hz =>
    have he := (Defeq.uniqTy hE hΓ hπ.typed hz.typed).sort_inj hE hΓ
    rw [(Level.imax_eq_zero_iff u v).mp he] at hc
    exact .proof hc

end Reflection

section Section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

/--
A section is given by pointwise computability, by lifting through a product, or by
elimination with sections for the nestable parameters.
-/
judgement Section (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Lifting ζ ℓ n → Prop where

  ∀ x, E[Γ] ⊩ x : a.type →
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x
  ──────────────────── computed {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Lifting ζ ℓ n}
  Section E Γ a

  E[Γ] ⊩ t : .sort u
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ x, E[Δ] ⊩ x : t.subst σ → E[Δ] ⊩ b.type.subst (σ.extend x) : .sort v
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ x, E[Δ] ⊩ x : t.subst σ → Section E Δ (b.subst (σ.extend x))
  Reflects E Γ (.pi t u b)
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {u v}
    {b : Lifting ζ ℓ (n + 1)}
  Section E Γ (.pi t u b)

  E[Γ] ⊨ ok
  ValidEliminator E Γ F
  ComputableSubst E Γ Δ σ
  ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) is i
  ∀ i, ∀ {k} {Θ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ m k}, Embedding E Δ Θ τ →
    ∀ xs : Subst ζ ℓ (ι.arity i) k,
    (∀ j, E[Θ] ⊩ xs j : (E.get F.args.head).block.inputType
      F.args.levels ((F.args.params.comp σ).comp τ) i xs j) →
    Section E Θ ((inputLifting (F.subst σ) i).subst (Fin.append τ xs))
  Reflects E Δ (.ofEliminator (F.subst σ) s is)
  ──────────────────── eliminate {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
    {σ : Subst ζ ℓ n m} {ι} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
  Section E Δ (.ofEliminator (F.subst σ) s is)

theorem Section.reflects {a : Lifting ζ ℓ n} (h : Section E Γ a) : Reflects E Γ a := by
  cases h with
  | computed hc => exact ⟨fun x hx _ => hc x hx⟩
  | pi _ _ _ hr | eliminate _ _ _ _ _ hr => exact hr

theorem InputSections.reflects (h : InputSections E (Section E) Γ F) :
    InputSections E (Reflects E) Γ F :=
  ⟨fun i {_ _ _} hσ xs hx => (h.input i hσ xs hx).reflects⟩

end Section

section InputSections

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {s : Fin ι.nsorts}

theorem InputSections.of_valid (w : ComputableSubst E Γ Δ σ) (hF : ValidMotives E Γ F)
    (hs : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊨ F.sections i : F.predicates i) :
    InputSections E (Section E) Δ (F.subst σ) := by
  apply InputSections.of_subst w
  intro i k Θ τ hτ xs hw
  exact .computed fun x hx => by
    have h := hw.snoc (A := F.args.inputs i) hx
    simpa [inputLifting] using
      show _ ∧ _ from ⟨(hF.predicates i).subst h, (hs i).subst h⟩

end InputSections

section ProofCases

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {F : Eliminator ζ ℓ n ι}
  {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

theorem proofCases (hE : EnvWF E) (hl : (E.get η).block.LargeElim E)
    (hz : (E.get η).block.level{ls} = .zero) (s : Fin ι.nsorts) :
    IsEmpty (Fin (ι.nctors s)) ∨ (∃ c, IsStructure ι s c) ∨
    (E.get η).block.level = .zero ∧ ∃ c : Fin (ι.nctors s), SingletonCase E η c := by
  rcases isEmpty_or_nonempty (Fin (ι.nctors s)) with he | hc
  · exact .inl he
  have ⟨c⟩ := hc
  have h := hl.subsingleton (ls := ls) (ν := fun _ => 0) (by simp [hz])
  by_cases hs : IsStructure ι s c
  · exact .inr (.inl ⟨c, hs⟩)
  rcases h.shape s c with ⟨heta, hi⟩ | ⟨h₀, hf, hr⟩
  · have hi' : IsEmpty (Fin (ι.nindices s)) := by
      rw [hi]
      infer_instance
    exact .inr (.inl ⟨c, ⟨fun j => h.unique s j c, hi',
      ((hE.entryWF η).block.flags.eta s heta).1⟩, h.no_recursive s c, heta⟩)
  have hf' : IsEmpty (Fin (ι.ctors s c).nfields) := by
    rw [hf]
    infer_instance
  have hr' : IsEmpty (Fin (ι.ctors s c).nposFields) := by
    rw [hr]
    infer_instance
  exact .inr (.inr ⟨h₀, c, fun j => h.unique s j c, hf', hr', hs⟩)

end ProofCases

section ComputableEliminator

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

/--
The elimination data are computable at their assigned types and elimination into
the target sort is allowed.
-/
structure ComputableEliminator (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  block : ValidBlock E ℓ (E.get F.args.head).block
  args : ComputableArgs E Γ F.args
  allowed : (E.get F.args.head).block.RecAllowed E F.level
  sections : ∀ i,
    let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)
    E[Ξ] ⊩ F.predicates i : .sort (F.predLevels i) ∧ E[Ξ] ⊩ F.sections i : F.predicates i
  motives : ∀ s, E[Γ] ⊩ F.motive s : F.motiveType s E
  minors : ∀ s c, E[Γ] ⊩ F.minor s c : F.caseFnType E s c
  minorType : F.level ≠ .zero → ∀ s c, DataType E Γ (F.caseFnType E s c)
  choices : ∀ s c j,
    let Ξ := Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
    let G := F.subst (Subst.wkN (ι.ctors s c).nfields)
    let fd := F.args.posField E s c j
    let q := F.choices s c j
    ∃ y, ChoiceNormalises E Ξ G fd q y

theorem ValidEliminator.computable (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hr : InputSections E (Reflects E) Δ (F.subst σ)) :
    ComputableEliminator E Δ (F.subst σ) := by
  have ⟨hF, hl, hc, hq⟩ := h
  have ha := ComputableArgs.of_valid (a := F.args) w hF.args.params hF.args.inputs
  exact ⟨hF.args.block, ha, hl, hr.sectionAt hE w.target hF.args.block ha, fun s => by
    have hm := (hF.motives s).subst w
    rw [Eliminator.motiveType_subst] at hm
    exact hm, fun s c => by
    have hm := (hc s c).subst w
    rw [Eliminator.caseFnType_subst] at hm
    exact hm, fun hu s c => by
    have ⟨u, he, ht⟩ := hF.caseFnType hE hΓ (hq s c)
    have ht := ht.subst w
    rw [Eliminator.caseFnType_subst] at ht
    exact ⟨he.not.mpr hu, ht⟩, fun s c j => by
    have hΞ := hF.args.ordinaryCtx hΓ s c
    have hh := (hq s c j).normal hE hΞ (w.liftN hE hΞ)
    rw [Ctor.ordinaryFieldTeleAux_subst, IndArgs.posField_subst, Eliminator.wkN_subst] at hh
    exact hh.2⟩

namespace ComputableEliminator

section

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : ComputableEliminator E Γ F)
  (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
  (hx : E[Γ] ⊩ x : F.args.ind s is)

include hE hΓ h hi

theorem congr {x₁ x₂ : Expr ζ ℓ n} :
    E[Γ] ⊢ x₁ ≡ x₂ : F.args.ind s is →
    E[Γ] ⊢ F.apply s is x₁ ≡ F.apply s is x₂ : motiveResult (F.motive s) is x₁ :=
  .recr (F₁ := F) (F₂ := F) (h.args.typed hE hΓ h.block) rfl (fun i => (h.sections i).1.typed)
    (fun i => (h.sections i).2.typed) rfl h.allowed (fun t => (h.motives t).typed)
    (fun t c => (h.minors t c).typed) (fun t c j => (h.choices t c j).choose_spec.typed)
    (fun i => (hi i).typed)

include hx

theorem typed : E[Γ] ⊢ F.apply s is x : motiveResult (F.motive s) is x :=
  h.congr hE hΓ hi hx.typed

theorem neutral (hl : (E.get F.args.head).block.LargeElim E) (hu : F.level ≠ .zero)
    (hs : ∀ c, ¬IsStructure ι s c)
    (hw : E[Γ] ⊢ F.apply s is x whne) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  have hΞ i := ((h.block.inputArgs hE hΓ h.args.params i).1).snoc
    ⟨_, (h.args.input hE hΓ h.block i).typed⟩
  have ⟨_, _, hp, ha⟩ := h.args.reify hE hΓ h.block
  have ⟨_, hP⟩ := Fin.exists_forall fun i => (h.sections i).1.reify hE (hΞ i)
  have ⟨_, hh⟩ := Fin.exists_forall fun i => (h.sections i).2.reify hE (hΞ i)
  have ⟨_, hm⟩ := Fin.exists_forall fun t => (h.motives t).reify hE hΓ
  have ⟨_, hc⟩ := Fin.exists_forall fun t => Fin.exists_forall fun c => (h.minors t c).reify hE hΓ
  have ⟨_, hq⟩ := Fin.exists_forall fun t =>
    Fin.exists_forall fun c => Fin.exists_forall (h.choices t c)
  have ⟨_, hj⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
  have ⟨_, hn⟩ := hx.reify hE hΓ
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  exact (ht.decode hE hΓ).reflect hE hΓ
    (.recr hw hl hu hs hp ha hP hh hm hc hq hj hn ⟨_, ht.typed⟩)

variable {η : Head ζ (.inductive ι)} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}

theorem singleton (hl : (E.get F.args.head).block.LargeElim E) (hu : F.level ≠ .zero)
    (hz : (E.get F.args.head).block.level{F.args.levels} = .zero)
    (hs : SingletonCase E F.args.head c) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := hs.fields.elim
  let rs : Subst ζ ℓ (ι.ctors s c).nposFields n := hs.positive.elim
  have hj := h.block.target (fs := fs) hΓ h.args.params hs.fields.elim
  have ⟨xs, hi'⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
  have ⟨ys, hj'⟩ := Fin.exists_forall fun i => (hj i).reify hE hΓ
  by_cases he : xs = ys
  · subst ys
    have hc := Computable.ctor (fs := fs) (rs := rs)
      hE hΓ h.block h.args hs.fields.elim hs.positive.elim
    have hd := transport
      hE hΓ hz (h.typed hE hΓ hi hx) (fun i => (hi' i).represents hE hΓ)
      (fun i => (hj' i).represents hE hΓ) hc.typed
    have hb := Computable.iotaRhs (fs := fs) (rs := rs)
      hE hΓ (h.minorType hu s c) (h.minors s c) hs.fields.elim hs.positive.elim hs.positive.elim
    have ht := Computable.motiveResult hE hΓ (h.motives s) hi hx
    exact (hb.conv hE hΓ ht hd.right).expand (.transport hz hs hi' hj' rfl) hd
  exact h.neutral hE hΓ hi hx hl hu (fun j => by rw [hs.unique j]; exact hs.nonstruct)
    (.mismatch hz hs hi' hj' rfl he)

omit hi in
theorem projections (hs : IsStructure ι s c)
    (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne) :
    (∀ f, E[Γ] ⊩ .proj f.val x : hs.projType E F.args f x) ∧
    ∀ j, E[Γ] ⊩ .proj ((ι.ctors s c).nfields + j.val) x : hs.projPositiveType E F.args j x ∧
      Reflected E Γ (hs.projPositiveType E F.args j x) (.proj ((ι.ctors s c).nfields + j.val) x) := by
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := fun f => .proj f.val x
  have hx' : E[Γ] ⊩ x : F.args.ind s hs.indices := hs.indices_eq is ▸ hx
  have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊩ fs f : hs.projType E F.args f x := by
    induction f using WellFoundedLT.induction with
    | ind f ih =>
      exact Computable.projection hE hΓ h.block h.args hs.toProjectible (.inl f) hx'
        (h.block.fieldTypeAt (fs := fs) hΓ h.args.params f ih)
  refine ⟨hf, fun j => ?_⟩
  have ht := h.block.positive (fs := fs) hE hΓ h.args hf j
  refine ⟨Computable.projection hE hΓ h.block h.args hs.toProjectible (.inr j) hx' ht, ?_⟩
  by_cases hz : (E.get F.args.head).block.level{F.args.levels} = .zero
  · have hl := (hE.entryWF F.args.head).block.projection_positive_level hs.toProjectible j
    dsimp only at ht
    rw [inst_eq_zero_of_le hl F.args.levels hz] at ht
    exact .proof ht
  exact .neutral (.proj (hn hz))

theorem record (hu : F.level ≠ .zero) (hs : IsStructure ι s c)
    (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne)
    (hr : ∀ j, Reflects E Γ ((F.field E s c j).subst
      (Fin.append Subst.id fun f : Fin (ι.ctors s c).nfields => .proj f.val x))) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  have ⟨hf, hj⟩ := h.projections hE hΓ hx hs hn
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := fun f => .proj f.val x
  let rs : Subst ζ ℓ (ι.ctors s c).nposFields n := fun j => .proj ((ι.ctors s c).nfields + j.val) x
  have ht := Computable.motiveResult hE hΓ (h.motives s) hi hx
  have ht' := h.typed hE hΓ hi hx
  have hb := Computable.iotaRhs (fs := fs)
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
    (hr : ∀ c, IsStructure ι s c → ∀ j,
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
  by_cases hs : ∃ c, IsStructure ι s c
  · have ⟨c, hs⟩ := hs
    exact h.record hE hΓ hi hx hu hs hn (hr c hs)
  exact h.neutral hE hΓ hi hx hl hu (not_exists.mp hs)
    (.recr hz (hn hz) fun c h => (hs ⟨c, h⟩).elim)

end

section

variable {c : Fin (ι.nctors s)} {y : Expr ζ ℓ n}
  {qs : Subst ζ ℓ ι.nparams n} {bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nposFields n}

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
    have ⟨ht, hx'⟩ := hx
    have ⟨_, _, _, _, _, hp⟩ := Layer.ind_inv hz ht
    rw [hp] at hx'
    exact ⟨ht, hp.symm ▸ ⟨hxy.right, Accessible.heads hh hx'.rel⟩⟩
  have hm {a b : Expr ζ ℓ n} (he : E[Γ] ⊢ a ≡ b : F.args.ind s is) :=
    motiveResult_congr (F := F) (h.motives s).typed (fun i => (hi i).typed) he
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  apply Computable.expandHeads hE hΓ (F.apply s is) hh hx.typed
  · intro a b hs hab hby
    have he := h.congr hE hΓ hi hab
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
    (hr : ∀ j, E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j)
    (hih : ∀ j, E[Γ] ⊩ F.iotaIH E s c fs rs j :
      ((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (rs j)) :
    let x := Expr.ctor F.args.head s c F.args.levels qs bs fs rs
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  dsimp
  have he := Defeq.ctor_congr (a₁ := F.args) (a₂ := ⟨F.args.head, F.args.levels, qs, bs⟩)
    (s := s) (c := c) (fds₁ := fs) (fds₂ := fs) (posFds₁ := rs) (posFds₂ := rs)
    hE (.id hΓ) ⟨rfl, rfl, hp, ha⟩ (fun f => (hf f).typed) (fun j => (hr j).typed)
  have hd := iota (F := F) (s := s) (c := c) (fs := fs) (rs := rs)
    hE hΓ (h.typed hE hΓ hi hx) (he.symm.retype hE hΓ hx.typed)
  have hb := Computable.iotaRhs (F := F) (s := s) (c := c) (fs := fs) (rs := rs)
    hE hΓ (h.minorType hu s c) (h.minors s c) hf hr hih
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  exact (hb.conv hE hΓ ht hd.right).expand (.iota hz) hd

end

end ComputableEliminator

end ComputableEliminator

section Reflected

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
  {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

theorem ComputableSubst.extendOrdinary (w : ComputableSubst E Γ Δ σ)
    (hf : ∀ f, E[Δ] ⊩ fs f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr
      F.args.levels (F.args.params.comp σ) fs f) :
    ComputableSubst E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      Δ (Fin.append σ fs) :=
  w.extendFamily fun f => by simpa using hf f

theorem ofEliminator_inst (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (x : Expr ζ ℓ n) :
    (Lifting.ofEliminator F s is).predicate.inst x = motiveResult (F.motive s) is x ∧
    (Lifting.ofEliminator F s is).value.inst x = F.apply s is x := by
  have hi : Subst.comp (fun i => (is i).wk) (Subst.id.extend x) = is := by
    funext i
    simp [Expr.wk_subst_extend]
  simp [Lifting.ofEliminator, Expr.inst, Expr.wk_subst_extend, hi]

theorem Reflects.ofEliminator (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : ComputableEliminator E Γ F)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (he : ∀ x, E[Γ] ⊩ x : F.args.ind s is →
      ((E.get F.args.head).block.level{F.args.levels} ≠ .zero → E[Γ] ⊢ x whne) →
      E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x) :
    Reflects E Γ (.ofEliminator F s is) := by
  constructor
  intro x hx hr
  have ⟨hp, hv⟩ := ofEliminator_inst F s is x
  rw [hp, hv]
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  exact ⟨ht, he x hx fun hz => by
    cases hr with
    | neutral hn => exact hn
    | proof h₀ =>
      have hA := Computable.ind hE hΓ h.block h.args hi
      exact (hz ((Defeq.uniqTy hE hΓ hA.typed h₀.typed).sort_inj hE hΓ)).elim⟩

theorem ValidEliminator.reflected (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hr : InputSections E (Reflects E) Δ (F.subst σ))
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) m)
    (hi : ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType
      F.args.levels s (F.args.params.comp σ) is i)
    (x : Expr ζ ℓ m) (hx : E[Δ] ⊩ x : (F.args.subst σ).ind s is)
    (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero → E[Δ] ⊢ x whne) :
    E[Δ] ⊩ (F.subst σ).apply s is x : motiveResult ((F.motive s).subst σ) is x := by
  induction h using ValidEliminator.rec
    (motive_2 := fun {n} Γ {ι} F {d} fd q _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      E[Γ] ⊨ ok → ValidMotives E Γ F → ComputableSubst E Γ Δ σ →
      InputSections E (Reflects E) Δ (F.subst σ) → d.Nonrecursive →
      Reflects E Δ ((fd.interpret E F q).subst σ))
    generalizing m with
  | @intro n Γ ι F hF hl hc hq ih =>
    have h : ValidEliminator E Γ F := ⟨hF, hl, hc, hq⟩
    have hh := h.computable hE hΓ w hr
    apply hh.reflected hE w.target hi hx hn
    intro c hs j
    let fs : Subst ζ ℓ (ι.ctors s c).nfields m := fun f => .proj f.val x
    have hf := (hh.projections hE w.target hx hs hn).1
    have hΞ := hF.args.ordinaryCtx hΓ s c
    have hw := w.extendOrdinary (F := F) (s := s) (c := c) (fs := fs) hf
    have hj := ih s c j hΞ (hF.substitution .wkN) hw (by simpa using hr) (hs.no_recursive j)
    change Reflects E Δ (((F.subst σ).field E s c j).subst (Fin.append Subst.id fs))
    rw [← Eliminator.field_subst, Lifting.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
    exact hj
  | skip ht _ _ w _ _ =>
    rw [PosField.interpret_skip, PosField.skip, Lifting.const_subst]
    exact .const (ht.subst w)
  | @pi n Γ ι F d t u b q ht hb ih m Δ σ hΓ hF w hr hd =>
    have .pi hd := hd
    let B := b.interpret E (F.subst Subst.wk) q
    have hF' := hF.substitution (ValidSubst.wkN (Θ := .snoc .nil t))
    rw [PosField.interpret, Lifting.pi_subst]
    apply Reflects.pi (v := b.level E (E.get F.args.head).block F.args.levels) hE w.target (ht.subst w)
    · intro k Θ τ hτ x hx
      change E[Θ] ⊩ (B.type.subst σ.lift).subst (τ.extend x) : .sort _
      rw [Expr.subst_subst, Subst.lift_comp_extend]
      exact (hb.predicate hE hF').type.subst ((w.map hτ).snoc (by simpa using hx))
    intro k Θ τ hτ x hx
    rw [Lifting.subst_subst, Subst.lift_comp_extend]
    exact ih (.snoc hΓ ⟨_, ht⟩) hF' ((w.map hτ).snoc (by simpa using hx))
      (by simpa using hr.map hτ) hd
  | leaf _ _ _ _ _ hd => cases hd
  | @input n Γ ι F i xs hx m Δ σ _ _ w hr _ =>
    rw [PosField.interpret_subst]
    exact hr.input i (.id w.target) (xs.comp σ) (fun j => by simpa using (hx j).subst w)
  | @nested n Γ ι F κ fields t η ds args ls ps is u ms cs qs es _ hG hi ih ihG m Δ σ hΓ hF w hr hd =>
    have .nested hd := hd
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    have ⟨hm, _, _, _⟩ := hG
    have hr' : InputSections E (Reflects E) Δ (G.subst σ) := by
      apply InputSections.of_subst w
      intro i k Θ τ hτ xs hw
      exact ih i (hm.args.inputCtx hΓ i) (hF.substitution .wkN) hw (by simpa using hr.map hτ) (hd i)
    have hj i : E[Δ] ⊩ (is.comp σ) i : (E.get η).block.indexType ls t (ps.comp σ) (is.comp σ) i := by
      simpa using (hi i).subst w
    rw [PosField.interpret, Lifting.ofEliminator_subst]
    exact Reflects.ofEliminator (F := G.subst σ) (s := t) (is := is.comp σ)
      hE w.target (hG.computable hE hΓ w hr') hj (ihG hΓ w hr' t (is.comp σ) hj)

end Reflected

section Section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

theorem ValidEliminator.sectionAt {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
    (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F) (w : ComputableSubst E Γ Δ σ)
    (hi : ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) is i)
    (hs : InputSections E (Section E) Δ (F.subst σ)) :
    Section E Δ (.ofEliminator (F.subst σ) s is) :=
  .eliminate hΓ h w hi hs.input (Reflects.ofEliminator (F := F.subst σ) (s := s) (is := is)
    hE w.target (h.computable hE hΓ w hs.reflects) hi (h.reflected hE hΓ w hs.reflects s is hi))

theorem ValidChoice.sectionAt {k : Nat} {Θ : Ctx ζ ℓ 0 k} {G : Eliminator ζ ℓ k ι}
    {ρ : Subst ζ ℓ k m} (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (hF : ValidMotives E Γ F) (h : ValidChoice E Γ F fd q)
    (w : ComputableSubst E Γ Δ σ) (hs : InputSections E (Section E) Δ (F.subst σ))
    (hΘ : E[Θ] ⊨ ok) (hg : ValidEliminator E Θ G) (v : ComputableSubst E Θ Δ ρ)
    (he : F.subst σ = G.subst ρ) :
    Section E Δ ((fd.interpret E F q).subst σ) := by
  induction h using ValidChoice.rec
    (motive_1 := fun {_} _ {_} _ _ => True) generalizing m with
  | intro => trivial
  | skip ht =>
    rw [PosField.interpret_skip, PosField.skip, Lifting.const_subst]
    exact .computed fun x hx => by
      simpa [Lifting.const, Expr.inst, Expr.wk_subst_extend] using show _ ∧ _ from ⟨ht.subst w, hx⟩
  | @pi n Γ ι F d t u b q ht hb ih =>
    let B := b.interpret E (F.subst Subst.wk) q
    have hΓ' : E[Γ.snoc t] ⊨ ok := .snoc hΓ ⟨_, ht⟩
    have hF' := hF.substitution (ValidSubst.wkN (Θ := .snoc .nil t))
    have hB := (hb.predicate hE hF').type
    rw [PosField.interpret, Lifting.pi_subst]
    have hd {p} {Ξ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p} (hτ : Embedding E Δ Ξ τ)
        (x : Expr ζ ℓ p) (hx : E[Ξ] ⊩ x : (t.subst σ).subst τ) :
        E[Ξ] ⊩ (B.type.subst σ.lift).subst (τ.extend x) :
          .sort (b.level E (E.get F.args.head).block F.args.levels) := by
      rw [Expr.subst_subst, Subst.lift_comp_extend]
      exact hB.subst ((w.map hτ).snoc (A := t) (by simpa using hx))
    have hc {p} {Ξ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p} (hτ : Embedding E Δ Ξ τ)
        (x : Expr ζ ℓ p) (hx : E[Ξ] ⊩ x : (t.subst σ).subst τ) :
        Section E Ξ ((B.subst σ.lift).subst (τ.extend x)) := by
      rw [Lifting.subst_subst, Subst.lift_comp_extend]
      exact ih hΓ' hF' ((w.map hτ).snoc (A := t) (by simpa using hx))
        (by simpa using hs.map hτ) hg (v.map hτ) (by simpa using congrArg (·.subst τ) he)
    exact .pi (ht.subst w) hd hc (.pi hE w.target (ht.subst w) hd fun hτ x hx => (hc hτ x hx).reflects)
  | @leaf n Γ ι F s is hi =>
    have hj j : E[Δ] ⊩ (is.comp σ) j : (E.get (F.subst σ).args.head).block.indexType
        (F.subst σ).args.levels s (F.subst σ).args.params (is.comp σ) j := by
      simpa using (hi j).subst w
    rw [PosField.interpret, Lifting.ofEliminator_subst]
    rw [he] at hs hj ⊢
    exact hg.sectionAt hE hΘ v hj hs
  | @input n Γ ι F i xs hx =>
    rw [PosField.interpret_subst]
    exact hs.input i (.id w.target) (xs.comp σ) (fun j => by
      simpa using (hx j).subst w)
  | @nested n Γ ι F κ fields t η ds args ls ps is u ms cs qs es hargs hG hi ih _ =>
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    have ⟨hM, _, _, _⟩ := hG
    change Section E Δ ((Lifting.ofEliminator G t is).subst σ)
    rw [Lifting.ofEliminator_subst]
    refine hG.sectionAt hE hΓ w (fun j => by simpa [G, Eliminator.ofLiftings] using (hi j).subst w)
      (InputSections.of_subst (F := G) (P := Section E) w ?_)
    intro i p Ξ τ hτ xs hw
    exact ih i (hM.args.inputCtx hΓ i) (hF.substitution ValidSubst.wkN) hw
      (by simpa using hs.map hτ) hg (v.map hτ) (by simpa using congrArg (·.subst τ) he)

variable {s : Fin ι.nsorts}

theorem ValidEliminator.field (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hs : InputSections E (Section E) Δ (F.subst σ))
    {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
    (wf : ComputableSubst E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      Δ (Fin.append σ fs)) (j : Fin (ι.ctors s c).nposFields) :
    Section E Δ (((F.subst σ).field E s c j).subst (Fin.append Subst.id fs)) := by
  let Ξ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  have ⟨hF, _, _, hq⟩ := h
  have hΞ : E[Γ ++ Ξ] ⊨ ok := hF.args.ordinaryCtx hΓ s c
  rw [← Eliminator.field_subst, Lifting.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
  exact (hq s c j).sectionAt hE hΞ (hF.substitution .wkN) wf
    (by simpa using hs) hΓ h w (by simp)

end Section

section SectionReflection

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Lifting ζ ℓ n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {A x : Expr ζ ℓ n}

theorem Section.atomic {u : Level ℓ} {y : Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Section E Γ a)
    (hn : E[Γ] ⊢ A ⇓ y : .sort u) (hy : Atomic u y)
    (he : E[Γ] ⊢ A ≡ a.type typ) (hx : E[Γ] ⊩ x : a.type) :
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x := by
  have ⟨hr, _⟩ := hx
  have ⟨eu, hz⟩ := hn.of_typeEq hE hΓ he hr.typeNorm
  by_cases hu : u = .zero
  · have ht := Computable.universe hr
    rw [← eu, hu] at ht
    exact h.reflects.apply _ hx (.proof ht)
  cases h with
  | computed hc => exact hc _ hx
  | pi =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv hz
    exact (hu hy.pi_zero).elim
  | eliminate =>
    obtain ⟨_, _, _, _, rfl⟩ := hz.ind_inv
    exact (hu hy.ind_zero).elim

end SectionReflection

section Elimination

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
  {is : Subst ζ ℓ (ι.nindices s) n} {A x : Expr ζ ℓ n} {a : Lifting ζ ℓ n}

theorem FieldAccessible.sectionAt (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : FieldAccessible E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ A x)
    (ha : Section E Γ a) (he : E[Γ] ⊢ A ≡ a.type typ) (hx : E[Γ] ⊩ x : a.type) :
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x := by
  induction h using FieldAccessible.rec
    (motive_1 := fun {n} Γ {ι} η s ls ps as x _ =>
      ∀ {F : Eliminator ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n},
      E[Γ] ⊢ ok → ComputableEliminator E Γ F → Reflects E Γ (.ofEliminator F s is) →
      (∀ {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n},
        (∀ f, E[Γ] ⊩ fs f :
          ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) →
        ∀ j, Section E Γ ((F.field E s c j).subst (Fin.append Subst.id fs))) →
      F.args.head = η → F.args.levels = ls →
      F.level ≠ .zero → (E.get η).block.level{ls} ≠ .zero →
      (∀ p, E[Γ] ⊢ F.args.params p ⇓ ps p : (E.get η).block.paramType ls F.args.params p) →
      (∀ i, E[Γ ++ (E.get η).block.inputTele ls F.args.params i] ⊢
        F.args.inputs i ⇓ as i : .sort ((E.get η).block.inputLevels i){ls}) →
      (∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) →
      E[Γ] ⊩ x : F.args.ind s is →
      E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x) with
  | @neutral n Γ ι η s ls ps as _ _ y _ _ hh _ hn _ F is hΓ hf hr _ hη hl _ hz _ _ hi hx =>
    subst η ls
    apply hf.ofHeads hE hΓ hi hz hx hh
    intro hy
    have h := (hr.apply _ hy (.neutral hn.whne)).2
    have ⟨hp, hv⟩ := ofEliminator_inst F s is y
    rw [hp, hv] at h
    exact h
  | @ctor n Γ ι b s c ps as x fs rs _ _ hh hq hj _ hr ho hc ih F is hΓ hf _ hs hη hl hu hz hp ha hi hx =>
    have ⟨η, ls, qs, bs⟩ := b
    change F.args.head = η at hη
    change F.args.levels = ls at hl
    subst η ls
    let b : IndArgs ζ ℓ n ι := ⟨F.args.head, F.args.levels, qs, bs⟩
    have hI := (hE.entryWF F.args.head).block
    have ep p := (hp p).defeq hE hΓ (hq p)
    have ei := Normalises.inputs_defeq hE hI hΓ ep ha hj
    have hP := Computes.computable (ℓ := ℓ) hE (rank (E.get F.args.head).block.level{F.args.levels})
    have hfs f := (hP.ordinary
      hI hf.block hΓ hz le_rfl hP hf.args.params ep
      f (fun g _ => by simpa using ho (.id hΓ) g)).1
    have et j := (hI.ctors s c).positiveFieldExpr_congr (a₁ := F.args) (a₂ := b)
      hE (.id hΓ) j ⟨rfl, rfl, ep, ei⟩ (fun f => (hfs f).typed)
    have hrs j : E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j := by
      have ht := hf.block.positive hE hΓ hf.args hfs j
      have hj := hc (.id hΓ) j
      simp only [Expr.subst_id] at hj
      exact ((ht.decode hE hΓ).fieldAccessible hE hP hΓ ((hI.ctors s c).positiveBound hz j)).mpr
        ⟨.defeqDF (et j).symm (hr j).typed, hj.conv (.ofDefEq (et j).symm)⟩
    apply hf.ofHeads hE hΓ hi hz hx hh
    intro hy
    apply hf.ctor hE hΓ hi hz hu hy ep ei hfs hrs
    intro j
    have ih' := ih (.id hΓ) j hΓ (hs hfs j)
    simp only [Expr.subst_id] at ih'
    exact (ih' (by rw [Eliminator.field_subst_type]; exact .ofDefEq (et j).symm)
      (by rw [Eliminator.field_subst_type]; exact hrs j)).2
  | atom ht hn hy _ => exact ha.atomic hE hΓ hn hy (ht.symm.trans he) hx
  | @pi n Γ A D B d c u f ht hn hu _ _ ih =>
    have e := ht.symm.trans he
    cases ha with
    | computed h => exact h _ hx
    | @pi _ _ t v w b hd hb hs _ =>
      have ⟨ed, _, eb⟩ := e.forallE_inj hE hΓ
      have hπ := Computable.forallE hE hΓ hd hb
      apply Computable.piValue hE hΓ hd
      intro m Δ σ hσ y hy
      have ed' := ed.substitution hσ.typed
      have eb' := eb.substitution (SubstEq.extend hy.typed hσ.typed)
      have hp := hπ.map hσ
      rw [Expr.subst] at hp
      have hc := hb hσ y hy
      rw [← Expr.inst_subst_lift] at hc
      have hz := Computable.app hE hσ.target hp hc (hx.map hσ) hy
      rw [Expr.inst_subst_lift] at hz
      exact ih hσ y ⟨ed'.symm.conv hy.typed, _, hy⟩ hσ.target (hs hσ y hy) eb' hz
    | eliminate =>
      have ⟨hr, _⟩ := hx
      have ⟨_, hy⟩ := hn.of_typeEq hE hΓ e hr.typeNorm
      have ⟨_, _, _, _, ey⟩ := hy.ind_inv
      cases ey
  | @ind n Γ _ _ _ _ _ _ _ _ _ x ht hn hz _ ih =>
    have e := ht.symm.trans he
    cases ha with
    | computed h => exact h _ hx
    | pi =>
      have ⟨hr, _⟩ := hx
      have ⟨_, hy⟩ := hn.of_typeEq hE hΓ e hr.typeNorm
      have ⟨_, _, _, _, _, _, ey⟩ := forallE_inv hy
      cases ey
    | @eliminate m _ Δ _ σ ι F s is hΔ hF w hi hs href =>
      have hs' : InputSections E (Section E) _ (F.subst σ) := ⟨hs⟩
      have hf := hF.computable hE hΔ w hs'.reflects
      have ⟨hr, _⟩ := hx
      have ⟨_, hy⟩ := hn.of_typeEq hE hΓ e hr.typeNorm
      have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s is x
      rw [hp, hv]
      have ht := Computable.motiveResult hE hΓ (hf.motives s) hi hx
      refine ⟨ht, ?_⟩
      by_cases hu : F.level = .zero
      · change E[Γ] ⊩ _ : Expr.sort F.level at ht
        rw [hu] at ht
        exact .of_proof hE hΓ ht (hf.typed hE hΓ hi hx)
      cases hy.canonical_type .ind with
      | ind hp ha _ =>
        exact ih hΓ hf href (fun hfs j => hF.field hE hΔ w hs' (w.extendOrdinary hfs) j)
          rfl rfl hu hz hp ha hi hx

theorem Valid.recr (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (hs : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊨ F.sections i : F.predicates i)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊨ x : F.args.ind s is) :
    E[Γ] ⊨ F.apply s is x : Inductive.motiveResult (F.motive s) is x := by
  constructor
  intro m Δ σ w
  have ⟨hm, _, _, _⟩ := h
  have hs' := InputSections.of_valid w hm hs
  have hi' i : E[Δ] ⊩ (is.comp σ) i :
      (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) (is.comp σ) i := by
    have h := (hi i).subst w
    rw [Inductive.indexType_subst] at h
    exact h
  have hA := Computable.ind
    hE w.target hm.args.block (.of_valid w hm.args.params hm.args.inputs) hi'
  have hx' := hx.subst w
  rw [IndArgs.ind_subst] at hx'
  have ha := ((hA.decode hE w.target).fieldAccessible hE (Computes.computable hE _) w.target le_rfl).mp hx'
  have hsec := h.sectionAt hE hΓ w hi' hs'
  have hc := (ha.2.sectionAt hE w.target hsec (.ofDefEq hA.typed) hx').2
  have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s (is.comp σ) (x.subst σ)
  rw [hp, hv] at hc
  rw [Eliminator.apply_subst, Inductive.motiveResult_subst]
  exact hc

end Elimination

end Metalean.Normalisation

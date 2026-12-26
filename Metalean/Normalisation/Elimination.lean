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

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}

section Case

variable {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nposFields n}

theorem Computable.iotaRhs (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ht : ∃ u, u ≠ .zero ∧ E[Γ] ⊩ F.caseFnType E s c : .sort u)
    (hc : E[Γ] ⊩ F.minor s c : F.caseFnType E s c)
    (hf : ∀ f, E[Γ] ⊩ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f)
    (hr : ∀ j, E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j)
    (hi : ∀ j, E[Γ] ⊩ F.iotaIH E s c fs rs j :
      ((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (rs j)) :
    E[Γ] ⊩ F.iotaRhs E s c fs rs : F.iotaType E s c fs rs := by
  have ⟨_, hu, ht⟩ := ht
  rw [Eliminator.caseFnType, Eliminator.caseTele, Ctx.pi, Tele.foldr_append] at ht hc
  rw [← Expr.subst_id (Tele.foldr Expr.forallE _ _)] at ht
  have ⟨⟨_, hv, ht'⟩, hc'⟩ := Computable.apps_nonzero (xs := fs) hE hΓ hu ht (by simpa using hf)
  have ⟨_, ha⟩ := Computable.apps_nonzero hE hΓ hv ht'
    (Lifting.forall_interleave (motive := fun _ e t => E[Γ] ⊩ e : t)
      (fun j => by rw [Eliminator.field_subst_type]; exact hr j) hi)
  rw [← Eliminator.caseType_subst_case E F s c fs rs (F.iotaIH E s c fs rs)]
  exact ha (hc' (by simpa using hc))

end Case

section Motive

open Inductive

variable {k : Nat}
  {Θ : Ctx ζ ℓ n (n + k)} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  {F : Eliminator ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

/-- The block and its ordinary and nestable arguments are valid in the normalisation model. -/
structure ValidArgs (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) : Prop where
  block : ValidBlock E ℓ (E.get a.head).block
  params : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p
  inputs : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
    .sort ((E.get a.head).block.inputLevels i){a.levels}

@[inherit_doc ValidArgs] scoped macro:65 E:term:66 "[" Γ:term "]" " ⊨ " a:term:arg &" args" :
    term =>
  `(ValidArgs $E $Γ $a)

@[app_unexpander ValidArgs]
meta def ValidArgs.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $a) => `($E[$Γ] ⊨ $a args)
  | _ => throw ()

/-- The arguments, input predicates and motives of `F` are valid at their declared types. -/
structure ValidMotives (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  args : E[Γ] ⊨ F.args args
  predicates : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
    (F.args.inputs i)] ⊨ F.predicates i : .sort (F.predLevels i)
  motives : ∀ s, E[Γ] ⊨ F.motive s : F.motiveType s E

@[inherit_doc ValidMotives] scoped macro:65
  E:term:66 "[" Γ:term "]" " ⊨ " F:term:arg &" motives" : term =>
  `(ValidMotives $E $Γ $F)

@[app_unexpander ValidMotives]
meta def ValidMotives.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $F) => `($E[$Γ] ⊨ $F motives)
  | _ => throw ()

theorem ValidSubst.wkN : E[Γ ++ Θ] ⊨ Subst.wkN k ⊣ Γ := by
  apply ValidSubst.of_valid
  intro i
  have h := Valid.var (E := E) (Γ := Γ ++ Θ) (i.castAdd k)
  rw [Ctx.get_append, Expr.wkN_eq_subst] at h
  exact h

theorem ValidArgs.substitution (h : E[Γ] ⊨ a args) (w : E[Δ] ⊨ σ ⊣ Γ) :
    E[Δ] ⊨ (a.subst σ) args := by
  refine ⟨h.block, fun p => by simpa using (h.params p).substitution w, ?_⟩
  intro i
  simpa using (h.inputs i).substitution
    (w.liftN ((E.get a.head).block.inputTele a.levels a.params i))

theorem ValidMotives.substitution (h : E[Γ] ⊨ F motives) (w : E[Δ] ⊨ σ ⊣ Γ) :
    E[Δ] ⊨ (F.subst σ) motives := by
  refine ⟨h.args.substitution w, ?_, fun s => by simpa using (h.motives s).substitution w⟩
  intro i
  simpa using (h.predicates i).substitution
    ((w.liftN ((E.get F.args.head).block.inputTele F.args.levels F.args.params i)).lift
      (F.args.inputs i))

theorem ValidArgs.inputCtx (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ a args) (i : Fin ι.nnestables) :
    E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ ok :=
  ValidCtx.substN (h.block.inputs a.levels i) hΓ (.params h.params)

theorem ValidArgs.ordinaryCtx (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ a args)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[Γ ++ ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params] ⊨ ok := by
  have hΔ := h.block.ordinary a.levels s c
  rw [Ctx.instL_append] at hΔ
  exact ValidCtx.substN hΔ hΓ (.params h.params)

theorem ValidArgs.motiveType (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ F.args args)
    (s : Fin ι.nsorts) :
    ∃ u, E[Γ] ⊨ F.motiveType s E : .sort u := by
  let I := (E.get F.args.head).block
  let Ξ := I.indexTele F.args.levels s F.args.params
  let a := F.args.subst (Subst.wkN (ι.nindices s))
  let is : Subst ζ ℓ (ι.nindices s) (n + ι.nindices s) := Expr.boundVars n (ι.nindices s) 0
  have hΞ : E[Γ ++ Ξ] ⊨ ok := by
    have h₀ := h.block.indices F.args.levels s
    rw [Inductive.argTele, Ctx.instL_append] at h₀
    exact ValidCtx.substN h₀ hΓ (.params h.params)
  have ha : E[Γ ++ Ξ] ⊨ a args := h.substitution .wkN
  have hi i : E[Γ ++ Ξ] ⊨ is i : I.indexType a.levels s a.params is i := by
    have hv := Valid.var (E := E) (Γ := Γ ++ I.indexTele F.args.levels s F.args.params) (i.natAdd n)
    have hp : a.params = fun p => (F.args.params p).wkN (ι.nindices s) :=
      funext fun p => ((F.args.params p).wkN_eq_subst _).symm
    rw [hp]
    rw [Inductive.indexTele_get] at hv
    exact hv
  have hmaj := Valid.ind hE ha.block ha.params ha.inputs hi
  exact Valid.piTele hE (.snoc hΞ ⟨_, hmaj⟩) (.sort F.level)

theorem Computable.motiveResult (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hm : E[Γ] ⊩ F.motive s : F.motiveType s E)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊩ x : F.args.ind s is) :
    E[Γ] ⊩ motiveResult (F.motive s) is x : .sort F.level := by
  let Ξ := (E.get F.args.head).block.indexTele F.args.levels s F.args.params
  let A := (F.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars n (ι.nindices s) 0)
  have ⟨hr, _⟩ := hm
  have ⟨_, ht⟩ := hr.normalises
  have hu := Normalises.pi_ne_zero
    (fun he => he.level_unique (normal_sort _ _ _) ▸ Level.succ_ne_zero _) ht
  have hd := Computable.universe hr
  rw [Eliminator.motiveType, Ctx.pi, Tele.foldr_snoc] at hd hm
  have ⟨⟨_, hv, hπ⟩, hap⟩ := Computable.apps_nonzero (Δ := Ξ) (σ := Subst.id) (xs := is)
    (B := .forallE A (.sort F.level)) hE hΓ hu (by simpa using hd) (fun i => by
      simpa [Ξ] using hi i)
  have hf := hap (by simpa using hm)
  have hA : A.subst (Fin.append Subst.id is) = F.args.ind s is := by
    simp only [IndArgs.ind_subst, IndArgs.subst_subst, Subst.wkN_comp_append, IndArgs.subst_id, A]
    congr 1
    funext i
    simp [Expr.boundVars, Expr.subst]
  simp only [Expr.subst, hA] at hπ hf
  exact (hπ.app_nonzero hE hΓ hv hx).2 hf

theorem Valid.motiveResult (hE : E ⊢ ok)
    (hm : E[Γ] ⊨ F.motive s : F.motiveType s E)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊨ x : F.args.ind s is) :
    E[Γ] ⊨ motiveResult (F.motive s) is x : .sort F.level := by
  constructor
  intro m Δ σ w
  rw [Inductive.motiveResult_subst]
  exact Computable.motiveResult (F := F.subst σ) hE w.target
    (by simpa using hm.subst w) (fun i => by simpa using (hi i).subst w) (hx.subst w)

end Motive

section Lifting

variable {t f : Expr ζ ℓ n} {u v : Level ℓ} {b : Lifting ζ ℓ (n + 1)}

theorem Valid.piPredicate (hE : E ⊢ ok) (ht : E[Γ] ⊨ t : .sort u)
    (hb : E[Γ.snoc t] ⊨ b.type : .sort v)
    (hp : E[(Γ.snoc t).snoc b.type] ⊨ b.predicate : .sort b.level) :
    E[Γ.snoc (.forallE t b.type)] ⊨ (Lifting.pi t u b).predicate :
      .sort (Lifting.pi t u b).level := by
  refine (ht.wk _).forallE hE ⟨?_⟩
  intro m Δ σ w
  rw [← Subst.extend_wk_comp σ, ← Subst.extend_wk_comp (Subst.wk.comp σ)] at w ⊢
  have ⟨w, hx⟩ := w.of_snoc
  have ⟨w, hf⟩ := w.of_snoc
  rw [Expr.wk_subst_extend] at hx
  have wx := w.snoc hx
  have hy := Computable.app hE w.target ((ht.forallE hE hb).subst w) (hb.subst wx) hf hx
  simpa [Subst.extend_comp, Expr.applyBound, Expr.subst, Expr.wk_subst_extend] using
    hp.subst (wx.snoc hy)

theorem Computable.piValue (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ t : .sort u)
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
    simpa [P, V, ψ, Subst.extend_comp, Expr.applyBound, Expr.subst, Expr.wk_subst_extend]
      using h hσ x hx)
  simpa [Lifting.pi, Expr.inst, Expr.subst, Expr.wk_subst_extend, P, V, ψ] using hp

end Lifting

section Choice

set_option hygiene false in
macro:65 (name := ValidEliminator.notation)
  E:term:66 "[" Γ:term "]" " ⊨ " F:term:arg &" elim" : term =>
  `(ValidEliminator $E $Γ $F)

set_option hygiene false in
notation:65 (name := ValidChoice.notation)
  E "[" Γ "]" " ⊨ " "[" F "; " fd "] " q:66 => ValidChoice E Γ F fd q

variable {ι : IndSig} {F : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}
  {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d} {σ : Subst ζ ℓ n m}

mutual

/--
The motives, methods and choices are valid and the block permits elimination into
the target sort.
-/
judgement ValidEliminator (E : Env ζ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι → Prop where

  E[Γ] ⊨ F motives
  (E.get F.args.head).block.RecAllowed E F.level
  ∀ s c, E[Γ] ⊨ F.minor s c : F.caseFnType E s c
  ∀ s c j,
    E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊨
    [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j
  ──────────────────── intro {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
  E[Γ] ⊨ F elim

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
  E[Γ] ⊨ [F; fd] .skip

  E[Γ] ⊨ t : .sort u
  E[Γ.snoc t] ⊨ [F.subst Subst.wk; b] q
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t u} {b : PosField ζ ℓ (n + 1) d} {q}
  E[Γ] ⊨ [F; .pi t u b] .pi q

  ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i
  ──────────────────── leaf {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
  E[Γ] ⊨ [F; .leaf is] .leaf

  ∀ j, E[Γ] ⊨ xs j : (E.get F.args.head).block.inputType F.args.levels F.args.params i xs j
  ──────────────────── input {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) n}
  E[Γ] ⊨ [F; .input xs] .input

  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊨ [F.subst (Subst.wkN _); args i] es i
  E[Γ] ⊨
    (Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩) elim
  ∀ i, E[Γ] ⊨ is i : (E.get η).block.indexType ls t ps is i
  ──────────────────── nested {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields} {t : Fin κ.nsorts} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls : Fin κ.nlevels → Level ℓ} {ps : Subst ζ ℓ κ.nparams n}
    {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es}
  E[Γ] ⊨ [F; .nested η ls ps args is] .nested ⟨u, ms, cs, qs⟩ es

end

attribute [inherit_doc ValidEliminator] ValidEliminator.notation
attribute [inherit_doc ValidChoice] ValidChoice.notation

@[app_unexpander ValidEliminator]
meta def ValidEliminator.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $F) => `($E[$Γ] ⊨ $F elim)
  | _ => throw ()

theorem ValidEliminator.reify (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok)
    (h : E[Γ] ⊨ F elim) (w : E[Δ] ⊩ σ ⊣ Γ) :
    let G := F.subst σ
    ∃ (ms : Fin ι.nsorts → Nf E ℓ m)
      (cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Nf E ℓ m)
      (qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
        Form.Choice E ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)),
    (∀ s, E[Δ] ⊢ G.motive s ⇓ ms s : G.motiveType s E) ∧
    (∀ s c, E[Δ] ⊢ G.minor s c ⇓ cs s c : G.caseFnType E s c) ∧
    ∀ s c j,
      E[Δ ++ ((E.get G.args.head).block.ctors s c).ordinaryFieldTele
        G.args.levels G.args.params] ⊢
      [G.subst (Subst.wkN _); G.args.posField E s c j] G.choices s c j ⇓ qs s c j := by
  induction h using ValidEliminator.rec
    (motive_2 := fun {n} Γ {_} F {_} fd q _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, E[Γ] ⊨ ok → E[Δ] ⊩ σ ⊣ Γ →
      ∃ y, E[Δ] ⊢ [F.subst σ; fd.subst σ] q.subst σ ⇓ y) generalizing m with
  | intro hM _ hc _ ih =>
    have hq s c j := by
      have hΘ := hM.args.ordinaryCtx hΓ s c
      have h := ih s c j hΘ (w.liftN hE hΘ)
      rw [Ctor.ordinaryFieldTeleAux_subst, IndArgs.posField_subst, Eliminator.wkN_subst] at h
      exact h
    have ⟨_, hm⟩ := Fin.exists_forall fun s => ((hM.motives s).subst w).reify hE w.target
    have ⟨_, hc⟩ := Fin.exists_forall fun s =>
      Fin.exists_forall fun c => ((hc s c).subst w).reify hE w.target
    have ⟨_, hq⟩ := Fin.exists_forall fun s =>
      Fin.exists_forall fun c => Fin.exists_forall (hq s c)
    exact ⟨_, _, _, fun s => by simpa using! hm s, fun s c => by simpa using! hc s c, hq⟩
  | skip => exact ⟨.skip, .skip⟩
  | pi ht _ ih hΓ w =>
    have ⟨q', hq⟩ := ih (.snoc hΓ ⟨_, ht⟩) (w.lift hE (ht.subst w))
    exact ⟨.pi q', .pi (by simpa using hq)⟩
  | leaf => exact ⟨.leaf, .leaf⟩
  | input => exact ⟨.input, .input⟩
  | nested _ hG _ ihe ihG hΓ w =>
    have ⟨hM, hr, _, _⟩ := hG
    have hargs i := by
      have hΘ := hM.args.inputCtx hΓ i
      have h := ihe i hΘ (w.liftN hE hΘ)
      rw [Inductive.inputTele_subst, Eliminator.wkN_subst] at h
      exact h
    have ⟨_, he⟩ := Fin.exists_forall hargs
    have h := ihG hΓ w
    dsimp only at h
    rw [Eliminator.ofLiftings_subst] at h
    simp only [PosField.interpret_subst, Eliminator.wkN_subst] at h
    have ⟨_, _, _, hm, hc, hq⟩ := h
    exact ⟨_, .nested hr hm hc hq he⟩

end Choice

section Predicate

variable {k : Nat}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

theorem ValidMotives.ofEliminator (hE : E ⊢ ok) (hF : E[Γ] ⊨ F motives)
    (hi : ∀ i, E[Γ] ⊨ is i :
      (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) :
    E[Γ] ⊨ F.args.ind s is : .sort (E.get F.args.head).block.level{F.args.levels} ∧
    E[Γ.snoc (F.args.ind s is)] ⊨ (Lifting.ofEliminator F s is).predicate : .sort F.level := by
  let T := F.args.ind s is
  refine ⟨Valid.ind hE hF.args.block hF.args.params hF.args.inputs hi, ?_⟩
  have hw : E[Γ.snoc T] ⊨ Subst.wk ⊣ Γ :=
    ValidSubst.wkN (Θ := .snoc .nil T)
  have hi' i : E[Γ.snoc T] ⊨ (is.comp Subst.wk) i :
      (E.get F.args.head).block.indexType F.args.levels s (F.args.subst Subst.wk).params
        (is.comp Subst.wk) i := by
    simpa using (hi i).substitution hw
  have hx : E[Γ.snoc T] ⊨ .var (Fin.last n) :
      (F.args.subst Subst.wk).ind s (is.comp Subst.wk) := by
    rw [← IndArgs.ind_subst, Expr.subst_wk]
    simpa [T] using Valid.var (Γ := Γ.snoc T) (Fin.last n)
  have hp := Valid.motiveResult hE ((hF.substitution hw).motives s) hi' hx
  rw [show is.comp Subst.wk = (fun i => (is i).wk) from funext fun i => (is i).subst_wk] at hp
  simpa [Lifting.ofEliminator, Expr.subst_wk, T] using hp

theorem ValidChoice.predicate (hE : E ⊢ ok) (hF : E[Γ] ⊨ F motives)
    (h : E[Γ] ⊨ [F; fd] q) :
    let a := fd.interpret E F q
    E[Γ] ⊨ a.type : .sort (fd.level E (E.get F.args.head).block F.args.levels) ∧
    E[Γ.snoc a.type] ⊨ a.predicate : .sort a.level := by
  induction h using ValidChoice.rec
    (motive_1 := fun {_} Γ {_} F _ => E[Γ] ⊨ F motives) with
  | intro hm _ _ _ _ => exact hm
  | skip ht =>
    rw [PosField.interpret_skip]
    exact ⟨ht, ht.wk _⟩
  | @pi n Γ ι F d t u b q ht _ ih =>
    have hw : E[Γ.snoc t] ⊨ Subst.wk ⊣ Γ :=
      ValidSubst.wkN (Θ := .snoc .nil t)
    have ⟨hb, hp⟩ := ih (hF.substitution hw)
    exact ⟨ht.forallE hE hb, Valid.piPredicate hE ht hb hp⟩
  | leaf hi => exact ValidMotives.ofEliminator hE hF hi
  | @input n Γ ι F i xs hx =>
    let Ξ := (E.get F.args.head).block.inputTele F.args.levels F.args.params i
    have hτ : E[Γ] ⊨ Fin.append Subst.id xs ⊣ (Γ ++ Ξ) := by
      refine ⟨fun w => ?_⟩
      rw [Subst.append_comp, Subst.id_comp]
      exact w.extendFamily fun j => by simpa [Ξ] using (hx j).subst w
    exact ⟨(hF.args.inputs i).substitution hτ, (hF.predicates i).substitution (hτ.lift _)⟩
  | nested _ _ hi _ ih => exact ValidMotives.ofEliminator hE ih hi

theorem ValidCtx.liftingTele {as : Fin k → Lifting ζ ℓ n} {us : Fin k → Level ℓ}
    (hΓ : E[Γ] ⊨ ok)
    (has : ∀ j, E[Γ] ⊨ (as j).type : .sort (us j) ∧
      E[Γ.snoc (as j).type] ⊨ (as j).predicate : .sort (as j).level) :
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

variable {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem ValidMotives.caseFnType (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ F motives)
    (hq : ∀ j,
      E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊨
      [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j) :
    ∃ u, (u = Level.zero ↔ F.level = .zero) ∧ E[Γ] ⊨ F.caseFnType E s c : .sort u := by
  let I := (E.get F.args.head).block
  let χ := ι.ctors s c
  let Ξ := (I.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Φ := Lifting.tele (F.field E s c)
  let σ₁ : Subst ζ ℓ n (n + χ.nfields) := Subst.wkN χ.nfields
  let σ₂ : Subst ζ ℓ (n + χ.nfields) (n + χ.nfields + 2 * χ.nposFields) :=
    Subst.wkN (2 * χ.nposFields)
  let G := (F.subst σ₁).subst σ₂
  let fs : Subst ζ ℓ χ.nfields (n + χ.nfields + 2 * χ.nposFields) := χ.caseOrdinary
  have hΞ : E[Γ ++ Ξ] ⊨ ok := h.args.ordinaryCtx hΓ s c
  have hF : E[Γ ++ Ξ] ⊨ (F.subst σ₁) motives := h.substitution .wkN
  have hcase : E[Γ ++ F.caseTele E s c] ⊨ ok := by
    rw [Eliminator.caseTele, ← Tele.append_assoc]
    exact ValidCtx.liftingTele hΞ (fun j => (hq j).predicate hE hF)
  have hG : E[Γ ++ F.caseTele E s c] ⊨ G motives := by
    rw [Eliminator.caseTele, ← Tele.append_assoc]
    exact hF.substitution .wkN
  have ⟨hf, hr⟩ := Eliminator.caseFields (Γ := Γ) (F := F) (E := E) (s := s) (c := c)
    (motive := fun e t => E[Γ ++ F.caseTele E s c] ⊨ e : t) Valid.var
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

variable {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {A B x : Expr ζ ℓ n} {u : Level ℓ}

theorem Valid.changeCtx (hE : E ⊢ ok) (hΓ : E[Γ₁] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (h : E[Γ₁] ⊨ x : A) :
    E[Γ₂] ⊨ x : A := by
  constructor
  intro m Θ σ w
  exact h.subst (ValidCtx.relatedOfTypes hΓ w.target fun i {_} hi => by
    have ht := (hw i).substitution w.typed
    rw [Expr.subst_id] at ht
    exact (w.var i).conv hE w.target hi ht)

theorem Valid.changeType (hE : E ⊢ ok) (hΓ : E[Γ₁] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (h : E[Γ₁] ⊨ x : A)
    (ht : E[Γ₂] ⊨ B : .sort u) (hx : E[Γ₂] ⊢ x : B) :
    E[Γ₂] ⊨ x : B :=
  (h.changeCtx hE hΓ hw).conv hE ht hx

end Substitution

section FieldSubstitution

variable {σ : Subst ζ ℓ m n}
  {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Subst ζ ℓ ι.nparams m}

theorem ValidField.substitution {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ m d}
    (h : ValidField E ℓ I ls Δ ps fd) (w : E[Γ] ⊨ σ ⊣ Δ) :
    ValidField E ℓ I ls Γ (ps.comp σ) (fd.subst σ) := by
  induction h using Interpretation.FieldJudgment.rec (motive_1 := fun _ _ =>
    True) generalizing n with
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

theorem ValidField.type {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d}
    {a : IndArgs ζ ℓ n ι} (hE : E ⊢ ok) (ha : E[Γ] ⊨ a args)
    (h : ValidField E ℓ (E.get a.head).block a.levels Γ a.params fd) :
    E[Γ] ⊨ fd.type a : .sort (fd.level E (E.get a.head).block a.levels) := by
  constructor
  intro m Δ σ w
  rw [PosField.type_subst]
  have hA := ComputableArgs.of_valid (a := a) w ha.params ha.inputs
  exact (h.positive ha.block w rfl rfl rfl hA.positive).computable hE w.target

structure ValidChoice.Context (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι)
    {d : FieldSig ι.toIndArity} (fd : PosField ζ ℓ n d) : Prop where
  ctx : E[Γ] ⊨ ok
  motives : E[Γ] ⊨ F motives
  field : ValidField E ℓ (E.get F.args.head).block F.args.levels Γ F.args.params fd

theorem ValidChoice.Context.pi {F : Eliminator ζ ℓ n ι} {t : Expr ζ ℓ n} {u}
    {d : FieldSig ι.toIndArity} {b : PosField ζ ℓ (n + 1) d}
    (h : ValidChoice.Context E Γ F (.pi t u b)) :
    E[Γ] ⊨ t : .sort u ∧ ValidChoice.Context E (Γ.snoc t) (F.subst Subst.wk) b := by
  have .pi ht hb := h.field
  exact ⟨ht, .snoc h.ctx ⟨_, ht⟩, h.motives.substitution (ValidSubst.wkN (Θ := .snoc .nil t)), hb⟩

theorem ValidMotives.posField {F : Eliminator ζ ℓ n ι} (hΓ : E[Γ] ⊨ ok)
    (h : E[Γ] ⊨ F motives) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields) :
    ValidChoice.Context E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.posField E s c j) := by
  refine ⟨h.args.ordinaryCtx hΓ s c, h.substitution .wkN, ?_⟩
  have hd := h.args.block.positive F.args.levels j
  rw [Ctx.instL_append] at hd
  have w := (ValidSubst.params h.args.params).liftN
    (((E.get F.args.head).block.ctors s c).ordinaryTele){F.args.levels}
  have h := ValidField.substitution hd w
  rw [Subst.wkN_comp_liftN] at h
  exact h

end FieldSubstitution

section Parameters

variable {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ n ι} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem ValidEq.indArgs (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok)
    (hb : ValidBlock E ℓ (E.get a₁.head).block)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊨ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i,
      let Ξ := Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i
      E[Ξ] ⊨ ok → E[Ξ] ⊨ a₁.inputs i ≡ a₂.inputs i :
        .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) :
    E[Γ] ⊨ a₁ args ∧ E[Γ] ⊨ a₂ args := by
  have hp₁ p := (hp p).left
  have hp₂ := ValidEq.params hE (hb.params a₁.levels) hp
  have hΞ i := ValidCtx.substN (hb.inputs a₁.levels i) hΓ (.params hp₁)
  have h₁ : E[Γ] ⊨ a₁ args := ⟨hb, hp₁, fun i => (ha i (hΞ i)).left⟩
  have hB := (hE.entryWF a₁.head).block
  have ha₂ (i : Fin ι.nnestables) :
      E[Γ ++ (E.get a₂.head).block.inputTele a₂.levels a₂.params i] ⊨ a₂.inputs i :
        .sort ((E.get a₂.head).block.inputLevels i){a₂.levels} := by
    have hσ := hB.inputTele_congr i (.id (ValidCtx.identity hE hΓ).target)
      (Inductive.paramSubstEq fun p => (hp p).defeq)
    rw [← hη, ← hl]
    exact (ha i (hΞ i)).right.changeCtx hE (hΞ i) hσ.2
  exact ⟨h₁, ⟨hη ▸ hb, fun p => by simpa [← hη, ← hl] using hp₂ p, ha₂⟩⟩

theorem ValidEq.sections (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok)
    (h₁ : E[Γ] ⊨ F₁.args args)
    (hargs : E[Γ] ⊢ F₁.args ≡ F₂.args args)
    (hv : F₁.predLevels = F₂.predLevels)
    (hP : ∀ i,
      E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊨
      F₁.predicates i ≡ F₂.predicates i : .sort (F₁.predLevels i))
    (hs : ∀ i,
      E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊨
      F₁.sections i ≡ F₂.sections i : F₁.predicates i) (i : Fin ι.nnestables) :
    let Ξ := (Γ ++ (E.get F₂.args.head).block.inputTele F₂.args.levels F₂.args.params i).snoc
      (F₂.args.inputs i)
    E[Ξ] ⊨ F₂.predicates i : .sort (F₂.predLevels i) ∧ E[Ξ] ⊨ F₂.sections i : F₂.predicates i := by
  let Δ₁ := Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i
  have hΔ₁ := h₁.inputCtx hΓ i
  have hB := (hE.entryWF F₁.args.head).block
  have ⟨e₁, e₂⟩ := hB.inputTele_congr i (.id (ValidCtx.identity hE hΓ).target)
    (Inductive.paramSubstEq hargs.params)
  have hτ := (e₁.snoc_congr_id e₂ (hargs.inputs i)).2
  have hΞ : E[Δ₁.snoc (F₁.args.inputs i)] ⊨ ok := .snoc hΔ₁ ⟨_, h₁.inputs i⟩
  have hP₂ := (hP i).right.changeCtx hE hΞ hτ
  have hs₂ := ((hs i).conv hE (hP i)).changeCtx hE hΞ hτ
  simpa [← hargs.head, ← hargs.levels, ← hv] using show _ ∧ _ from ⟨hP₂, hs₂⟩

end Parameters

section ChoiceValidity

open Inductive

variable {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem ValidEliminator.of_rel (hE : E ⊢ ok)
    (hΓ₁ : E[Γ₁] ⊨ ok) (hΓ₂ : E[Γ₂] ⊨ ok) (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁)
    (hA₁ : E[Γ₁] ⊨ F₁.args args) (hA₂ : E[Γ₂] ⊨ F₂.args args)
    (hP₁ : ∀ i, E[(Γ₁ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)] ⊨ F₁.predicates i : .sort (F₁.predLevels i))
    (hP₂ : ∀ i, E[(Γ₂ ++ (E.get F₂.args.head).block.inputTele F₂.args.levels F₂.args.params i).snoc
      (F₂.args.inputs i)] ⊨ F₂.predicates i : .sort (F₂.predLevels i))
    (hr₁ : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hr₂ : (E.get F₂.args.head).block.RecAllowed E F₂.level)
    (hm : ∀ s, E[Γ₁] ⊨ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E)
    (hm₂ : ∀ s, E[Γ₂] ⊢ F₂.motive s : F₂.motiveType s E)
    (hc : ∀ s c, E[Γ₁] ⊨ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c)
    (hc₂ : ∀ s c, E[Γ₂] ⊢ F₂.minor s c : F₂.caseFnType E s c)
    (hq : ∀ s c j,
      let Ξ₁ := Γ₁ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele
        F₁.args.levels F₁.args.params
      let Ξ₂ := Γ₂ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele
        F₂.args.levels F₂.args.params
      let G₁ := F₁.subst (Subst.wkN _)
      let G₂ := F₂.subst (Subst.wkN _)
      ValidChoice.Context E Ξ₁ G₁ (F₁.args.posField E s c j) →
      ValidChoice.Context E Ξ₂ G₂ (F₂.args.posField E s c j) →
      E[Ξ₁] ⊨ [G₁; F₁.args.posField E s c j] F₁.choices s c j ∧
      E[Ξ₂] ⊨ [G₂; F₂.args.posField E s c j] F₂.choices s c j) :
    E[Γ₁] ⊨ F₁ elim ∧ E[Γ₂] ⊨ F₂ elim := by
  have hM₁ : E[Γ₁] ⊨ F₁ motives := ⟨hA₁, hP₁, fun s => (hm s).left⟩
  have hM₂ : E[Γ₂] ⊨ F₂ motives := ⟨hA₂, hP₂, fun s => by
    have ⟨_, ht⟩ := hA₂.motiveType hE hΓ₂ s
    exact (hm s).right.changeType hE hΓ₁ hw ht (hm₂ s)⟩
  have h s c j := hq s c j (hM₁.posField hΓ₁ s c j) (hM₂.posField hΓ₂ s c j)
  exact ⟨⟨hM₁, hr₁, fun s c => (hc s c).left, fun s c j => (h s c j).1⟩,
    hM₂, hr₂, fun s c => by
      have ⟨_, _, ht⟩ := hM₂.caseFnType hE hΓ₂ fun j => (h s c j).2
      exact (hc s c).right.changeType hE hΓ₁ hw ht (hc₂ s c),
    fun s c j => (h s c j).2⟩

theorem ValidChoice.of_rel (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ F₁.args ≡ F₂.args args)
    (hP : ∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels
      F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i)
        (inputLifting F₂ i))
    (hu : F₁.level = F₂.level)
    (hm : ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E)
    (hq : ∀ s c j,
      E[Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels
        F₁.args.params] ⊢
      [F₁.subst (Subst.wkN _); F₁.args.posField E s c j] F₁.choices s c j ≡
      [F₂.subst (Subst.wkN _); F₂.args.posField E s c j] F₂.choices s c j)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    let Ξ₁ := Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele
      F₁.args.levels F₁.args.params
    let Ξ₂ := Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele
      F₂.args.levels F₂.args.params
    let G₁ := F₁.subst (Subst.wkN _)
    let G₂ := F₂.subst (Subst.wkN _)
    E[Ξ₁] ⊢[fun {_} Γ a b A => E[Γ] ⊨ ok → E[Γ] ⊨ a ≡ b : A]
      [G₁; F₁.args.posField E s c j] F₁.choices s c j ≡
      [G₂; F₂.args.posField E s c j] F₂.choices s c j →
    ValidChoice.Context E Ξ₁ G₁ (F₁.args.posField E s c j) →
    ValidChoice.Context E Ξ₂ G₂ (F₂.args.posField E s c j) →
    E[Ξ₁] ⊨ [G₁; F₁.args.posField E s c j] F₁.choices s c j ∧
    E[Ξ₂] ⊨ [G₂; F₂.args.posField E s c j] F₂.choices s c j := by
  refine Eliminator.choices_induction hE
    (fun {_} Γ₁ Γ₂ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ =>
      E[Γ₁] ⊢[fun {_} Γ a b A => E[Γ] ⊨ ok → E[Γ] ⊨ a ≡ b : A] [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ →
      ValidChoice.Context E Γ₁ F₁ fd₁ → ValidChoice.Context E Γ₂ F₂ fd₂ →
      E[Γ₁] ⊨ [F₁; fd₁] q₁ ∧ E[Γ₂] ⊨ [F₂; fd₂] q₂)
    ?_ ?_ ?_ ?_ ?_ hΓ ha.head ha.levels ha.params hP hu hm hq s c j
  · intro _ _ _ _ _ _ _ _ _ _ h₁ h₂
    exact ⟨.skip (ValidField.type hE h₁.motives.args h₁.field),
      .skip (ValidField.type hE h₂.motives.args h₂.field)⟩
  · intro _ _ _ _ _ _ _ _ _ _ hc₁ hc₂
    have .leaf h₁ := hc₁.field
    have .leaf h₂ := hc₂.field
    exact ⟨.leaf h₁, .leaf h₂⟩
  · intro _ _ _ _ _ _ _ _ _ _ hc₁ hc₂
    have .input h₁ := hc₁.field
    have .input h₂ := hc₂.field
    exact ⟨.input h₁, .input h₂⟩
  · intro n Γ₁ Γ₂ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ ih h hc₁ hc₂
    have .pi h := h
    have ⟨h₁, h₂⟩ := ih h hc₁.pi.2 hc₂.pi.2
    exact ⟨.pi hc₁.pi.1 h₁, .pi hc₂.pi.1 h₂⟩
  · intro n Γ₁ Γ₂ ι F₁ F₂ κ fields t η ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ cs₁ cs₂ qs₁ qs₂
      es₁ es₂ G₁ G₂ _ e₂ ie hal htm em htc ec iq h hc₁ hc₂
    have .nested he _ hm hc hq := h
    have .nested hb₁ hp₁ ha₁ hu₁ hi₁ := hc₁.field
    have .nested hb₂ hp₂ ha₂ hu₂ hi₂ := hc₂.field
    have hv i := ie i (he i)
      ⟨ValidCtx.substN (hb₁.inputs ls i) hc₁.ctx (.params hp₁),
        hc₁.motives.substitution .wkN, ha₁ i⟩
      ⟨ValidCtx.substN (hb₂.inputs ls i) hc₂.ctx (.params hp₂),
        hc₂.motives.substitution .wkN, ha₂ i⟩
    have hv₁ i := (hv i).1.predicate hE (hc₁.motives.substitution .wkN)
    have hv₂ i := (hv i).2.predicate hE (hc₂.motives.substitution .wkN)
    have hA₁ : E[Γ₁] ⊨ G₁.args args := ⟨hb₁, hp₁, fun i => hu₁ i ▸ (hv₁ i).1⟩
    have hA₂ : E[Γ₂] ⊨ G₂.args args := ⟨hb₂, hp₂, fun i => hu₂ i ▸ (hv₂ i).1⟩
    have ⟨hg₁, hg₂⟩ := ValidEliminator.of_rel hE hc₁.ctx hc₂.ctx e₂ hA₁ hA₂
      (fun i => (hv₁ i).2) (fun i => (hv₂ i).2) hal hal
      (fun s => hm s hc₁.ctx) (fun s => by simpa using! ((htm s).conv (em s).right).substitution e₂)
      (fun s c => hc s c hc₁.ctx) (fun s c => by
        simpa using! ((htc s c).conv (ec s c).right).substitution e₂)
      (fun s c j => iq s c j (hq s c j))
    exact ⟨.nested (fun i => (hv i).1) hg₁ hi₁, .nested (fun i => (hv i).2) hg₂ hi₂⟩

end ChoiceValidity

section ComputableSection

open Inductive

variable {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

theorem ValidEliminator.args (h : E[Γ] ⊨ F elim) (w : E[Δ] ⊩ σ ⊣ Γ) :
    ValidBlock E ℓ (E.get (F.subst σ).args.head).block ∧ E[Δ] ⊩ (F.subst σ).args args := by
  have ⟨hm, _, _, _⟩ := h
  exact ⟨hm.args.block, .of_valid w hm.args.params hm.args.inputs⟩

theorem ValidEliminator.motive (h : E[Γ] ⊨ F elim) (w : E[Δ] ⊩ σ ⊣ Γ)
    (s : Fin ι.nsorts) :
    E[Δ] ⊩ (F.subst σ).motive s : (F.subst σ).motiveType s E := by
  have ⟨hm, _, _, _⟩ := h
  simpa using (hm.motives s).subst w

/--
A section is given by pointwise computability, by lifting through a product, or by
elimination with sections for the nestable parameters.
-/
judgement ComputableSection (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Lifting ζ ℓ n → Prop where

  ∀ x, E[Γ] ⊩ x : a.type →
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x
  ──────────────────── computed {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Lifting ζ ℓ n}
  ComputableSection E Γ a

  E[Γ] ⊩ t : .sort u
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ x, E[Δ] ⊩ x : t.subst σ → E[Δ] ⊩ b.type.subst (σ.extend x) : .sort v
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ x, E[Δ] ⊩ x : t.subst σ → ComputableSection E Δ (b.subst (σ.extend x))
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {u v}
    {b : Lifting ζ ℓ (n + 1)}
  ComputableSection E Γ (.pi t u b)

  E[Γ] ⊨ ok
  E[Γ] ⊨ F elim
  E[Δ] ⊩ σ ⊣ Γ
  ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) is i
  ∀ i, ∀ {k} {Θ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ m k}, Embedding E Δ Θ τ →
    ∀ xs : Subst ζ ℓ (ι.arity i) k,
    (∀ j, E[Θ] ⊩ xs j : (E.get F.args.head).block.inputType
      F.args.levels ((F.args.params.comp σ).comp τ) i xs j) →
    ComputableSection E Θ ((inputLifting (F.subst σ) i).subst (Fin.append τ xs))
  ∀ x, E[Δ] ⊩ x : (F.subst σ).args.ind s is →
    (F.level ≠ .zero → (E.get F.args.head).block.level{F.args.levels} ≠ .zero → E[Δ] ⊢ x whne) →
    E[Δ] ⊩ (F.subst σ).apply s is x : motiveResult ((F.subst σ).motive s) is x
  ──────────────────── eliminate {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
    {σ : Subst ζ ℓ n m} {ι} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is :
      Subst ζ ℓ (ι.nindices s) m}
  ComputableSection E Δ (.ofEliminator (F.subst σ) s is)

theorem ofEliminator_inst (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (x : Expr ζ ℓ n) :
    (Lifting.ofEliminator F s is).predicate.inst x = motiveResult (F.motive s) is x ∧
    (Lifting.ofEliminator F s is).value.inst x = F.apply s is x := by
  have hi : Subst.comp (fun i => (is i).wk) (Subst.id.extend x) = is := by
    funext i
    simp [Expr.wk_subst_extend]
  simp [Lifting.ofEliminator, Expr.inst, Expr.wk_subst_extend, hi]

theorem ComputableSection.apply {a : Lifting ζ ℓ n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : ComputableSection E Γ a) (f : Expr ζ ℓ n) (hf : E[Γ] ⊩ f : a.type)
    (hr : E[Γ] ⊢ f whne ∨ ∃ u y, E[Γ] ⊢ a.type ⇓ y : .sort u ∧ AtomicType u y) :
    E[Γ] ⊩ a.predicate.inst f : .sort a.level ∧ E[Γ] ⊩ a.value.inst f : a.predicate.inst f := by
  induction h with
  | computed hc => exact hc f hf
  | @pi n Γ t u v b ht hb _ ih =>
    have hπ := Computable.forallE hE hΓ ht hb
    apply Computable.piValue hE hΓ ht
    intro m Δ σ hσ x hx
    have hc := hb hσ x hx
    have hy := Computable.app hE hσ.target (hπ.map hσ) hc (hf.map hσ) hx
    apply ih hσ x hx hσ.target _ hy
    rcases hr with hn | ⟨_, _, hn, hz⟩
    · exact .inl (.app (hn.map hσ))
    have he := (Defeq.uniqTy hE hΓ hπ.typed hn.typed).sort_inj hE hΓ
    obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv hn
    rw [(Level.imax_eq_zero_iff u v).mp (he.trans hz.pi_zero)] at hc
    have ⟨_, hy⟩ := hc.reify hE hσ.target
    exact .inr ⟨_, _, hy, .proof⟩
  | @eliminate n m Γ Δ σ ι F s is _ hF w hi _ he _ =>
    have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s is f
    rw [hp, hv]
    refine ⟨Computable.motiveResult hE hΓ (hF.motive w s) hi hf, he f hf ?_⟩
    intro _ hz
    rcases hr with hn | ⟨_, _, hn, hy⟩
    · exact hn
    obtain ⟨rfl, _, _, _, rfl⟩ := hn.ind_inv
    exact (hz hy.ind_zero).elim

end ComputableSection

section ComputableSections

variable {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {s : Fin ι.nsorts}

structure ComputableSections (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  input : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get F.args.head).block.inputType F.args.levels
      (F.args.params.comp σ) i xs j) →
    ComputableSection E Δ ((inputLifting F i).subst (Fin.append σ xs))

scoped macro:65 E:term:66 "[" Γ:term "]" " ⊩ " F:term:arg &" sections" : term =>
  `(ComputableSections $E $Γ $F)

@[app_unexpander ComputableSections]
meta def ComputableSections.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $F) => `($E[$Γ] ⊩ $F sections)
  | _ => throw ()

theorem ComputableSections.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊩ F sections) :
    E[Δ] ⊩ (F.subst σ) sections := by
  constructor
  intro i k Θ τ hτ xs hx
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact h.input i (hσ.comp hτ) xs (fun j => by
    simpa [Subst.comp_assoc] using hx j)

theorem ComputableSections.of_subst (w : E[Δ] ⊩ σ ⊣ Γ)
    (h : ∀ i, ∀ {k} {Θ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ m k}, Embedding E Δ Θ τ →
      ∀ xs : Subst ζ ℓ (ι.arity i) k,
      E[Θ] ⊩ Fin.append (σ.comp τ) xs ⊣
        (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i) →
      ComputableSection E Θ ((inputLifting F i).subst (Fin.append (σ.comp τ) xs))) :
    E[Δ] ⊩ (F.subst σ) sections := by
  constructor
  intro i k Θ τ hτ xs hx
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact h i hτ xs (w.extendInput hτ hx)

theorem ComputableSections.computable (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get F.args.head).block) (ha : E[Γ] ⊩ F.args args)
    (h : E[Γ] ⊩ F sections) (i : Fin ι.nnestables) :
    let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)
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
  have hh := hr.apply hE hw.target _ hy (.inl .var)
  simpa [inputLifting] using hh

theorem ComputableSections.of_valid (w : E[Δ] ⊩ σ ⊣ Γ) (hF : E[Γ] ⊨ F motives)
    (hs : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊨ F.sections i : F.predicates i) :
    E[Δ] ⊩ (F.subst σ) sections := by
  apply ComputableSections.of_subst w
  intro i k Θ τ hτ xs hw
  exact .computed fun x hx => by
    have h := hw.snoc hx
    simpa [inputLifting] using
      show _ ∧ _ from ⟨(hF.predicates i).subst h, (hs i).subst h⟩

end ComputableSections

section ProofCases

open Inductive

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {F : Eliminator ζ ℓ n ι}
  {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

theorem proofCases (hE : E ⊢ ok) (hl : (E.get η).block.LargeElim E)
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

namespace ValidEliminator

open Inductive

variable {σ : Subst ζ ℓ m n} {ι : IndSig} {G : Eliminator ζ ℓ m ι}
  {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

variable (hE : E ⊢ ok) (hΔ : E[Δ] ⊨ ok) (h : E[Δ] ⊨ G elim)
  (w : E[Γ] ⊩ σ ⊣ Δ) (hi₀ : E[Γ] ⊩ (G.subst σ) sections)

include h w

theorem minor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[Γ] ⊩ (G.subst σ).minor s c : (G.subst σ).caseFnType E s c := by
  have ⟨_, _, hc, _⟩ := h
  simpa using (hc s c).subst w

include hE hΔ

theorem minorType (hu : G.level ≠ .zero) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ u, u ≠ .zero ∧ E[Γ] ⊩ (G.subst σ).caseFnType E s c : .sort u := by
  have ⟨hm, _, _, hq⟩ := h
  have ⟨u, he, ht⟩ := hm.caseFnType hE hΔ (hq s c)
  exact ⟨u, he.not.mpr hu, by simpa using ht.subst w⟩

variable (hi : ∀ i, E[Γ] ⊩ is i : (E.get (G.subst σ).args.head).block.indexType
  (G.subst σ).args.levels s (G.subst σ).args.params is i)

include hi₀ hi

section

variable (hx : E[Γ] ⊩ x : (G.subst σ).args.ind s is)

theorem congr {x₁ x₂ : Expr ζ ℓ n} :
    E[Γ] ⊢ x₁ ≡ x₂ : (G.subst σ).args.ind s is →
    E[Γ] ⊢ (G.subst σ).apply s is x₁ ≡ (G.subst σ).apply s is x₂ :
      motiveResult ((G.subst σ).motive s) is x₁ := by
  have ⟨_, hal, _, _⟩ := h
  have ⟨hb, hA⟩ := h.args w
  have hsec := hi₀.computable hE w.target hb hA
  have ⟨_, _, _, hm, hc, hq⟩ := h.reify hE hΔ w
  exact .recr (hA.typed hE w.target hb) rfl (fun i => (hsec i).1.typed)
    (fun i => (hsec i).2.typed) rfl hal (fun t => (hm t).typed)
    (fun t c => (hc t c).typed) (fun t c j => (hq t c j).typed)
    (fun i => (hi i).typed)

include hx

theorem typed : E[Γ] ⊢ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x :=
  h.congr hE hΔ w hi₀ hi hx.typed

theorem neutral (hl : (E.get (G.subst σ).args.head).block.LargeElim E) (hu :
    (G.subst σ).level ≠ .zero)
    (hs : ∀ c, ¬IsStructure ι s c)
    (hw : E[Γ] ⊢ (G.subst σ).apply s is x whne) :
    E[Γ] ⊩ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x := by
  have ⟨hb, hA⟩ := h.args w
  have ⟨_, _, _, hm, hc, hq⟩ := h.reify hE hΔ w
  let F := G.subst σ
  have hsec := hi₀.computable hE w.target hb hA
  have hΞ i := ((hb.inputArgs hE w.target hA.params i).1).snoc
    ⟨_, (hA.input hE w.target hb i).typed⟩
  have ⟨_, _, hp, ha⟩ := hA.reify hE w.target hb
  have ⟨_, hP⟩ := Fin.exists_forall fun i => (hsec i).1.reify hE (hΞ i)
  have ⟨_, hh⟩ := Fin.exists_forall fun i => (hsec i).2.reify hE (hΞ i)
  have ⟨_, hj⟩ := Fin.exists_forall fun i => (hi i).reify hE w.target
  have ⟨_, hn⟩ := hx.reify hE w.target
  have ht := Computable.motiveResult hE w.target (h.motive w s) hi hx
  exact (ht.reducible hE w.target).reflect hE w.target
    (.recr hw hl hu hs hp ha hP hh hm hc hq hj hn ⟨_, ht.typed⟩)

variable {η : Head ζ (.inductive ι)} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}

omit hi₀ in
theorem expandIota {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    {rs : Subst ζ ℓ (ι.ctors s c).nposFields n} (hu : G.level ≠ .zero)
    (hs : E[Γ] ⊢ (G.subst σ).apply s is x ↝ (G.subst σ).iotaRhs E s c fs rs)
    (he : E[Γ] ⊢ (G.subst σ).apply s is x ≡ (G.subst σ).iotaRhs E s c fs rs :
      motiveResult ((G.subst σ).motive s) is x)
    (hf : ∀ f, E[Γ] ⊩ fs f :
      ((E.get G.args.head).block.ctors s c).ordinaryFieldExpr G.args.levels
        (G.subst σ).args.params fs f)
    (hr : ∀ j, E[Γ] ⊩ rs j : ((E.get G.args.head).block.ctors s c).positiveFieldExpr
      (G.subst σ).args fs j)
    (hih : ∀ j, E[Γ] ⊩ (G.subst σ).iotaIH E s c fs rs j :
      (((G.subst σ).field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (rs j)) :
    E[Γ] ⊩ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x := by
  have hb := Computable.iotaRhs hE w.target (h.minorType hE hΔ w hu s c) (h.minor w s c) hf hr hih
  have ht := Computable.motiveResult hE w.target (h.motive w s) hi hx
  exact (hb.conv hE w.target ht he.right).expand hs he

theorem singleton (hl : (E.get G.args.head).block.LargeElim E) (hu : G.level ≠ .zero)
    (hz : (E.get G.args.head).block.level{G.args.levels} = .zero)
    (hs : SingletonCase E G.args.head c) :
    E[Γ] ⊩ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x := by
  have ⟨hb, hA⟩ := h.args w
  let fs : Subst ζ ℓ (ι.ctors s c).nfields n := hs.fields.elim
  let rs : Subst ζ ℓ (ι.ctors s c).nposFields n := hs.positive.elim
  have hj := hb.target (fs := fs) w.target hA.params hs.fields.elim
  have ⟨xs, hi'⟩ := Fin.exists_forall fun i => (hi i).reify hE w.target
  have ⟨ys, hj'⟩ := Fin.exists_forall fun i => (hj i).reify hE w.target
  by_cases he : xs = ys
  · subst ys
    have hc := Computable.ctor (fs := fs) (rs := rs)
      hE w.target hb hA hs.fields.elim hs.positive.elim
    have hd := transport (F := G.subst σ)
      hE w.target hz (h.typed hE hΔ w hi₀ hi hx) (fun i => (hi' i).represents hE w.target)
      (fun i => (hj' i).represents hE w.target) hc.typed
    exact h.expandIota hE hΔ w hi hx hu (.transport hz hs hi' hj' rfl) hd
      hs.fields.elim hs.positive.elim hs.positive.elim
  exact h.neutral hE hΔ w hi₀ hi hx hl hu (fun j => by rw [hs.unique j]; exact hs.nonstruct)
    (.mismatch hz hs hi' hj' rfl he)

theorem record (hu : G.level ≠ .zero) (hs : IsStructure ι s c)
    (hn : (E.get G.args.head).block.level{G.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne)
    (hr : (∀ f, E[Γ] ⊩ .proj f.val x : hs.projType E (G.subst σ).args f x) →
      ∀ j, ComputableSection E Γ (((G.subst σ).field E s c j).subst
        (Fin.append Subst.id fun f : Fin (ι.ctors s c).nfields => .proj f.val x))) :
    E[Γ] ⊩ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x := by
  have ⟨hblock, hA⟩ := h.args w
  have proj := Computable.projection hE w.target hblock hA hs.toProjectible (hs.indices_eq is ▸ hx)
  have hf f := proj (.inl f)
  have he := hs.rebuildTerm_eta hE (.id w.target) (fun p => (hA.params p).typed)
    (fun i => (hA.input hE w.target hblock i).typed) hx.typed
  have hd := iota hE w.target (h.typed hE hΔ w hi₀ hi hx) he
  refine h.expandIota hE hΔ w hi hx hu ?_ hd hf (fun j => proj (.inr j)) ?_
  · by_cases hz : (E.get G.args.head).block.level{G.args.levels} = .zero
    · exact .proofStruct hs hz
    exact .eta hs hz (hn hz)
  intro j
  refine ((hr hf j).apply hE w.target (.proj ((ι.ctors s c).nfields + j.val) x)
    (by rw [Eliminator.field_subst_type]; exact proj (.inr j)) ?_).2
  by_cases hz : (E.get G.args.head).block.level{G.args.levels} = .zero
  · have hl := (hE.entryWF G.args.head).block.projection_positive_level hs.toProjectible j
    have ht := hblock.positiveField (fs := fun f => .proj f.val x) hE w.target hA hf j
    dsimp only at ht
    rw [inst_eq_zero_of_le hl G.args.levels hz] at ht
    have ⟨_, hy⟩ := ht.reify hE w.target
    rw [Eliminator.field_subst_type]
    exact .inr ⟨_, _, hy, .proof⟩
  exact .inl (.proj (hn hz))

theorem reflected (hn : G.level ≠ .zero → (E.get G.args.head).block.level{G.args.levels} ≠ .zero →
      E[Γ] ⊢ x whne)
    (hr : ∀ c (hs : IsStructure ι s c),
      (∀ f, E[Γ] ⊩ .proj f.val x : hs.projType E (G.subst σ).args f x) →
      ∀ j, ComputableSection E Γ (((G.subst σ).field E s c j).subst
        (Fin.append Subst.id fun f : Fin (ι.ctors s c).nfields => .proj f.val x))) :
    E[Γ] ⊩ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x := by
  have ⟨_, hal, _, _⟩ := h
  by_cases hu : G.level = .zero
  · have ht := Computable.motiveResult hE w.target (h.motive w s) hi hx
    change E[Γ] ⊩ _ : .sort G.level at ht
    rw [hu] at ht
    exact .of_proof hE w.target ht (h.typed hE hΔ w hi₀ hi hx)
  have hn := hn hu
  have hl := hal.resolve_right hu
  by_cases hz : (E.get G.args.head).block.level{G.args.levels} = .zero
  · rcases proofCases hE hl hz s with he | ⟨c, hs⟩ | ⟨_, c, hs⟩
    · exact h.neutral hE hΔ w hi₀ hi hx hl hu he.elim (.empty hz he)
    · exact h.record hE hΔ w hi₀ hi hx hu hs hn (hr c hs)
    · exact h.singleton hE hΔ w hi₀ hi hx hl hu hz hs
  by_cases hs : ∃ c, IsStructure ι s c
  · have ⟨c, hs⟩ := hs
    exact h.record hE hΔ w hi₀ hi hx hu hs hn (hr c hs)
  exact h.neutral hE hΔ w hi₀ hi hx hl hu (not_exists.mp hs)
    (.recr hz (hn hz) fun c h => (hs ⟨c, h⟩).elim)

end

theorem ofHeads {y : Expr ζ ℓ n} (hz : (E.get G.args.head).block.level{G.args.levels} ≠ .zero)
    (hx : E[Γ] ⊩ x : (G.subst σ).args.ind s is) (hh : E[Γ] ⊢ x ↠ y)
    (hy : E[Γ] ⊩ y : (G.subst σ).args.ind s is →
      E[Γ] ⊩ (G.subst σ).apply s is y : motiveResult ((G.subst σ).motive s) is y) :
    E[Γ] ⊩ (G.subst σ).apply s is x : motiveResult ((G.subst σ).motive s) is x := by
  apply Computable.expandHeads hE w.target ((G.subst σ).apply s is)
    (motiveResult ((G.subst σ).motive s) is) hh hx.typed (fun hs => .recr hz hs)
    (h.congr hE hΔ w hi₀ hi) (Computable.motiveResult hE w.target (h.motive w s) hi hx)
  intro ht
  apply hy
  have ⟨hr, hx⟩ := hx
  have ⟨_, hn⟩ := hr.normalises
  obtain ⟨rfl, _, _, _, rfl⟩ := hn.ind_inv
  refine ⟨hr, ?_⟩
  rw [hr.ind_eq hE w.target hz hn] at hx ⊢
  exact ⟨ht, hx.rel.heads hh⟩

end ValidEliminator

section Reflected

open Inductive

variable {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
  {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

theorem ComputableSubst.extendOrdinary (w : E[Δ] ⊩ σ ⊣ Γ)
    (hf : ∀ f, E[Δ] ⊩ fs f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr
      F.args.levels (F.args.params.comp σ) fs f) :
    E[Δ] ⊩ Fin.append σ fs ⊣
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params) :=
  w.extendFamily fun f => by simpa using hf f

end Reflected

section ComputableSection

variable {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

theorem ValidEliminator.section (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ F elim)
    (w : E[Δ] ⊩ σ ⊣ Γ) (hs : E[Δ] ⊩ (F.subst σ) sections) :
    (∀ {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m},
      (∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s
        (F.args.params.comp σ) is i) →
      ComputableSection E Δ (.ofEliminator (F.subst σ) s is)) ∧
    ∀ {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m},
    E[Δ] ⊩ Fin.append σ fs ⊣
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params) →
    ∀ j, ComputableSection E Δ (((F.subst σ).field E s c j).subst (Fin.append Subst.id fs)) := by
  induction h using ValidEliminator.rec
    (motive_2 := fun {n} Γ {ι} F {d} fd q _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      ValidChoice.Context E Γ F fd → E[Δ] ⊩ σ ⊣ Γ → E[Δ] ⊩ (F.subst σ) sections →
      (¬ d.Nonrecursive → ∀ {k} {Θ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ m k},
        Embedding E Δ Θ τ → ∀ {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) k},
        (∀ i, E[Θ] ⊩ is i : (E.get F.args.head).block.indexType
          F.args.levels s ((F.args.params.comp σ).comp τ) is i) →
        ComputableSection E Θ (.ofEliminator ((F.subst σ).subst τ) s is)) →
      ComputableSection E Δ ((fd.interpret E F q).subst σ)) generalizing m with
  | @intro n Γ ι F hF hl hc hq ih =>
    have h : E[Γ] ⊨ F elim := ⟨hF, hl, hc, hq⟩
    have hsec {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (w : E[Δ] ⊩ σ ⊣ Γ)
        (hs : E[Δ] ⊩ (F.subst σ) sections) {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
        (hi : ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s
          (F.args.params.comp σ) is i) :
        ComputableSection E Δ (.ofEliminator (F.subst σ) s is) := by
      refine .eliminate hΓ h w hi hs.input ?_
      intro x hx hn
      apply h.reflected hE hΓ w hs hi hx hn
      intro c hc hp j
      rw [← Eliminator.field_subst, Lifting.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
      exact ih s c j (hF.posField hΓ s c j) (w.extendOrdinary hp)
        (by simpa using hs) (fun hn => (hn (hc.no_recursive j)).elim)
    refine ⟨hsec w hs, ?_⟩
    intro s c fs wf j
    rw [← Eliminator.field_subst, Lifting.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
    exact ih s c j (hF.posField hΓ s c j) wf (by simpa using hs) fun _ _ _ _ hτ _ _ hi => by
      simpa using hsec (w.map hτ) (by simpa using hs.map hτ)
        (by simpa [Subst.comp_assoc] using hi)
  | skip ht _ w _ _ =>
    rw [PosField.interpret_skip, PosField.skip, Lifting.const_subst]
    exact .computed fun x hx => by
      simpa [Lifting.const, Expr.inst, Expr.wk_subst_extend] using show _ ∧ _ from ⟨ht.subst w, hx⟩
  | @pi n Γ ι F d t u b q ht _ ih m Δ σ hc w hs hr =>
    let B := b.interpret E (F.subst Subst.wk) q
    have h := hc.pi.2
    rw [PosField.interpret, Lifting.pi_subst]
    apply ComputableSection.pi (ht.subst w)
    · intro k Θ τ hτ x hx
      change E[Θ] ⊩ (B.type.subst σ.lift).subst (τ.extend x) : .sort _
      rw [Expr.subst_subst, Subst.lift_comp_extend, PosField.interpret_type]
      exact (ValidField.type hE h.motives.args h.field).subst ((w.map hτ).snoc (by simpa using hx))
    intro k Θ τ hτ x hx
    rw [Lifting.subst_subst, Subst.lift_comp_extend]
    exact ih h ((w.map hτ).snoc (by simpa using hx))
      (by simpa using hs.map hτ) fun hn _ _ _ hρ _ _ hi => by
        simpa [Subst.comp_assoc] using hr (fun | .pi h => hn h) (hτ.comp hρ)
          (by simpa [Subst.comp_assoc] using hi)
  | @leaf n Γ ι F s is hi _ _ _ _ w _ hr =>
    rw [PosField.interpret, Lifting.ofEliminator_subst]
    simpa using hr (fun h => nomatch h) (.id w.target) (fun j => by simpa using (hi j).subst w)
  | @input n Γ ι F i xs hx _ _ σ _ w hs _ =>
    rw [PosField.interpret_subst]
    exact hs.input i (.id w.target) (xs.comp σ) (fun j => by
      simpa using (hx j).subst w)
  | @nested n Γ ι F κ fields t η ds args ls ps is u ms cs qs es _ hG hi ih ihG
      m Δ σ hc w hs hr =>
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    have ⟨hM, _, _, _⟩ := hG
    have .nested _ _ ha _ _ := hc.field
    change ComputableSection E Δ ((Lifting.ofEliminator G t is).subst σ)
    rw [Lifting.ofEliminator_subst]
    refine (ihG hc.ctx w (ComputableSections.of_subst w ?_)).1
      (fun j => by simpa [G, Eliminator.ofLiftings] using (hi j).subst w)
    intro i p Ξ τ hτ xs hw
    exact ih i ⟨hM.args.inputCtx hc.ctx i, hc.motives.substitution .wkN, ha i⟩ hw
      (by simpa using hs.map hτ) fun hn _ _ _ hρ _ _ hi => by
        simpa [Subst.comp_assoc] using hr (fun | .nested h => hn (h i)) (hτ.comp hρ)
          (by simpa [Subst.comp_assoc] using hi)

end ComputableSection

section Elimination

open Inductive

variable {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
  {is : Subst ζ ℓ (ι.nindices s) n} {A x : Expr ζ ℓ n} {a : Lifting ζ ℓ n}

theorem AccessibleField.apply (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : AccessibleField E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ A x)
    (ha : ComputableSection E Γ a) (he : E[Γ] ⊢ A ≡ a.type typ) (hx : E[Γ] ⊩ x : a.type) :
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x := by
  induction h using AccessibleField.rec
    (motive_1 := fun {n} Γ {ι} η s ls ps as x _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {G : Eliminator ζ ℓ m ι} {σ : Subst ζ ℓ m n}
        {is : Subst ζ ℓ (ι.nindices s) n},
      let F := G.subst σ
      E[Δ] ⊨ ok → E[Δ] ⊨ G elim → E[Γ] ⊩ σ ⊣ Δ → E[Γ] ⊩ F sections →
      (∀ y, E[Γ] ⊩ y : F.args.ind s is →
        (F.level ≠ .zero → (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
          E[Γ] ⊢ y whne) →
        E[Γ] ⊩ F.apply s is y : motiveResult (F.motive s) is y) →
      F.args.head = η → F.args.levels = ls →
      F.level ≠ .zero → (E.get η).block.level{ls} ≠ .zero →
      (∀ p, E[Γ] ⊢ F.args.params p ⇓ ps p : (E.get η).block.paramType ls F.args.params p) →
      (∀ i, E[Γ ++ (E.get η).block.inputTele ls F.args.params i] ⊢
        F.args.inputs i ⇓ as i : .sort ((E.get η).block.inputLevels i){ls}) →
      (∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) →
      E[Γ] ⊩ x : F.args.ind s is →
      E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x) with
  | @neutral n Γ ι η s ls ps as _ _ y _ _ _ _ _ hh hn _ _ _ m Δ G σ is F hΔ hg w hs hr
      hη hl _ hz _ _ hi hx =>
    subst η ls
    apply hg.ofHeads hE hΔ w hs hi hz hx hh
    exact fun hy => hr y hy fun _ _ => hn.whne
  | @ctor n Γ ι b s c ps as x fs rs _ _ hh hq hj _ hr ho hc ih
      m Δ G σ is F hΔ hg w hs _ hη hl hu hz hp ha hi hx =>
    have hΓ := w.target
    have ⟨hb, hA⟩ := hg.args w
    have ⟨η, ls, qs, bs⟩ := b
    change F.args.head = η at hη
    change F.args.levels = ls at hl
    subst η ls
    let b : IndArgs ζ ℓ n ι := ⟨F.args.head, F.args.levels, qs, bs⟩
    have hI := (hE.entryWF F.args.head).block
    have ep p := (hp p).defeq hE hΓ (hq p)
    have ei := Normalises.inputs_defeq hE hI hΓ ep ha hj
    have hP := AgreesWithComputability.computable (ℓ := ℓ) hE
      (rank (E.get F.args.head).block.level{F.args.levels})
    have hfs f := (hP.ordinary
      hI hb hΓ hz le_rfl hP hA.params ep
      f (fun g _ => by simpa using ho (.id hΓ) g)).1
    have he : E[Γ] ⊢ F.args ≡ b args := ⟨rfl, rfl, ep, ei⟩
    have et j := (hI.ctors s c).positiveFieldExpr_congr
      hE (.id hΓ) j he (fun f => (hfs f).typed)
    have hrs j : E[Γ] ⊩ rs j :
      ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j := by
      have ht := hb.positiveField hE hΓ hA hfs j
      have hj := hc (.id hΓ) j
      simp only [Expr.subst_id] at hj
      exact ((ht.reducible hE hΓ).accessible_iff hE hP hΓ ((hI.ctors s c).positiveBound hz j)).mpr
        ⟨.defeqDF (et j).symm (hr j).typed, hj.conv (.ofDefEq (et j).symm)⟩
    apply hg.ofHeads hE hΔ w hs hi hz hx hh
    intro hy
    have hd := Defeq.ctor_congr hE (.id hΓ) he (fun f => (hfs f).typed) (fun j => (hrs j).typed)
    have hiota := iota hE hΓ (hg.typed hE hΔ w hs hi hy) (hd.symm.retype hE hΓ hy.typed)
    apply hg.expandIota hE hΔ w hi hy hu (.iota hz) hiota hfs hrs
    intro j
    have ih' := ih (.id hΓ) j hΓ ((hg.section hE hΔ w hs).2 (w.extendOrdinary hfs) j)
    simp only [Expr.subst_id] at ih'
    exact (ih' (by rw [Eliminator.field_subst_type]; exact .ofDefEq (et j).symm)
      (by rw [Eliminator.field_subst_type]; exact hrs j)).2
  | atom ht hn hy _ =>
    have ⟨hr, _⟩ := hx
    have ⟨eu, hz⟩ := hn.of_typeEq hE hΓ (ht.symm.trans he) hr.normalises
    exact ha.apply hE hΓ _ hx (.inr ⟨_, _, hz, eu ▸ hy⟩)
  | @pi n Γ A D B d c u f ht hn hu _ _ ih =>
    have e := ht.symm.trans he
    cases ha with
    | computed h => exact h _ hx
    | @pi _ _ t v w b hd hb hs =>
      have ⟨ed, _, eb⟩ := e.forallE_inj hE hΓ
      have hπ := Computable.forallE hE hΓ hd hb
      apply Computable.piValue hE hΓ hd
      intro m Δ σ hσ y hy
      have ed' := ed.substitution hσ.typed
      have eb' := eb.substitution (SubstEq.extend hy.typed hσ.typed)
      have hz := Computable.app hE hσ.target (hπ.map hσ) (hb hσ y hy) (hx.map hσ) hy
      exact ih hσ y ⟨ed'.symm.conv hy.typed, _, hy⟩ hσ.target (hs hσ y hy) eb' hz
    | eliminate =>
      have ⟨hr, _⟩ := hx
      have ⟨_, hy⟩ := hn.of_typeEq hE hΓ e hr.normalises
      cases hy.canonical_type .ind
  | @ind n Γ _ _ _ _ _ _ _ _ _ x ht hn hz _ ih =>
    have e := ht.symm.trans he
    cases ha with
    | computed h => exact h _ hx
    | pi =>
      have ⟨hr, _⟩ := hx
      have ⟨_, hy⟩ := hn.of_typeEq hE hΓ e hr.normalises
      cases hy.canonical_type .pi
    | @eliminate m _ Δ _ σ ι F s is hΔ hF w hi hs href =>
      have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s is x
      rw [hp, hv]
      refine ⟨Computable.motiveResult hE hΓ (hF.motive w s) hi hx, ?_⟩
      by_cases hu : F.level = .zero
      · exact href x hx (fun h => (h hu).elim)
      have ⟨hr, _⟩ := hx
      have ⟨_, hy⟩ := hn.of_typeEq hE hΓ e hr.normalises
      cases hy.canonical_type .ind with
      | ind hp ha _ => exact ih hΔ hF w ⟨hs⟩ href rfl rfl hu hz hp ha hi hx

theorem Valid.recr (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ F elim)
    (hs : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊨ F.sections i : F.predicates i)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊨ x : F.args.ind s is) :
    E[Γ] ⊨ F.apply s is x : Inductive.motiveResult (F.motive s) is x := by
  constructor
  intro m Δ σ w
  have ⟨hm, _, _, _⟩ := h
  have hs' := ComputableSections.of_valid w hm hs
  have hi' i : E[Δ] ⊩ (is.comp σ) i :
      (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) (is.comp σ) i := by
    simpa using (hi i).subst w
  have hx' := hx.subst w
  rw [IndArgs.ind_subst] at hx'
  have ha := hx'.accessible hE w.target
  have hsec := (h.section hE hΓ w hs').1 hi'
  have hc := (ha.apply hE w.target hsec (.ofDefEq hx'.typed.regular.choose_spec) hx').2
  have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s (is.comp σ) (x.subst σ)
  simpa [hp, hv] using hc

end Elimination

end Metalean.Normalisation

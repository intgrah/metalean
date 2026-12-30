/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Conversion

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Typing.Env
import Mathlib.Data.List.OfFn
import Metalean.Injectivity.Inversion
import Metalean.SubjectReduction
import Metalean.Typing.InstLevel

@[expose] public section

namespace Metalean

section

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ m n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem Defeq.appList_congr {e₁ e₂ t u : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ e₁ ≡ e₂ : u →
    E[Γ] ⊢ e₁.appList xs : t →
    E[Γ] ⊢ e₁.appList xs ≡ e₂.appList xs : t := by
  intro he ht
  induction xs generalizing e₁ e₂ u with
  | nil => exact he.retype hE hΓ ht
  | cons x xs ih =>
    have ⟨⟨_, h⟩, _⟩ := Defeq.appList_inv (f := .app _ _) (xs := xs) ht
    have ⟨_, _, hf, hx, _⟩ := h.app_inv
    exact ih ((he.retype hE hΓ hf).app hx) ht

theorem Frame.plug_appList_defeq {x y t u : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)}
    (K : Frame ζ ℓ n) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ x ≡ y : u →
    E[Γ] ⊢ (K.plug x).appList xs : t →
    E[Γ] ⊢ (K.plug x).appList xs ≡ (K.plug y).appList xs : t := by
  intro he ht
  have ⟨_, hp⟩ := ht.appList_inv.1
  exact Defeq.appList_congr hE hΓ (K.plug_defeq hE hΓ (fun h => he.retype hE hΓ h) hp) ht

end

namespace Checker.Fast

namespace FEnv.Reads

open Export

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ}
  {lps : List Lean.Name} {n : Nat} {i : ExprRef} {e : Expr ζ lps.length n}

theorem spine {v : Export.ExprNode} {xs : Array ExprRef}
    (h : F.Reads D lps i e) (hs : F.source.spine i = some (v, xs)) :
    ∃ j f ys, F.source.get? j = some v ∧ F.Reads D lps j f ∧
      List.Forall₂ (F.Reads D lps (n := n)) xs.toList ys ∧ e = f.appList ys := by
  have go (args : List ExprRef) (ys : List (Expr ζ lps.length n)) (i : ExprRef)
      (e : Expr ζ lps.length n)
      (h : F.Reads D lps i e) (hs : Source.spine.go F.source args i = some (v, xs))
      (ha : List.Forall₂ (F.Reads D lps) args ys) :
      ∃ j f zs, F.source.get? j = some v ∧ F.Reads D lps j f ∧
        List.Forall₂ (F.Reads D lps (n := n)) xs.toList zs ∧ e.appList ys = f.appList zs := by
    induction i using (measure ExprRef.idx).wf.induction generalizing args ys e with
    | h i ih =>
      rw [Source.spine.go] at hs
      have ⟨⟨u, hu⟩, hv, hs⟩ := Option.bind_eq_some_iff.mp hs
      have ⟨j, hj, he⟩ := view (e := e) (D := D) hv
      dsimp only at hs
      split at hs
      · next f x =>
        obtain ⟨u, v, rfl, hf, hx⟩ := (he.mp h).of_app hj
        exact ih f hu.1 (x :: args) (v :: ys) u hf hs (.cons hx ha)
      cases hs
      exact ⟨j, e, ys, hj, he.mp h, by simpa using ha, rfl⟩
  exact go [] [] i e h hs .nil

theorem lambdas {k m : Nat} {j : ExprRef}
    (h : F.Reads D lps i e) (hl : F.source.lambdas i = some (k, j)) (hm : n + k = m) :
    ∃ (Γ : Ctx ζ lps.length n m) (u : Expr ζ lps.length m),
      F.Reads D lps j u ∧ e = Γ.lam u := by
  subst m
  have go (r : Nat) (i : ExprRef) (e : Expr ζ lps.length (n + r))
      (h : F.Reads D lps i e) (hl : Source.lambdas.go F.source r i = some (k, j)) :
      ∃ (Γ : Ctx ζ lps.length (n + r) (n + k)) (u : Expr ζ lps.length (n + k)),
        F.Reads D lps j u ∧ e = Γ.lam u := by
    induction i using (measure ExprRef.idx).wf.induction generalizing r with
    | h i ih =>
      rw [Source.lambdas.go] at hl
      have ⟨⟨v, hv⟩, hn, hl⟩ := Option.bind_eq_some_iff.mp hl
      dsimp only at hl
      split at hl
      · next t b =>
        have ⟨_, hj, he⟩ := view (e := e) (D := D) hn
        obtain ⟨u, _, rfl, _, hb⟩ := (he.mp h).of_lam hj
        obtain ⟨Γ, w, hw, rfl⟩ := ih b hv.2 (r + 1) _ hb hl
        exact ⟨(Tele.nil.snoc u) ++ Γ, w, hw, by simp [Ctx.lam, Tele.foldr_append]⟩
      cases hl
      exact ⟨.nil, _, h, rfl⟩
  exact go 0 i e h hl

theorem of_const {name : Lean.Name} {ls : List ELevel}
    (h : F.Reads D lps i e) (hn : F.source.get? i = some (.const name ls)) :
    ∃ p, ∃ (t : Expr ζ ls.length 0) (us : Fin ls.length → RawLevel lps.length),
      F.lookup name = some p ∧ D.code p ls.length = some t ∧
      (∀ j, readLevelExpr lps ls[j] = some (us j)) ∧
      e = t{fun j => (⟦us j⟧ : Level lps.length)}.wkClosed := by
  cases h with
  | const hi hp hc hu =>
    cases Option.some.inj (hi.symm.trans hn)
    exact ⟨_, _, _, hp, hc, hu, rfl⟩
  | _ => grind

theorem bvar_view {j : Nat}
    (h : F.Reads D lps i e) (hn : F.source.view i = some ⟨.bvar j, trivial⟩) :
    ∃ x : Fin n, x.val + j + 1 = n ∧ e = .var x := by
  have ⟨_, hv, he⟩ := view (e := e) (D := D) hn
  cases he.mp h with
  | bvar x h hi =>
    cases Option.some.inj (hi.symm.trans hv)
    exact ⟨x, h, rfl⟩
  | _ => grind

theorem bvar_eq {j : Nat}
    (h : F.Reads D lps i e) (hn : F.source.view i = some ⟨.bvar j, trivial⟩)
    (x : Fin n) (hx : x.val + j + 1 = n) : e = .var x := by
  have ⟨y, hy, he⟩ := h.bvar_view hn
  exact he.trans (congrArg Expr.var (Fin.ext (by omega)))

end FEnv.Reads

open Acceleration
open Std.WP

set_option experimental.vcgen true

section

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ m n : Nat} {Γ : Ctx ζ ℓ 0 n}

variable {F : FEnv} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {a b : LocalArena} {ρ : Nat → Option Nat} {p k : Nat} {c : FConst} {d : FDefinition}
  {hints : Export.Hints} {i f z : ExprId} {ls : Array LevelId} {args : Array ExprId}

theorem Interpretation.Valid.definition (hv : D.Valid F E) (hc : F.get? p = some c)
    (hd : c.entry = .def d hints) :
    ∃ u v : Expr ζ c.levelParams.length 0, D.code p c.levelParams.length = some u ∧
      F.Reads D c.levelParams d.value v ∧
      ∀ {ζ' : Sigs} {E' : Env ζ'} (pre : E.Prefix E'), E' ⊢ ok →
      ∀ {ℓ n : Nat} (us : Param c.levelParams.length → Level ℓ),
        Step E' ((u.map pre.sigs){us}.wkClosed : Expr ζ' ℓ n)
          ((v.map pre.sigs){us}.wkClosed) := by
  have ⟨_, _, u, t, hu, _, _, he⟩ := hv.entries _ _ hc
  unfold FConst.nlevels at u t hu
  rw [hd] at he
  cases he with
  | @«def» η _ v _ _ h hread hget =>
    refine ⟨_, v, hu, hread, ?_⟩
    intro ζ' E' pre hE ℓ n us
    rw [h]
    change Step E' ((Expr.const (η.map pre.sigs) Level.param){us}.wkClosed : Expr ζ' ℓ n) _
    simp only [Expr.inst_const, Level.inst_param_tuple, Expr.wkClosed_const]
    have hs : Step E' (.const (η.map pre.sigs) us : Expr ζ' ℓ n)
        (E'.get (η.map pre.sigs)).defValue{us}.wkClosed := ⟨fun _ => WHRed.delta_defeq hE⟩
    rw [Env.get_map pre, Entry.defValue_map, hget] at hs
    exact hs

theorem ExprId.Spine.definition {e : Expr ζ' ℓ n} (hs : Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hw : D.WF F E)
    (hc : F.get? p = some c) (hd : c.entry = .def d hints) (hl : ls.size = c.nlevels)
    (pre : E.Prefix E') (he : D'.Extends pre.sigs D) (hE : E' ⊢ ok)
    (hi : Denotes a D' ρ 0 i e) :
    ∃ (σ : Param c.levelParams.length → RawLevel ℓ) (xs : List (Expr ζ' ℓ n))
      (v : Expr ζ c.levelParams.length 0),
      LevelId.Arguments a ls σ ∧ List.Forall₂ (Denotes a D' ρ 0) args.toList xs ∧
      F.Reads D c.levelParams d.value v ∧
      Step E' e (((v.map pre.sigs){fun j => (⟦σ j⟧ : Level ℓ)}.wkClosed).appList xs) := by
  have ⟨_, v, hu, hv, hstep⟩ := hw.valid.definition hc hd
  obtain ⟨σ, xs, hσ, hx, rfl⟩ := hs.const_denotes hf hi (he.code _ _ _ hu) hl
  exact ⟨σ, xs, v, hσ, hx, hv, (hstep pre hE _).appList hE _⟩

theorem ExprId.Spine.delta (hs : Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hw : D.WF F E) (hc : F.get? p = some c) (hd : c.entry = .def d hints)
    (ht : Caches.Realized a D E i.Typable) (hb : b.Extends a)
    (hz : applySource.Applies F b c.levelParams ls #[] d.value args.toList z) :
    Caches.Stable b D E (i.Reduces z) := by
  have ⟨_, _, _, _, _, _, _, _, hi, _⟩ := ht
  have hl := hs.levels_eq hf hi hw hc
  intro ζ' a' D' E' pre ha ha' hd' hE ℓ n Γ ρ _ hΓ e t hi' ht
  arena_mono a' at hs hf
  have ⟨_, _, _, hσ, hx, hv, hδ⟩ := hs.definition hf hw hc hd hl pre hd' hE hi'
  have ⟨_, hv, hs⟩ := hz ha ha' hE hσ .nil (hv.map hd') hx
  rw [Expr.subst_closed] at hs
  exact ⟨_, hv, (hδ.trans hs).eq hΓ ht⟩

theorem FEnv.Reads.apply_const {lps : List Lean.Name} {b : Export.ExprRef}
    {name : Lean.Name} {ls : List ELevel} {xs : Array Export.ExprRef}
    {e : Expr ζ lps.length m} {j : Nat} {v : Expr ζ j 0}
    (h : F.Reads D lps b e) (hs : F.source.spine b = some (.const name ls, xs))
    (hw : D.WF F E) (hp : F.lookup name = some p)
    (hc : D.code p j = some v) (hlen : xs.size = k)
    (pre : ζ ≤ ζ') (us : Param lps.length → Level ℓ) (σ : Metalean.Subst ζ' ℓ m n) :
    ∃ (vs : Param j → Level ℓ) (ys : Metalean.Subst ζ lps.length k m),
      List.Forall₂ (F.Reads D lps) xs.toList (List.ofFn ys) ∧
      (e.map pre){us}.subst σ =
        ((v.map pre){vs}.wkClosed).apps (fun i => ((ys i).map pre){us}.subst σ) := by
  obtain ⟨_, _, zs, hf, hconst, hz, rfl⟩ := h.spine hs
  obtain ⟨_, _, rs, hp', hc', _, rfl⟩ := hconst.of_const hf
  cases Option.some.inj (hp'.symm.trans hp)
  have ⟨_, hg, hl⟩ := hw.supported.code _ _ _ hc
  obtain rfl := hl.symm.trans (hw.supported.code_levels hg hc')
  cases Option.some.inj (hc'.symm.trans hc)
  obtain ⟨ys, rfl⟩ := List.exists_ofFn (show zs.length = k by simpa [hlen] using hz.length_eq.symm)
  refine ⟨fun i => (⟦rs i⟧ : Level lps.length){us}, ys, hz, ?_⟩
  rw [← Expr.apps_eq_appList]
  simp [InstLevel.inst_tuple]

theorem FEnv.Fields.ctor {q nf : Nat} (h : F.Fields D) (hw : D.WF F E)
    (hc : F.get? q = some c) (he : c.entry = .ctor p nf) :
    ∃ (I : FInductive) (η : Head ζ (.inductive I.sig)) (s : Fin I.sig.nsorts)
      (j : Fin (I.sig.nctors s)) (π : Equiv.Perm (Fin (I.sig.nparams + I.sig.nnestables)))
      (τ : Frontend.FieldPerm (I.sig.ctors s j)),
      F.inductive? p = some I ∧ I.numParams = I.sig.nparams + I.sig.nnestables ∧
      nf = (I.sig.ctors s j).nfields + (I.sig.ctors s j).nposFields ∧
      D.Declares q (FInductive.ctor η s j π τ) ∧
      (I.sig.hasProjections[s] → ∀ k, D.field p k.val = some (τ k).val) := by
  have ⟨_, _, _, _, _, _, _, hd⟩ := hw.valid.entries _ _ hc
  rw [he] at hd
  cases hd with
  | @ctor _ _ I ι μ s j hi ht _ hm hs hn _ =>
    have ⟨η, t, π, _, _, hη, hst, _, hc'⟩ := h p I hi
    have hι : ι = I.sig := Sig.inductive.inj
      (μ.valid.unique (by rw [← hm, ← hη]; exact η.valid))
    subst ι
    have hs' : s = t := Fin.ext (hs.symm.trans hst.symm)
    subst t
    have ⟨hnp, _, _, _, hp⟩ := hw.valid.inductive hi s hs.symm
    have ⟨_, _, τ, _, hq, _, _, hv, hf⟩ := hc' j
    cases Option.some.inj (hq.symm.trans ht)
    exact ⟨I, η, s, j, π, τ, hi, hnp, hn, ⟨_, hv⟩, fun h => hf (hp.symm ▸ h)⟩

theorem Interpretation.Declares.exact {j : Nat} {u : Expr ζ j k} {e : Expr ζ ℓ n}
    (h : D.Declares p u) (hE : E ⊢ ok)
    (hs : ExprId.Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hd : ExprId.Denotes a D ρ 0 i e) (hl : ls.size = j) (hlen : args.size = k) :
    ∃ (σ : Param j → RawLevel ℓ) (τ : Metalean.Subst ζ ℓ k n),
      LevelId.Arguments a ls σ ∧ List.Forall₂ (ExprId.Denotes a D ρ 0) args.toList (List.ofFn τ) ∧
      Step E e (u{fun j => (⟦σ j⟧ : Level ℓ)}.subst τ) := by
  have ⟨σ, τ, ys, hσ, hx, ht⟩ := h.saturated hE hs hf hd hl hlen.ge
  have he := hx.length_eq
  have hempty : ys = [] := by
    apply List.length_eq_zero_iff.mp
    simpa [hlen] using he.symm
  subst ys
  exact ⟨σ, τ, hσ, by simpa using hx, ht⟩

theorem ExprId.Spine.ctor {ι ι' : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {η : Head ζ (.inductive ι)} {π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))}
    {τ : Frontend.FieldPerm (ι.ctors s c)}
    {v : IndArgs ζ ℓ n ι'} {s' : Fin ι'.nsorts} {is : Metalean.Subst ζ ℓ (ι'.nindices s') n}
    {e : Expr ζ ℓ n} {nf : Nat}
    (hs : Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hc : D.Declares p (FInductive.ctor η s c π τ)) (hl : ls.size = ι.nlevels)
    (hn : nf = (ι.ctors s c).nfields + (ι.ctors s c).nposFields)
    (hd : Denotes a D ρ 0 i e) (ht : E[Γ] ⊢ e : v.ind s' is) :
    ∃ (u : IndArgs ζ ℓ n ι)
      (fields : Metalean.Subst ζ ℓ ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) n),
      let (fs, xs) := Frontend.splitPermuted τ fields
      List.Forall₂ (Denotes a D ρ 0) (args.extract (args.size - nf) args.size).toList
        (List.ofFn fields) ∧ Step E e (u.ctor s c fs xs) := by
  have hlen := FInductive.ctor_arity hE hΓ hs hf hc hl hd ht
  have ⟨_, σ, _, hx, hr⟩ := hc.exact hE hs hf hd hl hlen
  rw [FInductive.ctor_subst] at hr
  refine ⟨_, fun i => σ (i.natAdd (ι.nparams + ι.nnestables)), ?_, hr⟩
  rw [List.ofFn_add] at hx
  exact hx.extract (by simp [hlen, hn])

theorem FCtx.Denotes.take {xs : Metalean.Subst ζ ℓ m n} {ys : List (Expr ζ ℓ n)}
    (h : List.Forall₂ (ExprId.Denotes a D ρ 0) args.toList (List.ofFn xs ++ ys)) :
    FCtx.Denotes a D ρ (args.extract 0 m) xs := by
  apply of_list
  simpa [List.extract_eq_take_drop] using List.forall₂_take_append _ _ _ h

theorem ExprId.Spine.definition_body {e : Expr ζ' ℓ n} (hs : Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hw : D.WF F E) (ha : F.Analyzed)
    (hc : F.get? p = some c) (hd : c.entry = .def d hints) (hl : ls.size = c.nlevels)
    (hlen : d.lambdas ≤ args.size) (pre : E.Prefix E') (he : D'.Extends pre.sigs D)
    (hE : E' ⊢ ok) (hi : Denotes a D' ρ 0 i e) :
    ∃ (σ : Param c.levelParams.length → RawLevel ℓ) (xs : Metalean.Subst ζ' ℓ d.lambdas n)
      (ys : List (Expr ζ' ℓ n)) (v : Expr ζ c.levelParams.length d.lambdas),
      LevelId.Arguments a ls σ ∧
      List.Forall₂ (Denotes a D' ρ 0) args.toList (List.ofFn xs ++ ys) ∧
      F.Reads D c.levelParams d.body v ∧
      Step E' e (((v.map pre.sigs){fun j => (⟦σ j⟧ : Level ℓ)}.subst xs).appList ys) := by
  have ⟨σ, zs, _, hσ, hz, hv, hδ⟩ := hs.definition hf hw hc hd hl pre he hE hi
  obtain ⟨Δ, v, hb, rfl⟩ := hv.lambdas (ha _ _ hc _ _ hd).lambdas (Nat.zero_add _)
  obtain ⟨xs, ys, rfl⟩ := List.exists_ofFn_append (show d.lambdas ≤ zs.length by
    simpa [← hz.length_eq] using hlen)
  let us := fun j => (⟦σ j⟧ : Level ℓ)
  refine ⟨σ, xs, ys, v, hσ, hz, hb, hδ.trans ?_⟩
  rw [Expr.appList_append, ← Expr.apps_eq_appList, Ctx.map_lam, Ctx.lam_instL]
  exact (Step.lam_apps hE (Δ.map pre.sigs){us} (v.map pre.sigs){us} xs).appList hE _

end

theorem applySource.Applies.lambdas {F : FEnv} {a : LocalArena} {lps : List Lean.Name}
    {ls : Array LevelId} {i j : Export.ExprRef} {r : ExprId} {ys : Array ExprId} {n : Nat}
    (hl : F.source.lambdas i = some (n, j)) (hn : n ≤ ys.size)
    (h : applySource.Applies F a lps ls (if ys.size == n then ys else ys.extract 0 n)
      j (ys.toList.drop n) r) : applySource.Applies F a lps ls #[] i ys.toList r := by
  rw [ite_eq_right_iff.mpr (fun he => (Array.extract_eq_self_of_le (eq_of_beq he).le).symm)] at h
  intro b hb ha ζ D E ρ ℓ m k σ τ e xs hw hσ hg hd hx
  have hm : m = 0 := hg.size.symm
  subst m
  obtain ⟨Γ, v, hv, rfl⟩ := hd.lambdas hl (Nat.zero_add _)
  obtain ⟨vs, zs, rfl⟩ := List.exists_ofFn_append (show n ≤ xs.length by
    simpa [← hx.length_eq] using hn)
  have ⟨_, hr, hs⟩ := h (xs := zs) hb ha hw hσ (FCtx.Denotes.take hx) hv (by
    simpa using List.forall₂_drop_append _ _ _ hx)
  let us := fun j => (⟦σ j⟧ : Level ℓ)
  refine ⟨_, hr, ?_⟩
  rw [Expr.subst_closed, Expr.appList_append, ← Expr.apps_eq_appList, Ctx.lam_instL]
  exact ((Step.lam_apps hw Γ{us} v{us} vs).appList hw zs).trans hs

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {ℓ n : Nat} {a b : LocalArena} {ρ : Nat → Option Nat}
  {p q m idx : Nat} {decl c : FConst} {k : Export.QuotKind}
  {i f e x z y u v g j r : ExprId} {ls us : Array LevelId} {args xs : Array ExprId}
  {Γ : Ctx ζ ℓ 0 n} {d t : Expr ζ ℓ n}

open scoped Domain in
private theorem quot_head {η η' : Head ζ .init_quot} {l l' : Level ℓ}
    {α α' r r' : Expr ζ ℓ n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ .quot η l α r ≡ .quot η' l' α' r' typ →
    η = η' := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp only [value, eval_eq E Γ (.quot ..), evaluate, Expr.subst_id, unpack_pack,
    Layer.quot.injEq] at e
  exact e.1

private theorem quotLift_step {η η' : Head ζ .init_quot} {l₁ l₂ l : Level ℓ}
    {α r β f h α' r' x : Expr ζ ℓ n} (hE : E ⊢ ok) :
    Step E (.quotLift η l₁ l₂ α r β f h (.quotMk η' l α' r' x)) (.app f x) := by
  constructor
  intro Γ t hΓ ht
  have .quotLift _ _ _ _ _ _ hm := ht.generation
  have h := quot_head hE hΓ hm.right.quotMk_inv
  cases h
  exact WHRed.quotIota_defeq hE hΓ ht

private theorem quotInd_step {η η' : Head ζ .init_quot} {l₁ l : Level ℓ}
    {α r β f α' r' x : Expr ζ ℓ n} (hE : E ⊢ ok) :
    Step E (.quotInd η l₁ α r β f (.quotMk η' l α' r' x)) (.app f x) := by
  constructor
  intro Γ t hΓ ht
  have .quotInd _ _ _ _ _ hm _ := ht.generation
  have h := quot_head hE hΓ hm.right.quotMk_inv
  cases h
  exact WHRed.quotIndIota_defeq hE hΓ ht

private theorem Interpretation.Quotient.saturated {ζ' : Sigs} {D' : Interpretation ζ'}
    {E' : Env ζ'} {η : Head ζ .init_quot} {d : Expr ζ' ℓ n}
    (h : D.Quotient p η k) (hk : k = .lift ∧ idx = 5 ∨ k = .ind ∧ idx = 4)
    (hs : ExprId.Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hx : args[idx]? = some x) (hj : args[3]? = some j)
    (hw : D.WF F E) (ht : Caches.Realized a D E i.Typable)
    (hb : b.Extends a) (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) (hE : E' ⊢ ok)
    (hi : ExprId.Denotes b D' ρ 0 i d) :
    ∃ (K : Frame ζ' ℓ n) (major minor : Expr ζ' ℓ n) (ys : List (Expr ζ' ℓ n)),
      ExprId.Denotes b D' ρ 0 x major ∧ ExprId.Denotes b D' ρ 0 j minor ∧
      List.Forall₂ (ExprId.Denotes b D' ρ 0) (args.extract (idx + 1) args.size).toList ys ∧
      Step E' d ((K.plug major).appList ys) ∧
      ∀ η' l α r x, Step E' (K.plug (.quotMk η' l α r x)) (.app minor x) := by
  have ⟨hn, _⟩ := Array.getElem?_eq_some_iff.mp hx
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases h with
    | lift h =>
      have ⟨_, hc⟩ := h
      have hl := hs.levels hf hw hc ht
      arena_mono b at hs hf
      have ⟨σ, vs, ys, _, hy, he⟩ := (h.map hd).saturated hE hs hf hi hl hn
      refine ⟨.quotLift (η.map pre.sigs) ⟦σ 0⟧ ⟦σ 1⟧ (vs 0) (vs 1) (vs 2) (vs 3) (vs 4),
        vs 5, vs 3, ys, hy.get_ofFn_append hx (by decide), hy.get_ofFn_append hj (by decide),
        hy.extract (by simp), ?_, fun _ _ _ _ _ => quotLift_step hE⟩
      simpa [Frame.plug] using he
  cases h with
  | ind h =>
    have ⟨_, hc⟩ := h
    have hl := hs.levels hf hw hc ht
    arena_mono b at hs hf
    have ⟨σ, vs, ys, _, hy, he⟩ := (h.map hd).saturated hE hs hf hi hl hn
    refine ⟨.quotInd (η.map pre.sigs) ⟦σ 0⟧ (vs 0) (vs 1) (vs 2) (vs 3),
      vs 4, vs 3, ys, hy.get_ofFn_append hx (by decide), hy.get_ofFn_append hj (by decide),
      hy.extract (by simp), ?_, fun _ _ _ _ _ => quotInd_step hE⟩
    simpa [Frame.plug] using he

theorem quotIota_spec {normalize : ExprId → CheckM ExprId}
    (hw : D.WF F E) (hq : F.Quotients D) (hn : Normalizes F D E normalize)
    (i f : ExprId) (p : Nat) (ls : Array LevelId) (args : Array ExprId)
    (idx : Nat) (hc : F.get? p = some decl) (he : decl.entry = .quot k)
    (hk : k = .lift ∧ idx = 5 ∨ k = .ind ∧ idx = 4) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E i.Typable ∧ ExprId.Spine a i f args ∧
        a.node? f = some (.const p ls))
      (fun r a => ∀ z, r = some z → Caches.Stable a D E (i.Reduces z))
      (quotIota F normalize args idx) := by
  intro post
  constructor
  intro s ⟨hv, ⟨ht, hs, hf⟩, hp⟩
  have ⟨_, _, hquot⟩ := hq _ _ hc _ he
  unfold Normalizes CheckM.Spec at hn
  vcgen [quotIota, hn]
  all_goals try assumption
  all_goals try exact hp _ _ hv (.refl _) (by simp)
  case vc2 hx => exact hs.arg hx ht
  case vc3 | vc6 | vc7 => exact hp _ _ (by assumption) (by assumption) (by simp)
  case vc4 =>
    exact Caches.ValidTranslations.replacements
      (Caches.Valid.translations (F := F) (D := D) (E := E) (by assumption))
  case vc5 hx _ s' hv' hb hr _ _ hs' _ _ hg hl _ hc' he' _ hj _ _ hb' hz =>
    have ⟨η, _, hctor⟩ := hq _ _ hc' _ he'
    have .ctor hctor := hctor
    have ⟨_, hcode⟩ := hctor
    have hu := hs'.levels hg hw hcode ((hs.arg hx ht).reduced hb s'.arenaWF hw.env hr)
    apply hp _ _ (hv'.of_subst hb') (by arena_mono)
    rintro z ⟨⟩
    intro ζ' a' D' E' pre ha ha' hd hE ℓ n Γ ρ hρ hΓ d t hi ht'
    have ⟨K, major, minor, ys, hx', hj', hy, hδ, hι⟩ :=
      hquot.saturated hk hs hf hx hj hw ht (by arena_mono) pre hd hE hi
    arena_mono a' at hs hs' hg
    have ⟨_, _, hx'', hty⟩ := hs.typed_arg hx hi ht'
    cases hx'.unique hx''
    have ⟨_, hy', heq⟩ := hr pre (by arena_mono) ha' hd hE hρ hΓ hx' hty
    have ⟨σ, vs, _, hv, hs⟩ := (hctor.map hd).exact hE hs' hg hy' hu hl
    have ⟨_, hv⟩ := Array.forall₂_ofFn.mp hv
    have ⟨_, hz, hβ⟩ := hz.closed (xs := vs 2 :: ys) ha ha' hE hj' (by
      simpa using List.Forall₂.cons (hv 2) hy)
    have hδ' := hδ.eq hΓ ht'
    have hm := heq.trans (hs.eq hΓ heq.right)
    have h := hδ'.trans (K.plug_appList_defeq hE hΓ hm hδ'.right)
    have hstep := (hι (η.map pre.sigs) ⟦σ 0⟧ (vs 0) (vs 1) (vs 2)).appList hE ys |>.trans hβ
    exact ⟨_, hz, h.trans (hstep.eq hΓ h.right)⟩

end

section

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F : FEnv}
  {ℓ n m : Nat} {a b : LocalArena} {ρ : Nat → Option Nat}
  {lps : List Lean.Name} {ls : Array LevelId} {G : FCtx}
  {is : Array Export.ExprRef} {xs : Array ExprId}

private def Translation.Instances (F : FEnv) (a : LocalArena) (lps : List Lean.Name)
    (ls : Array LevelId) (G : FCtx) (is : List Export.ExprRef) (xs : List ExprId) : Prop :=
  List.Forall₂ (fun i x => ∃ m p, Translation.Valid F a lps ls G 0 i ⟨x, m, p⟩) is xs

private theorem translations_spec (F : FEnv) (lps : List Lean.Name)
    (ls : Array LevelId) (G : FCtx) (is : Array Export.ExprRef)
    (post : Array ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      ∀ xs s', Translation.Extends F s' s →
        Translation.Instances F s'.arena lps ls G is.toList xs.toList → post xs s' ⦄
    is.mapM (translateClosed F lps ls G)
    ⦃ post; fun _ _ => True ⦄ := by
  refine CheckM.mapM_spec (Caches.ValidTranslations F) (Translation.Extends F)
    Translation.Extends.refl Translation.Extends.trans Translation.Extends.valid
    (fun h => h.caches.arena) is _ (fun a i x => ∃ m p,
      Translation.Valid F a lps ls G 0 i ⟨x, m, p⟩) ?_ ?_ post
  · intro _ _ _ _ h he
    have ⟨_, _, hv⟩ := h
    exact ⟨_, _, hv.arena he⟩
  intro i post
  constructor
  intro s ⟨hv, hp⟩
  exact (translateClosed_spec F lps ls G i post).le_wp s
    ⟨hv, fun _ _ he _ _ ht _ _ _ => hp _ _ he ⟨_, _, ht⟩⟩

private theorem Translation.Instances.denotes {σ : Param lps.length → RawLevel ℓ}
    {τ : Metalean.Subst ζ ℓ m n} {es : Fin is.size → Expr ζ lps.length m}
    (h : Translation.Instances F a lps ls G is.toList xs.toList) (hb : b.Extends a) (ha : b.WF)
    (hl : LevelId.Arguments b ls σ) (hg : FCtx.Denotes b D ρ G τ)
    (hr : ∀ j, F.Reads D lps is[j] (es j)) :
    List.Forall₂ (ExprId.Denotes b D ρ 0) xs.toList
      (List.ofFn fun j => (es j){fun i => (⟦σ i⟧ : Level ℓ)}.subst τ) := by
  have ⟨he, hv⟩ := Array.forall₂_toList.mp h
  refine Array.forall₂_ofFn.mpr ⟨he, ?_⟩
  intro i
  have ⟨_, _, hi⟩ := hv i
  exact (hi.arena hb).closed ha hl hg (hr i)

variable {ζ' : Sigs} {D' : Interpretation ζ'} {E' : Env ζ'} {Γ : Ctx ζ' ℓ 0 n}
  {p q : Nat} {r : FRecursor} {rule : FRule} {decl : FConst}
  {i f g x y j z : ExprId} {us : Array LevelId} {args : Array ExprId}
  {ι : IndSig} {s : Fin ι.nsorts} {R : Eliminator ζ r.levelParams.length r.common ι}
  {c : Fin (ι.nctors s)} {π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))}
  {τ : Frontend.FieldPerm (ι.ctors s c)}

theorem FRule.Denotes.iota {u major e t : Expr ζ' ℓ n} {ys : List (Expr ζ' ℓ n)}
    {σ : Param r.levelParams.length → Level ℓ} {vs : Metalean.Subst ζ' ℓ r.common n}
    {is : Metalean.Subst ζ' ℓ (ι.nindices s) n}
    (h : rule.Denotes F D E r R s c τ)
    (hc : D.Declares rule.ctor (FInductive.ctor R.args.head s c π τ))
    (hn : rule.nfields = (ι.ctors s c).nfields + (ι.ctors s c).nposFields)
    (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) (hE : E' ⊢ ok) (hΓ : E'[Γ] ⊢ ok)
    (hs : ExprId.Spine a y g xs) (hg : a.node? g = some (.const rule.ctor us))
    (hl : us.size = ι.nlevels) (hy : ExprId.Denotes a D' ρ 0 y e)
    (hr : E'[Γ] ⊢ major ≡ e : u)
    (ht : E'[Γ] ⊢ ((((R.map pre.sigs){σ}).subst vs).apply s is major).appList ys : t) :
    ∃ (hm : rule.minor < r.common)
      (fields : Metalean.Subst ζ' ℓ ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) n)
      (ih : Fin rule.hypotheses.size → Expr ζ r.levelParams.length
        (r.common + ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))),
      let hs := fun j => ((ih j).map pre.sigs){σ}.subst (Fin.append vs fields)
      List.Forall₂ (ExprId.Denotes a D' ρ 0)
        (xs.extract (xs.size - rule.nfields) xs.size).toList (List.ofFn fields) ∧
      (∀ j, F.Reads D r.levelParams rule.hypotheses[j] (ih j)) ∧
      E'[Γ] ⊢ ((((R.map pre.sigs){σ}).subst vs).apply s is major).appList ys ≡
        (vs ⟨rule.minor, hm⟩).appList (List.ofFn fields ++ List.ofFn hs ++ ys) : t := by
  have ⟨hm, ih, hread, hi⟩ := h
  have ⟨_, _, hv⟩ := FRecursor.term_major ht
  have hc' := hc.map hd
  rw [FInductive.ctor_map] at hc'
  have heq := hr.retype hE hΓ hv
  have ⟨v, fields, hx, hstep⟩ := hs.ctor hg hE hΓ hc' hl hn hy heq.right
  refine ⟨hm, fields, ih, hx, hread, ?_⟩
  let K := Frame.recr (((R.map pre.sigs){σ}).subst vs) s is
  have h := K.plug_appList_defeq hE hΓ (heq.trans (hstep.eq hΓ heq.right)) ht
  simpa [K, Frame.plug, Expr.appList_append] using
    h.trans (((hi pre hE σ vs is v fields).appList hE ys).eq hΓ h.right)

@[spec] theorem FRecursor.withRule_spec (r : FRecursor) (y : ExprId)
    (k : FRule → Array ExprId → CheckM ExprId) (post : Option ExprId → Caches → Prop) :
    ⦃ fun s => post none s ∧ ∀ g us xs rule, ExprId.Spine s.arena y g xs →
      s.arena.node? g = some (.const rule.ctor us) → rule ∈ r.rules →
      wp (k rule (xs.extract (xs.size - rule.nfields) xs.size)) (fun z => post (some z))
        (fun _ _ => True) s ⦄
    r.withRule y k
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hn, hk⟩
  vcgen -errorOnMissingSpec [FRecursor.withRule]
  all_goals try exact hn
  case vc2 hs _ _ hg rule hr _ =>
    have hc := Array.find?_some hr
    rw [← eq_of_beq hc] at hg
    simp only [binderNameHint, MonadicWP.wp_pure_eq]
    exact hk _ _ _ _ hs hg (Array.mem_of_find?_eq_some hr)

theorem iotaStep_spec (hw : D.WF F E) (hr : F.Recursors D E)
    (hc : F.get? p = some decl) (he : decl.entry = .recr q)
    (hd : F.recursors[q]? = some r) (ht : Caches.Realized a D E i.Typable)
    (hsp : ExprId.Spine a i f args) (hf : a.node? f = some (.const p ls))
    (y : ExprId) :
    CheckM.Spec F D E (fun b => b.Extends a ∧
      ∃ x, args[r.common + r.numIndices]? = some x ∧ Caches.Stable b D E (x.Reduces y))
      (fun v b => ∀ z, v = some z → Caches.Stable b D E (i.Reduces z))
      (iotaStep F r ls args y) := by
  intro post
  constructor
  intro s₀ ⟨hv, ⟨hb, x, hx, hred⟩, hp⟩
  have ⟨ι, s, R, hn, _, hdecl, hrules⟩ := hr _ _ hc _ he _ hd
  have ⟨_, hcode⟩ := hdecl
  have hl := hsp.levels hf hw hcode ht
  simp (disch := intro he; simp [Array.isEmpty_iff.mp he]) only [iotaStep, ite_eq_right_iff.mpr]
  refine (FRecursor.withRule_spec r y _ post).le_wp s₀ ⟨hp _ _ hv (.refl _) (by simp), ?_⟩
  intro g us xs rule hs' hg hrule
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hn', hctor, hι⟩ := hrules rule hrule
  have ⟨_, hcode'⟩ := hctor
  have hu := hs'.levels hg hw hcode' ((hsp.arg hx ht).reduced hb s₀.arenaWF hw.env hred)
  rw [hn] at hx
  have ⟨hlen, _⟩ := Array.getElem?_eq_some_iff.mp hx
  vcgen [translations_spec]
  case vc1 => exact hv.translations
  case vc2 ha _ => exact ha.valid.replacements
  case vc3 hj _ ha hi _ _ ha' hz =>
    apply hp _ _ ((hv.extend ha).of_subst ha') (by arena_mono)
    rintro z ⟨⟩
    rw [hn] at hz
    intro ζ' a' D' E' pre he ha₀ hd hE ℓ n Γ ρ hρ hΓ d t hi' ht'
    arena_mono a' at hsp hf hs' hg
    have hdecl' := hdecl.map hd
    rw [FRecursor.term_map] at hdecl'
    have ⟨σ, vs, is, major, ys, hσ, hargs, hδ⟩ :=
      FRecursor.saturated hdecl' hE hsp hf hi' hl hlen
    have hδ' := hδ.eq hΓ ht'
    have ⟨_, _, hv⟩ := FRecursor.term_major hδ'.right
    have hx := ExprId.Denotes.major hargs hx (by simp)
    have ⟨_, hy, heq⟩ := hred pre (by arena_mono) ha₀ hd hE hρ hΓ hx hv
    have ⟨hj', fields, ih, hfields, hread, hι'⟩ :=
      hι.iota hctor hn' pre hd hE hΓ hs' hg hu hy heq hδ'.right
    have htail : List.Forall₂ (ExprId.Denotes a' D' ρ 0)
        (args.extract (r.common + ι.nindices s + 1) args.size).toList ys := by
      rw [← List.singleton_append, ← List.append_assoc] at hargs
      exact hargs.extract (by simp [Nat.add_assoc])
    rw [List.append_assoc] at hargs
    have hminor := hargs.get_ofFn_append hj hj'
    have hg' := (FCtx.Denotes.take hargs).append (.of_list hfields)
    have hih := hi.denotes (es := fun i => (ih i).map pre.sigs) (by arena_mono) ha₀ hσ hg'
      (fun i => (hread i).map hd)
    have hrest := List.rel_append (List.rel_append hfields hih) htail
    rw [Array.toList_append, Array.toList_append] at hz
    have ⟨_, hz, hβ⟩ := hz.closed he ha₀ hE hminor hrest
    exact ⟨_, hz, hδ'.trans hι' |>.trans (hβ.eq hΓ hι'.right)⟩

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {a : LocalArena}
  {p q : Nat} {r : FRecursor} {I : FInductive} {decl : FConst}
  {i f g x y t u v j : ExprId} {ls us : Array LevelId} {args ps : Array ExprId}

private theorem nil_apps {k : Nat}
    {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ m (m + k)}
    {e : Expr ζ ℓ (m + k)} {v : Expr ζ ℓ 0} {xs : Metalean.Subst ζ ℓ m n} (hk : k = 0)
    (ht : E[.nil] ⊢ (Δ ++ Θ).lam e : v) (hx : E[Γ] ⊢ xs ⊣ Δ) :
    ∃ u, E[Γ] ⊢ ((Δ ++ Θ).lam e).wkClosed.apps xs : u := by
  subst k
  rw [eq_of_heq (Θ.heq_nil le_rfl)] at ht ⊢
  have ⟨hΔ, _, he⟩ := Ctx.lam_inv ht
  exact ⟨_, Ctx.lam_apps hΔ he hx⟩

theorem ExprId.Infers.normalized (hi : Caches.Stable a D E (x.Infers #[] u false))
    (hr : Caches.Stable a D E (u.Reduces t)) :
    Caches.Stable a D E (x.Infers #[] t false) := by
  intro ζ' b D' E' pre ha hb hd hE ℓ n Γ ρ hρ hΓ e he ht
  have ⟨_, hu, hx⟩ := hi pre ha hb hd hE hρ hΓ he ht
  have ⟨_, hv⟩ := hx.regular
  have ⟨_, hv, heq⟩ := hr pre ha hb hd hE hρ hΓ hu hv
  exact ⟨_, hv, .defeqDF heq hx⟩

def ExprId.KRelated (x y : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {e u}, Denotes a D ρ 0 x e → E[Γ] ⊢ e : u →
    E[Γ] ⊢ u : .prop ∧ y.Typable a D E Γ ρ

private theorem makeK_eq {pos ctor : Nat} (hw : D.WF F E) (hr : F.Recursors D E)
    (hfields : F.Fields D)
    (hc : F.get? p = some decl) (he : decl.entry = .recr q) (hd : F.recursors[q]? = some r)
    (hk : r.k) (ht : Caches.Realized a D E i.Typable) (hs : ExprId.Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hx : args[r.common + r.numIndices]? = some x)
    (ha : a.WF) (hi : Caches.Stable a D E (x.Infers #[] t false))
    (hs' : ExprId.Spine a t g ps) (hg : a.node? g = some (.const pos us))
    (hi' : F.inductive? pos = some I) (hq : I.ctors[0]? = some ctor)
    (hj : a.node? j = some (.const ctor us))
    (hy : ExprId.Apps a j (ps.extract 0 I.numParams) y) :
    Caches.Stable a D E (x.KRelated y) := by
  have ⟨η, s, π, Δ, Θ, _, hsort, hcode, hctors⟩ := hfields pos I hi'
  have ⟨hK, hls⟩ : I.sig.isK ∧ us.size = I.sig.nlevels := by
    have ⟨_, _, _, _, hρ, hΓ, _, _, hi', ht'⟩ := ht
    have ⟨_, _, _, _, _, hk', hx, hv⟩ := hs.recr_major hw hr hf hc he hd hx hi' hΓ ht'
    have ⟨_, hu, hmaj⟩ := hi.apply ha hw.env hρ hΓ (hx.opens ha #[]) (fun _ => ⟨_, hv⟩)
    have ⟨_, hpos, hl⟩ := hw.supported.code _ _ _ hcode
    have hls := (hs'.levels_eq hg hu hw hpos).trans hl
    have ⟨_, _, _, _, _, _, heq⟩ := hs'.ind_params hg hw.env hΓ hcode hls hu hmaj.regular
    have hι := (TypeEq.ind_head hw.env hΓ ((Defeq.uniqTy hw.env hΓ hv hmaj).trans heq)).1
    exact ⟨hι ▸ hk' hk, hls⟩
  have ⟨hn, _, _, _, _⟩ := hw.valid.inductive hi' s hsort
  have ⟨_, hz, hflags⟩ := (hw.env.entryWF η).block.flags.k hK
  have ⟨hctors', hfields⟩ := hflags s
  let c : Fin (I.sig.nctors s) := ⟨0, by omega⟩
  have ⟨hf, hp⟩ := hfields c
  have ⟨ctor', _, τ, Ξ, hq', _, _, hctor, _⟩ := hctors c
  cases Option.some.inj (hq'.symm.trans hq)
  have ⟨_, hty⟩ := hw.typed hctor
  rw [hn] at hy
  intro ζ' b D' E' pre hb hb' hd hE ℓ n Γ ρ hρ hΓ e u he hu
  have ⟨_, ht', hv⟩ := hi pre hb hb' hd hE hρ hΓ (he.opens hb' #[]) (fun _ => ⟨_, hu⟩)
  have hcode' := hd.code _ _ _ hcode
  have hctor' := hd.code _ _ _ hctor
  have hty' := hty.map pre
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ind_map] at hcode'
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ctor_map] at hctor' hty'
  arena_mono b at hs' hg hy hj
  have ⟨σ, xs, is, hσ, hx, hxs, heq⟩ := hs'.ind_params hg hE hΓ hcode' hls ht' hv.regular
  let levels := fun i => (⟦σ i⟧ : Level ℓ)
  let v := ((FInductive.args (η.map pre.sigs) π Expr.var){levels}).subst xs
  constructor
  · have ⟨_, ht⟩ := heq.right
    have h := (Defeq.ind_result (a₂ := v) ht).conv ht
    have hz' : (E'.get v.head).block.level = .zero := by
      rw [show v.head = η.map pre.sigs from rfl, Env.get_map pre, Entry.block_map]
      exact hz
    rw [hz'] at h
    have he := heq.symm.trans (Defeq.uniqTy hE hΓ hv hu)
    exact (he.sortEq hE hΓ (by simpa using h : E'[Γ] ⊢ v.ind s is : .prop)).right
  have hu := hty'.instLevel levels
  simp only [Ctx.lam_instL, Ctx.instL_append] at hu
  have ⟨_, hr⟩ := nil_apps (by rw [hf, hp]) hu hxs
  refine ⟨_, _, ?_, hr⟩
  rw [← Ctx.instL_append, ← Ctx.lam_instL]
  have hg := FCtx.Denotes.take hx
  exact hy.denotes_of_size (.const_of_arguments hj hctor' hls hσ) hg.size hg.getElem

theorem ExprId.KRelated.typable (h : Caches.Stable a D E (x.KRelated y))
    (ha : a.WF) (hE : E ⊢ ok) (hx : Caches.Realized a D E x.Typable) :
    Caches.Realized a D E y.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hx, ht⟩ := hx
  exact ⟨_, _, _, _, hρ, hΓ, (h.apply ha hE hρ hΓ hx ht).2⟩

theorem ExprId.KRelated.comparable (h : Caches.Stable a D E (x.KRelated y))
    (ha : a.WF) (hE : E ⊢ ok) (hx : Caches.Realized a D E x.Typable)
    (hu : Caches.Stable a D E (y.Infers #[] u false))
    (hv : Caches.Stable a D E (x.Infers #[] v false)) :
    Caches.Realized a D E (u.Comparable v .types) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hx, ht⟩ := hx
  have ⟨_, _, hy, ht'⟩ := (h.apply ha hE hρ hΓ hx ht).2
  have ⟨_, hu, hr⟩ := hu.apply ha hE hρ hΓ (hy.opens ha #[]) (fun _ => ⟨_, ht'⟩)
  have ⟨_, hv, hs⟩ := hv.apply ha hE hρ hΓ (hx.opens ha #[]) (fun _ => ⟨_, ht⟩)
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hu, hv, .types hr.regular hs.regular⟩

theorem ExprId.KRelated.reduces (h : Caches.Stable a D E (x.KRelated y))
    (hu : Caches.Stable a D E (y.Infers #[] u false))
    (hv : Caches.Stable a D E (x.Infers #[] v false))
    (heq : u.Equivalent a D E v) :
    Caches.Stable a D E (x.Reduces y) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ d t hx ht
  have ⟨_, hv, hs⟩ := hv pre he hb hd hE hρ hΓ (hx.opens hb #[]) (fun _ => ⟨_, ht⟩)
  have ⟨hprop, _, _, hy, ht'⟩ := h pre he hb hd hE hρ hΓ hx hs
  have ⟨_, hu, hr⟩ := hu pre he hb hd hE hρ hΓ (hy.opens hb #[]) (fun _ => ⟨_, ht'⟩)
  have hu' := ((heq.mono he).map pre hd).defeq hρ hu hv hE hΓ hr.regular.choose_spec
  exact ⟨_, hy, (Defeq.proofIrrel hprop hs (.defeqDF hu' hr)).retype hE hΓ ht⟩

theorem reduceRec_k_spec {normalize infer : ExprId → CheckM ExprId}
    {equal : ExprId → ExprId → CheckM Bool} (hw : D.WF F E) (hr : F.Recursors D E)
    (hfields : F.Fields D) (hn : Normalizes F D E normalize)
    (hi : ∀ i, InferSpec F D E #[] i false (infer i))
    (heq : ∀ i j, Compares F D E i j .types (equal i j))
    (hc : F.get? p = some decl) (he : decl.entry = .recr q) (hd : F.recursors[q]? = some r)
    (hk : r.k) (hx : args[r.common + r.numIndices]? = some x)
    (i f : ExprId) (ls : Array LevelId) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E i.Typable ∧ ExprId.Spine a i f args ∧
        a.node? f = some (.const p ls))
      (fun v a => ∀ z, v = some z → Caches.Stable a D E (i.Reduces z)) (do
        let some (pos, us, ps) ← constApp (← normalize (← infer x)) | return none
        let I ← F.inductive? pos
        let ctor ← intern (.const (← I.ctors[0]?) us)
        let y ← apps ctor (ps.extract 0 I.numParams)
        if ← equal (← infer y) (← infer x) then return ← iotaStep F r ls args y
        return none) := by
  intro post
  constructor
  intro s ⟨hv, ⟨ht, hs, hf⟩, hp⟩
  have hι := iotaStep_spec hw hr hc he hd ht hs hf
  have hx' := hs.arg hx ht
  unfold Normalizes CheckM.Spec at hn
  vcgen -errorOnMissingSpec [InferSpec.only hw.env hi x, hn, apps_result_spec]
  all_goals try assumption
  case vc4 h => exact h.typable
  case vc5 hv _ _ => exact hp _ _ hv (by arena_mono) (by simp)
  case vc6 hi' _ _ _ hv hb hr' _ _ hs' _ _ hg hI _ hq _ _ hj b _ hy =>
    have ht' := ExprId.Infers.normalized (hi'.mono hb) hr'
    arena_mono b at hv ht hs hf ht' hs' hg hj hx'
    have h := makeK_eq hw hr hfields hc he hd hk ht hs hf hx b.arenaWF ht' hs' hg hI hq hj hy
    have hy' := ExprId.KRelated.typable h b.arenaWF hw.env hx'
    simp only [binderNameHint, MonadicWP.wp_bind_eq]
    refine (InferSpec.only hw.env hi _ _).le_wp b ⟨hv, hy', ?_⟩
    intro u s₁ hv h₁ hu _
    refine (InferSpec.only hw.env hi x _).le_wp s₁ ⟨hv, hx'.typable_mono h₁, ?_⟩
    intro v s₂ hv _ hv' _
    arena_mono s₂ at h hu hx'
    have ht := ExprId.KRelated.comparable h s₂.arenaWF hw.env hx' hu hv'
    refine (heq u v _).le_wp s₂ ⟨hv, ht, ?_⟩
    intro _ s₃ hv _ heq
    split
    · next hk =>
        arena_mono s₃ at h hu hv'
        have hr := ExprId.KRelated.reduces h hu hv' (heq hk)
        refine (hι _ post).le_wp s₃ ⟨hv, ⟨by arena_mono, x, hx, hr⟩, ?_⟩
        exact fun _ _ hv _ => hp _ _ hv (by arena_mono)
    vcgen
    exact hp _ _ hv (by arena_mono) (by simp)

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {a b : LocalArena}
  {p q : Nat} {r : FRecursor} {decl : FConst} {i f x y t u : ExprId}
  {ls : Array LevelId} {args : Array ExprId}
  {normalize infer : ExprId → CheckM ExprId} {equal : ExprId → ExprId → CheckM Bool}

theorem normalizeMajor_spec (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hwh : Normalizes F D E normalize) (x : ExprId) (expandNat : Bool) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E x.Typable)
      (fun y a => Caches.Stable a D E (x.Reduces y)) (normalizeMajor F normalize x expandNat) := by
  intro post
  constructor
  intro s ⟨hv, ht, hp⟩
  vcgen -errorOnMissingSpec [normalizeMajor]
  refine (hwh x _).le_wp s ⟨hv, ht, ?_⟩
  intro y b hv hb hr
  have hy := ht.reduced hb b.arenaWF hw.env hr
  have finish (z : ExprId) (c : Caches) (hv : c.Valid F D E) (he : c.arena.Extends b.arena)
      (h : Caches.Stable c.arena D E (y.Reduces z)) : post z c :=
    hp _ _ hv (by arena_mono) (.trans (hr.mono he) h)
  simp only [binderNameHint]
  vcgen -errorOnMissingSpec
  all_goals try exact hp _ b hv hb hr
  case vc1 h k he _ => exact (natCtor_spec hw hi hn y k post).le_wp b ⟨hv, ⟨hy, he ▸ h⟩, finish⟩
  case vc4 h bs he =>
    exact (byteArrayLitExpand_spec hw hi y bs post).le_wp b ⟨hv, ⟨hy, he ▸ h⟩, finish⟩
  case vc3 h str he =>
    refine (strLitExpand_spec hw hi y str _).le_wp b ⟨hv, ⟨hy, he ▸ h⟩, ?_⟩
    intro z c hv hc hz
    refine (hwh z post).le_wp c ⟨hv, hy.reduced hc c.arenaWF hw.env hz, ?_⟩
    exact fun _ _ hv he h => finish _ _ hv (by arena_mono) (.trans (hz.mono he) h)

theorem ExprId.Eta.reduces (hi : Caches.Stable a D E (x.Infers #[] t false))
    (hr : Caches.Stable a D E (x.Eta t y)) :
    Caches.Stable a D E (x.Reduces y) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e u hx ht
  have ⟨_, hu, hv⟩ := hi pre he hb hd hE hρ hΓ (hx.opens hb #[]) (fun _ => ⟨_, ht⟩)
  have ⟨_, hy, heq⟩ := hr pre he hb hd hE hρ hΓ hx hu hv
  exact ⟨_, hy, heq.retype hE hΓ ht⟩

theorem reduceRec_spec (hw : D.WF F E) (hI : F.Inductives D) (hn : F.Naturals)
    (hr : F.Recursors D E) (hfields : F.Fields D) (hwh : Normalizes F D E normalize)
    (hi : ∀ i, InferSpec F D E #[] i false (infer i))
    (heq : ∀ i j, Compares F D E i j .types (equal i j))
    (hc : F.get? p = some decl) (he : decl.entry = .recr q) (hd : F.recursors[q]? = some r)
    (i f : ExprId) (ls : Array LevelId) (args : Array ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable ∧ ExprId.Spine a i f args ∧
        a.node? f = some (.const p ls))
      (fun v a => ∀ z, v = some z → Caches.Stable a D E (i.Reduces z))
      (reduceRec F normalize infer equal r ls args) := by
  intro post
  constructor
  intro s ⟨hv, ⟨ht, hs, hf⟩, hp⟩
  have hnone := hp none s hv (.refl _) (by simp)
  unfold reduceRec
  split
  case h_2 => vcgen; exact hnone
  next x hx =>
    split
    · vcgen; exact hnone
    split
    · next hk =>
        exact (reduceRec_k_spec hw hr hfields hwh hi heq hc he hd hk hx i f ls post).le_wp s
          ⟨hv, ⟨ht, hs, hf⟩, hp⟩
    have hι := iotaStep_spec hw hr hc he hd ht hs hf
    have hm := normalizeMajor_spec hw hI hn hwh x true
    rw [MonadicWP.wp_bind_eq]
    have hx' := hs.arg hx ht
    refine (hm _).le_wp s ⟨hv, hx', ?_⟩
    intro maj b hv ha hmaj
    rw [MonadicWP.wp_bind_eq]
    refine (hι maj _).le_wp b ⟨hv, ⟨ha, x, hx, hmaj⟩, ?_⟩
    intro v c hv hb h
    cases v with
    | some z =>
      vcgen
      exact hp _ _ hv (by arena_mono) h
    | none =>
      have ht := hx'.reduced (by arena_mono) c.arenaWF hw.env (hmaj.mono hb)
      vcgen -errorOnMissingSpec
      case vc2 => exact hp _ _ hv (by arena_mono) (by simp)
      case vc1 =>
        refine (InferSpec.only hw.env hi maj _).le_wp c ⟨hv, ht, ?_⟩
        intro t s₁ hv _ hi ht
        simp only [binderNameHint, MonadicWP.wp_bind_eq]
        refine (hwh t _).le_wp s₁ ⟨hv, ht.typable, ?_⟩
        intro u s₂ hv h₂ hn
        have htype := ht.reduced_type h₂ s₂.arenaWF hw.env hn
        refine (etaStruct_spec hw hfields u maj _).le_wp s₂ ⟨hv, htype, ?_⟩
        intro v s₃ hv _ hη
        cases v with
        | none => vcgen; exact hp _ _ hv (by arena_mono) (by simp)
        | some z =>
          arena_mono s₃ at hi hn hmaj
          have ht := ExprId.Infers.normalized hi hn
          have h := ExprId.Eta.reduces ht (hη _ rfl)
          refine (hι z post).le_wp s₃ ⟨hv,
            ⟨by arena_mono, x, hx, .trans hmaj h⟩, ?_⟩
          exact fun _ _ hv _ => hp _ _ hv (by arena_mono)

end Checker.Fast

end Metalean

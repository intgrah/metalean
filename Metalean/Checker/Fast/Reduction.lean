/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Reduction.Recursor

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Typing.Env
import Metalean.Injectivity.Inversion
import Metalean.SubjectReduction
import Mathlib.Data.List.OfFn
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP Acceleration

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {ℓ n : Nat} {a : LocalArena} {p idx : Nat} {i f e : ExprId} {args : Array ExprId}

private theorem project {ζ₀ : Sigs} {D₀ : Interpretation ζ₀} {pre : ζ₀ ≤ ζ}
    {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {τ : Frontend.FieldPerm (ι.ctors s c)}
    {v : IndArgs ζ ℓ n ι} {j : Nat} {u z : Expr ζ ℓ n} {zs : List (Expr ζ ℓ n)}
    (hE : E ⊢ ok) (hd : D.Extends pre D₀)
    (hi : idx < (ι.ctors s c).nfields + (ι.ctors s c).nposFields)
    (hfield : ι.hasProjections[s] → ∀ i, D₀.field p i.val = some (τ i).val)
    (hj : D.field p idx = some j)
    (ys : Metalean.Subst ζ ℓ ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) n)
    (hctor : let (fs, xs) := Frontend.splitPermuted τ ys; Step E u (v.ctor s c fs xs))
    (hβ : Step E ((ys ⟨idx, hi⟩).appList zs) z) :
    Step E ((Expr.proj j u).appList zs) z := by
  refine (((hctor.frame hE (.proj j)).trans ?_).appList hE zs).trans hβ
  let fs := (Frontend.splitPermuted τ ys).1
  let xs := (Frontend.splitPermuted τ ys).2
  have hf (i : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) :
      ∃ f : (ι.ctors s c).Field, f.index = i.val ∧ Sum.elim fs xs f = ys (τ.symm i) := by
    cases i using Fin.addCases with
    | left k => exact ⟨.inl k, rfl, rfl⟩
    | right k => exact ⟨.inr k, rfl, rfl⟩
  have ⟨f, he, hy⟩ := hf (τ ⟨idx, hi⟩)
  rw [Equiv.symm_apply_apply] at hy
  constructor
  intro Γ t hΓ h
  have ⟨_, _, _, _, hp, _, _, _, _, hm, _⟩ := h.proj_typed hE hΓ
  have hres := Defeq.ctor_result (a₂ := v) hm
  obtain ⟨rfl, _, hs⟩ := TypeEq.ind_head hE hΓ hres
  obtain rfl := eq_of_heq hs
  have hj' := Option.some.inj (hj.symm.trans (hd.field _ _ _ (hfield hp.enabled ⟨idx, hi⟩)))
  rw [hj', ← he] at h ⊢
  rw [← hy]
  exact WHRed.proj_defeq (f := f) hE hΓ h

def ExprId.ReducesProj (e : ExprId) (p idx : Nat) (args : Array ExprId) (z : ExprId) :
    Caches.Claim :=
  fun a D E Γ ρ => ∀ {u j ys t}, Denotes a D ρ 0 e u → D.field p idx = some j →
    List.Forall₂ (Denotes a D ρ 0) args.toList ys →
    E[Γ] ⊢ (Expr.proj j u).appList ys : t →
    ∃ v, Denotes a D ρ 0 z v ∧ E[Γ] ⊢ (Expr.proj j u).appList ys ≡ v : t

theorem reduceProj_spec (hw : D.WF F E) (ha : F.Analyzed) (hfields : F.Fields D)
    (p idx : Nat) (e : ExprId) (args : Array ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E e.Typable)
      (fun v a => ∀ z, v = some z → Caches.Stable a D E (e.ReducesProj p idx args z))
      (reduceProj F p idx e args) := by
  intro post
  constructor
  intro s ⟨hv, ht, hp⟩
  vcgen [reduceProj]
  all_goals try exact hp _ _ hv (.refl _) (by simp)
  case vc3 => exact hv.translations.replacements
  case vc4 xs hs _ _ hf hc q n he h _ hx _ _ ha' hz =>
    obtain ⟨⟨rfl, hi⟩, _⟩ : (p = q ∧ idx < n) ∧ n ≤ xs.size := by simpa using h
    apply hp _ _ (hv.of_subst ha') ha'.caches.arena
    rintro z ⟨⟩
    have ⟨_, _, _, _, _, τ, _, _, hn, hctor, hfield⟩ := hfields.ctor hw hc he
    have ⟨_, hcode⟩ := hctor
    have hl := hs.levels hf hw hcode ht
    intro ζ' a' D' E' pre hb hwf hd hE ℓ m Γ ρ _ hΓ u j ys t hu hj hy ht'
    arena_mono a' at hs hf
    have hc' := hctor.map hd
    rw [FInductive.ctor_map] at hc'
    have ⟨_, hp⟩ := ht'.appList_inv.1
    have ⟨_, _, _, _, _, _, _, _, _, hv, _⟩ := hp.proj_typed hE hΓ
    have ⟨v, fields, hx', hstep⟩ := hs.ctor hf hE hΓ hc' hl hn hu hv
    have ⟨_, hget⟩ := Array.forall₂_ofFn.mp hx'
    have ⟨_, hx⟩ := Array.getElem?_eq_some_iff.mp hx
    have hi := hi.trans_eq hn
    have ⟨_, hz, hβ⟩ := hz.closed (e := fields ⟨idx, hi⟩) hb hwf hE (by
      simpa [Array.getElem_extract, hx] using hget ⟨idx, hi⟩) hy
    have h := project (v := v) (τ := τ) hE hd hi hfield hj fields hstep hβ
    exact ⟨_, hz, h.eq hΓ ht'⟩
  case vc5 => exact hv.translations
  case vc6 xs hs _ _ hf hc d _ he r fields hdir h hx _ _ ha' hz =>
    obtain ⟨⟨rfl, _⟩, hsize⟩ : (p = r ∧ idx < fields.size) ∧ xs.size = d.lambdas := by
      simpa using h
    apply hp _ _ (hv.extend ha') ha'.caches.arena
    rintro z ⟨⟩
    have ⟨_, _, _, _, _, _, _, _, h₁, _⟩ := ht
    have hl := hs.levels_eq hf h₁ hw hc
    have hv := (ha _ _ hc _ _ he).direct
    rw [hdir] at hv
    cases hv with
    | @ctor name us ys pos c r nf I hs' hp hc' he' hi hn =>
      have ⟨_, η, s, j, π, τ, hi', hnp, hnf, hctor, hfield⟩ := hfields.ctor hw hc' he'
      cases Option.some.inj (hi'.symm.trans hi)
      have ⟨Δ, hcode⟩ := hctor
      have ⟨hi, hget⟩ := Array.getElem?_eq_some_iff.mp hx
      simp only [Array.size_extract, Nat.min_self] at hi
      have hi' : idx < (I.sig.ctors s j).nfields + (I.sig.ctors s j).nposFields := by omega
      have hlen : ys.size = I.sig.nparams + I.sig.nnestables +
          ((I.sig.ctors s j).nfields + (I.sig.ctors s j).nposFields) := by omega
      intro ζ' a' D' E' pre hb hwf hd hE ℓ n Γ ρ _ hΓ u k zs t hu hj hy ht'
      arena_mono a' at hs hf
      have ⟨σ, vs, extra, body, hσ, hx, hr, hδ⟩ :=
        hs.definition_body hf hw ha hc he hl hsize.ge pre hd hE hu
      obtain rfl : extra = [] := List.length_eq_zero_iff.mp (by
        simpa [hsize] using hx.length_eq.symm)
      rw [List.append_nil] at hx
      let levels := fun i => (⟦σ i⟧ : Level ℓ)
      have ⟨us, ws, hws, heq⟩ := hr.apply_const hs' hw hp hcode hlen pre.sigs levels vs
      rw [Expr.appList_nil, heq, Ctx.map_lam, Ctx.lam_instL, FInductive.ctor_map] at hδ
      let ws' := fun i => ((ws i).map pre.sigs){levels}.subst vs
      have hβ := Step.lam_apps hE (Δ.map pre.sigs){us}
        (FInductive.ctor (η.map pre.sigs) s j π τ){us} ws'
      rw [FInductive.ctor_subst] at hβ
      let i := (⟨idx, hi'⟩ : Fin _).natAdd (I.sig.nparams + I.sig.nnestables)
      have ⟨_, hz, hstep⟩ := hz (e := (ws i).map pre.sigs) hb hwf hE hσ (.of_list hx) (by
        refine FEnv.Reads.map ?_ hd
        have ⟨_, hw⟩ := Array.forall₂_ofFn.mp hws
        rw [← hget]
        simpa [i, Array.getElem_extract, hnp] using hw i) hy
      have h := project (τ := τ) hE hd hi' hfield hj
        (fun l => ws' (l.natAdd (I.sig.nparams + I.sig.nnestables))) (hδ.trans hβ) hstep
      exact ⟨_, hz, h.eq hΓ ht'⟩

theorem ExprId.Spine.proj (hs : Spine a i f args) (hf : a.node? f = some (.proj p idx e))
    (hE : E ⊢ ok) (hi : Caches.Realized a D E i.Typable) :
    Caches.Realized a D E e.Typable ∧
      ∀ {b : LocalArena} {x z}, b.Extends a → Caches.Stable b D E (e.Reduces x) →
      Caches.Stable b D E (x.ReducesProj p idx args z) → Caches.Stable b D E (i.Reduces z) := by
  constructor
  · have ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩ := hi
    obtain ⟨_, _, hf', _, rfl⟩ := hs.denotes hd
    obtain ⟨_, _, _, he, rfl⟩ := hf'.of_proj hf
    have ⟨⟨_, hp⟩, _⟩ := ht.appList_inv
    have ⟨_, _, _, _, _, _, _, _, _, hv, _⟩ := hp.proj_typed hE hΓ
    exact ⟨_, _, _, _, hρ, hΓ, _, _, he, hv⟩
  intro b x z _ hx hz ζ' a' D' E' pre ha hw hd hE ℓ n Γ ρ hρ hΓ u t hi ht
  arena_mono a' at hs hf
  obtain ⟨_, _, hf', hy, rfl⟩ := hs.denotes hi
  obtain ⟨j, _, hj, he, rfl⟩ := hf'.of_proj hf
  have ⟨⟨_, hp⟩, _⟩ := ht.appList_inv
  have ⟨_, _, _, _, _, _, _, _, _, hv, _⟩ := hp.proj_typed hE hΓ
  have ⟨_, hx', heq⟩ := hx pre ha hw hd hE hρ hΓ he hv
  have h := Frame.plug_appList_defeq (.proj j) hE hΓ heq ht
  have ⟨_, hz', hr⟩ := hz pre ha hw hd hE hρ hΓ hx' hj hy h.right
  exact ⟨_, hz', h.trans hr⟩

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
  {whnf inferOnly : ExprId → CheckM ExprId} {equal : ExprId → ExprId → Mode → CheckM Bool}
  (h : F.Valid D E) (hw : Normalizes F D E whnf)
  (heq : ∀ i j mode, Compares F D E i j mode (equal i j mode))
  (hi : ∀ i, InferSpec F D E #[] i false (inferOnly i))

include h hw in
theorem stepCore.proj_spec (i f x : ExprId) (p j : Nat) (xs : Array ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable ∧
      ExprId.Spine a i f xs ∧ a.node? f = some (.proj p j x))
      (fun v a => ∀ z, v = some z → Caches.Stable a D E (i.Reduces z))
      (do
        if let some r ← reduceProj F p j x xs then return some r
        else reduceProj F p j (← normalizeMajor F whnf x false) xs) := by
  intro post
  constructor
  intro s ⟨hv, ⟨ht, hs, hf⟩, hp⟩
  have ⟨hx, hr⟩ := hs.proj hf h.wf.env ht
  have hproj (e : ExprId) := reduceProj_spec h.wf h.analyzed h.fields p j e xs
  have hm := normalizeMajor_spec h.wf h.inductives h.naturals hw x false
  unfold CheckM.Spec at hm hproj
  vcgen [hproj, hm]
  all_goals try assumption
  case vc3 hv ha hy _ he =>
    cases he
    exact hp _ _ hv ha fun z hz => hr ha (.refl _) (hy _ hz)
  case vc5 he _ _ _ _ => exact hx.typable_mono he
  case vc7 b _ _ hu => exact hx.reduced (by arena_mono) b.arenaWF h.wf.env hu
  case vc8 hu _ c hv _ hz =>
    arena_mono c at hu
    exact hp _ _ hv (by arena_mono) fun z h => hr (by arena_mono) hu (hz z h)

include h hw heq hi in
theorem stepCore_spec (i : ExprId) (m : ExprNode) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable ∧ a.node? i = some m)
      (fun v a => ∀ z, v = some z → Caches.Stable a D E (i.Reduces z))
      (stepCore F whnf equal inferOnly i m) := by
  intro post
  constructor
  intro s ⟨hv, ⟨ht, hm⟩, hp⟩
  unfold stepCore
  rw [MonadicWP.wp_bind_eq]
  apply (m.spine_spec i _).le_wp s
  refine ⟨hm, ?_⟩
  intro f xs hs n hn
  have hnone := hp none s hv (.refl _) (by simp)
  have hβ : wp (do pure (some (← betaSpine f xs)) : CheckM (Option ExprId))
      post (fun _ _ => True) s := by
    vcgen
    · exact hv.translations.replacements
    case vc2 he hz =>
      apply hp _ _ (hv.of_subst he) he.caches.arena
      rintro z ⟨⟩
      intro ζ' b D' E' pre ha hb hd hE ℓ n Γ ρ hρ hΓ e t hi ht
      arena_mono b at hs
      obtain ⟨_, _, hf, hx, rfl⟩ := hs.denotes hi
      have ⟨_, hz, hβ⟩ := hz.closed ha hb hE hf hx
      exact ⟨_, hz, hβ.eq hΓ ht⟩
  cases n with
  | letE => exact hβ
  | lam =>
    dsimp only
    split
    · vcgen
      exact hnone
    exact hβ
  | proj p j x =>
    exact (stepCore.proj_spec h hw i f x p j xs post).le_wp s ⟨hv, ⟨ht, hs, hn⟩, hp⟩
  | const p ls =>
    vcgen -errorOnMissingSpec
    all_goals try exact hnone
    case vc1 hc _ he _ hr =>
      exact (reduceRec_spec h.wf h.inductives h.naturals h.recursors h.fields hw hi
        (fun i j => heq i j .types) hc he hr i f ls xs post).le_wp s ⟨hv, ⟨ht, hs, hn⟩, hp⟩
    case vc2 hc he =>
      exact (quotIota_spec h.wf h.quotients hw i f p ls xs 5 hc he (.inl ⟨rfl, rfl⟩) post).le_wp s
        ⟨hv, ⟨ht, hs, hn⟩, hp⟩
    case vc3 hc he =>
      exact (quotIota_spec h.wf h.quotients hw i f p ls xs 4 hc he (.inr ⟨rfl, rfl⟩) post).le_wp s
        ⟨hv, ⟨ht, hs, hn⟩, hp⟩
  | _ => vcgen; exact hnone

end

section

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {F : FEnv} {D : Interpretation ζ}
  {ℓ n m k : Nat} {a : LocalArena} {ρ : Nat → Option Nat}
  {lps : List Lean.Name} {r : FRecursor} {rule : FRule}
  {ys : Array Export.ExprRef} {e : Export.ExprRef}
  {d : FDefinition} {decl : FConst} {hints : Export.Hints} {p j : Nat}

theorem open_lam (hE : E ⊢ ok) (Γ : Ctx ζ ℓ m (m + k)) (e : Expr ζ ℓ (m + k))
    (σ : Metalean.Subst ζ ℓ m n) (τ : Metalean.Subst ζ ℓ k n) :
    Step E (((Γ.lam e).subst σ).apps τ) (e.subst (Fin.append σ τ)) := by
  induction Γ using Tele.addInduction with
  | nil =>
    rw [Fin.append_zero_right]
    exact .refl
  | snoc k Γ t ih =>
    rw [Ctx.lam, Expr.apps_last]
    have h := ih (.lam t e) (Fin.init τ)
    rw [Expr.subst] at h
    apply (h.app .refl).trans
    let vs := Fin.append σ (Fin.init τ)
    have hb : Step E (.app (.lam (t.subst vs) (e.subst (Metalean.Subst.lift vs))) (τ (Fin.last _)))
        ((e.subst (Metalean.Subst.lift vs)).inst (τ (Fin.last _))) :=
      ⟨fun hΓ => WHRed.beta_defeq hE hΓ⟩
    simpa [vs, Metalean.Subst.extend, ← Fin.append_snoc] using hb

theorem FEnv.GeneratesUniform.applyBound_lam (hE : E ⊢ ok) (Δ : Ctx ζ ℓ n (n + k))
    (e : Expr ζ ℓ (n + k)) : Step E ((Δ.lam e).applyBound k) e := by
  rw [Expr.applyBound_eq_apps, Expr.wkN_eq_subst]
  have h := open_lam hE Δ e (Metalean.Subst.wkN k) (Expr.boundVars n k 0)
  rw [Metalean.Subst.append_wkN_boundVars, Expr.subst_id] at h
  exact h

theorem FEnv.Reads.argument {zs : Fin k → Expr ζ lps.length m}
    (h : List.Forall₂ (F.Reads D lps) ys.toList (List.ofFn zs))
    (hx : ys[j]? = some e) (hj : j < k) :
    F.Reads D lps e (zs ⟨j, hj⟩) := by
  have ⟨_, hg⟩ := Array.forall₂_ofFn.mp h
  have ⟨_, hx⟩ := Array.getElem?_eq_some_iff.mp hx
  simpa [hx] using hg ⟨j, hj⟩

theorem FRule.Forward.apply {common nf : Nat} {zs : Fin k → Expr ζ lps.length m}
    (h : Forward F.source common ys rule)
    (hm : rule.minor < common) (hc : common ≤ m) (hj : rule.minor < k)
    (hread : List.Forall₂ (F.Reads D lps) ys.toList (List.ofFn zs))
    (pre : ζ ≤ ζ') (hE : E' ⊢ ok)
    (us : Param lps.length → Level ℓ) (σ : Metalean.Subst ζ' ℓ m n)
    (hnf : rule.nfields = nf) (fields : Metalean.Subst ζ' ℓ nf n)
    (ih : Metalean.Subst ζ' ℓ rule.hypotheses.size n) :
    Step E' ((((zs ⟨rule.minor, hj⟩).map pre){us}.subst σ).appList
      (List.ofFn fields ++ List.ofFn ih))
      ((σ ⟨m - common + rule.minor, by omega⟩).appList (List.ofFn fields)) := by
  subst nf
  let j : Fin m := ⟨m - common + rule.minor, by omega⟩
  cases h with
  | var hx hempty hv =>
    have hz := (FEnv.Reads.argument hread hx hj).bvar_eq hv j (by dsimp [j]; omega)
    have hnil : List.ofFn ih = [] := List.ofFn_eq_nil_iff.mpr (by
      rw [Array.isEmpty_iff.mp hempty]; rfl)
    rw [hz, hnil, List.append_nil]
    exact .refl
  | @lam x n' b args hx hl hn hs ha hv =>
    have ⟨Γ, body, hb, hz⟩ := (FEnv.Reads.argument hread hx hj).lambdas hl rfl
    obtain ⟨_, _, ts, hget, hf, hts, rfl⟩ := hb.spine hs
    have he := hf.bvar_eq (j := common - 1 - rule.minor + n')
      (by rw [Export.Source.view]; split <;> grind) (j.castAdd n') (by dsimp [j]; omega)
    subst n'
    obtain ⟨ts, rfl⟩ := List.exists_ofFn (show ts.length = rule.nfields by
      simpa [ha] using hts.length_eq.symm)
    let vs := Fin.append σ (Fin.append fields ih)
    have ⟨_, hts⟩ := Array.forall₂_ofFn.mp hts
    have hts' (l : Fin rule.nfields) : ((ts l).map pre){us}.subst vs = fields l := by
      have hv := hv ⟨l.val, by rw [ha]; exact l.isLt⟩
      have h := (hts l).bvar_eq hv ((l.castAdd rule.hypotheses.size).natAdd m) (by simp; omega)
      simp [h, vs]
    have happ : List.ofFn fields ++ List.ofFn ih = List.ofFn (Fin.append fields ih) := by
      simp [List.ofFn_add]
    rw [hz, he, ← Expr.apps_eq_appList, happ, ← Expr.apps_eq_appList, Ctx.map_lam, Ctx.lam_instL]
    have h := open_lam hE (Γ.map pre){us}
      (((Expr.var (j.castAdd _)).apps ts).map pre){us} σ (Fin.append fields ih)
    rw [← Expr.apps_eq_appList]
    simpa [vs, show (fun i => ((ts i).map pre){us}.subst vs) = fields from funext hts']
      using h

def FRecursor.Applied (F : FEnv) (D : Interpretation ζ) (pre : E.Prefix E') (r : FRecursor)
    (body major : Expr ζ' ℓ n) (P : FRule → Expr ζ' ℓ n → Prop) : Prop :=
  ∃ (ι : IndSig) (s : Fin ι.nsorts) (R : Eliminator ζ r.levelParams.length r.common ι)
    (us : Param r.levelParams.length → Level ℓ) (vs : Metalean.Subst ζ' ℓ r.common n)
    (is : Metalean.Subst ζ' ℓ (ι.nindices s) n),
    Step E' body ((((R.map pre.sigs){us}).subst vs).apply s is major) ∧
    ∀ rule ∈ r.rules, ∃ (c : Fin (ι.nctors s))
      (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))) (τ : Frontend.FieldPerm (ι.ctors s c)),
      rule.nfields = (ι.ctors s c).nfields + (ι.ctors s c).nposFields ∧
      D.Declares rule.ctor (FInductive.ctor R.args.head s c π τ) ∧
      rule.Denotes F D E r R s c τ ∧
      ∃ minor, P rule minor ∧ ∀ (hm : rule.minor < r.common)
        (fields : Metalean.Subst ζ' ℓ ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) n)
        (ih : Metalean.Subst ζ' ℓ rule.hypotheses.size n),
        Step E' ((vs ⟨rule.minor, hm⟩).appList (List.ofFn fields ++ List.ofFn ih))
          (minor.appList (List.ofFn fields))

theorem FDefinition.Direct.Valid.applied {b : Export.ExprRef} {body : Expr ζ lps.length m}
    {P : FRule → Expr ζ' ℓ n → Prop}
    (hv : Valid F m b (.recr j k)) (hw : D.WF F E) (hr : F.Recursors D E)
    (hd : F.recursors[j]? = some r) (hread : F.Reads D lps b body)
    (pre : E.Prefix E') (hE : E' ⊢ ok)
    (us : Param lps.length → Level ℓ) (σ : Metalean.Subst ζ' ℓ m n)
    (hp : ∀ rule ∈ r.rules, ∀ (h : m - r.common + rule.minor < m),
      P rule (σ ⟨m - r.common + rule.minor, h⟩)) :
    ∃ hk : k < m, r.Applied F D pre ((body.map pre.sigs){us}.subst σ) (σ ⟨k, hk⟩) P := by
  cases hv with
  | @recr name ls xs p c i rec x l hs hp' hc he hrec hn hx hv hl _ hcm hf =>
    cases Option.some.inj (hrec.symm.trans hd)
    have ⟨ι, s, R, hidx, _, hdecl, hv'⟩ := hr _ _ hc _ he _ hd
    have ⟨Δ, hcode⟩ := hdecl
    rw [hidx] at hn
    have ⟨vs, ys, hy, hbody⟩ := hread.apply_const hs hw hp' hcode hn pre.sigs us σ
    let ys' := fun i => ((ys i).map pre.sigs){us}.subst σ
    have hlast : xs[r.common + ι.nindices s]? = some x := by
      simpa [Array.back?, hn] using hx
    have hread' := FEnv.Reads.argument hy hlast (by omega)
    have hmajor : ys' (Fin.last _) = σ ⟨m - 1 - l, by omega⟩ := by
      dsimp [ys', Fin.last]
      simp [hread'.bvar_eq hv ⟨m - 1 - l, by omega⟩ (by dsimp; omega)]
    refine ⟨by omega, ι, s, R, vs, fun i => ys' (i.castAdd _).castSucc,
      fun i => ys' (i.natAdd _).castSucc, ?_, ?_⟩
    · rw [hbody, Ctx.map_lam, FRecursor.term_map, Ctx.lam_instL]
      have hβ := Step.lam_apps hE (Δ.map pre.sigs){vs}
        (FRecursor.term (R.map pre.sigs) s){vs} ys'
      rw [FRecursor.term_subst, hmajor] at hβ
      exact hβ
    intro rule h
    have ⟨hval, _, _, _, c, π, τ, _, _, _, _, hn, hctor, hi⟩ := hv' _ h
    have hm := hval.minor
    refine ⟨c, π, τ, hn, hctor, hi, _, hp _ h (by omega), ?_⟩
    intro hm' fields ih
    exact (hf _ h).apply hm hcm (by omega) hy pre.sigs hE us σ hn fields ih

theorem FDefinition.Direct.Valid.cases_applied {b : Export.ExprRef} {body : Expr ζ lps.length m}
    {P : FRule → Expr ζ' ℓ n → Prop}
    (hv : Valid F m b (.cases j e ys)) (hw : D.WF F E)
    (ha : F.Analyzed) (hr : F.Recursors D E) (hd : F.recursors[j]? = some r)
    (hread : F.Reads D lps b body) (pre : E.Prefix E') (hE : E' ⊢ ok)
    (us : Param lps.length → Level ℓ) (σ : Metalean.Subst ζ' ℓ m n)
    (hm : ∀ rule ∈ r.rules, ∀ i, ys[ys.size - r.common + rule.minor]? = some i →
      ∀ v : Expr ζ lps.length m, F.Reads D lps i v → P rule ((v.map pre.sigs){us}.subst σ)) :
    ∃ v : Expr ζ lps.length m, F.Reads D lps e v ∧
      r.Applied F D pre ((body.map pre.sigs){us}.subst σ) ((v.map pre.sigs){us}.subst σ) P := by
  cases hv with
  | @cases name ls xs p c d hints j k x hs hp hc he hdir hlen hx =>
    have h := ha _ _ hc _ _ he
    have hrec := h.direct
    rw [hdir] at hrec
    have ⟨_, _, hcode, hvalue, hδ⟩ := hw.valid.definition hc he
    have ⟨vs, zs, hz, hbody⟩ := hread.apply_const hs hw hp hcode hlen pre.sigs us σ
    let zs' := fun i => ((zs i).map pre.sigs){us}.subst σ
    obtain ⟨Δ, value, hr', rfl⟩ := hvalue.lambdas h.lambdas (Nat.zero_add _)
    have hp (rule : FRule) (hv : rule ∈ r.rules) (hi : d.lambdas - r.common + rule.minor <
        d.lambdas) : P rule (zs' ⟨_, hi⟩) := by
      have hj : ys.size - r.common + rule.minor < ys.size := by rwa [hlen]
      have hx' := Array.getElem?_eq_getElem (xs := ys) hj
      refine hm _ hv _ hx' _ ?_
      exact FEnv.Reads.argument hz (by rw [← hlen]; exact hx') hi
    have ⟨hk, ι, s, R, us', vs', is, hstep, hrules⟩ :=
      hrec.applied hw hr hd hr' pre hE vs zs' hp
    refine ⟨_, FEnv.Reads.argument hz hx hk, ι, s, R, us', vs', is, ?_, hrules⟩
    rw [hbody, Expr.apps_eq_appList]
    refine ((hδ pre hE vs).appList hE _).trans ?_
    rw [← Expr.apps_eq_appList, Ctx.map_lam, Ctx.lam_instL]
    exact (Step.lam_apps hE (Δ.map pre.sigs){vs} (value.map pre.sigs){vs} zs').trans hstep

variable {pre : E.Prefix E'} {body major : Expr ζ' ℓ n} {P : FRule → Expr ζ' ℓ n → Prop}
  {Γ : Ctx ζ' ℓ 0 n} {extra : List (Expr ζ' ℓ n)} {t : Expr ζ' ℓ n}

theorem FRecursor.Applied.typed (h : Applied F D pre r body major P)
    (hE : E' ⊢ ok) (hΓ : E'[Γ] ⊢ ok) (ht : E'[Γ] ⊢ body.appList extra : t) :
    ∃ v, E'[Γ] ⊢ major : v := by
  have ⟨_, _, _, _, _, _, hδ, _⟩ := h
  have ⟨_, _, hmaj⟩ := FRecursor.term_major ((hδ.appList hE extra).eq hΓ ht).right
  exact ⟨_, hmaj⟩

theorem FRecursor.Applied.iota {D' : Interpretation ζ'} {u e : Expr ζ' ℓ n}
    {y g : ExprId} {xs : Array ExprId} {ls : Array LevelId}
    (h : Applied F D pre r body major P)
    (hd : D'.Extends pre.sigs D) (hE : E' ⊢ ok) (hΓ : E'[Γ] ⊢ ok)
    (hs : ExprId.Spine a y g xs) (hg : a.node? g = some (.const rule.ctor ls))
    (hr : rule ∈ r.rules) (hl : ∀ m v, D.code rule.ctor m = some v → ls.size = m)
    (hy : ExprId.Denotes a D' ρ 0 y e) (heq : E'[Γ] ⊢ major ≡ e : u)
    (ht : E'[Γ] ⊢ body.appList extra : t) :
    ∃ minor fields, P rule minor ∧
      List.Forall₂ (ExprId.Denotes a D' ρ 0)
        (xs.extract (xs.size - rule.nfields) xs.size).toList fields ∧
      E'[Γ] ⊢ body.appList extra ≡ minor.appList (fields ++ extra) : t := by
  have ⟨_, _, _, us, vs, _, hδ, hrules⟩ := h
  have ⟨_, _, _, hn, hc, hi, minor, hp, hf⟩ := hrules rule hr
  have ⟨_, hcode⟩ := hc
  have hv := (hδ.appList hE extra).eq hΓ ht
  have ⟨hm, fields, ih, hfields, _, hι⟩ := hi.iota hc hn pre hd hE hΓ hs hg
    (hl _ _ hcode) hy heq hv.right
  refine ⟨minor, _, hp, hfields, ?_⟩
  let ih' := fun j => ((ih j).map pre.sigs){us}.subst (Fin.append vs fields)
  have hforward := (hf hm fields ih').appList hE extra
  simp only [Expr.appList_append] at hι hforward ⊢
  exact hv.trans hι |>.trans (hforward.eq hΓ hι.right)

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {ℓ n m k : Nat} {a b : LocalArena} {ρ : Nat → Option Nat}
  {lps : List Lean.Name} {r : FRecursor} {rule : FRule}
  {ys : Array Export.ExprRef} {e : Export.ExprRef}
  {d : FDefinition} {decl : FConst} {hints : Export.Hints} {p j : Nat}
  {i x y f g z : ExprId} {ls us : Array LevelId} {args xs : Array ExprId}
  {refs : Option (Array Export.ExprRef)}

judgement FRule.Minor (F : FEnv) (a : LocalArena) (D : Interpretation ζ)
    (ρ : Nat → Option Nat) (m : Nat) (lps : List Lean.Name) (ls : Array LevelId)
    (args : Array ExprId) (r : FRecursor) (rule : FRule) :
    Expr ζ ℓ n → Option (Array Export.ExprRef) → Prop where

  args[m - r.common + rule.minor]? = some i
  ExprId.Denotes a D ρ 0 i minor
  ──────────────────── recr {i : ExprId} {minor : Expr ζ ℓ n}
  FRule.Minor F a D ρ m lps ls args r rule minor none

  ys[ys.size - r.common + rule.minor]? = some i
  LevelId.Arguments a ls σ
  FCtx.Denotes a D ρ (args.extract 0 m) τ
  F.Reads D lps i v
  ──────────────────── cases {i : Export.ExprRef} {ys : Array Export.ExprRef}
    {σ : Param lps.length → RawLevel ℓ} {τ : Metalean.Subst ζ ℓ m n} {v : Expr ζ lps.length m}
  FRule.Minor F a D ρ m lps ls args r rule (v{fun j => (⟦σ j⟧ : Level ℓ)}.subst τ) (some ys)

def FRecursor.Redex (r : FRecursor) (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (a : LocalArena) (i x : ExprId) (m : Nat) (lps : List Lean.Name)
    (ls : Array LevelId) (args : Array ExprId) (refs : Option (Array Export.ExprRef)) : Prop :=
  ∀ ⦃ζ' : Sigs⦄ ⦃b : LocalArena⦄ ⦃D' : Interpretation ζ'⦄ ⦃E' : Env ζ'⦄ (pre : E.Prefix E'),
    b.Extends a → b.WF → D'.Extends pre.sigs D → E' ⊢ ok →
    ∀ {ℓ n ρ} {e : Expr ζ' ℓ n}, ExprId.Denotes b D' ρ 0 i e →
    ∃ body major extra, ExprId.Denotes b D' ρ 0 x major ∧
      List.Forall₂ (ExprId.Denotes b D' ρ 0) (args.extract m args.size).toList extra ∧
      Step E' e (body.appList extra) ∧
      r.Applied F D pre body major
        (fun rule minor => rule.Minor F b D' ρ m lps ls args r minor refs)

theorem FRecursor.Redex.recr (hw : F.Valid D E)
    (hc : F.get? p = some decl) (he : decl.entry = .def d hints)
    (ht : Caches.Realized a D E i.Typable) (hs : ExprId.Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hlen : d.lambdas ≤ args.size)
    (hdir : d.direct = .recr j k) (hd : F.recursors[j]? = some r) (hx : args[k]? = some x) :
    r.Redex F D E a i x d.lambdas decl.levelParams ls args none := by
  have ⟨_, _, _, _, _, _, _, _, hi, _⟩ := ht
  have hl := hs.levels_eq hf hi hw.wf hc
  have hv := (hw.analyzed _ _ hc _ _ he).direct
  rw [hdir] at hv
  intro ζ' b D' E' pre hb _ hd' hE ℓ n ρ e h
  arena_mono b at hs hf
  have ⟨σ, vs, extra, body, hσ, hx', hr, hδ⟩ :=
    hs.definition_body hf hw.wf hw.analyzed hc he hl hlen pre hd' hE h
  have ⟨hk, hcall⟩ := hv.applied
    (P := fun rule v => rule.Minor F b D' ρ d.lambdas decl.levelParams ls args r v none)
    hw.wf hw.recursors hd hr pre hE (fun j => (⟦σ j⟧ : Level ℓ)) vs (fun _ _ h => by
      have hget := Array.getElem?_eq_getElem (xs := args) (h.trans_le hlen)
      exact .recr hget (hx'.get_ofFn_append hget h))
  exact ⟨_, _, _, hx'.get_ofFn_append hx hk, hx'.extract (by simp), hδ, hcall⟩

theorem FRecursor.Redex.cases {v : Translation} (hw : F.Valid D E)
    (hc : F.get? p = some decl) (he : decl.entry = .def d hints)
    (ht : Caches.Realized a D E i.Typable) (hs : ExprId.Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hlen : d.lambdas ≤ args.size)
    (hdir : d.direct = .cases j e ys) (hd : F.recursors[j]? = some r)
    (hb : b.Extends a)
    (hx : Translation.Valid F b decl.levelParams ls (args.extract 0 d.lambdas) 0 e v) :
    r.Redex F D E b i v.value d.lambdas decl.levelParams ls args (some ys) := by
  have ⟨_, _, _, _, _, _, _, _, hi, _⟩ := ht
  have hl := hs.levels_eq hf hi hw.wf hc
  have hv := (hw.analyzed _ _ hc _ _ he).direct
  rw [hdir] at hv
  intro ζ' a' D' E' pre ha hwf hd' hE ℓ n ρ e' h
  arena_mono a' at hs hf
  have ⟨σ, vs, extra, body, hσ, hx', hr, hδ⟩ := hs.definition_body hf
    hw.wf hw.analyzed hc he hl hlen pre hd' hE h
  have hg := FCtx.Denotes.take hx'
  have ⟨_, hread, hcall⟩ := hv.cases_applied
    (P := fun rule v => rule.Minor F a' D' ρ d.lambdas decl.levelParams ls args r v (some ys))
    hw.wf hw.analyzed hw.recursors hd hr pre hE (fun j => (⟦σ j⟧ : Level ℓ)) vs
    (fun _ _ _ h _ ht => .cases h hσ hg (ht.map hd'))
  have hmajor := (hx.arena ha).closed hwf hσ hg (hread.map hd')
  exact ⟨_, _, _, hmajor, hx'.extract (by simp), hδ, hcall⟩

judgement FRule.Applies (F : FEnv) (a : LocalArena) (m : Nat) (lps : List Lean.Name)
    (ls : Array LevelId) (args : Array ExprId) (r : FRecursor) (rule : FRule)
    (rest : List ExprId) (z : ExprId) :
    Option (Array Export.ExprRef) → Prop where

  args[m - r.common + rule.minor]? = some i
  betaSpine.Applies a #[] #[] i rest z
  ──────────────────── recr {i : ExprId}
  FRule.Applies F a m lps ls args r rule rest z none

  ys[ys.size - r.common + rule.minor]? = some i
  applySource.Applies F a lps ls (args.extract 0 m) i rest z
  ──────────────────── cases {i : Export.ExprRef} {ys : Array Export.ExprRef}
  FRule.Applies F a m lps ls args r rule rest z (some ys)

theorem FRule.Applies.step {rest : List ExprId} {minor : Expr ζ ℓ n}
    {es : List (Expr ζ ℓ n)} (h : Applies F a m lps ls args r rule rest z refs)
    (hb : b.Extends a) (ha : b.WF) (hE : E ⊢ ok)
    (hm : rule.Minor F b D ρ m lps ls args r minor refs)
    (hr : List.Forall₂ (ExprId.Denotes b D ρ 0) rest es) :
    ∃ v, ExprId.Denotes b D ρ 0 z v ∧ Step E (minor.appList es) v := by
  cases h with
  | recr hi hβ =>
    cases hm with
    | recr hi' hd =>
      cases Option.some.inj (hi.symm.trans hi')
      exact hβ.closed hb ha hE hd hr
  | cases hi hs =>
    cases hm with
    | cases hi' hσ hg hd =>
      cases Option.some.inj (hi.symm.trans hi')
      exact hs hb ha hE hσ hg hd hr

theorem FRecursor.Redex.typable (h : r.Redex F D E a i x m lps ls args refs)
    (ha : a.WF) (hE : E ⊢ ok) (ht : Caches.Realized a D E i.Typable) :
    Caches.Realized a D E x.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, ht⟩ := ht
  have ⟨_, _, _, hx, _, hδ, hcall⟩ := h .refl (.refl _) ha (.refl _) hE hi
  have ⟨_, hv⟩ := hcall.typed hE hΓ (hδ.eq hΓ ht).right
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hx, hv⟩

theorem FRecursor.Redex.reduces {b' : LocalArena}
    (h : r.Redex F D E a i x m lps ls args refs)
    (hw : D.WF F E) (ha : a.WF) (ht : Caches.Realized a D E i.Typable)
    (hb : b.Extends a) (hwf : b.WF) (hr : Caches.Stable b D E (x.Reduces y))
    (hs : ExprId.Spine b y g xs) (hg : b.node? g = some (.const rule.ctor us))
    (hrule : rule ∈ r.rules) (hb' : b'.Extends b)
    (hz : rule.Applies F b' m lps ls args r
      (xs.extract (xs.size - rule.nfields) xs.size ++ args.extract m args.size).toList z refs) :
    Caches.Stable b' D E (i.Reduces z) := by
  have hy := (h.typable ha hw.env ht).reduced hb hwf hw.env hr
  intro ζ' a' D' E' pre he ha' hd hE ℓ n Γ ρ hρ hΓ e t hi ht
  have ⟨_, _, _, hx, htail, hδ, hcall⟩ := h pre (by arena_mono) ha' hd hE hi
  have hδ' := hδ.eq hΓ ht
  have ⟨_, hx'⟩ := hcall.typed hE hΓ hδ'.right
  have ⟨_, hy', heq⟩ := hr pre (by arena_mono) ha' hd hE hρ hΓ hx hx'
  arena_mono a' at hs hg hy
  have ⟨_, _, hminor, hfields, hι⟩ := hcall.iota hd hE hΓ hs hg hrule
    (fun _ _ hcode => hs.levels hg hw hcode hy) hy' heq hδ'.right
  rw [Array.toList_append] at hz
  have ⟨_, hz, hβ⟩ := hz.step he ha' hE hminor (List.rel_append hfields htail)
  exact ⟨_, hz, hδ'.trans hι |>.trans (hβ.eq hΓ hι.right)⟩

theorem eliminate_spec {normalize : ExprId → CheckM ExprId}
    (hw : F.Valid D E) (hn : Normalizes F D E normalize)
    (hc : F.get? p = some decl) (he : decl.entry = .def d hints)
    (i f : ExprId) (ls : Array LevelId) (args : Array ExprId) (hlen : d.lambdas ≤ args.size) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E i.Typable ∧ ExprId.Spine a i f args ∧
        a.node? f = some (.const p ls))
      (fun v a => ∀ z, v = some z → Caches.Stable a D E (i.Reduces z))
      (eliminate F normalize decl.levelParams d ls args) := by
  intro post
  constructor
  intro s ⟨hv, ⟨ht, hs, hf⟩, hp⟩
  have hrun {b : Caches} (r : FRecursor) (x : ExprId) (refs : Option (Array Export.ExprRef))
      (hv : b.Valid F D E) (hb : b.arena.Extends s.arena)
      (h : r.Redex F D E b.arena i x d.lambdas decl.levelParams ls args refs) :
      wp (eliminate.run F normalize decl.levelParams d ls args r x
        (refs.map (·, args.extract 0 d.lambdas))) post (fun _ _ => True) b := by
    have ht := ht.typable_mono hb
    have hx := h.typable b.arenaWF hw.wf.env ht
    simp (disch := intro he; simp [← eq_of_beq he]) only [eliminate.run, ite_eq_right_iff.mpr]
    rw [MonadicWP.wp_bind_eq]
    refine (normalizeMajor_spec hw.wf hw.inductives hw.naturals hn x true _).le_wp b ⟨hv, hx, ?_⟩
    intro y c hv he hr
    refine (FRecursor.withRule_spec r y _ _).le_wp c ⟨hp _ _ hv (by arena_mono) (by simp), ?_⟩
    intro g us xs rule hs hc hmem
    cases refs with
    | none =>
      dsimp only [Option.map]
      vcgen
      · exact hv.translations.replacements
      case vc2 hj _ _ hu hz =>
        apply hp _ _ (hv.of_subst hu) (by arena_mono)
        rintro z ⟨⟩
        exact h.reduces hw.wf b.arenaWF ht he c.arenaWF hr hs hc hmem hu.caches.arena (.recr hj hz)
    | some xs =>
      dsimp only [Option.map]
      vcgen
      · exact hv.translations
      case vc2 hj _ _ hu hz =>
        apply hp _ _ (hv.extend hu) (by arena_mono)
        rintro z ⟨⟩
        exact h.reduces hw.wf b.arenaWF ht he c.arenaWF hr hs hc hmem hu.caches.arena (.cases hj hz)
  simp (disch := intro he; exact (Array.extract_eq_self_of_le (eq_of_beq he).le).symm)
    only [eliminate, ite_eq_right_iff.mpr]
  vcgen -errorOnMissingSpec
  all_goals try exact hp _ _ hv (.refl _) (by simp)
  case vc1 hdir hx hd => exact hrun _ _ none hv (.refl _) (.recr hw hc he ht hs hf hlen hdir hd hx)
  case vc2 => exact hv.translations
  case vc3 hdir _ hb _ _ hx _ _ _ hd =>
    exact hrun _ _ (some _) (hv.extend hb) hb.caches.arena
      (.cases hw hc he ht hs hf hlen hdir hd hb.caches.arena hx)

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}

theorem unfoldDefinition_spec {whnf : ExprId → CheckM ExprId} {read : Number}
    (hw : F.Valid D E) (hn : Normalizes F D E whnf) (hr : ReadsNumber F D E read) :
    Normalizes F D E (unfoldDefinition F whnf read) := by
  intro i
  apply CheckM.Spec.withMemo
  intro post s hv ht hp store
  have hm {z : ExprId} {b : Caches} (hv : b.Valid F D E) (he : b.arena.Extends s.arena)
      (hz : Caches.Stable b.arena D E (i.Reduces z)) :
      wp (modifyMemo i z (fun m => { m with delta := .some z })) post (fun _ _ => True) b :=
    store hv he hz fun _ h =>
      ⟨⟨h.type, h.core, h.normal, by simpa using hz, h.prop, h.unit⟩, rfl⟩
  vcgen -errorOnMissingSpec [unfoldDefinition]
  case vc1 hm _ he => exact hp _ s hv (.refl _) ((hv.memo _ _ hm).delta _ he)
  case vc2 f xs hs p ls hf hc d _ he =>
    refine (reduceLiteral_spec hw.wf hw.inductives hw.naturals hw.accelerates hw.offsets hr
      i f p ls xs _).le_wp s ⟨hv, ⟨ht, hs, hf⟩, ?_⟩
    intro v b hv hb hz
    simp only [binderNameHint]
    cases v with
    | some z => exact hm hv hb (hz _ rfl)
    | none =>
      arena_mono b at ht hs hf
      dsimp only
      split
      · rw [MonadicWP.wp_bind_eq]
        refine (applySource_spec _ _ _ _ _ _ _ _).le_wp b ⟨hv.translations, ?_⟩
        intro z _ ha h
        exact hm (hv.extend ha) (by arena_mono) (hs.delta hf hw.wf hc he ht ha.caches.arena h)
      next hl =>
        rw [MonadicWP.wp_bind_eq]
        have hl := Nat.le_of_not_lt hl
        refine (eliminate_spec hw hn hc he i f ls xs hl _).le_wp b ⟨hv, ⟨ht, hs, hf⟩, ?_⟩
        intro v c hv hc' h
        cases v with
        | some z => exact hm hv (by arena_mono) (h _ rfl)
        | none =>
          rw [MonadicWP.wp_bind_eq]
          refine (applySource_spec _ _ _ _ _ _ _ _).le_wp c ⟨hv.translations, ?_⟩
          intro z d' ha hz
          exact hm (hv.extend ha) (by arena_mono) (hs.delta hf hw.wf hc he ht (by arena_mono)
            (applySource.Applies.lambdas (hw.analyzed _ _ hc _ _ he).lambdas hl hz))

end Metalean.Checker.Fast

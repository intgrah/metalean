/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Inductive.Sort
public import Metalean.Checker.Fast.Cache.Validity
public import Metalean.Checker.Fast.Declaration.Inductive.Family

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Typing.Inductive.PosField
import Metalean.Checker.Fast.Reduction
import Metalean.Injectivity.Inversion
import Metalean.Typing.Env
import Mathlib.Data.List.OfFn
import Metalean.Checker.Fast.Correctness
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

namespace FEnv.GeneratesUniform

open Acceleration

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {lps : List Lean.Name} {ℓ n k : Nat} {κ : IndSig} {η : Head ζ (.inductive κ)}
  {s : Fin κ.nsorts} {π : Equiv.Perm (Fin (κ.nparams + κ.nnestables))}
  {name : Lean.Name} {p : Nat} {ls : List ELevel} {us : Fin κ.nlevels → Level lps.length}
  {indices : Fin (κ.nindices s) → EExpr} {is : Fin (κ.nindices s) → Expr ζ lps.length n}

private theorem ind_inputs {us : Fin κ.nlevels → Level ℓ}
    {qs : Fin κ.nparams → Expr ζ ℓ n}
    {args₁ args₂ : (i : Fin κ.nnestables) → Expr ζ ℓ (n + κ.arity i)}
    {is : Fin (κ.nindices s) → Expr ζ ℓ n}
    (hE : E ⊢ ok) (h : ∀ i, Step E (args₁ i) (args₂ i)) :
    Step E (.ind η s us qs args₁ is) (.ind η s us qs args₂ is) := by
  constructor
  intro Γ t hΓ ht
  let a : IndArgs ζ ℓ n κ := ⟨η, us, qs, args₁⟩
  have ⟨hp, ha, hi⟩ := Defeq.ind_typed (a := a) hE hΓ ht
  refine Defeq.retype hE hΓ
    (Defeq.indDF (a₁ := a) (a₂ := { a with inputs := args₂ }) rfl rfl hp ?_ hi) ht
  intro i
  exact (h i).eq (((hE.entryWF a.head).block.inputTele i hp).appendCtxWF hΓ) (ha i)

theorem append {m : Nat} {x : Fin m → EExpr} {y : Fin k → EExpr}
    {a : Fin m → Expr ζ lps.length n} {b : Fin k → Expr ζ lps.length n}
    (hx : ∀ i, F.GeneratesUniform D E lps (x i) (a i))
    (hy : ∀ j, F.GeneratesUniform D E lps (y j) (b j)) (i : Fin (m + k)) :
    F.GeneratesUniform D E lps (Fin.append x y i) (Fin.append a b i) := by
  cases i using Fin.addCases with
  | left i => simpa using hx i
  | right i => simpa using hy i

theorem indApply {raw : Fin (κ.nparams + κ.nnestables) → EExpr}
    {ps : Fin (κ.nparams + κ.nnestables) → Expr ζ lps.length n}
    (hE : E ⊢ ok) (hp : F.lookup name = some p) (hc : D.Declares p (FInductive.ind η s π))
    (hl : ls.length = κ.nlevels)
    (hu : ∀ j : Fin κ.nlevels, ∃ l, ls[j.val]? = some l ∧ ReadsLevel lps l (us j))
    (hps : ∀ j, F.GeneratesUniform D E lps (raw j) (ps j))
    (his : ∀ j, F.GeneratesUniform D E lps (indices j) (is j)) :
    let (qs, as) := Frontend.splitPermuted π ps
    F.GeneratesUniform D E lps
      (Frontend.applyArgs (.const name ls) (List.ofFn (Fin.append raw indices)))
      (.ind η s us qs (fun i => (as i).applyBound (κ.arity i)) is) := by
  have hg := const hE hp hc hl hu (append hps his)
  rw [FInductive.ind_subst] at hg
  simpa [FInductive.args, Frontend.splitPermuted, Fin.appendEquiv, IndArgs.ind] using! hg

theorem ind {params : Fin κ.nparams → EExpr} {inputs : Fin κ.nnestables → EExpr}
    {qs : Fin κ.nparams → Expr ζ lps.length n}
    {args : (i : Fin κ.nnestables) → Expr ζ lps.length (n + κ.arity i)}
    {Δ : (i : Fin κ.nnestables) → Ctx ζ lps.length n (n + κ.arity i)}
    (hE : E ⊢ ok) (hp : F.lookup name = some p) (hc : D.Declares p (FInductive.ind η s π))
    (hl : ls.length = κ.nlevels)
    (hu : ∀ j : Fin κ.nlevels, ∃ l, ls[j.val]? = some l ∧ ReadsLevel lps l (us j))
    (hqs : ∀ j, F.GeneratesUniform D E lps (params j) (qs j))
    (hargs : ∀ i, F.GeneratesUniform D E lps (inputs i) ((Δ i).lam (args i)))
    (his : ∀ j, F.GeneratesUniform D E lps (indices j) (is j)) :
    F.GeneratesUniform D E lps
      (Frontend.applyArgs (.const name ls)
        (List.ofFn (Fin.append ((Fin.append params inputs) ∘ π) indices)))
      (.ind η s us qs args is) := by
  have ⟨u, hg, hs⟩ := indApply hE hp hc hl hu (fun i => append hqs hargs (π i)) his
  refine ⟨u, hg, fun σ => (hs σ).trans ?_⟩
  simp only [Expr.subst, Equiv.toFun_as_coe, Fin.appendEquiv_symm_apply, Function.comp_apply,
    Equiv.apply_symm_apply, Fin.append_left, Fin.append_right, Expr.applyBound_subst, Ctx.lam_subst]
  exact ind_inputs hE fun i => applyBound_lam hE _ _

variable {c : Fin (κ.nctors s)} {τ : Frontend.FieldPerm (κ.ctors s c)}

theorem ctor {params : Fin κ.nparams → EExpr} {inputs : Fin κ.nnestables → EExpr}
    {fields : Fin (κ.ctors s c).nfields → EExpr} {positive : Fin (κ.ctors s c).nposFields → EExpr}
    {qs : Fin κ.nparams → Expr ζ lps.length n}
    {args : (i : Fin κ.nnestables) → Expr ζ lps.length (n + κ.arity i)}
    {Δ : (i : Fin κ.nnestables) → Ctx ζ lps.length n (n + κ.arity i)}
    {fs : Fin (κ.ctors s c).nfields → Expr ζ lps.length n}
    {xs : Fin (κ.ctors s c).nposFields → Expr ζ lps.length n}
    (hE : E ⊢ ok) (hp : F.lookup name = some p)
    (hc : D.Declares p (FInductive.ctor η s c π τ))
    (hl : ls.length = κ.nlevels)
    (hu : ∀ j : Fin κ.nlevels, ∃ l, ls[j.val]? = some l ∧ ReadsLevel lps l (us j))
    (hqs : ∀ j, F.GeneratesUniform D E lps (params j) (qs j))
    (hargs : ∀ i, F.GeneratesUniform D E lps (inputs i) ((Δ i).lam (args i)))
    (hfields : ∀ j, F.GeneratesUniform D E lps (fields j) (fs j))
    (hpositive : ∀ j, F.GeneratesUniform D E lps (positive j) (xs j)) :
    F.GeneratesUniform D E lps
      (Frontend.applyArgs (.const name ls)
        (List.ofFn (Fin.append ((Fin.append params inputs) ∘ π)
          ((Fin.append fields positive) ∘ τ))))
      (.ctor η s c us qs args fs xs) := by
  have hr := append (fun i => append hqs hargs (π i))
    (fun j => append hfields hpositive (τ j))
  have ⟨u, hg, hs⟩ := const hE hp hc hl hu hr
  refine ⟨u, hg, fun σ => (hs σ).trans ?_⟩
  rw [FInductive.ctor_subst]
  simp only [IndArgs.ctor, FInductive.args, Frontend.splitPermuted, Fin.appendEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk, Function.comp_apply, IndArgs.head_instL,
    IndArgs.levels_instL, Level.inst_param_tuple, IndArgs.params_instL, Expr.instL_var_tuple,
    Fin.append_left, IndArgs.inputs_instL, Expr.instL_applyBound, Expr.inst_var,
    Expr.applyBound_subst, Expr.subst, Equiv.apply_symm_apply, Fin.append_right,
    Metalean.Subst.comp, Ctx.lam_subst]
  exact Step.ctor hE (fun i => applyBound_lam hE _ _) (fun _ => .refl) (fun _ => .refl)

end FEnv.GeneratesUniform

namespace Template

open Frontend (Declaration FieldShape Scope FieldPerm)

section

variable {m n k : Nat}

def image (xs : Fin n → EExpr) (j : Nat) : EExpr :=
  if h : j < n then xs (Fin.rev ⟨j, h⟩) else .bvar j

def under (xs : Fin n → EExpr) (k : Nat) : Fin (n + k) → EExpr :=
  Fin.append (fun i => (xs i).rename (· + k)) (fun j => .bvar j.rev.val)

def levelMap (lps : List Lean.Name) (ls : List ELevel) (p : Lean.Name) : ELevel :=
  ((lps.finIdxOf? p).bind fun i => ls[i.val]?).getD (.param p)

def sortApp (S : Declaration m) (s : Fin m) (ps : Fin (S.sig.nparams + S.sig.nnestables) → EExpr)
    (indices : List EExpr) : EExpr :=
  Frontend.applyArgs (.const (S.sorts s).name (S.levelParams.map .param)) (List.ofFn ps ++ indices)

def inputFunction (K : Declaration k) (ls : List ELevel) (ps : Fin K.sig.nparams → EExpr)
    (i : Fin K.sig.nnestables) (e : EExpr) : EExpr :=
  let domains := List.ofFn fun j : Fin (K.sig.arity i) =>
    ((input K i j).instLevels (levelMap K.levelParams ls)).subst (image (under ps j.val))
  domains.foldr EExpr.lam e

def nestedType (K : Declaration k) (s : Fin k) (ls : List ELevel) (params : List EExpr)
    (args : Fin K.sig.nnestables → Option EExpr) (indices : List EExpr) : Option EExpr := do
  let π ← K.order.perm (K.sig.nparams + K.sig.nnestables)
  if h : params.length = K.sig.nparams then
    let ps := fun i : Fin K.sig.nparams => params[i.val]'(h.symm ▸ i.isLt)
    let inputs ← Fin.mapM fun i : Fin K.sig.nnestables => do
      return inputFunction K ls ps i (← args i)
    return Frontend.applyArgs (.const (K.sorts s).name ls)
      (List.ofFn (Fin.append ps inputs ∘ π) ++ indices)
  else none

def fieldType (F : FEnv) (S : Declaration m)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (ps : Fin (S.sig.nparams + S.sig.nnestables) → EExpr) {n : Nat}
    (δ : Scope n) (xs : Fin n → EExpr) : FieldShape S.sig.toIndArity → Option EExpr
  | .const t => some ((reorder δ t).subst (image xs))
  | .pi t b => do
    let e ← fieldType F S π (fun i => (ps i).rename (· + 1)) δ.push (under xs 1) b
    return .forallE ((reorder δ t).subst (image xs)) e
  | .leaf s is =>
    some (sortApp S s ps ((is.map (reorder δ)).map (·.subst (image xs))))
  | .input i ys =>
    some (Frontend.applyArgs (ps (π.symm (i.natAdd S.sig.nparams)))
      ((ys.map (reorder δ)).map (·.subst (image xs))))
  | .nested p κ s us params args indices => do
    let I ← F.inductive? p
    if h : κ = I.shape.sig then
      let f := fun i => fieldType F S π (fun j => (ps j).rename (· + κ.arity i))
        (δ.pushN (κ.arity i)) (under xs (κ.arity i)) (args i)
      nestedType I.shape (h ▸ s : Fin I.shape.sig.nsorts) us
        ((params.map (reorder δ)).map (·.subst (image xs))) (h ▸ f)
        ((indices.map (reorder δ)).map (·.subst (image xs)))
    else none

def positiveType (F : FEnv) (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (τ : FieldPerm (S.sig.ctors s c)) (f : Fin (S.sig.ctors s c).nposFields) : Option EExpr :=
  let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
    (fun i => EExpr.bvar i.rev.val)
  let xs := Fin.append (Frontend.splitPermuted π ps).1 fs
  fieldType F S π ps (positive S s c f) xs (S.fields s c f)

def targetType (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (τ : FieldPerm (S.sig.ctors s c)) : EExpr :=
  let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
    (fun i => EExpr.bvar i.rev.val)
  let xs := Fin.append (Frontend.splitPermuted π ps).1 fs
  sortApp S s ps ((target S s c).map (·.subst (image xs)))

end

section

variable {m : Nat}

def checkOrdinaryField (T : FEnv) (S : Declaration m) (G : FCtx)
    (s : Fin m) (c : Fin (S.sig.nctors s))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (τ : FieldPerm (S.sig.ctors s c))
    (f : Fin (S.sig.ctors s c).nfields) : CheckM Unit :=
  let χ := S.sig.ctors s c
  let np := S.sig.nparams + S.sig.nnestables
  let field := fun i : Fin χ.nfields => (τ.symm (i.castAdd χ.nposFields)).natAdd np
  checkVariable T S.levelParams G (field f)
    (Fin.append (paramVar π (χ.nfields + χ.nposFields))
      fun j : Fin f.val => field (j.castLE f.isLt.le)) (ordinary S s c f)

def checkPositiveField (F T : FEnv) (S : Declaration m) (G : FCtx)
    (s : Fin m) (c : Fin (S.sig.nctors s))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (τ : FieldPerm (S.sig.ctors s c))
    (f : Fin (S.sig.ctors s c).nposFields) : CheckM Unit := do
  let t ← positiveType F S s c π τ f
  let χ := S.sig.ctors s c
  let np := S.sig.nparams + S.sig.nnestables
  checkVariable T S.levelParams G ((τ.symm (f.natAdd χ.nfields)).natAdd np) id t

end

section

variable {ζ : Sigs} {E : Env ζ} {F T : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {m : Nat} {S : Declaration m} {J : Inductive ζ S.sig}

def checkFields (F T : FEnv) (S : Declaration m) (G : FCtx)
    (s : Fin m) (c : Fin (S.sig.nctors s))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (τ : FieldPerm (S.sig.ctors s c)) :
    CheckM Unit := do
  checkAll (checkOrdinaryField T S G s c π τ)
  checkAll (checkPositiveField F T S G s c π τ)

theorem checkFields_spec (h : Inference T D E P) (hE : E ⊢ ok)
    (η : Head ζ (.inductive S.sig)) (hJ : (E.get η).block = J)
    (hg : T.GeneratesBlock D S J) (s : Fin m) (c : Fin (S.sig.nctors s))
    {Δ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables +
      ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields))}
    (hΔ : E[Δ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))) (τ : FieldPerm (S.sig.ctors s c))
    (ha :
      let a := FInductive.args η π
        (Metalean.Subst.wkN ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields))
      E[Δ] ⊢ a ≡ a args)
    (hr : ∀ f,
      let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
        (Expr.var (ζ := ζ) (ℓ := S.sig.nlevels))
      ∃ e, positiveType F S s c π τ f = some e ∧ T.GeneratesUniform D E S.levelParams e
        ((J.ctors s c).positiveFieldExpr (FInductive.args η π ps) fs f))
    (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Δ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
        let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
          (Expr.var (ζ := ζ) (ℓ := S.sig.nlevels))
        let a := FInductive.args η π ps
        E[Δ] ⊢ FInductive.ctor η s c π τ :
          a.ind s ((J.ctors s c).targetIndex a.levels a.params fs) → post () t' ⦄
    checkFields F T S G s c π τ
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hv, hb, hp⟩
  let χ := S.sig.ctors s c
  let np := S.sig.nparams + S.sig.nnestables
  let a := FInductive.args η π (Metalean.Subst.wkN (χ.nfields + χ.nposFields))
  let field := fun i : Fin χ.nfields => (τ.symm (i.castAdd χ.nposFields)).natAdd np
  let fs := fun i => Expr.var (ζ := ζ) (ℓ := S.sig.nlevels) (field i)
  let xs := fun i : Fin χ.nposFields =>
    Expr.var (ζ := ζ) (ℓ := S.sig.nlevels) ((τ.symm (i.natAdd χ.nfields)).natAdd np)
  have ho (f : Fin χ.nfields) := checkVariable_spec h hΔ ρ G used (field f)
    (Fin.append (paramVar π (χ.nfields + χ.nposFields))
      fun j : Fin f.val => field (j.castLE f.isLt.le)) (.refl (hg.ordinary s c f))
  rw [checkFields, MonadicWP.wp_bind_eq]
  refine (checkBinders_spec (lps := S.levelParams) Δ ρ G used _ P _ ho _).le_wp t ⟨hv, hb, ?_⟩
  intro t₁ hv₁ he₁ hf
  refine (checkBinders_spec (lps := S.levelParams) Δ ρ G used (checkPositiveField F T S G s c π τ)
    P (fun f => E[Δ] ⊢ xs f : ((J.ctors s c).positiveFieldExpr a fs f).subst Metalean.Subst.id)
    ?_ post).le_wp t₁ ⟨hv₁, hb.mono he₁, ?_⟩
  · intro f post
    have ⟨e, he, ht⟩ := hr f
    rw [checkPositiveField, he]
    exact checkVariable_spec h hΔ ρ G used ((τ.symm (f.natAdd χ.nfields)).natAdd np) id ht post
  intro t₂ hv₂ _ hx
  apply hp _ hv₂ (by arena_mono)
  subst J
  refine Defeq.ctor_congr (a₁ := a) (a₂ := a) (s := s) (c := c) (fds₁ := fs)
    (fds₂ := fs) (posFds₁ := xs) (posFds₂ := xs) hE (.id hΔ) ha ?_ (by simpa using! hx)
  intro f
  simpa [a, Ctor.fieldType, Fin.append_comp, Frontend.splitPermuted,
    FInductive.args, paramVar, Function.comp_def] using! hf f

end

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {F G : FEnv} {pre : ζ ≤ ζ'} {m n k r : Nat} {lps : List Lean.Name}
  {S : Declaration m} {K : Declaration k} {J : Inductive ζ S.sig}
  {η : Head ζ (.inductive S.sig)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}

theorem generates_image {xs : Fin n → EExpr} {σ : Metalean.Subst ζ lps.length n r}
    (h : ∀ i, F.Generates D lps (xs i) (σ i)) (i : Fin n) (j : Nat) (hj : i.val + j + 1 = n) :
    F.Generates D lps (image xs j) (σ i) := by
  have hrev : Fin.rev ⟨j, show j < n by omega⟩ = i := Fin.ext (by simp; omega)
  simpa [image, show j < n by omega, hrev] using h i

theorem generates_wkN {x : EExpr} {e : Expr ζ lps.length n}
    (h : F.Generates D lps x e) (k : Nat) :
    F.Generates D lps (x.rename (· + k)) (e.subst (Metalean.Subst.wkN k)) := by
  apply h.rename
  intro j l hl
  exact ⟨j.castAdd k, rfl, by simp; omega⟩

theorem generates_append {xs : Fin n → EExpr} {σ : Metalean.Subst ζ lps.length n r}
    {ys : Fin k → EExpr} {τ : Metalean.Subst ζ lps.length k r}
    (hx : ∀ i, F.Generates D lps (xs i) (σ i))
    (hy : ∀ i, F.Generates D lps (ys i) (τ i)) (i : Fin (n + k)) :
    F.Generates D lps (Fin.append xs ys i) (Fin.append σ τ i) := by
  cases i using Fin.addCases with
  | left i => simpa using hx i
  | right i => simpa using hy i

theorem generates_under {xs : Fin n → EExpr} {σ : Metalean.Subst ζ lps.length n r}
    (h : ∀ i, F.Generates D lps (xs i) (σ i)) (k : Nat) (i : Fin (n + k)) :
    F.Generates D lps (under xs k i) (σ.liftN k i) := by
  rw [under, Metalean.Subst.liftN_eq_append]
  exact generates_append (fun j => generates_wkN (h j) k)
    (fun j => .bvar (j.natAdd r) (by simp; omega)) i

theorem generates_args {xs : Fin n → EExpr} {σ : Metalean.Subst ζ lps.length n r}
    (h : ∀ i, F.Generates D lps (xs i) (σ i)) {es : List EExpr}
    {ts : Fin k → Expr ζ lps.length n} (ht : F.GeneratesArgs D lps es ts) :
    ∃ ys : Fin k → EExpr, es.map (·.subst (image xs)) = List.ofFn ys ∧
      ∀ i, F.Generates D lps (ys i) ((ts i).subst σ) := by
  have ⟨x, he, hg⟩ := ht.repr
  refine ⟨fun i => (x i).subst (image xs), ?_,
    fun i => (hg i).subst _ _ (generates_image h)⟩
  simp [he, List.map_ofFn, Function.comp_def]

private theorem generates_lam {raw : Fin k → EExpr}
    {types : (i : Fin k) → Expr ζ lps.length (n + i.val)}
    (ht : ∀ i, F.Generates D lps (raw i) (types i))
    {x : EExpr} {e : Expr ζ lps.length (n + k)} (he : F.GeneratesUniform D E lps x e) :
    F.GeneratesUniform D E lps ((List.ofFn raw).foldr EExpr.lam x)
      ((Ctx.ofEntries types).lam e) := by
  induction k generalizing x with
  | zero => exact he
  | succ k ih =>
    rw [List.ofFn_succ_last, List.foldr_append]
    exact ih (fun i => ht i.castSucc) (.lam (.refl (ht (Fin.last k))) he)

theorem levelParams_spec (hn : lps.Nodup) (i : Fin lps.length) :
    ∃ l, (lps.map ELevel.param)[i.val]? = some l ∧ ReadsLevel lps l (.param i) := by
  have hi : lps.finIdxOf? lps[i] = some i :=
    List.finIdxOf?_eq_some_iff.mpr ⟨rfl, fun j =>
      List.Pairwise.rel_getElem_of_lt j.isLt i.isLt hn⟩
  exact ⟨.param lps[i], by simp, .param i, by rw [readLevelExpr, hi]; rfl, rfl⟩

private theorem sortApp_spec
    (hn : S.levelParams.Nodup) (hE : E ⊢ ok)
    (hdecl : ∀ s, ∃ p, F.lookup (S.sorts s).name = some p ∧
      D.Declares p (FInductive.ind η s π))
    {raw : Fin (S.sig.nparams + S.sig.nnestables) → EExpr}
    {ps : Fin (S.sig.nparams + S.sig.nnestables) → Expr ζ S.sig.nlevels n}
    (hps : ∀ i, F.Generates D S.levelParams (raw i) (ps i))
    (s : Fin m) {indices : Fin (S.sig.nindices s) → EExpr}
    {is : Fin (S.sig.nindices s) → Expr ζ S.sig.nlevels n}
    {es : List EExpr} (hi : es = List.ofFn indices)
    (his : ∀ i, F.Generates D S.levelParams (indices i) (is i)) :
    F.GeneratesUniform D E S.levelParams (sortApp S s raw es)
      ((FInductive.args η π ps).ind s is) := by
  have ⟨p, hp, hc⟩ := hdecl s
  unfold sortApp
  rw [hi, ← List.ofFn_fin_append]
  exact .indApply hE hp hc (List.length_map _)
    (levelParams_spec hn) (fun i => .refl (hps i)) (fun i => .refl (his i))

private theorem ctor_variables (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (τ : FieldPerm (S.sig.ctors s c)) :
    let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
      (Expr.var (ζ := ζ) (ℓ := S.sig.nlevels))
    let (raw, fields, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables)
      (S.sig.ctors s c) τ (fun i => EExpr.bvar i.rev.val)
    (∀ i, F.Generates D S.levelParams (raw i) (ps i)) ∧
      ∀ i, F.Generates D S.levelParams (Fin.append (Frontend.splitPermuted π raw).1 fields i)
        (Fin.append (Frontend.splitPermuted π ps).1 fs i) := by
  constructor
  · intro i
    exact .bvar _ (by simp; omega)
  exact generates_append (fun i => .bvar _ (by simp; omega)) (fun i => .bvar _ (by simp; omega))

theorem targetType_spec (hn : S.levelParams.Nodup) (hE : E ⊢ ok)
    (hg : F.GeneratesBlock D S J)
    (hdecl : ∀ s, ∃ p, F.lookup (S.sorts s).name = some p ∧
      D.Declares p (FInductive.ind η s π))
    (s : Fin m) (c : Fin (S.sig.nctors s)) (τ : FieldPerm (S.sig.ctors s c)) :
    let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
      (Expr.var (ζ := ζ) (ℓ := S.sig.nlevels))
    let a := FInductive.args η π ps
    F.GeneratesUniform D E S.levelParams (targetType S s c π τ)
      (a.ind s ((J.ctors s c).targetIndex a.levels a.params fs)) := by
  have ⟨hp, hx⟩ := ctor_variables (F := F) (D := D) S s c π τ
  have ⟨is, hi, his⟩ := generates_args hx (hg.targets s c)
  apply sortApp_spec hn hE hdecl hp s hi
  intro i
  simpa [Ctor.targetIndex, FInductive.args] using! his i

theorem inputFunction_spec
    {I : Inductive ζ K.sig} (hg : F.GeneratesHeader D K I)
    {ls : List ELevel} {us : Param K.sig.nlevels → Level lps.length}
    (hu : ∀ i : Fin K.sig.nlevels, ∃ l, ls[i.val]? = some l ∧ ReadsLevel lps l (us i))
    {ps : Fin K.sig.nparams → EExpr} {qs : Metalean.Subst ζ lps.length K.sig.nparams n}
    (hp : ∀ j, F.Generates D lps (ps j) (qs j)) (i : Fin K.sig.nnestables)
    {x : EExpr} {e : Expr ζ lps.length (n + K.sig.arity i)}
    (he : F.GeneratesUniform D E lps x e) :
    ∃ Δ : Ctx ζ lps.length n (n + K.sig.arity i),
      F.GeneratesUniform D E lps (inputFunction K ls ps i x) (Δ.lam e) := by
  have hl (p j) (hj : K.levelParams.finIdxOf? p = some j) :
      ReadsLevel lps (levelMap K.levelParams ls p) (us j) := by
    have ⟨l, hi, h⟩ := hu j
    unfold levelMap
    rw [hj, Option.bind_some, hi]
    exact h
  refine ⟨Ctx.ofEntries fun j => (((I.inputs i).proj j){us}).subst (qs.liftN j.val),
    generates_lam (fun j => ?_) he⟩
  exact ((hg.inputs i j).instLevel _ _ hl).subst _ _ (generates_image (generates_under hp _))

theorem nestedType_spec
    (hd : D'.Extends pre D) (hf : G.Extends F) (hE' : E' ⊢ ok)
    {start : Nat} {α : Head ζ (.inductive K.sig)} (h : F.DeclaresBlock D E start K α)
    (s : Fin K.sig.nsorts) {ls : List ELevel} {us : Param K.sig.nlevels → Level lps.length}
    (hl : ls.length = K.sig.nlevels)
    (hu : ∀ i : Fin K.sig.nlevels, ∃ l, ls[i.val]? = some l ∧ ReadsLevel lps l (us i))
    {ps : Fin K.sig.nparams → EExpr} {qs : Metalean.Subst ζ' lps.length K.sig.nparams n}
    (hp : ∀ j, G.Generates D' lps (ps j) (qs j))
    {args : Fin K.sig.nnestables → Option EExpr}
    {es : (i : Fin K.sig.nnestables) → Expr ζ' lps.length (n + K.sig.arity i)}
    (ha : ∀ i, ∃ x, args i = some x ∧ G.GeneratesUniform D' E' lps x (es i))
    {indices : Fin (K.sig.nindices s) → EExpr}
    {is : Fin (K.sig.nindices s) → Expr ζ' lps.length n}
    (hi : ∀ j, G.Generates D' lps (indices j) (is j)) :
    ∃ e, nestedType K s ls (List.ofFn ps) args (List.ofFn indices) = some e ∧
      G.GeneratesUniform D' E' lps e (.ind (α.map pre) s us qs es is) := by
  have ⟨cs, hn, _, _, hfamily, _⟩ := h.sorts s
  have ⟨π, _, hπ, _, _, hc, _⟩ := hfamily.map hd
  choose xs hx hg using ha
  choose Δ hΔ using fun i => inputFunction_spec (h.templates.map hd hf).toGeneratesHeader
    hu hp i (hg i)
  refine ⟨_, ?_, .ind hE' (hf.lookup _ _ hn) hc hl hu
    (fun i => .refl (hp i)) hΔ (fun i => .refl (hi i))⟩
  change K.order.perm (K.sig.nparams + K.sig.nnestables) = some π at hπ
  simp [nestedType, hπ, hx]

private theorem input_subst {ℓ : Nat} (e : Expr ζ ℓ n)
    (ys : Metalean.Subst ζ ℓ k n) :
    (e.applyBound k).subst (Fin.append Metalean.Subst.id ys) = e.apps ys := by
  rw [Expr.applyBound_eq_apps, Expr.subst_apps, Expr.wkN_subst_append, Expr.subst_id]
  simp [Expr.subst]

private theorem fieldType_spec
    (hv : F.Valid D E) (hr : F.Registrations D E) (hn : S.levelParams.Nodup)
    (hd : D'.Extends pre D) (hf : G.Extends F) (hE' : E' ⊢ ok)
    {η : Head ζ' (.inductive S.sig)}
    (hdecl : ∀ s, ∃ p, G.lookup (S.sorts s).name = some p ∧
      D'.Declares p (FInductive.ind η s π))
    {raw : Fin (S.sig.nparams + S.sig.nnestables) → EExpr}
    {ps : Metalean.Subst ζ' S.sig.nlevels (S.sig.nparams + S.sig.nnestables) r}
    (hps : ∀ i, G.Generates D' S.levelParams (raw i) (ps i))
    {xs : Fin n → EExpr} {σ : Metalean.Subst ζ' S.sig.nlevels n r}
    (hx : ∀ i, G.Generates D' S.levelParams (xs i) (σ i))
    {δ : Scope n} {d : FieldShape S.sig.toIndArity}
    {fd : PosField ζ S.sig.nlevels n d.sig} (h : F.Describes D S.levelParams δ d fd) :
    ∃ e, fieldType F S π raw δ xs d = some e ∧
      G.GeneratesUniform D' E' S.levelParams e
        ((((fd.map pre).instL Level.param).subst σ).type (FInductive.args η π ps)) := by
  induction h generalizing r raw with
  | const h =>
    simp only [PosField.map, PosField.instL, Expr.instL_param]
    exact ⟨_, rfl, .refl ((h.map hd hf).subst _ _ (generates_image hx))⟩
  | pi h _ ih =>
    have ⟨x, he, hg⟩ := ih (fun i => generates_wkN (hps i) 1) (generates_under hx 1)
    simp only [fieldType, he, PosField.map, PosField.instL, Expr.instL_param,
      PosField.subst, PosField.type]
    refine ⟨_, rfl, .forallE (.refl ((h.map hd hf).subst _ _ (generates_image hx))) ?_⟩
    convert hg using 1
    exact congrArg (fun a => PosField.type a _) (FInductive.args_subst η π ps Metalean.Subst.wk)
  | leaf h =>
    simp only [PosField.map, PosField.instL, InstLevel.inst_tuple, Expr.instL_param]
    have ⟨is, hi, his⟩ := generates_args hx (h.map hd hf)
    exact ⟨_, rfl, sortApp_spec hn hE' hdecl hps _ hi his⟩
  | @input _ _ i _ _ h =>
    have ⟨ys, hy, hys⟩ := generates_args hx (h.map hd hf)
    simp only [fieldType, hy, PosField.map, PosField.instL, InstLevel.inst_tuple,
      Expr.instL_param, PosField.subst, PosField.type, FInductive.args]
    refine ⟨_, rfl, ?_⟩
    convert FEnv.GeneratesUniform.apps (.refl (hps (π.symm (i.natAdd S.sig.nparams))))
      (fun j => .refl (hys j)) using 1
    exact input_subst _ _
  | @nested _ _ p κ s us params args indices α ls qs as is hα hl hu hq _ hi ih =>
    have ⟨I, _, hI, _⟩ := hα
    have ⟨β, hb, hβ⟩ := hr.declaration hv hI
    obtain ⟨rfl, rfl⟩ := hβ.unique hα
    have ⟨ps', hp, hps'⟩ := generates_args hx (hq.map hd hf)
    have ⟨is', his, his'⟩ := generates_args hx (hi.map hd hf)
    simp only [fieldType, hI, Option.bind_eq_bind, Option.bind_some, hp, his, dite_true,
      PosField.map, PosField.instL, InstLevel.inst_tuple, Expr.instL_param,
      PosField.subst, PosField.type]
    refine nestedType_spec hd hf hE' hb s hl ?_ hps' ?_ his'
    · intro i
      have ⟨l, hl, hr⟩ := hu i
      exact ⟨l, hl, (congrArg (ReadsLevel _ l) (Level.inst_id (ls i))).mpr hr⟩
    intro i
    have ⟨e, he, hg⟩ := ih i (fun j => generates_wkN (hps j) (I.shape.sig.arity i))
      (generates_under hx (I.shape.sig.arity i))
    refine ⟨e, he, ?_⟩
    convert hg using 1
    exact congrArg (fun a => PosField.type a _)
      (FInductive.args_subst η π ps (Metalean.Subst.wkN (I.shape.sig.arity i)))

theorem positiveType_spec
    (hv : F.Valid D E) (hr : F.Registrations D E) (hn : S.levelParams.Nodup)
    (hd : D'.Extends pre D) (hf : G.Extends F) (hE' : E' ⊢ ok)
    (hg : F.GeneratesBlock D S J) {η : Head ζ' (.inductive S.sig)}
    (hdecl : ∀ s, ∃ p, G.lookup (S.sorts s).name = some p ∧
      D'.Declares p (FInductive.ind η s π))
    (s : Fin m) (c : Fin (S.sig.nctors s)) (τ : FieldPerm (S.sig.ctors s c))
    (f : Fin (S.sig.ctors s c).nposFields) :
    let (ps, fs, _) := Frontend.ctorArgs (S.sig.nparams + S.sig.nnestables) (S.sig.ctors s c) τ
      (Expr.var (ζ := ζ') (ℓ := S.sig.nlevels))
    let a := FInductive.args η π ps
    ∃ e, positiveType F S s c π τ f = some e ∧ G.GeneratesUniform D' E' S.levelParams e
      (((J.map pre).ctors s c).positiveFieldExpr a fs f) := by
  have ⟨hp, hx⟩ := ctor_variables (F := G) (D := D') S s c π τ
  exact fieldType_spec hv hr hn hd hf hE' hdecl hp hx (hg.positive s c f)

end Template

open Frontend (Declaration)
open stageInductive

variable {ζ : Sigs} {E : Env ζ} {F T : FEnv} {D : Interpretation ζ}
  {m : Nat} {S : Declaration m} {J : Inductive ζ S.sig}
  {D' : Interpretation (ζ.snoc (.inductive S.sig))}
  {Γ : Ctx ζ S.levelParams.length 0 (S.sig.nparams + S.sig.nnestables)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}

def Template.checkConstructor (F T H : FEnv) (S : Declaration m) (G : FCtx)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (f : Fin (S.sig.nparams + S.sig.nnestables) → EExpr)
    (s : Fin m) (c : Fin (S.sig.nctors s)) : CheckM Unit := do
  let d := (shape S s c).decl
  let χ := S.sig.ctors s c
  let τ ← permutation d.order χ.nfields χ.nposFields
  let q ← H.lookup d.name
  let decl ← H.get? q
  let (xs, g) ← extend T S.levelParams G d.fields (χ.nfields + χ.nposFields)
  checkFields F T S xs s c π τ
  checkType T S.levelParams decl.type (pi f (pi g (targetType S s c π τ)))

def checkConstructors (F T H : FEnv) (S : Declaration m) (G : FCtx) : CheckM Unit := do
  let π ← S.order.perm (S.sig.nparams + S.sig.nnestables)
  let f ← Template.binders S.params (S.sig.nparams + S.sig.nnestables)
  Template.checkAll fun s => Template.checkAll (Template.checkConstructor F T H S G π f s)

variable (hv : F.Valid D E) (hr : F.Registrations D E) (hn : S.levelParams.Nodup)
  (hd : D'.Extends (.step .refl) D) (hf : T.Extends F)
  (ht : T.Valid D' (E.snoc (.inductive J))) (hg : F.GeneratesBlock D S J)
  (hdecl : ∀ s, ∃ p, T.lookup (S.sorts s).name = some p ∧
    D'.Declares p (FInductive.ind .here s π))
  (hΓ : E[Γ] ⊢ ok) (hp : Template.Parameters F D E S J Γ π)
  (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (H : FEnv)

include hv hr hn hd hf ht hg hdecl hΓ hp

theorem Template.checkConstructor_spec {f : Fin (S.sig.nparams + S.sig.nnestables) → EExpr}
    (hgen : binders S.params (S.sig.nparams + S.sig.nnestables) = some f)
    (s : Fin m) (c : Fin (S.sig.nctors s)) (post : Unit → Caches → Prop) :
    ⦃ fun t => Caches.Valid T D' (E.snoc (.inductive J)) t ∧
      G.Binders t.arena D' (Γ.map (.step .refl)) ρ used ∧
      ∀ t', Caches.Valid T D' (E.snoc (.inductive J)) t' → t'.arena.Extends t.arena →
        TypedCtor T H D' (E.snoc (.inductive J)) S .here π (Γ.map (.step .refl)) s c →
        post () t' ⦄
    checkConstructor F T H S G π f s c
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hw, hb, hk⟩
  let d := (shape S s c).decl
  let χ := S.sig.ctors s c
  let E' := E.snoc (.inductive J)
  have pre : E.Prefix E' := .step .refl
  simp only [checkConstructor, MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp t
  intro τ hτ
  apply (liftOption_spec _ _).le_wp t
  intro q hq
  apply (liftOption_spec _ _).le_wp t
  intro decl hdecl'
  refine (extend_spec (lps := S.levelParams) ht.inference (hΓ.map pre) ρ G used d.fields
    (χ.nfields + χ.nposFields) _).le_wp t ⟨hw, hb, ?_⟩
  intro xs g t₁ hv₁ _ Ξ hΞ hg' ρ₁ used₁ hx
  have hmap := hg.map hd hf
  have hE := ht.wf.env
  have hJ : (E'.get (.here (sig := .inductive S.sig))).block = J.map pre.sigs := by
    simp [E']
    rfl
  refine (checkFields_spec ht.inference hE .here hJ hmap s c hΞ ρ₁ xs used₁ π τ
    (hp.wkN Ξ) (positiveType_spec hv hr hn hd hf hE hg hdecl s c τ) _).le_wp t₁ ⟨hv₁, hx, ?_⟩
  intro t₂ hv₂ _ hctor
  have htarget := targetType_spec hn hE hmap hdecl s c τ
  have hu := (htarget.step.pi (Δ := Ξ) hg').piClosed (Γ := Γ.map pre.sigs) (f := f)
    fun i => by simpa [← Ctx.entry_map] using! (hp.generates f hgen i).map hd hf
  refine (checkType_spec ht.inference ht.conversion hu decl.type post).le_wp t₂ ⟨hv₂, ?_⟩
  intro t₃ hv₃ _ u hu he
  apply hk t₃ hv₃ (by arena_mono)
  intro q' decl' hq' hd'
  cases hq.symm.trans hq'
  cases hdecl'.symm.trans hd'
  have ⟨hτ, hpτ⟩ := permutation_spec hτ
  refine ⟨τ, Ξ, u, hτ, hpτ, hu, he.symm.conv ?_⟩
  exact close hΞ hctor

theorem checkConstructors_spec
    (hπ : S.order.perm (S.sig.nparams + S.sig.nnestables) = some π)
    (post : Unit → Caches → Prop) :
    ⦃ fun t => Caches.Valid T D' (E.snoc (.inductive J)) t ∧
      G.Binders t.arena D' (Γ.map (.step .refl)) ρ used ∧
      ∀ t', Caches.Valid T D' (E.snoc (.inductive J)) t' → t'.arena.Extends t.arena →
        TypedCtors T H D' (E.snoc (.inductive J)) S .here π (fun _ => Γ.map (.step .refl)) →
          post () t' ⦄
    checkConstructors F T H S G
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hw, hb, hk⟩
  simp only [checkConstructors, hπ, MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp t
  intro τ hτ
  cases hτ
  apply (liftOption_spec _ _).le_wp t
  intro f hgen
  have hctor := Template.checkConstructor_spec hv hr hn hd hf ht hg hdecl hΓ hp ρ G used H hgen
  exact (Template.checkBinders_spec (lps := S.levelParams) (Γ.map (.step .refl)) ρ G used _ _ _
    (fun s => Template.checkBinders_spec (lps := S.levelParams) (Γ.map (.step .refl)) ρ G used
      _ _ _ (hctor s)) post).le_wp t ⟨hw, hb, hk⟩

end Metalean.Checker.Fast

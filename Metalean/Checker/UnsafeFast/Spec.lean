/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Typing
public import Metalean.Checker.UnsafeFast.Coherence
public import Metalean.Checker.UnsafeFast.Quot
public import Metalean.Checker.UnsafeFast.Whnf

import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Checker.UnsafeFast

scoped instance : MonadLift Option (OptionT BaseIO) where
  monadLift x := OptionT.mk (pure x)

section

variable {ζ : Sigs} (F : FEnv) (ℓ : Nat)

structure Sem (G : FCtx) {ζ : Sigs} {ℓ : Nat} (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    Prop where
  env : FEnv.Denotes F E
  wf : E ⊢ ok
  ctx : FCtx.Denotes E G Γ
  ctxWF : E[Γ] ⊢ ok

def InferSpec (G : FCtx) (fe ft : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃Γ : Ctx ζ ℓ 0 G.size⦄ ⦃e : Expr ζ ℓ G.size⦄,
  Sem F G E Γ →
  FExpr.Denotes E k fe e →
  ∃ t, FExpr.Denotes E 0 ft t ∧ E[Γ] ⊢ e : t

def InferOnlySpec (G : FCtx) (fe ft : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃Γ : Ctx ζ ℓ 0 G.size⦄ ⦃e t : Expr ζ ℓ G.size⦄,
  Sem F G E Γ →
  FExpr.Denotes E k fe e →
  E[Γ] ⊢ e : t →
  ∃ t', FExpr.Denotes E 0 ft t' ∧ E[Γ] ⊢ e : t'

def SortSpec (G : FCtx) (ft : FExpr) (l : FLevel) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃t : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 ft t →
  E[Γ] ⊢ t typ →
  ∃ l', FLevel.Denotes l l' ∧ E[Γ] ⊢ t ≡ .sort ⟦l'⟧ typ

def ForallSpec (G : FCtx) (ft ft₁ fb : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃t : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 ft t →
  E[Γ] ⊢ t typ →
  ∃ t₁ b, FExpr.Denotes E 0 ft₁ t₁ ∧ FExpr.Denotes E 1 fb b ∧
    E[Γ] ⊢ t ≡ .forallE t₁ b typ

def CheckSpec (G : FCtx) (fe ft : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E k fe e →
  ∀ ⦃t⦄, FExpr.Denotes E k ft t → E[Γ] ⊢ t typ → E[Γ] ⊢ e : t

def TypeEqSpec (G : FCtx) (ft₁ ft₂ : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃t₁ t₂ : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E k ft₁ t₁ →
  FExpr.Denotes E k ft₂ t₂ →
  E[Γ] ⊢ t₁ typ →
  E[Γ] ⊢ t₂ typ →
  E[Γ] ⊢ t₁ ≡ t₂ typ

def DefEqSpec (G : FCtx) (fe₁ fe₂ : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e₁ e₂ t₁ t₂ : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E k fe₁ e₁ →
  FExpr.Denotes E k fe₂ e₂ →
  E[Γ] ⊢ e₁ : t₁ →
  E[Γ] ⊢ e₂ : t₂ →
  E[Γ] ⊢ e₁ ≡ e₂ : t₁

def PropSpec (G : FCtx) (ft : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃t : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 ft t →
  E[Γ] ⊢ t typ →
  E[Γ] ⊢ t : .prop

def RedSpec (G : FCtx) (fe₁ fe₂ : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e₁ t : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 fe₁ e₁ →
  E[Γ] ⊢ e₁ : t →
  ∃ e₂, FExpr.Denotes E 0 fe₂ e₂ ∧ E[Γ] ⊢ e₁ ≡ e₂ : t

def TypedSpec (G : FCtx) (fe ft : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e t : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 fe e →
  FExpr.Denotes E 0 ft t →
  E[Γ] ⊢ e : t

def DefEqAtSpec (G : FCtx) (ft fe₁ fe₂ : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃t e₁ e₂ : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 ft t →
  FExpr.Denotes E 0 fe₁ e₁ →
  FExpr.Denotes E 0 fe₂ e₂ →
  E[Γ] ⊢ e₁ ≡ e₂ : t

def UnfoldsTo (F : FEnv) (pos : Nat) (ls : Array FLevel) (v : FExpr) : Prop :=
  ∀ nlevels t v₀, F[pos]? = some (.def nlevels t v₀) → v = v₀{ls}

structure Checked (G : FCtx) (fe : FExpr) where
  rev : List FExpr
  type : FExpr
  spec : InferSpec F ℓ G fe (FExpr.instManyRev rev type)

def Checked.result {F : FEnv} {ℓ : Nat} {G : FCtx} {fe : FExpr} :
    Checked F ℓ G fe → {ft : FExpr // InferSpec F ℓ G fe ft}
  | ⟨[], t, h⟩ => ⟨t, h⟩
  | ⟨[a], b, h⟩ => ⟨FExpr.instAt a 0 b, h⟩
  | ⟨rev, b, h⟩ => ⟨FExpr.instManyRev rev b, h⟩

inductive InferEntry (G : FCtx) (fe : FExpr) where
  | checked (r : Checked F ℓ G fe)
  | inferred (r : {ft : FExpr // InferOnlySpec F ℓ G fe ft})

structure Caches where
  whnfCore : Std.DHashMap (FCtx × FExpr)
    (fun ⟨G, fe⟩ => {fe₂ : FExpr // RedSpec F ℓ G fe fe₂}) := ∅
  whnf : Std.DHashMap (FCtx × FExpr)
    (fun ⟨G, fe⟩ => {fe₂ : FExpr // RedSpec F ℓ G fe fe₂}) := ∅
  infer : Std.DHashMap (FCtx × FExpr) (fun ⟨G, fe⟩ => InferEntry F ℓ G fe) := ∅
  defEq : Std.DHashMap (FCtx × FExpr × FExpr)
    (fun ⟨G, fe₁, fe₂⟩ => PLift (DefEqSpec F ℓ G fe₁ fe₂)) := ∅
  failure : Std.HashSet (FExpr × FExpr) := ∅
  unfold : Std.DHashMap (Nat × Array FLevel)
    (fun ⟨pos, ls⟩ => {v : FExpr // UnfoldsTo F pos ls v}) := ∅
  intern : Std.HashSet FExpr := ∅
  ancestors : Std.DHashMap FCtx FCtx.Ancestors := ∅
  push : Std.DHashMap (FCtx × FExpr)
    (fun ⟨G, t⟩ => {G' : FCtx // G' = G.push t}) := ∅

abbrev CheckM := StateRefT (Caches F ℓ) (OptionT BaseIO)

def CheckM.eval {α : Type} (x : CheckM F ℓ α) : OptionT BaseIO α :=
  x.run' {}

instance {α : Type} : Inhabited (CheckM F ℓ α) := ⟨failure⟩

variable {F ℓ}

theorem Sem.nil {E : Env ζ} (hF : FEnv.Denotes F E) (hE : E ⊢ ok) :
    Sem F #[] E (.nil (ℓ := ℓ)) :=
  ⟨hF, hE, .nil, Tele.Forall.nil⟩

theorem Sem.size {G : FCtx} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hS : Sem F G E Γ) :
    G.size = n := by
  have := hS.ctx.size
  omega

theorem Sem.snoc {G : FCtx} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hS : Sem F G E Γ) {ft : FExpr} {t : Expr ζ ℓ n} {l : Level ℓ}
    (ht : FExpr.Denotes E 0 ft t) (hty : E[Γ] ⊢ t : .sort l) :
    Sem F (G.push ft) E (Γ.snoc t) :=
  ⟨hS.env, hS.wf, hS.ctx.snoc ht, hS.ctxWF.snoc ⟨l, hty⟩⟩

theorem Sem.proj {G : FCtx} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hS : Sem F G E Γ) {pos s idx : Nat} {ι : IndSig} {I : FInductive ι}
    {ls : Array FLevel} {ps is : FCtx} {as : Array (Nat × FExpr)}
    {fe ft : FExpr} {e T : Expr ζ ℓ n}
    (hfe : F[pos]? = some (.inductive ι I)) (hs : s < ι.nsorts)
    (hcc : 0 < ι.nctors ⟨s, hs⟩) (hstruct : Projectible ι ⟨s, hs⟩ ⟨0, hcc⟩)
    (hidx : (I.ctor ⟨s, hs⟩ ⟨0, hcc⟩).projType F ⟨pos, ls, ps, as⟩ G.size idx fe = some ft) :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 0 (.ind pos s ls ps as is) T →
    E[Γ] ⊢ e : T →
    ∃ t, FExpr.Denotes E 0 ft t ∧ E[Γ] ⊢ .proj idx e : t := by
  intro hd ht he
  have ⟨η, hη, hI⟩ := hS.env.inductive hfe
  obtain ⟨t, _, ps', as', is', rfl, rfl, haD, _⟩ := ht.ind_inv hη
  obtain ⟨ls', hl, rfl⟩ := haD.levels
  let c : Fin (ι.nctors t) := ⟨0, hcc⟩
  let fctor := I.ctor t c
  let a : IndArgs ζ ℓ n ι := ⟨η, (⟦ls' ·⟧), ps', as'⟩
  let fa : FIndArgs := ⟨pos, ls, ps, as⟩
  have hproj : fctor.projType F fa n idx fe = some ft := hS.size ▸ hidx
  have ⟨_, heT⟩ := he.regular
  have ⟨hpt, hat, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF heT
  have hargs : E[Γ] ⊢ a ≡ a args := ⟨rfl, rfl, hpt, hat⟩
  have hm : E[Γ] ⊢ e : a.ind t hstruct.indices := hstruct.indices_eq is' ▸ he
  have hc : FCtor.Denotes E fctor ((E.get η).block.ctors t c) := hI.ctors t c
  let fs := FExpr.projFields pos t.val fctor.ordinary.size fe
  have hf : ArgsDenote E fs (fun j : Fin (ι.ctors t c).nfields => .proj j.val e) := by
    refine ⟨Array.size_ofFn, ?_⟩
    intro j
    simpa [fs, FExpr.projFields] using FExpr.Denotes.proj hd
  by_cases h : idx < fctor.ordinary.size
  · let f : Fin (ι.ctors t c).nfields := ⟨idx, h⟩
    have hft : fctor.ordinaryFieldExpr ls ps fs ⟨idx, h⟩ = ft := by
      simpa [FCtor.projType, fa, fs, h] using hproj
    refine ⟨_, ?_, hstruct.projTerm_congr hS.wf f hargs hm⟩
    rw [← hft]
    exact hc.ordinaryFieldExpr haD.levelsSize hl haD.params hf f
  · let j := idx - fctor.ordinary.size
    have hj : j < fctor.positive.size := by
      by_contra hj
      simp [FCtor.projType, guardProof, h, j, hj] at hproj
    let r : Fin (ι.ctors t c).nposFields := ⟨j, hj⟩
    have ⟨u, hu, ht⟩ := hc.positiveFieldExpr hS.env haD hf r
    have hft : fctor.positiveFieldExpr fs n F fa ⟨j, hj⟩ = some ft := by
      simpa [FCtor.projType, guardProof, fa, fs, j, h, hj] using hproj
    obtain rfl := Option.some.inj (hu.symm.trans hft)
    have hr : (ι.ctors t c).nfields + r.val = idx :=
      Nat.add_sub_of_le (Nat.le_of_not_gt h)
    have he := hstruct.projPositive_congr hS.wf (.id hS.ctxWF) r hargs hm
    exact ⟨_, ht, hr ▸ he⟩

@[elab_as_elim]
theorem Sem.prefix_elim {G₀ G : FCtx} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {motive : {m : Nat} → Ctx ζ ℓ 0 m → Prop}
    (hS : Sem F G E Γ) (hx : FCtx.Extends G₀ G)
    (step : ∀ {m k : Nat} (Γ₀ : Ctx ζ ℓ 0 m) (Δ : Ctx ζ ℓ m (m + k)),
      Sem F G₀ E Γ₀ → motive (Γ₀ ++ Δ)) :
    motive Γ := by
  induction hx generalizing n motive with
  | refl => exact step (k := 0) Γ .nil hS
  | @push G t hx ih =>
    have hwf := hS.ctxWF
    revert hwf
    refine hS.ctx.push_elim ?_
    intro m Γ₁ t' hΓ₁ _ hwf
    have .snoc hwf _ := hwf
    refine ih (motive := fun Γ₁ => ∀ t', motive (Γ₁.snoc t')) ⟨hS.env, hS.wf, hΓ₁, hwf⟩ ?_ t'
    intro m k Γ₀ Δ hS₀ t'
    exact step (k := k + 1) Γ₀ (Δ.snoc t') hS₀

theorem InferSpec.apply {G : FCtx} {fe ft : FExpr} {k n : Nat} {E : Env ζ}
    {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n} (h : InferSpec F ℓ G fe ft k)
    (hS : Sem F G E Γ) (hd : FExpr.Denotes E k fe e) :
    ∃ t, FExpr.Denotes E 0 ft t ∧ E[Γ] ⊢ e : t := by
  have hn := hS.size
  subst n
  exact h hS hd

theorem InferOnlySpec.apply {G : FCtx} {fe ft : FExpr} {k n : Nat} {E : Env ζ}
    {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n} (h : InferOnlySpec F ℓ G fe ft k)
    (hS : Sem F G E Γ) (hd : FExpr.Denotes E k fe e) (he : E[Γ] ⊢ e : t) :
    ∃ t', FExpr.Denotes E 0 ft t' ∧ E[Γ] ⊢ e : t' := by
  have hn := hS.size
  subst n
  exact h hS hd he

theorem InferSpec.extend {G₀ G : FCtx} {fe ft : FExpr}
    (hr : fe.fvarRange ≤ G₀.size) (hc : fe.data.looseBVarRange.toNat = 0) :
    FCtx.Extends G₀ G →
    InferSpec F ℓ G₀ fe ft →
    InferSpec F ℓ G fe ft := by
  intro hx h ζ E Γ e₀ hS hd
  revert e₀
  refine hS.prefix_elim hx ?_
  intro m k Γ₀ Δ hS₀ e₀ hd
  have ⟨_, he₀⟩ := hd.strengthenN (hS₀.size ▸ hr) hc
  have ⟨t, ht, hty⟩ := h.apply hS₀ he₀
  rw [hd.unique (he₀.wkN k)]
  exact ⟨t.wkN k, ht.wkN k, hty.wkN⟩

theorem RedSpec.extend {G₀ G : FCtx} {fe₁ fe₂ ft : FExpr}
    (hr : fe₁.fvarRange ≤ G₀.size) (hc : fe₁.data.looseBVarRange.toNat = 0)
    (hinf : InferSpec F ℓ G₀ fe₁ ft) :
    FCtx.Extends G₀ G →
    RedSpec F ℓ G₀ fe₁ fe₂ →
    RedSpec F ℓ G fe₁ fe₂ := by
  intro hx h ζ E n Γ e₁ ty hS hd hty
  have hwf := hS.ctxWF
  revert hwf e₁ ty
  refine hS.prefix_elim hx ?_
  intro m k Γ₀ Δ hS₀ e₁ ty hd hty hwf
  have ⟨_, he₀⟩ := hd.strengthenN (hS₀.size ▸ hr) hc
  have ⟨_, _, ht⟩ := hinf.apply hS₀ he₀
  have ⟨e₂, he₂, heq⟩ := h hS₀ he₀ ht
  rw [hd.unique (he₀.wkN k)] at hty ⊢
  exact ⟨e₂.wkN k, he₂.wkN k, heq.wkN.retype hS.wf hwf hty⟩

theorem DefEqSpec.extend {G₀ G : FCtx} {fe₁ fe₂ ft₁ ft₂ : FExpr}
    (hr₁ : fe₁.fvarRange ≤ G₀.size) (hr₂ : fe₂.fvarRange ≤ G₀.size)
    (hc₁ : fe₁.data.looseBVarRange.toNat = 0) (hc₂ : fe₂.data.looseBVarRange.toNat = 0)
    (hinf₁ : InferSpec F ℓ G₀ fe₁ ft₁) (hinf₂ : InferSpec F ℓ G₀ fe₂ ft₂) :
    FCtx.Extends G₀ G →
    DefEqSpec F ℓ G₀ fe₁ fe₂ →
    DefEqSpec F ℓ G fe₁ fe₂ := by
  intro hx h ζ E n Γ e₁ e₂ ty₁ ty₂ hS hd₁ hd₂ hty₁ hty₂
  clear hty₂ ty₂
  have hwf := hS.ctxWF
  revert hwf e₁ e₂ ty₁
  refine hS.prefix_elim hx ?_
  intro m k Γ₀ Δ hS₀ e₁ e₂ ty₁ hd₁ hd₂ hty₁ hwf
  have ⟨_, hu₁⟩ := hd₁.strengthenN (hS₀.size ▸ hr₁) hc₁
  have ⟨_, hu₂⟩ := hd₂.strengthenN (hS₀.size ▸ hr₂) hc₂
  have ⟨_, _, ht₁⟩ := hinf₁.apply hS₀ hu₁
  have ⟨_, _, ht₂⟩ := hinf₂.apply hS₀ hu₂
  have heq := h hS₀ hu₁ hu₂ ht₁ ht₂
  rw [hd₁.unique (hu₁.wkN k)] at hty₁ ⊢
  rw [hd₂.unique (hu₂.wkN k)]
  exact heq.wkN.retype hS.wf hwf hty₁

theorem InferSpec.fvar {G : FCtx} {i : Nat} (hi : i < G.size) :
    InferSpec F ℓ G (.fvar i) G[i] := by
  intro ζ E Γ e₀ hS hden
  rw [hden.unique (.fvar (by simpa using hi))]
  exact ⟨_, hS.ctx.get i hi, hS.ctxWF.var _⟩

theorem InferSpec.sort {G : FCtx} (l : FLevel) :
    InferSpec F ℓ G (.sort l) (.sort (.succ l)) :=
  fun {_ _ _ _} _ (.sort hl) => ⟨_, .sort (.succ hl), .sortDF⟩

theorem CheckSpec.ofInfer {G : FCtx} {fe te ft : FExpr} :
    InferSpec F ℓ G fe te →
    TypeEqSpec F ℓ G te ft →
    CheckSpec F ℓ G fe ft :=
  fun he hconv {_ _ _ _ _} hS hed {_} htd htt =>
    have ⟨_, hte, hety⟩ := he.apply hS hed
    (hconv hS hte htd hety.regular htt).conv hety

theorem CheckSpec.openBVars {G : FCtx} {k : Nat} {v ft : FExpr} (hk : k ≤ G.size) :
    CheckSpec F ℓ G (v.openBVars (G.size - k) k) (ft.openBVars (G.size - k) k) →
    CheckSpec F ℓ G v ft k := by
  intro h _ _ n _ _ hS he _ ht
  have hn := hS.size
  subst n
  exact h hS he.openBVars ht.openBVars

theorem CheckSpec.lam {G : FCtx} {k : Nat} {a b c : FExpr} (hk : k ≤ G.size) :
    CheckSpec F ℓ (G.push (a.openBVars (G.size - k) k)) b c (k + 1) →
    CheckSpec F ℓ G (.lam a b) (.forallE a c) k := by
  intro h _ _ n _ _ hS he _ ht ⟨_, hty⟩
  have hn := hS.size
  subst n
  have .lam ha hb := he
  have .forallE ha' hc := ht
  cases ha.unique ha'
  have ⟨⟨_, hd⟩, ⟨_, hcod⟩⟩ := hty.forallE_inv
  have hbody := h (hS.snoc ha.openBVars hd) hb hc ⟨_, hcod⟩
  exact .lamDF hd hcod hcod hbody hbody

theorem TypedSpec.ofCheck {G : FCtx} {fe ft : FExpr} {l : FLevel} :
    InferSpec F ℓ G ft (.sort l) →
    CheckSpec F ℓ G fe ft →
    TypedSpec F ℓ G fe ft :=
  fun htt hc {_ _ _ _ _ _} hS hed htd =>
    have ⟨_, .sort _, hty⟩ := htt.apply hS htd
    hc hS hed htd ⟨_, hty⟩

theorem InferSpec.app {G : FCtx} {f a tf t b : FExpr} :
    InferSpec F ℓ G f tf →
    ForallSpec F ℓ G tf t b →
    CheckSpec F ℓ G a t →
    InferSpec F ℓ G (.app f a) (FExpr.instAt a 0 b) :=
  fun hf hpi ha {_ _ _ _} hS (.app hfd had) =>
    have ⟨_, htf, hfty⟩ := hf hS hfd
    have ⟨_, _, ht₁, hb, hconv⟩ := hpi hS htf hfty.regular
    have hfty' := hconv.conv hfty
    have ⟨_, hty⟩ := hfty'.regular
    have hinv := hty.forallE_inv
    have haty := ha hS had ht₁ hinv.1
    ⟨_, hb.inst had, hfty'.app haty⟩

def TeleSpec (F : FEnv) (ℓ : Nat) (only : Bool) (G : FCtx) (fe ft : FExpr) (k : Nat := 0) : Prop :=
  if only then InferOnlySpec F ℓ G fe ft k else InferSpec F ℓ G fe ft k

namespace TeleSpec

variable {only : Bool} {G : FCtx} {k : Nat}

theorem iff {fe ft : FExpr} :
    TeleSpec F ℓ only G fe ft k ↔
      ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃Γ : Ctx ζ ℓ 0 G.size⦄ ⦃e : Expr ζ ℓ G.size⦄,
      Sem F G E Γ → FExpr.Denotes E k fe e →
      (only → ∃ t, E[Γ] ⊢ e : t) →
      ∃ t, FExpr.Denotes E 0 ft t ∧ E[Γ] ⊢ e : t := by
  cases only with
  | false => exact ⟨fun h {_ _ _ _} hS hd _ => h hS hd, fun h {_ _ _ _} hS hd => h hS hd nofun⟩
  | true =>
    exact ⟨fun h {_ _ _ _} hS hd he => (he rfl).elim fun _ ht => h hS hd ht,
      fun h {_ _ _ _ _} hS hd he => h hS hd fun _ => ⟨_, he⟩⟩

theorem base {fe ty : FExpr} (hk : k ≤ G.size) :
    TeleSpec F ℓ only G (fe.openBVars (G.size - k) k) ty →
    TeleSpec F ℓ only G fe ty k := by
  rw [iff, iff]
  exact fun h {_ _ _ _} hS hd => h hS hd.openBVars

theorem lam {t b ty : FExpr} {ds : List FExpr} (hk : k ≤ G.size) :
    (only = false → ∃ l, InferSpec F ℓ G (t.openBVars (G.size - k) k) (.sort l)) →
    TeleSpec F ℓ only (G.push (t.openBVars (G.size - k) k)) b
      (FExpr.mkPi (G.push (t.openBVars (G.size - k) k)).size ty ds) (k + 1) →
    TeleSpec F ℓ only G (.lam t b)
      (FExpr.mkPi G.size ty (t.openBVars (G.size - k) k :: ds)) k := by
  rw [iff, iff]
  intro htt hr ζ E Γ e hS hden he
  rw [Array.size_push] at hr
  have .lam (t' := t') htd hbd := hden
  have hd := htd.openBVars (base := G.size - k)
  have ht : E[Γ] ⊢ t' typ := by
    cases only with
    | true => exact (he rfl).choose_spec.lam_inv.choose_spec.1
    | false =>
      have ⟨_, .sort _, hts⟩ := (htt rfl).choose_spec hS hd
      exact ⟨_, hts⟩
  have ⟨_, hts⟩ := ht
  have ⟨_, htb', hbty⟩ := hr (hS.snoc hd hts) hbd fun h =>
    have ⟨_, _, hb, _⟩ := (he h).choose_spec.lam_inv
    ⟨_, hb⟩
  have ⟨_, htb''⟩ := hbty.regular
  exact ⟨_, .forallE hd htb'.abstractAt, .lamDF hts htb'' htb'' hbty hbty⟩

theorem pi {t b : FExpr} {l₁ l₂ : FLevel} (hk : k ≤ G.size) :
    TeleSpec F ℓ only G (t.openBVars (G.size - k) k) (.sort l₁) →
    TeleSpec F ℓ only (G.push (t.openBVars (G.size - k) k)) b (.sort l₂) (k + 1) →
    TeleSpec F ℓ only G (.forallE t b) (.sort (.imax l₁ l₂)) k := by
  rw [iff, iff, iff]
  intro htt hr ζ E Γ e hS hden he
  rw [Array.size_push] at hr
  have .forallE htd hbd := hden
  have hd := htd.openBVars (base := G.size - k)
  have hinv h := (he h).choose_spec.forallE_inv
  have ⟨_, .sort hl₁', hts⟩ := htt hS hd fun h => ⟨_, (hinv h).1.choose_spec⟩
  have ⟨_, .sort hl₂', hbs⟩ := hr (hS.snoc hd hts) hbd fun h => ⟨_, (hinv h).2.choose_spec⟩
  exact ⟨_, .sort (.imax hl₁' hl₂'), .forallEDF hts hbs hbs⟩

end TeleSpec

theorem CheckSpec.fixArgs {G : FCtx} {E : Env ζ} {n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hS : Sem F G E Γ) {xs : Array FExpr} {fts : Fin k → FExpr} {e : Subst ζ ℓ k n}
    (S : Subst ζ ℓ k n) (he : ArgsDenote E xs e)
    (hden : ∀ p, FExpr.Denotes E 0 (fts p) (S p))
    (hpre : ∀ p, (∀ q, q < p → E[Γ] ⊢ e q : S q) → E[Γ] ⊢ S p typ)
    (hcheck : ∀ p : Fin k, CheckSpec F ℓ G (xs[p.val]'(he.size.symm ▸ p.isLt)) (fts p)) :
    ∀ p, E[Γ] ⊢ e p : S p := by
  intro p
  induction p using WellFoundedLT.induction with
  | ind p ih => exact hcheck p hS (he.denotes p) (hden p) (hpre p ih)

theorem ForallSpec.refl {G : FCtx} (t b : FExpr) : ForallSpec F ℓ G (.forallE t b) t b :=
  fun {_ _ _ _ _} _ (.forallE ht hb) hty => ⟨_, _, ht, hb, hty.typeEq⟩

theorem InferOnlySpec.app {G : FCtx} {f a tf t b : FExpr} :
    InferOnlySpec F ℓ G f tf →
    ForallSpec F ℓ G tf t b →
    InferOnlySpec F ℓ G (.app f a) (FExpr.instAt a 0 b) :=
  fun hf hpi {_ _ _ _ _} hS (.app hfd had) he =>
    have ⟨_, _, hfty, haty, _⟩ := he.app_inv
    have ⟨_, htf, hfty'⟩ := hf hS hfd hfty
    have ⟨_, _, _, hb, hconv⟩ := hpi hS htf hfty'.regular
    have hfAB := hconv.conv hfty'
    have ⟨hdom, _⟩ := TypeEq.forallE_inj hS.wf hS.ctxWF
      (Defeq.uniqTy hS.wf hS.ctxWF hfty hfAB)
    have haA := hdom.conv haty
    ⟨_, hb.inst had, hfAB.app haA⟩

theorem InferSpec.appPending {G : FCtx} {f a t b : FExpr} {rev : List FExpr} :
    InferSpec F ℓ G f (FExpr.instManyRev rev (.forallE t b)) →
    CheckSpec F ℓ G a (FExpr.instManyRev rev t) →
    InferSpec F ℓ G (.app f a) (FExpr.instManyRev (a :: rev) b) := by
  have ⟨heq, hinst⟩ := FExpr.instManyRev_cons_forallE rev a t b
  rw [heq, ← hinst]
  exact fun hf => hf.app (ForallSpec.refl _ _)

theorem InferOnlySpec.appPending {G : FCtx} {f a t b : FExpr} {rev : List FExpr} :
    InferOnlySpec F ℓ G f (FExpr.instManyRev rev (.forallE t b)) →
    InferOnlySpec F ℓ G (.app f a) (FExpr.instManyRev (a :: rev) b) := by
  intro hf
  have ⟨heq, hinst⟩ := FExpr.instManyRev_cons_forallE rev a t b
  rw [heq] at hf
  rw [← hinst]
  exact hf.app (ForallSpec.refl _ _)

theorem TeleSpec.letPending {only : Bool} {G : FCtx} {t v b r : FExpr} {rev : List FExpr} :
    (only = false → TypedSpec F ℓ G (FExpr.instManyRev rev v) (FExpr.instManyRev rev t)) →
    TeleSpec F ℓ only G (FExpr.instManyRev (FExpr.instManyRev rev v :: rev) b) r →
    TeleSpec F ℓ only G (FExpr.instManyRev rev (.letE t v b)) r := by
  have ⟨heq, hinst⟩ := FExpr.instManyRev_letE rev t v b
  rw [heq, ← hinst, TeleSpec.iff, TeleSpec.iff]
  intro hv hr ζ E Γ e hS hd he
  have .letE (t' := t') (v' := v') htd hvd hbd := hd
  have hinv h := (he h).choose_spec.letE_inv
  have hvty : E[Γ] ⊢ v' : t' := by
    cases only with
    | false => exact hv rfl hS hvd htd
    | true => exact (hinv rfl).choose_spec.2.1
  have ⟨_, hts⟩ := hvty.regular
  have ⟨_, hr', hbty⟩ := hr hS (hbd.inst hvd) fun h => ⟨_, (hinv h).choose_spec.2.2.1⟩
  have ⟨_, hrs⟩ := hbty.regular
  exact ⟨_, hr', (Defeq.zeta hts hvty hrs hbty).left⟩

theorem InferSpec.toOnly {G : FCtx} {fe ft : FExpr} :
    InferSpec F ℓ G fe ft →
    InferOnlySpec F ℓ G fe ft :=
  fun h {_ _ _ _ _} hS hd _ => h hS hd

theorem RedSpec.ofRed {G : FCtx} {fe₁ fe₂ : FExpr} :
    FWHRedS F G.size fe₁ fe₂ →
    RedSpec F ℓ G fe₁ fe₂ := by
  intro hr _ _ _ _ _ _ hS hd he
  have hn := hS.size
  subst hn
  have ⟨_, hd₂, hred⟩ := FWHRedS.denotes hS.env hr hd
  exact ⟨_, hd₂, WHRedS.defeq hS.wf hS.ctxWF hred he⟩

theorem RedSpec.refl {G : FCtx} (fe : FExpr) : RedSpec F ℓ G fe fe :=
  fun {_ _ _ _ _ _} _ hd he => ⟨_, hd, he⟩

instance {G : FCtx} {fe₁ : FExpr} : Nonempty {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} :=
  ⟨fe₁, RedSpec.refl fe₁⟩

theorem RedSpec.trans {G : FCtx} {fe₁ fe₂ fe₃ : FExpr} :
    RedSpec F ℓ G fe₁ fe₂ →
    RedSpec F ℓ G fe₂ fe₃ →
    RedSpec F ℓ G fe₁ fe₃ := by
  intro h₁ h₂ _ _ _ _ _ _ hS hd he
  have ⟨_, hd₂, hc₁⟩ := h₁ hS hd he
  have ⟨_, hd₃, hc₂⟩ := h₂ hS hd₂ hc₁.right
  exact ⟨_, hd₃, hc₁.trans hc₂⟩

theorem RedSpec.frame {G : FCtx} {fe₁ fe₂ : FExpr} (K : FFrame) :
    RedSpec F ℓ G fe₁ fe₂ →
    RedSpec F ℓ G (K.plug fe₁) (K.plug fe₂) := by
  intro h ζ E n Γ e₁ t hS hd he
  obtain ⟨K', e₁'', rfl, hd₁, hK⟩ := FFrame.denotes hd
  have ⟨ft₁, ht₁⟩ : ∃ ft₁, E[Γ] ⊢ e₁'' : ft₁ := by
    cases K' with
    | app fa =>
      have ⟨_, _, hf, _, _⟩ := he.app_inv
      exact ⟨_, hf⟩
    | proj =>
      have ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := Defeq.proj_typed hS.wf hS.ctxWF he
      exact ⟨_, hm⟩
    | recr r s is =>
      have ⟨_, _, _, _, _, _, _, _, _, hm⟩ := Defeq.recr_typed hS.wf hS.ctxWF he
      exact ⟨_, hm⟩
    | quotLift =>
      have .quotLift _ _ _ _ _ _ ha := he.generation
      exact ⟨_, ha.right⟩
    | quotInd =>
      have .quotInd _ _ _ _ _ ha _ := he.generation
      exact ⟨_, ha.right⟩
  have ⟨e₂, hd₂, hc₀⟩ := h hS hd₁ ht₁
  exact ⟨_, hK hd₂, K'.plug_defeq hS.wf hS.ctxWF (fun hf => Defeq.retype hS.wf hS.ctxWF hc₀ hf) he⟩

theorem RedSpec.appList {G : FCtx} {fe₁ fe₂ : FExpr} (as : List FExpr) :
    RedSpec F ℓ G fe₁ fe₂ →
    RedSpec F ℓ G (FExpr.appList fe₁ as) (FExpr.appList fe₂ as) := by
  intro h
  induction as generalizing fe₁ fe₂ with
  | nil => exact h
  | cons a as ih => exact ih (h.frame (.app a))

theorem RedSpec.betaMany {G : FCtx} {f b : FExpr} {m : Nat} (as : List FExpr)
    (hm : m ≤ as.length) :
    FExpr.LamBody m f b →
    RedSpec F ℓ G (FExpr.appList f as)
      (FExpr.appList (FExpr.instMany (as.take m) b) (as.drop m)) := by
  intro h
  have hlen : (as.take m).length = m := by simp [hm]
  have hβ := FWHRedS.appList (F := F) (n := G.size) (as.drop m)
    (FWHRedS.betaMany (as := as.take m) (hlen ▸ h))
  have happ : FExpr.appList (FExpr.appList f (as.take m)) (as.drop m) = FExpr.appList f as := by
    simp [FExpr.appList, ← List.foldl_append]
  rw [happ] at hβ
  exact .ofRed hβ

theorem DefEqSpec.ofRedSpec {G : FCtx} {fe₁ fe₂ fe₃ fe₄ : FExpr} :
    RedSpec F ℓ G fe₁ fe₃ →
    RedSpec F ℓ G fe₂ fe₄ →
    DefEqSpec F ℓ G fe₃ fe₄ →
    DefEqSpec F ℓ G fe₁ fe₂ := by
  intro hr₁ hr₂ h _ _ _ _ _ _ _ _ hS hd₁ hd₂ he₁ he₂
  have ⟨_, hd₃, h₁⟩ := hr₁ hS hd₁ he₁
  have ⟨_, hd₄, h₂⟩ := hr₂ hS hd₂ he₂
  have hmid := h hS hd₃ hd₄ h₁.right h₂.right
  exact h₁.trans (hmid.trans (h₂.symm.retype hS.wf hS.ctxWF hmid.right))

theorem DefEqSpec.proj {G : FCtx} {pos s idx : Nat} {e₁ e₂ : FExpr} :
    DefEqSpec F ℓ G e₁ e₂ →
    DefEqSpec F ℓ G (.proj pos s idx e₁) (.proj pos s idx e₂) := by
  intro h _ _ _ _ _ _ _ _ hS hd₁ hd₂ he₁ he₂
  have .proj hm₁ := hd₁
  have .proj hm₂ := hd₂
  have ⟨_, _, _, _, _, _, _, _, _, ht₂, _⟩ := he₂.proj_typed hS.wf hS.ctxWF
  exact Defeq.proj_congr_defeq hS.wf hS.ctxWF he₁ fun ht₁ => h hS hm₁ hm₂ ht₁ ht₂

theorem RedSpec.arg {G : FCtx} {ff a₁ a₂ : FExpr} :
    RedSpec F ℓ G a₁ a₂ →
    RedSpec F ℓ G (.app ff a₁) (.app ff a₂) := by
  intro h _ _ _ _ _ _ hS hd he
  have .app (f' := f) hf ha := hd
  have ⟨_, _, hfty, hay, ht⟩ := he.app_inv
  have ⟨a₂', hd₂, hc⟩ := h hS ha hay
  exact ⟨.app f a₂', .app hf hd₂, ht.symm.conv (hfty.app hc)⟩

theorem RedSpec.strLit {G : FCtx} {P : StrPos} {str : String} :
    RedSpec F ℓ G (.strLit P str) (FExpr.strLitExpand P str) :=
  fun {_ _ _ _ _ _} _ hd he => ⟨_, hd.ofStrLit, he⟩

theorem RedSpec.byteArrayLit {G : FCtx} {P : ByteArrayPos} {bs : ByteArray} :
    RedSpec F ℓ G (.byteArrayLit P bs) (FExpr.byteArrayLitExpand P bs) :=
  fun {_ _ _ _ _ _} _ hd he => ⟨_, hd.ofByteArrayLit, he⟩

theorem RedSpec.projCtor {G : FCtx} {pos pos₂ s s₂ idx c : Nat} {ls₂ : Array FLevel}
    {ps₂ fds posFds : Array FExpr} {as₂ : Array (Nat × FExpr)}
    (hidx : idx < (fds ++ posFds).size) :
    RedSpec F ℓ G (.proj pos s idx (.ctor pos₂ s₂ c ls₂ ps₂ as₂ fds posFds))
      (fds ++ posFds)[idx] := by
  intro _ _ _ _ _ _ hS hd he
  have .proj hctor := hd
  have .ctor (ι := ι) (s' := t) (c' := c') _ _ _ hfs hxs _ _ _ _ _ _ _ hfd hposFds := hctor
  by_cases hlt : idx < fds.size
  · let f : Fin (ι.ctors t c').nfields := ⟨idx, hfs ▸ hlt⟩
    rw [Array.getElem_append_left hlt]
    exact ⟨_, hfd f, WHRed.proj_defeq (f := .inl f) hS.wf hS.ctxWF he⟩
  · have hle := Nat.le_of_not_gt hlt
    have hj : idx - fds.size < posFds.size := by
      rw [Array.size_append] at hidx
      omega
    let j : Fin (ι.ctors t c').nposFields := ⟨idx - fds.size, hxs ▸ hj⟩
    have hr : CtorSig.Field.index (σ := ι.ctors t c') (.inr j) = idx := by
      simpa [CtorSig.Field.index, j, ← hfs] using (Nat.add_sub_of_le hle)
    have heq := WHRed.proj_defeq (f := .inr j) hS.wf hS.ctxWF (hr.symm ▸ he)
    rw [Array.getElem_append_right hle]
    exact ⟨_, hposFds j, hr ▸ heq⟩

theorem PropSpec.irrel {G : FCtx} {fe ft : FExpr} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₁ e₂ t : Expr ζ ℓ n} (hp : PropSpec F ℓ G ft) (ht : InferOnlySpec F ℓ G fe ft)
    (hS : Sem F G E Γ) (hd : FExpr.Denotes E 0 fe e₁) :
    E[Γ] ⊢ e₁ : t →
    E[Γ] ⊢ e₂ : t →
    E[Γ] ⊢ e₁ ≡ e₂ : t := by
  intro he₁ he₂
  have ⟨_, hdt, hty⟩ := ht.apply hS hd he₁
  have hty₂ := (Defeq.uniqTy hS.wf hS.ctxWF he₁ hty).conv he₂
  exact Defeq.retype hS.wf hS.ctxWF (.proofIrrel (hp hS hdt hty.regular) hty hty₂) he₁

theorem DefEqSpec.refl {G : FCtx} (fe : FExpr) : DefEqSpec F ℓ G fe fe :=
  fun {_ _ _ _ _ _ _ _} _ hd₁ hd₂ he₁ _ =>
    hd₁.unique hd₂ ▸ he₁

theorem DefEqSpec.symm {G : FCtx} {fe₁ fe₂ : FExpr} :
    DefEqSpec F ℓ G fe₁ fe₂ →
    DefEqSpec F ℓ G fe₂ fe₁ := by
  intro h _ _ _ _ _ _ _ _ hS hd₂ hd₁ he₂ he₁
  exact (h hS hd₁ hd₂ he₁ he₂).symm.retype hS.wf hS.ctxWF he₂

theorem DefEqSpec.app {G : FCtx} {ff g fa fb : FExpr} :
    DefEqSpec F ℓ G ff g →
    DefEqSpec F ℓ G fa fb →
    DefEqSpec F ℓ G (.app ff fa) (.app g fb) := by
  intro hf ha _ _ _ _ _ _ _ _ hS hd₁ hd₂ he₁ he₂
  have .app hdf hda := hd₁
  have .app hdg hdb := hd₂
  exact EqWhenTyped.app hS.wf hS.ctxWF (fun {_ _} => hf hS hdf hdg)
    (fun {_ _} => ha hS hda hdb) he₁ he₂

theorem Sem.append {G ts : FCtx} {E : Env ζ} {n b : Nat} {Γ : Ctx ζ ℓ 0 n}
    {Δ : Ctx ζ ℓ n b} {P : Level ℓ → Prop} :
    Sem F G E Γ →
    FCtx.Denotes E ts Δ →
    E[Γ] ⊢ Δ ctx[P] →
    Sem F (G ++ ts) E (Γ ++ Δ) := fun hS hΔ hwf =>
  ⟨hS.env, hS.wf, hS.ctx.append hΔ, hwf.appendCtxWF hS.ctxWF⟩

theorem TypeEqSpec.forallE {G : FCtx} {k : Nat} {ft₁ ft₂ b₁ b₂ : FExpr}
    (hk : k ≤ G.size) :
    TypeEqSpec F ℓ G ft₁ ft₂ k →
    TypeEqSpec F ℓ (G.push (ft₁.openBVars (G.size - k) k)) b₁ b₂ (k + 1) →
    TypeEqSpec F ℓ G (.forallE ft₁ b₁) (.forallE ft₂ b₂) k := by
  intro hdom hcod ζ E n Γ t₁ t₂ hS hd₁ hd₂ ⟨_, he₁⟩ ⟨_, he₂⟩
  have hn := hS.size
  subst hn
  have .forallE hdt₁ hb₁ := hd₁
  have .forallE hdt₂ hb₂ := hd₂
  have hinv₁ := he₁.forallE_inv
  have hinv₂ := he₂.forallE_inv
  have hd := hdom hS hdt₁ hdt₂ hinv₁.1 hinv₂.1
  have ⟨_, ht₁⟩ := hinv₁.1
  have ⟨u, hcl⟩ := hinv₂.2
  have hcod₁ : IsType _ _ _ := ⟨u, hcl.snocConvTy hd.symm⟩
  exact hd.forallE_congr
    (hcod (hS.snoc hdt₁.openBVars ht₁) hb₁ hb₂ hinv₁.2 hcod₁)

theorem TypeEqSpec.toDefEq {G : FCtx} {ft₁ ft₂ b₁ b₂ : FExpr} :
    TypeEqSpec F ℓ G (.forallE ft₁ b₁) (.forallE ft₂ b₂) →
    DefEqSpec F ℓ G (.forallE ft₁ b₁) (.forallE ft₂ b₂) := by
  intro h ζ E n Γ e₁ e₂ t₁ t₂ hS hd₁ hd₂ he₁ he₂
  have .forallE hdt₁ hb₁ := hd₁
  have .forallE hdt₂ hb₂ := hd₂
  have ⟨⟨_, ht₁⟩, ⟨_, hc₁⟩⟩ := he₁.forallE_inv
  have ⟨⟨_, ht₂⟩, ⟨_, hc₂⟩⟩ := he₂.forallE_inv
  have ⟨_, hpi⟩ := (h hS (.forallE hdt₁ hb₁) (.forallE hdt₂ hb₂)
    ⟨_, .forallEDF ht₁ hc₁ hc₁⟩ ⟨_, .forallEDF ht₂ hc₂ hc₂⟩).sort_uniq hS.wf hS.ctxWF
  exact Defeq.retype hS.wf hS.ctxWF hpi he₁

inductive Lazy (F : FEnv) (ℓ : Nat) (G : FCtx) (fe₁ fe₂ : FExpr) where
  | eq (h : DefEqSpec F ℓ G fe₁ fe₂)
  | stuck (e₁ e₂ : FExpr) (h₁ : RedSpec F ℓ G fe₁ e₁) (h₂ : RedSpec F ℓ G fe₂ e₂)

def Lazy.ofRed {G : FCtx} {fe₁ fe₂ fe₃ fe₄ : FExpr}
    (hr₁ : RedSpec F ℓ G fe₁ fe₃)
    (hr₂ : RedSpec F ℓ G fe₂ fe₄) :
    Lazy F ℓ G fe₃ fe₄ →
    Lazy F ℓ G fe₁ fe₂
  | .eq h => .eq (h.ofRedSpec hr₁ hr₂)
  | .stuck e₅ e₆ h₅ h₆ => .stuck e₅ e₆ (hr₁.trans h₅) (hr₂.trans h₆)

end

end Metalean.Checker.UnsafeFast

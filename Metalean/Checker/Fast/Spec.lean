/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.LiteralTyping
public import Metalean.Checker.Fast.Coherence
public import Metalean.Checker.Fast.Quot
public import Metalean.Checker.Fast.Whnf
public import Metalean.Control.Fin
public import Metalean.Control.Guard
public import Metalean.Export.Basic
public import Metalean.Injectivity.Inversion
public import Metalean.SubjectReduction
public import Metalean.Typing.Context
public import Metalean.Typing.Inversion

import Metalean.Typing.Env
import Metalean.Typing.Structure
import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Fast

scoped instance : MonadLift Option (OptionT BaseIO) where
  monadLift x := OptionT.mk (pure x)

section

variable {ζ : Sigs} (F : FEnv) (ℓ : Nat)

structure Sem (G : FCtx) {ζ : Sigs} {ℓ : Nat} (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    Prop where
  env : FEnv.Denotes F E
  wf : EnvWF E
  ctx : FCtx.Denotes E G Γ
  ctxWF : E[Γ] ⊢ ok

def InferSpec (G : FCtx) (fe ft : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e₀ : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E k fe e₀ →
  ∃ e t : Expr ζ ℓ n, FExpr.Denotes E k fe e ∧ FExpr.Denotes E 0 ft t ∧
    E[Γ] ⊢ e : t

def InferOnlySpec (G : FCtx) (fe ft : FExpr) (k : Nat := 0) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e t : Expr ζ ℓ n⦄,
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

def CheckSpec (G : FCtx) (fe ft : FExpr) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e₀ : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 fe e₀ →
  ∃ e : Expr ζ ℓ n, FExpr.Denotes E 0 fe e ∧
    ∀ ⦃t⦄, FExpr.Denotes E 0 ft t → E[Γ] ⊢ t typ → E[Γ] ⊢ e : t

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
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e₀ t₀ : Expr ζ ℓ n⦄,
  Sem F G E Γ →
  FExpr.Denotes E 0 fe e₀ →
  FExpr.Denotes E 0 ft t₀ →
  ∃ e t : Expr ζ ℓ n, FExpr.Denotes E 0 fe e ∧ FExpr.Denotes E 0 ft t ∧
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

inductive InferEntry (G : FCtx) (fe : FExpr) where
  | checked (r : {ft : FExpr // InferSpec F ℓ G fe ft})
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

theorem Sem.nil {E : Env ζ} (hF : FEnv.Denotes F E) (hE : EnvWF E) :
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
    (hS : Sem F G E Γ) {pos s idx : Nat} {ι : IndSig} {I : FBlock ι}
    {ls : Array FLevel} {ps is : FCtx} {as : Array (Nat × FExpr)}
    {fe ft : FExpr} {e₀ e T : Expr ζ ℓ n}
    (hfe : F[pos]? = some (.inductive ι I)) (hsc : s < I.ctors.size)
    (hcc : 0 < (I.ctors[s]'hsc).size)
    (hidx : ((I.ctors[s]'hsc)[0]'hcc).projType F ⟨pos, ls, ps, as⟩ G.size s idx fe = some ft) :
    FExpr.Denotes E 0 (.proj pos s idx fe) e₀ →
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 0 (.ind pos s ls ps as is) T →
    E[Γ] ⊢ e : T →
    ∃ e' t, FExpr.Denotes E 0 (.proj pos s idx fe) e' ∧
      FExpr.Denotes E 0 ft t ∧ E[Γ] ⊢ e' : t := by
  intro hd₀ hd ht he
  cases ht with
  | @ind _ _ _ _ ι' η t _ ls' _ _ ps' _ as' is' hls hps has _ hη hs hl hp haa ha _ =>
    have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
    cases hη₀.symm.trans hη
    subst s
    let c : Fin (ι.nctors t) := ⟨0, I.rowSize t ▸ hcc⟩
    let fctor := I.ctor t c
    let a : IndArgs ζ ℓ n ι := ⟨η₀, (⟦ls' ·⟧), ps', as'⟩
    let fa : FIndArgs := ⟨pos, ls, ps, as⟩
    have hproj : fctor.projType F fa n t.val idx fe = some ft := hS.size ▸ hidx
    have hstruct : (E.get η₀).block.IsStructure E t c := by
      cases hd₀ with
      | @proj _ _ _ _ _ _ t₂ c₂ _ _ _ _ hstruct₂ hη₂ hs₂ _ _
      | @projRecursive _ _ _ _ _ _ t₂ c₂ _ _ _ _ hstruct₂ hη₂ hs₂ _ _ =>
        cases hη₂.symm.trans hη₀
        obtain rfl : t₂ = t := Fin.ext hs₂
        exact (hstruct₂.ctor_unique c).symm ▸ hstruct₂
    have haD : FIndArgs.Denotes E fa a :=
      ⟨hη₀, hls, ⟨ls', hl, rfl⟩, ⟨hps, hp⟩, has, haa, fun i => by simpa using ha i⟩
    have he' : E[Γ] ⊢ e : a.ind t is' := he
    have ⟨_, heT⟩ := he'.regular
    have ⟨hpt, hat, _⟩ := heT.ind_typed hS.wf hS.ctxWF
    have hm : E[Γ] ⊢ e : a.ind t hstruct.indices := hstruct.indices_eq (a := a) is' ▸ he
    have hc : FCtor.Denotes E fctor ((E.get η₀).block.ctors t c) := hI.ctors t c
    let fs := FExpr.projFields pos t.val fctor.ordinary.size fe
    have hf : ArgsDenote E fs (fun j => hstruct.projTerm a j e) := by
      refine ⟨by simp [fs, FExpr.projFields, hc.ordinarySize], ?_⟩
      intro j
      simpa [fs, FExpr.projFields] using FExpr.Denotes.proj hstruct hη₀ rfl rfl hd
    by_cases h : idx < fctor.ordinary.size
    · let f : Fin (ι.ctors t c).nfields := ⟨idx, hc.ordinarySize ▸ h⟩
      have hft : fctor.ordinaryFieldExpr ls ps fs ⟨idx, h⟩ = ft := by
        simpa [FCtor.projType, fa, fs, h] using hproj
      refine ⟨_, _, .proj hstruct hη₀ rfl rfl hd, ?_,
        hstruct.projTerm_hasType hS.wf (.id hS.ctxWF) f hpt hat hm⟩
      rw [← hft]
      exact hc.ordinaryFieldExpr hls hl haD.params hf f
    · let j := idx - fctor.ordinary.size
      have hj : j < fctor.recursive.size := by
        by_contra hj
        simp [FCtor.projType, guardProof, h, j, hj] at hproj
      let r : Fin (ι.ctors t c).nrecFields := ⟨j, hc.recursiveSize ▸ hj⟩
      have ⟨u, hu, ht⟩ := hc.recursiveFieldExpr hS.env haD hf r
      have hft : fctor.recursiveFieldExpr fs n F fa ⟨j, hj⟩ = some ft := by
        simpa [FCtor.projType, guardProof, fa, fs, j, h, hj] using hproj
      obtain rfl := Option.some.inj (hu.symm.trans hft)
      have hr : (ι.ctors t c).nfields + r.val = idx :=
        hc.ordinarySize ▸ Nat.add_sub_of_le (Nat.le_of_not_gt h)
      exact ⟨_, _, .projRecursive hstruct hη₀ rfl hr hd,
        ht, hstruct.projRecursive_hasType hS.wf (.id hS.ctxWF) r hpt hat hm⟩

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

theorem InferSpec.extend {G₀ G : FCtx} {fe ft : FExpr}
    (hr : fe.fvarRange ≤ G₀.size) (hc : fe.data.looseBVarRange.toNat = 0) :
    FCtx.Extends G₀ G →
    InferSpec F ℓ G₀ fe ft →
    InferSpec F ℓ G fe ft := by
  intro hx h ζ E n Γ e₀ hS hd
  revert e₀
  refine hS.prefix_elim hx ?_
  intro m k Γ₀ Δ hS₀ e₀ hd
  have ⟨_, he₀⟩ := hd.strengthenN (hS₀.size ▸ hr) hc
  have ⟨e, t, he, ht, hty⟩ := h hS₀ he₀
  exact ⟨e.wkN k, t.wkN k, he.wkN k, ht.wkN k, hty.wkN⟩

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
  have ⟨_, _, he, _, ht⟩ := hinf hS₀ he₀
  have ⟨e₂, he₂, heq⟩ := h hS₀ he ht
  have hco := FExpr.Denotes.defeq hS.wf hwf hd (he.wkN k) hty ht.wkN
  exact ⟨e₂.wkN k, he₂.wkN k, hco.trans (heq.wkN.retype hS.wf hwf hco.right)⟩

theorem DefEqSpec.extend {G₀ G : FCtx} {fe₁ fe₂ ft₁ ft₂ : FExpr}
    (hr₁ : fe₁.fvarRange ≤ G₀.size) (hr₂ : fe₂.fvarRange ≤ G₀.size)
    (hc₁ : fe₁.data.looseBVarRange.toNat = 0) (hc₂ : fe₂.data.looseBVarRange.toNat = 0)
    (hinf₁ : InferSpec F ℓ G₀ fe₁ ft₁) (hinf₂ : InferSpec F ℓ G₀ fe₂ ft₂) :
    FCtx.Extends G₀ G →
    DefEqSpec F ℓ G₀ fe₁ fe₂ →
    DefEqSpec F ℓ G fe₁ fe₂ := by
  intro hx h ζ E n Γ e₁ e₂ ty₁ ty₂ hS hd₁ hd₂ hty₁ hty₂
  have hwf := hS.ctxWF
  revert hwf e₁ e₂ ty₁ ty₂
  refine hS.prefix_elim hx ?_
  intro m k Γ₀ Δ hS₀ e₁ e₂ ty₁ ty₂ hd₁ hd₂ hty₁ hty₂ hwf
  have ⟨_, hu₁⟩ := hd₁.strengthenN (hS₀.size ▸ hr₁) hc₁
  have ⟨_, hu₂⟩ := hd₂.strengthenN (hS₀.size ▸ hr₂) hc₂
  have ⟨_, _, hv₁, _, htv₁⟩ := hinf₁ hS₀ hu₁
  have ⟨_, _, hv₂, _, htv₂⟩ := hinf₂ hS₀ hu₂
  have heq := h hS₀ hv₁ hv₂ htv₁ htv₂
  have hco₁ := FExpr.Denotes.defeq hS.wf hwf hd₁ (hv₁.wkN k) hty₁ htv₁.wkN
  have hco₂ := FExpr.Denotes.defeq hS.wf hwf hd₂ (hv₂.wkN k) hty₂ htv₂.wkN
  have hmid := heq.wkN.retype hS.wf hwf hco₁.right
  exact hco₁.trans (hmid.trans (hco₂.symm.retype hS.wf hwf hmid.right))

theorem InferSpec.fvar {G : FCtx} {i : Nat} (hi : i < G.size) :
    InferSpec F ℓ G (.fvar i) G[i] := by
  intro ζ E n Γ e₀ hS hden
  have hn := hS.size
  subst hn
  exact ⟨_, _, .fvar (by simpa using hi), hS.ctx.get i hi, hS.ctxWF.var _⟩

theorem InferSpec.sort {G : FCtx} (l : FLevel) :
    InferSpec F ℓ G (.sort l) (.sort (.succ l)) :=
  fun {_ _ _ _ _} _ (.sort hl) => ⟨_, _, .sort hl, .sort (.succ hl), .sortDF⟩

theorem CheckSpec.ofInfer {G : FCtx} {fe te ft : FExpr} :
    InferSpec F ℓ G fe te →
    TypeEqSpec F ℓ G te ft →
    CheckSpec F ℓ G fe ft :=
  fun he hconv {_ _ _ _ _} hS hed =>
    have ⟨_, _, hed', hte, hety⟩ := he hS hed
    ⟨_, hed', fun {_} htd htt => (hconv hS hte htd hety.regular htt).conv hety⟩

theorem CheckSpec.at {G : FCtx} {fe ft : FExpr} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₀ t : Expr ζ ℓ n} :
    CheckSpec F ℓ G fe ft →
    Sem F G E Γ →
    FExpr.Denotes E 0 fe e₀ →
    FExpr.Denotes E 0 ft t →
    E[Γ] ⊢ t typ →
    ∃ e, FExpr.Denotes E 0 fe e ∧ E[Γ] ⊢ e : t :=
  fun h hS hed htd htt =>
    have ⟨_, hd, ht⟩ := h hS hed
    ⟨_, hd, ht htd htt⟩

theorem TypedSpec.ofCheck {G : FCtx} {fe ft : FExpr} {l : FLevel} :
    InferSpec F ℓ G ft (.sort l) →
    CheckSpec F ℓ G fe ft →
    TypedSpec F ℓ G fe ft :=
  fun htt hc {_ _ _ _ _ _} hS hed htd =>
    have ⟨_, _, htd', .sort _, hty⟩ := htt hS htd
    have ⟨_, hed', hety⟩ := hc.at hS hed htd' ⟨_, hty⟩
    ⟨_, _, hed', htd', hety⟩

theorem InferSpec.app {G : FCtx} {f a tf t b : FExpr} :
    InferSpec F ℓ G f tf →
    ForallSpec F ℓ G tf t b →
    CheckSpec F ℓ G a t →
    InferSpec F ℓ G (.app f a) (FExpr.instAt a 0 b) :=
  fun hf hpi ha {_ _ _ _ _} hS (.app hfd had) =>
    have ⟨_, _, hfd', htf, hfty⟩ := hf hS hfd
    have ⟨_, _, ht₁, hb, hconv⟩ := hpi hS htf hfty.regular
    have hfty' := hconv.conv hfty
    have ⟨_, hty⟩ := hfty'.regular
    have hinv := hty.forallE_inv
    have ⟨_, had', haty⟩ := ha.at hS had ht₁ hinv.1
    have ⟨_, ht⟩ := hinv.1
    have ⟨_, ht'⟩ := hinv.2
    ⟨_, _, .app hfd' had', hb.inst had', .appDF ht ht' hfty' haty (ht'.inst_congr haty)⟩

theorem InferSpec.base {G : FCtx} {k : Nat} {fe ty : FExpr} (hk : k ≤ G.size) :
    InferSpec F ℓ G (fe.openBVars (G.size - k) k) ty →
    InferSpec F ℓ G fe ty k := by
  intro h ζ E n Γ e₀ hS hden
  have hn := hS.size
  subst hn
  have ⟨_, _, he, hty, hety⟩ := h hS (hden.openBVars (by omega))
  exact ⟨_, _, hden.unopenBVars (by omega) he, hty, hety⟩

theorem InferSpec.lam {G : FCtx} {k : Nat} {t b ty : FExpr} {l : FLevel}
    {ds : List FExpr} (hk : k ≤ G.size) :
    InferSpec F ℓ G (t.openBVars (G.size - k) k) (.sort l) →
    InferSpec F ℓ (G.push (t.openBVars (G.size - k) k)) b
      (FExpr.mkPi (G.push (t.openBVars (G.size - k) k)).size ty ds) (k + 1) →
    InferSpec F ℓ G (.lam t b)
      (FExpr.mkPi G.size ty (t.openBVars (G.size - k) k :: ds)) k := by
  intro htt hr ζ E n Γ e₀ hS hden
  have hn := hS.size
  subst hn
  have .lam htd hbd := hden
  have ⟨_, _, hd', .sort _, hts⟩ := htt hS (htd.openBVars (by omega))
  have ⟨_, _, hb', htb', hbty⟩ := hr (hS.snoc hd' hts) hbd
  have ⟨_, htb''⟩ := hbty.regular
  simp only [Array.size_push] at htb'
  exact ⟨_, _, .lam (htd.unopenBVars (by omega) hd') hb',
    .forallE hd' (htb'.abstractAt (by omega)), .lamDF hts htb'' htb'' hbty hbty⟩

theorem InferSpec.pi {G : FCtx} {k : Nat} {t b : FExpr} {l₁ l₂ : FLevel}
    (hk : k ≤ G.size) :
    InferSpec F ℓ G (t.openBVars (G.size - k) k) (.sort l₁) →
    InferSpec F ℓ (G.push (t.openBVars (G.size - k) k)) b (.sort l₂) (k + 1) →
    InferSpec F ℓ G (.forallE t b) (.sort (.imax l₁ l₂)) k := by
  intro htt hr ζ E n Γ e₀ hS hden
  have hn := hS.size
  subst hn
  have .forallE htd hbd := hden
  have ⟨_, _, hd', .sort hl₁', hts⟩ := htt hS (htd.openBVars (by omega))
  have ⟨_, _, hb', .sort hl₂', hbs⟩ := hr (hS.snoc hd' hts) hbd
  exact ⟨_, _, .forallE (htd.unopenBVars (by omega) hd') hb', .sort (.imax hl₁' hl₂'),
    .forallEDF hts hbs hbs⟩

theorem CheckSpec.fixArgs {G : FCtx} {E : Env ζ} {n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hS : Sem F G E Γ) {xs : Array FExpr} {fts : Fin k → FExpr} {e₀ : Subst ζ ℓ k n}
    (S : Subst ζ ℓ k n → Subst ζ ℓ k n) (he₀ : ArgsDenote E xs e₀)
    (hden : ∀ e, ArgsDenote E xs e → ∀ p, FExpr.Denotes E 0 (fts p) (S e p))
    (hpre : ∀ e (p : Fin k),
      (∀ q : Fin k, q < p → E[Γ] ⊢ e q : S e q) → E[Γ] ⊢ S e p typ)
    (hcheck : ∀ p : Fin k, CheckSpec F ℓ G (xs[p.val]'(he₀.size.symm ▸ p.isLt)) (fts p)) :
    ∃ e, ArgsDenote E xs e ∧ ∀ p, E[Γ] ⊢ e p : S e p := by
  choose e hde hty using fun p => hcheck p hS (he₀.denotes p)
  have hd : ArgsDenote E xs e := ⟨he₀.size, hde⟩
  refine ⟨e, hd, ?_⟩
  intro p
  induction p using WellFoundedLT.induction with
  | ind p ih => exact hty p (hden e hd p) (hpre e p ih)

theorem TypedSpec.at {G : FCtx} {fe ft : FExpr} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₀ T : Expr ζ ℓ n} :
    TypedSpec F ℓ G fe ft →
    Sem F G E Γ →
    FExpr.Denotes E 0 fe e₀ →
    FExpr.Denotes E 0 ft T →
    E[Γ] ⊢ T typ →
    ∃ e, FExpr.Denotes E 0 fe e ∧ E[Γ] ⊢ e : T := by
  intro h hS he₀ hT ⟨_, hTty⟩
  have ⟨_, _, hd, htd, hty⟩ := h hS he₀ hT
  have ⟨_, htty⟩ := hty.regular
  exact ⟨_, hd, (TypeEq.ofDefEq (FExpr.Denotes.defeq hS.wf hS.ctxWF htd hT htty hTty)).conv hty⟩

theorem ForallSpec.refl {G : FCtx} (t b : FExpr) : ForallSpec F ℓ G (.forallE t b) t b :=
  fun {_ _ _ _ _} _ (.forallE ht hb) hty => ⟨_, _, ht, hb, hty.typeEq⟩

theorem InferOnlySpec.app {G : FCtx} {f a tf t b : FExpr} :
    InferOnlySpec F ℓ G f tf →
    ForallSpec F ℓ G tf t b →
    InferOnlySpec F ℓ G (.app f a) (FExpr.instAt a 0 b) :=
  fun hf hpi {_ _ _ _ _ _} hS (.app hfd had) he =>
    have ⟨_, _, hfty, haty, _⟩ := he.app_inv
    have ⟨_, htf, hfty'⟩ := hf hS hfd hfty
    have ⟨_, _, _, hb, hconv⟩ := hpi hS htf hfty'.regular
    have hfAB := hconv.conv hfty'
    have ⟨hdom, _⟩ := TypeEq.forallE_inj hS.wf hS.ctxWF
      (Defeq.uniqTy hS.wf hS.ctxWF hfty hfAB)
    have haA := hdom.conv haty
    have ⟨_, hty⟩ := hfAB.regular
    have hinv := hty.forallE_inv
    have ⟨_, ht⟩ := hinv.1
    have ⟨_, ht'⟩ := hinv.2
    ⟨_, hb.inst had, .appDF ht ht' hfAB haA (ht'.inst_congr haA)⟩

theorem InferOnlySpec.appPending {G : FCtx} {f a t b : FExpr} {rev : List FExpr} :
    InferOnlySpec F ℓ G f (FExpr.instManyRev rev (.forallE t b)) →
    InferOnlySpec F ℓ G (.app f a) (FExpr.instManyRev (a :: rev) b) := by
  intro hf
  have ⟨t', heq, hinst⟩ := FExpr.instManyRev_cons_forallE rev a t b
  rw [heq] at hf
  rw [← hinst]
  exact hf.app (ForallSpec.refl _ _)

theorem InferOnlySpec.letE {G : FCtx} {t v b r : FExpr} :
    InferOnlySpec F ℓ G (FExpr.instAt v 0 b) r →
    InferOnlySpec F ℓ G (.letE t v b) r :=
  fun hr {_ _ _ _ _ _} hS (.letE _ hvd hbd) he =>
    have ⟨_, ⟨_, hts⟩, hvty, hbody, _⟩ := he.letE_inv
    have ⟨_, hr', hbty⟩ := hr hS (hbd.inst hvd) hbody
    have ⟨_, hrs⟩ := hbty.regular
    ⟨_, hr', (Defeq.zeta hts hvty hrs hbty).left⟩

theorem InferOnlySpec.letPending {G : FCtx} {t v b r : FExpr} {rev : List FExpr} :
    InferOnlySpec F ℓ G (FExpr.instManyRev (FExpr.instManyRev rev v :: rev) b) r →
    InferOnlySpec F ℓ G (FExpr.instManyRev rev (.letE t v b)) r := by
  intro hr
  have ⟨heq, hinst⟩ := FExpr.instManyRev_letE rev t v b
  rw [heq]
  rw [← hinst] at hr
  exact InferOnlySpec.letE hr

theorem InferSpec.toOnly {G : FCtx} {fe ft : FExpr} :
    InferSpec F ℓ G fe ft →
    InferOnlySpec F ℓ G fe ft :=
  fun h {_ _ _ _ _ _} hS hd he =>
    have ⟨_, _, hd', htd, hty⟩ := h hS hd
    ⟨_, htd, (FExpr.Denotes.defeq hS.wf hS.ctxWF hd' hd hty he).right⟩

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
  exact ⟨_, hK hd₂, K'.plug_defeq (fun hf => Defeq.retype hS.wf hS.ctxWF hc₀ hf) he⟩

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
  cases hd₁ with
  | @proj _ _ _ _ _ _ s₁ c₁ f₁ a₁ _ _ hstruct₁ hη₁ hs₁ hf₁ hed₁ =>
    cases a₁
    cases hd₂ with
    | @proj _ _ _ _ _ _ s₂ c₂ f₂ a₂ _ _ hstruct₂ hη₂ hs₂ hf₂ hed₂ =>
      cases a₂
      cases hη₂.symm.trans hη₁
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      exact hstruct₁.projTerm_congr_defeq hstruct₂ rfl f₁ f₂
        (hf₁.trans hf₂.symm) hS.wf hS.ctxWF he₁ he₂ fun ht₁ ht₂ => h hS hed₁ hed₂ ht₁ ht₂
    | @projRecursive _ _ _ _ _ _ s₂ c₂ j₂ a₂ _ _ _ hη₂ hs₂ hj₂ _ =>
      cases a₂
      cases hη₂.symm.trans hη₁
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      obtain rfl := hstruct₁.ctor_unique c₂
      have := f₁.isLt
      omega
  | @projRecursive _ _ _ _ _ _ s₁ c₁ j₁ a₁ _ _ hstruct₁ hη₁ hs₁ hj₁ hed₁ =>
    cases a₁
    cases hd₂ with
    | @proj _ _ _ _ _ _ s₂ c₂ f₂ a₂ _ _ _ hη₂ hs₂ hf₂ _ =>
      cases a₂
      cases hη₂.symm.trans hη₁
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      obtain rfl := hstruct₁.ctor_unique c₂
      have := f₂.isLt
      omega
    | @projRecursive _ _ _ _ _ _ s₂ c₂ j₂ a₂ _ _ hstruct₂ hη₂ hs₂ hj₂ hed₂ =>
      cases a₂
      cases hη₂.symm.trans hη₁
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      obtain rfl := hstruct₁.ctor_unique c₂
      exact hstruct₁.projRecursive_congr_defeq hstruct₂ rfl j₁ j₂
        (by omega) hS.wf hS.ctxWF he₁ he₂ fun ht₁ ht₂ => h hS hed₁ hed₂ ht₁ ht₂

theorem RedSpec.arg {G : FCtx} {ff a₁ a₂ : FExpr} :
    RedSpec F ℓ G a₁ a₂ →
    RedSpec F ℓ G (.app ff a₁) (.app ff a₂) := by
  intro h _ _ _ _ _ _ hS hd he
  have .app (f' := f) hf ha := hd
  have ⟨_, _, hfty, hay, ht⟩ := he.app_inv
  have ⟨_, hπ⟩ := hfty.regular
  have ⟨⟨_, ht₁⟩, ⟨_, ht₂⟩⟩ := hπ.forallE_inv
  have ⟨a₂', hd₂, hc⟩ := h hS ha hay
  exact ⟨.app f a₂', .app hf hd₂,
    ht.symm.conv (.appDF ht₁ ht₂ hfty hc (ht₂.inst_congr hc))⟩

theorem RedSpec.strLit {G : FCtx} {P : StrPos} {str : String} :
    RedSpec F ℓ G (.strLit P str) (FExpr.strLitExpand P str) :=
  fun {_ _ _ _ _ _} _ hd he => ⟨_, hd.ofStrLit, he⟩

theorem RedSpec.projCtor {G : FCtx} {pos pos₂ s s₂ idx c : Nat} {ls₂ : Array FLevel}
    {ps₂ fds recFds : Array FExpr} {as₂ : Array (Nat × FExpr)}
    (hpos : pos₂ = pos) (hs : s₂ = s) (hidx : idx < (fds ++ recFds).size) :
    RedSpec F ℓ G (.proj pos s idx (.ctor pos₂ s₂ c ls₂ ps₂ as₂ fds recFds))
      (fds ++ recFds)[idx] := by
  subst pos₂ s₂
  intro _ _ _ _ _ _ hS hd he
  cases hd with
  | @proj _ _ _ _ _ _ s₁ c₁ f _ _ _ hstruct hη hs₁ hf hctor =>
    have .ctor (c' := c₂) _ _ _ hfs _ hη₂ hs₂ _ _ _ _ _ hfd _ := hctor
    cases hη₂.symm.trans hη
    obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
    obtain rfl := hstruct.ctor_unique c₂
    subst idx
    have hlt : f.val < fds.size := hfs.symm ▸ f.isLt
    rw [Array.getElem_append_left hlt]
    exact ⟨_, hfd f, hstruct.projTerm_ctor_defeq f hS.wf hS.ctxWF he⟩
  | @projRecursive _ _ _ _ _ _ s₁ c₁ j _ _ _ hstruct hη hs₁ hj hctor =>
    have .ctor (c' := c₂) _ _ _ hfs _ hη₂ hs₂ _ _ _ _ _ _ hrec := hctor
    cases hη₂.symm.trans hη
    obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
    obtain rfl := hstruct.ctor_unique c₂
    have hle : fds.size ≤ idx := by omega
    have hj' : idx - fds.size = j.val := by omega
    rw [Array.getElem_append_right hle]
    exact ⟨_, by simpa [hj'] using hrec j, hstruct.projRecursive_ctor_defeq j hS.wf hS.ctxWF he⟩

theorem PropSpec.irrel {G : FCtx} {fe ft : FExpr} {E : Env ζ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₁ e₂ t : Expr ζ ℓ n} (hp : PropSpec F ℓ G ft) (ht : InferOnlySpec F ℓ G fe ft)
    (hS : Sem F G E Γ) (hd : FExpr.Denotes E 0 fe e₁) :
    E[Γ] ⊢ e₁ : t →
    E[Γ] ⊢ e₂ : t →
    E[Γ] ⊢ e₁ ≡ e₂ : t := by
  intro he₁ he₂
  have ⟨_, hdt, hty⟩ := ht hS hd he₁
  have hty₂ := (Defeq.uniqTy hS.wf hS.ctxWF he₁ hty).conv he₂
  exact Defeq.retype hS.wf hS.ctxWF (.proofIrrel (hp hS hdt hty.regular) hty hty₂) he₁

theorem DefEqSpec.refl {G : FCtx} (fe : FExpr) : DefEqSpec F ℓ G fe fe :=
  fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ =>
    FExpr.Denotes.defeq hS.wf hS.ctxWF hd₁ hd₂ he₁ he₂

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
    TeleWF E P Γ Δ →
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
    (hcod (hS.snoc (hdt₁.openBVars (by omega)) ht₁) hb₁ hb₂ hinv₁.2 hcod₁)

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

end Metalean.Checker.Fast

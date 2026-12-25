/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Interpret
public import Metalean.Syntax.Reduction

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open Relation

variable (F : FEnv) (n : Nat)

inductive FFrame where
  | app (a : FExpr)
  | recr (r : FEliminator) (s : Nat) (is : FCtx)
  | quotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h : FExpr)
  | quotInd (pos : Nat) (l : FLevel) (α r β f : FExpr)
  | proj (pos s idx : Nat)

def FFrame.plug (e : FExpr) : FFrame → FExpr
  | .app a => .app e a
  | .recr r s is => r.apply s is e
  | .quotLift pos l₁ l₂ α r β f h => .quotLift pos l₁ l₂ α r β f h e
  | .quotInd pos l α r β f => .quotInd pos l α r β f e
  | .proj pos s idx => .proj pos s idx e

judgement FWHRed : FExpr → FExpr → Prop where

  FWHRed e₁ e₂
  ──────────────────── frame {e₁ e₂ : FExpr} (K : FFrame)
  FWHRed (K.plug e₁) (K.plug e₂)

  ──────────────────── beta (t b a : FExpr)
  FWHRed (.app (.lam t b) a) (FExpr.instAt a 0 b)

  ──────────────────── zeta (t v b : FExpr)
  FWHRed (.letE t v b) (FExpr.instAt v 0 b)

  F[pos]? = some (.def nlevels t v)
  ls.size = nlevels
  ──────────────────── delta {pos nlevels : Nat} {t v : FExpr} {ls : Array FLevel}
  FWHRed (.const pos ls) v{ls}

  pos₂ = pos₁
  ──────────────────── quotIota {pos₁ pos₂ : Nat} {l₁ l₂ l₃ : FLevel} {α₁ r₁ β f h α₂ r₂ a : FExpr}
  FWHRed (.quotLift pos₁ l₁ l₂ α₁ r₁ β f h (.quotMk pos₂ l₃ α₂ r₂ a)) (.app f a)

  pos₂ = pos₁
  ──────────────────── quotIndIota {pos₁ pos₂ : Nat} {l₁ l₂ : FLevel} {α₁ r₁ β f α₂ r₂ a : FExpr}
  FWHRed (.quotInd pos₁ l₁ α₁ r₁ β f (.quotMk pos₂ l₂ α₂ r₂ a)) (.app f a)

  F[r.args.pos]? = some (.inductive ι I)
  pos = r.args.pos
  s₂ = s
  I.iotaRhs F r n ⟨s, hs⟩ ⟨c, hc⟩ fds posFds = some rhs
  ──────────────────── iota {r : FEliminator} {pos s s₂ c : Nat} {ι : IndSig} {I : FInductive ι}
    {ls : Array FLevel} {ps is fds posFds : FCtx} {as : Array (Nat × FExpr)} {rhs : FExpr}
    (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩)
  FWHRed (r.apply s is (.ctor pos s₂ c ls ps as fds posFds)) rhs

  ──────── natLitZero {p : Nat}
  FWHRed (.natLit p 0) (.ctor p 0 0 #[] #[] #[] #[] #[])

  ──────── natLitSucc {p num : Nat}
  FWHRed (.natLit p (num + 1)) (.ctor p 0 1 #[] #[] #[] #[] #[.natLit p num])

abbrev FWHRedS : FExpr → FExpr → Prop := ReflTransGen (FWHRed F n)

variable {F n} {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

theorem FFrame.denotes {K : FFrame} {e₁ e₂ : FExpr} {e₁' : Expr ζ ℓ n} :
    FExpr.Denotes E 0 (K.plug e₁) e₁' →
    ∃ (K' : Frame ζ ℓ n) (e₁'' : Expr ζ ℓ n), e₁' = K'.plug e₁'' ∧ FExpr.Denotes E 0 e₁ e₁'' ∧
      ∀ {e₂' : Expr ζ ℓ n},
      FExpr.Denotes E 0 e₂ e₂' → FExpr.Denotes E 0 (K.plug e₂) (K'.plug e₂') := by
  intro h
  cases K with
  | app a =>
    have .app hf ha := h
    exact ⟨.app _, _, by rfl, hf, fun h₂ => .app h₂ ha⟩
  | recr r s is =>
    change FExpr.Denotes E 0 (r.apply s is e₁) e₁' at h
    unfold FEliminator.apply at h
    cases h with
    | recr hls hps has hvs hpreds hsecs his hη hs hl hu hp ha hinput hv hP hpred
        hh hsec hm hc hq hi hmaj =>
      exact ⟨.recr ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩ _ _, _, rfl, hmaj,
        fun h₂ => .recr hls hps has hvs hpreds hsecs his hη hs hl hu hp ha hinput
          hv hP hpred hh hsec hm hc hq hi h₂⟩
  | quotLift pos l₁ l₂ α r β f g =>
    have .quotLift hη hl₁ hl₂ hα hr hβ hf hg ha := h
    exact ⟨.quotLift _ _ _ _ _ _ _ _, _, by rfl, ha,
      fun h₂ => .quotLift hη hl₁ hl₂ hα hr hβ hf hg h₂⟩
  | quotInd pos l α r β f =>
    have .quotInd hη hl hα hr hβ hf ha := h
    exact ⟨.quotInd _ _ _ _ _ _, _, by rfl, ha, fun h₂ => .quotInd hη hl hα hr hβ hf h₂⟩
  | proj _ _ idx =>
    have .proj hmaj := h
    exact ⟨.proj idx, _, rfl, hmaj, fun h₂ => .proj h₂⟩

theorem FWHRed.denotes {e₁ e₂ : FExpr} {e₁' : Expr ζ ℓ n} :
    FEnv.Denotes F E →
    FWHRed F n e₁ e₂ →
    FExpr.Denotes E 0 e₁ e₁' →
    ∃ e₂', FExpr.Denotes E 0 e₂ e₂' ∧ E ⊢ e₁' ⤳* e₂' := by
  intro hE hred he
  induction hred generalizing e₁' with
  | frame K _ ih =>
    obtain ⟨K', e₁'', rfl, he₁, hK⟩ := FFrame.denotes he
    have ⟨e₂', he₂, hr⟩ := ih he₁
    exact ⟨_, hK he₂, hr.lift K'.plug fun _ _ => .frame K'⟩
  | beta =>
    have .app hf ha := he
    have .lam _ hb := hf
    exact ⟨_, hb.inst ha, .single .beta⟩
  | zeta =>
    have .letE _ hv hb := he
    exact ⟨_, hb.inst hv, .single .zeta⟩
  | @delta pos nlevels t v ls hfe hsize =>
    have .const hls hη hls' := he
    have ⟨η₀, hη₀, hden⟩ := hE.get hfe
    cases hη.symm.trans hη₀
    generalize hentry : E.get η₀ = entry at hden
    have .«def» _ hv := hden
    have hentry' : E.get (sig := .const .def nlevels) η₀ = .def _ _ := hentry
    refine ⟨_, ?_, .single .delta⟩
    rw [hentry']
    exact (hv.instL hls hls').wkClosed _
  | quotIota hpos =>
    subst hpos
    have .quotLift hη _ _ _ _ _ hf _ ha := he
    have .quotMk hη₂ _ _ _ ha := ha
    cases hη.symm.trans hη₂
    exact ⟨_, .app hf ha, .single .quotIota⟩
  | quotIndIota hpos =>
    subst hpos
    have .quotInd hη _ _ _ _ hf ha := he
    have .quotMk hη₂ _ _ _ ha := ha
    cases hη.symm.trans hη₂
    exact ⟨_, .app hf ha, .single .quotIndIota⟩
  | @iota fr pos s s₂ c ι I _ _ _ _ _ _ _ hs hc hfe hp hs₂ hstep =>
    subst pos s₂
    obtain ⟨κ, r, ms, cs, t, is, maj, ht, rfl, hr, hi, hmaj⟩ := he.recr_inv
    have ⟨J, hJ, hI⟩ := hE.block hr.args.head
    cases hJ.symm.trans hfe
    obtain rfl : t = ⟨s, hs⟩ := Fin.ext ht
    cases hmaj with
    | @ctor _ _ _ _ _ _ η t' c' _ _ _ _ _ _ _ _ _ _
        _ _ _ hf hx hη ht' hc' _ _ _ _ hfd hxd =>
      cases hr.args.head.symm.trans hη
      obtain rfl : t' = ⟨s, hs⟩ := Fin.ext ht'
      obtain rfl : c' = ⟨c, hc⟩ := Fin.ext hc'
      have ⟨rhs, hh, hd⟩ := hr.iotaRhs ⟨s, hs⟩ ⟨c, hc⟩ hE hI ⟨hf, hfd⟩ ⟨hx, hxd⟩
      obtain rfl := Option.some.inj (hstep.symm.trans hh)
      exact ⟨_, hd, .single .iota⟩
  | natLitZero =>
    have .natLit hη := he
    exact ⟨_, FExpr.Denotes.zero hη, .refl⟩
  | natLitSucc =>
    have .natLit hη := he
    exact ⟨_, FExpr.Denotes.succLit hη, .refl⟩

theorem FWHRedS.denotes {e₁ e₂ : FExpr} {e₁' : Expr ζ ℓ n} :
    FEnv.Denotes F E →
    FWHRedS F n e₁ e₂ →
    FExpr.Denotes E 0 e₁ e₁' →
    ∃ e₂', FExpr.Denotes E 0 e₂ e₂' ∧ E ⊢ e₁' ⤳* e₂' := by
  intro hE hred he
  induction hred with
  | refl => exact ⟨_, he, .refl⟩
  | tail _ hstep ih =>
    have ⟨_, he₂, hr₁⟩ := ih
    have ⟨_, he₃, hr₂⟩ := hstep.denotes hE he₂
    exact ⟨_, he₃, hr₁.trans hr₂⟩

theorem FWHRedS.frame {e₁ e₂ : FExpr} (K : FFrame) :
    FWHRedS F n e₁ e₂ →
    FWHRedS F n (K.plug e₁) (K.plug e₂) :=
  fun h => h.lift K.plug fun _ _ => .frame K

theorem FWHRedS.appList {e₁ e₂ : FExpr} (as : List FExpr) :
    FWHRedS F n e₁ e₂ →
    FWHRedS F n (FExpr.appList e₁ as) (FExpr.appList e₂ as) := by
  intro h
  induction as generalizing e₁ e₂ with
  | nil => exact h
  | cons a as ih => exact ih (h.frame (.app a))

theorem FWHRedS.betaMany {as : List FExpr} {f b : FExpr} :
    FExpr.LamBody as.length f b →
    FWHRedS F n (FExpr.appList f as) (FExpr.instMany as b) := by
  intro h
  induction as generalizing f b with
  | nil =>
    cases h
    exact .refl
  | cons a as ih =>
    cases h with
    | @succ _ t f' _ h' =>
      have hstep : FWHRedS F n (FExpr.appList (.app (.lam t f') a) as)
          (FExpr.appList (FExpr.instAt a 0 f') as) :=
        FWHRedS.appList as (.single (.beta t f' a))
      have hrest := ih (h'.instAt a 0)
      rw [Nat.zero_add] at hrest
      exact hstep.trans hrest

instance {e₁ : FExpr} : Nonempty {e₂ : FExpr // FWHRedS F n e₁ e₂} :=
  ⟨e₁, .refl⟩

variable (F n)

theorem FExpr.LamBody.snoc {n : Nat} {f t b : FExpr} (h : LamBody n f (.lam t b)) :
    LamBody (n + 1) f b := by
  induction n generalizing f with
  | zero => cases h; exact .succ .zero
  | succ n ih => cases h with | succ h => exact .succ (ih h)

def betaSpine (f : FExpr) (args : List FExpr) :
    {e : FExpr // FWHRedS F n (FExpr.appList f args) e} :=
  go f [] args .zero
where
  go (b : FExpr) (rev as : List FExpr) (h : FExpr.LamBody rev.length f b) :
      {e : FExpr // FWHRedS F n (FExpr.appList f (rev.reverse ++ as)) e} :=
    match b, as with
    | .lam _ b, a :: as => by
      simpa using
        go b (a :: rev) as h.snoc
    | b, as => ⟨FExpr.appList (FExpr.instManyRev rev b) as, by
        have hb : FExpr.LamBody rev.reverse.length f b := by simpa using h
        simpa [FExpr.appList, FExpr.instManyRev] using
          FWHRedS.appList as (FWHRedS.betaMany (F := F) (n := n) hb)⟩

def litToCtor : (maj : FExpr) → {maj₂ : FExpr // FWHRedS F n maj maj₂}
  | .natLit _ 0 => ⟨_, .single .natLitZero⟩
  | .natLit _ (_ + 1) => ⟨_, .single .natLitSucc⟩
  | maj => ⟨maj, .refl⟩

def iotaStep (r : FEliminator) (s : Nat) (is : FCtx) :
    (maj : FExpr) → Option {e : FExpr // FWHRed F n (r.apply s is maj) e}
  | .ctor pos s₂ c _ _ _ fds posFds =>
    match hfe : F[r.args.pos]? with
    | some (.inductive ι I) => do
      let ⟨hp⟩ ← guardProof (pos = r.args.pos)
      let ⟨hs₂⟩ ← guardProof (s₂ = s)
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨hc⟩ ← guardProof (c < ι.nctors ⟨s, hs⟩)
      match h : I.iotaRhs F r n ⟨s, hs⟩ ⟨c, hc⟩ fds posFds with
      | none => none
      | some e => pure ⟨e, .iota hs hc hfe hp hs₂ h⟩
    | _ => none
  | _ => none

end Metalean.Checker.UnsafeFast

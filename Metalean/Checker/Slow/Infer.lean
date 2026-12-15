/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Whnf
public import Metalean.Checker.Slow.Conversion
public import Metalean.Checker.Slow.Eta
public import Metalean.Syntax.Expr.Zeta
public import Metalean.Control
public import Metalean.Typing.Substitution
public import Metalean.Typing.Telescope
public import Metalean.Injectivity
public import Metalean.SubjectReduction
public import Metalean.Unique
import Metalean.Typing.Env
import Metalean.Typing.Inversion
import Metalean.Typing.Structure
import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Slow

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

def etaStruct (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (e₁ : Expr ζ ℓ n) (he : E[Γ] ⊢ e₁ : .ind η s ls ps is) :
    Except Failure {e₂ : Expr ζ ℓ n // E[Γ] ⊢ e₁ ≡ e₂ : .ind η s ls ps is} := do
  if e₁ matches .ctor .. then throw (.reject .notDefEq)
  let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .notDefEq)
  let c : Fin (ι.nctors s) := ⟨0, by omega⟩
  let ⟨hs⟩ ← guardProofOr ((E.get η).block.IsStructure s c) (.reject .notDefEq)
  pure ⟨hs.rebuildTerm η ls ps e₁,
    have ⟨_, hind⟩ := he.regular
    structure_eta hs hE hΓ (Defeq.ind_typed hE hind).1 he⟩

def etaStep (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
    (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is) :
    Conversion {e // ∀ {t}, E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t →
      E[Γ] ⊢ .recr η s ls l ps ms mins is maj ≡ e : t} := do
  let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .notDefEq)
  let c : Fin (ι.nctors s) := ⟨0, by omega⟩
  let ⟨hs⟩ ← guardProofOr ((E.get η).block.IsStructure s c) (.reject .notDefEq)
  let e := Expr.recr η s ls l ps ms mins is maj
  if ∃ f, (e.decEq? (hs.projTerm η ls ps f maj)).isOk = true then
    throw (.reject .notDefEq)
  pure ⟨.recr η s ls l ps ms mins is (hs.rebuildTerm η ls ps maj), by
    have ⟨_, hind⟩ := hmaj.regular
    have hη := structure_eta hs hE hΓ (Defeq.ind_typed hE hind).1 hmaj
    exact fun {_} h => (Frame.recr η s ls l ps ms mins is).plug_defeq (hη.retype hE hΓ) h⟩

set_option linter.longDeclaration.maxLines 600 in
mutual

def whnfType {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t₁ typ) :
    Conversion {t₂ : Expr ζ ℓ n // E[Γ] ⊢ t₁ ≡ t₂ typ} := do
  let ⟨t₂, hred⟩ ← whnf hE hΓ t₁ (have ⟨_, htu⟩ := ht; ⟨_, htu⟩)
  pure ⟨t₂, have ⟨_, htu⟩ := ht; .ofDefEq (hred htu)⟩
partial_fixpoint

def ensureSort {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (hty : E[Γ] ⊢ e : t) :
    Conversion {l : Level ℓ // E[Γ] ⊢ e : .sort l} := do
  let ⟨.sort l, hred⟩ ← whnfType hE hΓ t hty.regular | throw (.reject .notSort)
  pure ⟨l, hred.conv hty⟩
partial_fixpoint

def ensureForall {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (hty : E[Γ] ⊢ e : t) :
    Conversion ((t₁ : Expr ζ ℓ n) × {t' : Expr ζ ℓ (n + 1) //
      E[Γ] ⊢ e : .forallE t₁ t'}) := do
  let ⟨.forallE t₁ t', hred⟩ ← whnfType hE hΓ t hty.regular | throw (.reject .notForall)
  pure ⟨t₁, t', hred.conv hty⟩
partial_fixpoint

def inferTyped (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) →
    Conversion {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | .var v => fun _ => pure ⟨Γ.get v, hΓ.var v⟩
  | .sort l => fun _ => pure ⟨.sort (.succ l), .sortDF⟩
  | .const η ls => fun _ =>
    pure ⟨(E.get η).constType{ls}.wkClosed,
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      .constDF htype⟩
  | .ind η _ ls _ _ => fun he =>
    pure ⟨.sort (E.get η).block.level{ls}, have ⟨_, h⟩ := he; h.ind_result.conv h⟩
  | .ctor η s c ls ps fds _ => fun he =>
    pure ⟨.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds),
      have ⟨_, h⟩ := he; h.ctor_result.conv h⟩
  | .recr _ s _ _ _ ms _ is maj => fun he =>
    pure ⟨Inductive.motiveResult (ms s) is maj, have ⟨_, h⟩ := he; h.recr_result.conv h⟩
  | .quot _ l _ _ => fun he =>
    pure ⟨.sort (.max .one l), have ⟨_, h⟩ := he; h.quot_inv.conv h⟩
  | .quotMk η l α r _ => fun he =>
    pure ⟨.quot η l α r, have ⟨_, h⟩ := he; h.quotMk_inv.conv h⟩
  | .quotLift _ _ _ _ _ β _ _ _ => fun he => pure ⟨β, have ⟨_, h⟩ := he; h.quotLift_inv.conv h⟩
  | .quotInd _ _ _ _ β _ a => fun he =>
    pure ⟨.app β a, have ⟨_, h⟩ := he; h.quotInd_inv.conv h⟩
  | .app f a => fun he => do
    let ⟨_, hf⟩ ← inferTyped hE hΓ f
      (have ⟨_, h⟩ := he; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    let ⟨_, t', hpi⟩ ← ensureForall hE hΓ hf
    pure ⟨t'.inst a, by
      have ⟨_, h⟩ := he
      have ⟨_, _, hf', ha, ht⟩ := h.app_inv
      have ⟨_, hc, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' hpi)
      exact (ht.trans (hc.inst_congr₂ ha)).conv h⟩
  | .lam t b => fun he => do
    have ht : E[Γ] ⊢ t typ :=
      have ⟨_, h⟩ := he
      have ⟨_, ht, _⟩ := h.lam_inv
      ht
    let ⟨tb, hb⟩ ← inferTyped hE (hΓ.snoc ht) b
      (have ⟨_, h⟩ := he; have ⟨_, _, hb, _⟩ := h.lam_inv; ⟨_, hb⟩)
    pure ⟨.forallE t tb, by
      have ⟨_, ht⟩ := ht
      have ⟨_, htb⟩ := hb.regular
      exact .lamDF ht htb htb hb hb⟩
  | .forallE t t' => fun he => do
    let ⟨l, ht⟩ ← sortOf hE hΓ t
      (have ⟨_, h⟩ := he; have ⟨_, _, ht, _⟩ := h.forallE_ty_inv; ⟨_, ht⟩)
    let ⟨l₁, ht'⟩ ← sortOf hE (hΓ.snoc ⟨l, ht⟩) t'
      (have ⟨_, h⟩ := he; have ⟨_, _, _, ht', _⟩ := h.forallE_ty_inv; ⟨_, ht'⟩)
    pure ⟨.sort (.imax l l₁), .forallEDF ht ht' ht'⟩
  | .letE _ v b => fun he => do
    let ⟨r, hb⟩ ← inferTyped hE hΓ (b.inst v)
      (have ⟨_, h⟩ := he; have ⟨_, _, _, hb, _⟩ := h.letE_inv; ⟨_, hb⟩)
    pure ⟨r, by
      have ⟨_, h⟩ := he
      have ⟨_, ⟨_, ht⟩, hv, _, _⟩ := h.letE_inv
      have ⟨_, hr⟩ := hb.regular
      exact (Defeq.zeta ht hv hr hb).left⟩
partial_fixpoint

def sortOf (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Conversion {l : Level ℓ // E[Γ] ⊢ t : .sort l} := do
  let ⟨_, hts⟩ ← inferTyped hE hΓ t (have ⟨_, h⟩ := ht; ⟨_, h⟩)
  ensureSort hE hΓ hts
partial_fixpoint

def checkTypeEq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (ht₁ : E[Γ] ⊢ t₁ typ) :
    Conversion (PLift (E[Γ] ⊢ t ≡ t₁ typ)) :=
  match t.decEq? t₁ with
  | .ok ⟨he⟩ =>
    pure ⟨have ⟨_, htu⟩ := ht; he ▸ .ofDefEq htu⟩
  | .error _ => do
    let ⟨l, htl⟩ ← sortOf hE hΓ t ht
    let ⟨l₁, htl₁⟩ ← sortOf hE hΓ t₁ ht₁
    if rfl : l = l₁ then
      let ⟨hc⟩ ← isDefEq hE hΓ (.sort l) t t₁ htl htl₁
      pure ⟨.ofDefEq hc⟩
    else throw (.reject .notDefEq)
partial_fixpoint

def isForallEq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n) (t₁' t₂' : Expr ζ ℓ (n + 1))
    (ht₁ : E[Γ] ⊢ t₁ typ ∧ E[Γ.snoc t₁] ⊢ t₁' typ)
    (ht₂ : E[Γ] ⊢ t₂ typ ∧ E[Γ.snoc t₂] ⊢ t₂' typ) :
    Conversion (PLift (E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ)) := do
  let ⟨hdom⟩ ← checkTypeEq hE hΓ t₁ t₂ ht₁.1 ht₂.1
  have hcod₂ : E[Γ.snoc t₁] ⊢ t₂' typ :=
    have ⟨u, hcl⟩ := ht₂.2
    ⟨u, Defeq.snocConvTy hdom.symm hcl⟩
  let ⟨hcod⟩ ← checkTypeEq hE (hΓ.snoc ht₁.1) t₁' t₂' ht₁.2 hcod₂
  pure ⟨hdom.forallE_congr hcod⟩
partial_fixpoint

def isDefEq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t e₁ e₂ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Conversion (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  if let .ok ⟨heq⟩ := e₁.decEq? e₂ then return ⟨heq ▸ he₁⟩
  let ⟨l, ht⟩ ← sortOf hE hΓ t he₁.regular
  if hzero : l = .zero then
    return ⟨by
      subst hzero
      exact .proofIrrel ht he₁ he₂⟩
  let ⟨e₃, hstep₁⟩ ← whnf hE hΓ e₁ ⟨_, he₁⟩
  let ⟨e₄, hstep₂⟩ ← whnf hE hΓ e₂ ⟨_, he₂⟩
  have he₃ := (hstep₁ he₁).right
  have he₄ := (hstep₂ he₂).right
  let ⟨hc⟩ ←
    (do let ⟨rfl⟩ ← e₃.decEq? e₄; pure ⟨he₃⟩) <|>
    isDefEqCore hE hΓ t (e₃, e₄) he₃ he₄ <|>
    isDefEqEta hE hΓ .left t e₄ he₄ e₃ he₃ <|>
    (do let ⟨h⟩ ← isDefEqEta hE hΓ .right t e₃ he₃ e₄ he₄; pure ⟨h.symm⟩) <|>
    isDefEqStruct hE hΓ .left t e₄ he₄ e₃ he₃ <|>
    (do let ⟨h⟩ ← isDefEqStruct hE hΓ .right t e₃ he₃ e₄ he₄; pure ⟨h.symm⟩) <|>
    isDefEqUnitLike hE hΓ t e₃ e₄ he₃ he₄
  pure ⟨(hstep₁ he₁).trans (hc.trans (hstep₂ he₂).symm)⟩
partial_fixpoint

def whnf (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (e₁ : Expr ζ ℓ n) (he : ∃ t, E[Γ] ⊢ e₁ : t) :
    Conversion {e₂ : Expr ζ ℓ n //
      ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t} := do
  let ⟨e₂, hr₁⟩ ← whnfCore E e₁
  have h₁ {t} (h : E[Γ] ⊢ e₁ : t) : E[Γ] ⊢ e₁ ≡ e₂ : t := WHRedS.defeq hE hΓ hr₁.red h
  have he₂ : ∃ t, E[Γ] ⊢ e₂ : t := have ⟨_, h⟩ := he; ⟨_, (h₁ h).right⟩
  let some ⟨e₃, h₂⟩ ← (whnfStep hE hΓ e₂ he₂ >>= fun step => pure (some step)) <|> pure none
    | return ⟨e₂, h₁⟩
  let ⟨e₄, h₃⟩ ← whnf hE hΓ e₃ (have ⟨_, h⟩ := he₂; ⟨_, (h₂ h).right⟩)
  pure ⟨e₄, fun h => (h₁ h).trans ((h₂ (h₁ h).right).trans (h₃ (h₂ (h₁ h).right).right))⟩
partial_fixpoint

def whnfStep (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) :
    (e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) →
    Conversion {e₂ : Expr ζ ℓ n //
      ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  | .app f₁ a => fun he => do
    let ⟨f₂, hr⟩ ← whnfStep hE hΓ f₁
      (have ⟨_, h⟩ := he; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    pure ⟨.app f₂ a, fun h => (Frame.app a).plug_defeq hr h⟩
  | .recr η s ls l ps ms mins is maj₁ => fun he => do
    if l = .zero then throw (.reject .notDefEq)
    have hmaj : E[Γ] ⊢ maj₁ : .ind η s ls ps is :=
      have ⟨_, h⟩ := he
      (Defeq.recr_typed hE h).2.2.2.2.2
    let e := Expr.recr η s ls l ps ms mins is maj₁
    (do
      if (E.get η).block.level{ls} = .zero then throw (.reject .notDefEq)
      let ⟨maj₂, hm⟩ ← whnfStep hE hΓ maj₁ ⟨_, hmaj⟩
      pure ⟨.recr η s ls l ps ms mins is maj₂,
        fun h => (Frame.recr η s ls l ps ms mins is).plug_defeq hm h⟩) <|>
    kLikeStep hE hΓ e he <|> etaStep hE hΓ η s ls l ps ms mins is maj₁ hmaj
  | .quotLift η l₁ l₂ α r β f h a₁ => fun he => do
    let ⟨a₂, hr⟩ ← whnfStep hE hΓ a₁
      (have ⟨_, hq⟩ := he
       have .quotLift _ _ _ _ _ _ ha := hq.generation
       ⟨_, ha.right⟩)
    pure ⟨.quotLift η l₁ l₂ α r β f h a₂,
      fun hq => (Frame.quotLift η l₁ l₂ α r β f h).plug_defeq hr hq⟩
  | _ => fun _ => throw (.reject .notDefEq)
partial_fixpoint

def isDefEqStruct (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (side : Side) (t e₂ : Expr ζ ℓ n) (he₂ : E[Γ] ⊢ e₂ : t) :
    (e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t →
    Conversion (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  | .ctor η s c ls ps fds recFds => fun he₁ => do
    have hT := he₁.ctor_result.symm
    let ⟨e₃, hη⟩ ← etaStruct hE hΓ η s ls ps _ e₂ (hT.symm.conv he₂)
    if side = .left then
      let ⟨hc⟩ ← isDefEqCore hE hΓ t (.ctor η s c ls ps fds recFds, e₃) he₁ (hT.conv hη.right)
      return ⟨hc.trans (hT.conv hη).symm⟩
    let ⟨hc⟩ ← isDefEqCore hE hΓ t (e₃, .ctor η s c ls ps fds recFds) (hT.conv hη.right) he₁
    pure ⟨hc.symm.trans (hT.conv hη).symm⟩
  | _ => fun _ => throw (.reject .notDefEq)
partial_fixpoint

def isDefEqEta (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (side : Side) (t e₂ : Expr ζ ℓ n) (he₂ : E[Γ] ⊢ e₂ : t) :
    (e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t →
    Conversion (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  | .lam t₂ b => fun he₁ => do
    let isLam := e₂ matches .lam ..
    if isLam then throw (.reject .notDefEq)
    have heta : E[Γ] ⊢ .lam t₂ (e₂.applyBound 1) ≡ e₂ : t := by
      have ⟨_, _, _, ht⟩ := he₁.lam_inv
      have hpi := ht.conv he₂
      have ⟨_, htype⟩ := hpi.regular
      have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := htype.forallE_inv
      exact ht.symm.conv (Defeq.eta hd hc (by simpa [Expr.wk] using hd.wk t₂)
        (by simpa [Expr.wk, Expr.applyBound] using hpi.wk t₂) hpi)
    if side = .left then
      let ⟨h⟩ ← isDefEq hE hΓ t (.lam t₂ b) (.lam t₂ (e₂.applyBound 1)) he₁ heta.left
      return ⟨h.trans heta⟩
    let ⟨h⟩ ← isDefEq hE hΓ t (.lam t₂ (e₂.applyBound 1)) (.lam t₂ b) heta.left he₁
    pure ⟨h.symm.trans heta⟩
  | _ => fun _ => throw (.reject .notDefEq)
partial_fixpoint

def isDefEqUnitLike (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Conversion (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  let ⟨l, hsort⟩ ← sortOf hE hΓ t he₁.regular
  if hzero : l = .zero then
    return ⟨by subst hzero; exact .proofIrrel hsort he₁ he₂⟩
  match ← whnfType hE hΓ t he₁.regular with
  | ⟨.forallE dom cod, ht⟩ =>
    have hpi := ht.right.choose_spec.forallE_inv
    have hd := hpi.1.choose_spec
    have hc := hpi.2.choose_spec
    have hΔ := hΓ.snoc hpi.1
    have happ {e : Expr ζ ℓ n} (he : E[Γ] ⊢ e : t) :
        E[Γ.snoc dom] ⊢ .app e.wk (.var (Fin.last n)) : cod :=
      Ctx.pi_applyBound (Δ := .snoc .nil dom) hΔ (ht.conv he)
    let ⟨hb⟩ ← isDefEqUnitLike hE hΔ cod (.app e₁.wk (.var (Fin.last n)))
      (.app e₂.wk (.var (Fin.last n))) (happ he₁) (happ he₂)
    have heta {e : Expr ζ ℓ n} (he : E[Γ] ⊢ e : t) :
        E[Γ] ⊢ .lam dom (.app e.wk (.var (Fin.last n))) ≡ e : .forallE dom cod :=
      .eta hd hc (by simpa [Expr.wk] using hd.wk dom)
        (by simpa [Expr.wk] using (ht.conv he).wk dom) (ht.conv he)
    pure ⟨ht.symm.conv ((heta he₁).symm.trans
      ((Defeq.lamDF hd hc hc hb hb).trans (heta he₂)))⟩
  | ⟨.ind (ι := ι) η s ls ps is, ht⟩ =>
    let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .notDefEq)
    let c : Fin (ι.nctors s) := ⟨0, by omega⟩
    let ⟨hs⟩ ← guardProofOr ((E.get η).block.IsStructure s c) (.reject .notDefEq)
    have hB := (hE.entryWF η).block
    have hps := (Defeq.ind_typed hE ht.right.choose_spec).1
    have hη₁ := structure_eta hs hE hΓ hps (ht.conv he₁)
    have hη₂ := structure_eta hs hE hΓ hps (ht.conv he₂)
    let fs₁ := fun f => hs.projTerm η ls ps f e₁
    let fs₂ := fun f => hs.projTerm η ls ps f e₂
    have hf₁ := (Defeq.ctor_typed hE hη₁.right).2.1
    have hf₂ := (Defeq.ctor_typed hE hη₂.right).2.1
    let ⟨hf⟩ ← Fin.sequenceLtM (P := fun i => E[Γ] ⊢ fs₁ i ≡ fs₂ i :
        ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs₁ i) fun i ih =>
      have hty := (hB.ctors s c).ordinaryFieldExpr_congr hB.params i hps ih
      isDefEqUnitLike hE hΓ _ (fs₁ i) (fs₂ i) (hf₁ i) (.defeqDF hty.symm (hf₂ i))
    have heq := Defeq.ctor_congr hB hps hf (fun i => hs.no_recursive.elim i)
      (recFds₁ := hs.recursive) (recFds₂ := hs.recursive)
    pure ⟨ht.symm.conv (hη₁.trans ((heq.retype hE hΓ hη₁.right).trans hη₂.symm))⟩
  | _ => throw (.reject .notDefEq)
partial_fixpoint

def kLikeStep (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) :
    (e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) →
    Conversion {e₂ : Expr ζ ℓ n //
      ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  | .recr (ι := ι) η s ls l ps ms mins is maj => fun he => do
    unless ι.nsorts = 1 do throw (.reject .notDefEq)
    let ⟨hp⟩ ← guardProofOr ((E.get η).block.level = .zero) (.reject .notDefEq)
    let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .notDefEq)
    let c : Fin (ι.nctors s) := ⟨0, by omega⟩
    let ⟨hf⟩ ← guardProofOr ((ι.ctors s c).nfields = 0) (.reject .notDefEq)
    let ⟨hr⟩ ← guardProofOr ((ι.ctors s c).nrecFields = 0) (.reject .notDefEq)
    have hrecr := have ⟨_, h⟩ := he; Defeq.recr_typed hE h
    have ⟨_, hps, _, _, his, hmaj⟩ := hrecr
    have hfields : IsEmpty (Fin (ι.ctors s c).nfields) := by
      rw [hf]
      infer_instance
    have hrecFields : IsEmpty (Fin (ι.ctors s c).nrecFields) := by
      rw [hr]
      infer_instance
    let fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n := hfields.elim
    let recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n := hrecFields.elim
    have hctor : E[Γ] ⊢ .ctor η s c ls ps fds recFds :
        .ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i :=
      .ctor_congr (hE.entryWF η).block hps hfields.elim hrecFields.elim
    have hB := (hE.entryWF η).block
    let ⟨hidx⟩ ← isDefEqIndices hE hΓ η s ls is
      (((E.get η).block.ctors s c).targetIndex ls ps fds) hps his
      (fun i => (hB.ctors s c).targetIndex_congr hB.params i hps hfields.elim)
    have hprop : E[Γ] ⊢ .ind η s ls ps is : .prop := by
      have hind := Defeq.indDF hps his
      rwa [hp] at hind
    have hm := Defeq.proofIrrel hprop hmaj (.defeqDF (Defeq.indDF hps hidx).symm hctor)
    pure ⟨_, fun h => (Frame.recr η s ls l ps ms mins is).plug_defeq (hm.retype hE hΓ) h⟩
  | _ => fun _ => throw (.reject .notDefEq)
partial_fixpoint

def isDefEqParams (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n)
    (hp₁ : ∀ p, E[Γ] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p)
    (hp₂ : ∀ p, E[Γ] ⊢ ps₂ p : (E.get η).block.paramType ls ps₂ p) :
    Conversion (PLift (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)) :=
  Fin.sequenceLtM fun p ih =>
    have ht := Inductive.paramType_congrLt (hE.entryWF η).block p hp₁ ih
    isDefEq hE hΓ _ (ps₁ p) (ps₂ p) (hp₁ p) (ht.symm.conv (hp₂ p))
partial_fixpoint

def isDefEqIndices (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} (is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n)
    (hp : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hi₁ : ∀ i, E[Γ] ⊢ is₁ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (hi₂ : ∀ i, E[Γ] ⊢ is₂ i : (E.get η).block.indexType ls s ps₂ is₂ i) :
    Conversion (PLift (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)) :=
  Fin.sequenceLtM fun i ih =>
    have ht := Inductive.indexType_congrLt (hE.entryWF η).block i hp hi₁ ih
    isDefEq hE hΓ _ (is₁ i) (is₂ i) (hi₁ i) (ht.symm.conv (hi₂ i))
partial_fixpoint

def isDefEqSpine (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t : Expr ζ ℓ n) :
    (p : Expr ζ ℓ n × Expr ζ ℓ n) → E[Γ] ⊢ p.1 : t → (∃ t₁, E[Γ] ⊢ p.2 : t₁) →
    Conversion (PLift (E[Γ] ⊢ p.1 ≡ p.2 : t))
  | (.var v, .var w) => fun he _ => do
    let ⟨rfl⟩ ← guardProofOr (v = w) (.reject .notDefEq)
    pure ⟨he⟩
  | (.const (kind := kind) (nlevels := nlevels) η ls,
      .const (kind := kind₁) (nlevels := nlevels₁) η₁ ls₁) => fun he _ => do
    let ⟨rfl⟩ ← guardProofOr (kind = kind₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (nlevels = nlevels₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (ls = ls₁) (.reject .notDefEq)
    pure ⟨he⟩
  | (.recr (ι := ι) η s ls l ps ms mins is maj,
      .recr (ι := ι₁) η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁) => fun he he₁ => do
    if rfl : ι = ι₁ then
      if rfl : η = η₁ then
        if rfl : s = s₁ then
          if rfl : l = l₁ then
            if rfl : ls = ls₁ then
              have ⟨hrec, hpsl, hmsl, hminsl, hisl, hmajl⟩ := Defeq.recr_typed hE he
              have ⟨_, hpsr, hmsr, hminsr, hisr, hmajr⟩ := Defeq.recr_typed hE he₁.choose_spec
              have hB := (hE.entryWF η).block
              if ∃ c, (E.get η).block.IsStructure s c then
                let ⟨hp⟩ ← guardProofOr (∃ c, ∃ hs : (E.get η).block.IsStructure s c, ∃ f,
                  ((Expr.recr η s ls l ps ms mins is maj).decEq?
                    (hs.projTerm η ls ps f maj)).isOk = true ∧
                  ((Expr.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁).decEq?
                    (hs.projTerm η ls ps₁ f maj₁)).isOk = true) (.reject .notDefEq)
                let ⟨hmaj⟩ ← isDefEqSpine hE hΓ (.ind η s ls ps is) (maj, maj₁) hmajl ⟨_, hmajr⟩
                return ⟨by
                  have ⟨c, hs, f, h₁, h₂⟩ := hp
                  have hm : E[Γ] ⊢ maj ≡ maj₁ : .ind η s ls ps hs.indices := by
                    rwa [hs.indices_eq is] at hmaj
                  have ⟨_, ht⟩ := (Defeq.uniqTy hE hΓ hm.right hmajr).sort_uniq hE hΓ
                  have ⟨_, hps, _⟩ := Defeq.ind_inj hE hΓ ht
                  have hx := hs.projTerm_congr hB f hps hm
                  rw [← (Expr.decEq?_isOk _ _).mp h₁, ← (Expr.decEq?_isOk _ _).mp h₂] at hx
                  exact hx.retype hE hΓ he⟩
              let ⟨hps⟩ ← isDefEqParams hE hΓ η ls ps ps₁ hpsl hpsr
              let ⟨hms⟩ ← Fin.sequenceM fun t =>
                have ht := Inductive.motiveType_congr (s := t) (l := l) hB hps
                isDefEq hE hΓ _ (ms t) (ms₁ t) (hmsl t) (ht.symm.conv (hmsr t))
              let ⟨hmins⟩ ← Fin.sequenceM fun t => Fin.sequenceM fun c =>
                have ht := Inductive.caseFnType_congr (s := t) (c := c) hB hps hms
                isDefEq hE hΓ _ (mins t c) (mins₁ t c) (hminsl t c) (ht.symm.conv (hminsr t c))
              let ⟨his⟩ ← isDefEqIndices hE hΓ η s ls is is₁ hps hisl hisr
              let ⟨hmaj⟩ ←
                if hz : (E.get η).block.level{ls} = .zero then
                  pure ⟨Defeq.proofIrrel (by have ht := (Defeq.indDF hps his).left; rwa [hz] at ht)
                    hmajl (.defeqDF (Defeq.indDF hps his).symm hmajr)⟩
                else isDefEqSpine hE hΓ (.ind η s ls ps is) (maj, maj₁) hmajl ⟨_, hmajr⟩
              return ⟨Defeq.retype hE hΓ (.recr hrec hps hms hmins his hmaj) he⟩
            else throw (.reject .notDefEq)
          else throw (.reject .notDefEq)
        else throw (.reject .notDefEq)
      else throw (.reject .notDefEq)
    else throw (.reject .notDefEq)
  | (.quotLift η l₁ l₂ α r β f h a, .quotLift η₁ l₁' l₂' α₁ r₁ β₁ f₁ h₁ a₁) => fun he he₁ => do
    if rfl : l₁ = l₁' then
      if rfl : l₂ = l₂' then
        if rfl : η = η₁ then
          have ⟨hαl, hrl, hβl, hfl, hhl, hal⟩ := Defeq.quotLift_typed (hE.eqBlock η) he
          have ⟨hαr, hrr, hβr, hfr, hhr, har⟩ := Defeq.quotLift_typed (hE.eqBlock η) he₁.choose_spec
          let ⟨hα⟩ ← isDefEq hE hΓ (.sort l₁) α α₁ hαl hαr
          let ⟨hr⟩ ← isDefEq hE hΓ (Quot.relType α) r r₁ hrl
            (.defeqDF (Quot.relType_congr hα).symm hrr)
          let ⟨hβ⟩ ← isDefEq hE hΓ (.sort l₂) β β₁ hβl hβr
          let ⟨hf⟩ ← isDefEq hE hΓ (.forallE α β.wk) f f₁ hfl
            (.defeqDF (.forallEDF hα.symm (hβ.symm.wk α₁) (hβ.symm.wk α)) hfr)
          have ht := Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf
          have hcompat := Defeq.proofIrrel ht.left hhl (.defeqDF ht.symm hhr)
          let ⟨ha⟩ ← isDefEqSpine hE hΓ (.quot η l₁ α r) (a, a₁) hal ⟨_, har⟩
          return ⟨Defeq.retype hE hΓ (.quotLiftDF hα hr hβ hf hcompat ha) he⟩
        else throw (.reject .notDefEq)
      else throw (.reject .notDefEq)
    else throw (.reject .notDefEq)
  | (.app f a, .app f₁ a₁) => fun he he₁ => do
    let ⟨_, hfn⟩ ← inferTyped hE hΓ f
      (have ⟨_, _, hf, _⟩ := he.app_inv; ⟨_, hf⟩)
    let ⟨t₂, t₂', hpi⟩ ← ensureForall hE hΓ hfn
    let ⟨hfeq⟩ ← isDefEqSpine hE hΓ (.forallE t₂ t₂') (f, f₁) hpi
      (have ⟨_, hy⟩ := he₁; have ⟨_, _, hf, _⟩ := hy.app_inv; ⟨_, hf⟩)
    have ha : E[Γ] ⊢ a : t₂ :=
      have ⟨_, _, hf, ha, _⟩ := he.app_inv
      have ⟨hdom, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf hpi)
      hdom.conv ha
    have ha₁ : E[Γ] ⊢ a₁ : t₂ :=
      have ⟨_, hy⟩ := he₁
      have ⟨_, _, hf, hx, _⟩ := hy.app_inv
      have ⟨hdom, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf hfeq.right)
      hdom.conv hx
    let ⟨haeq⟩ ← isDefEq hE hΓ t₂ a a₁ ha ha₁
    pure ⟨by
      have ⟨_, hty⟩ := hpi.regular
      have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
      exact Defeq.retype hE hΓ (.appDF ht ht' hfeq haeq (ht'.inst_congr haeq)) he⟩
  | _ => fun _ _ => throw (.reject .notDefEq)
partial_fixpoint

def isDefEqCore (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t : Expr ζ ℓ n) :
    (p : Expr ζ ℓ n × Expr ζ ℓ n) → E[Γ] ⊢ p.1 : t → E[Γ] ⊢ p.2 : t →
    Conversion (PLift (E[Γ] ⊢ p.1 ≡ p.2 : t))
  | (.sort l₁, .sort l₂) => fun he _ => do
    let ⟨rfl⟩ ← guardProofOr (l₁ = l₂) (.reject .notDefEq)
    pure ⟨Defeq.retype hE hΓ .sortDF he⟩
  | (.forallE t₂ t₂', .forallE t₃ t₃') => fun he he₁ => do
    let ⟨hpi⟩ ← isForallEq hE hΓ t₂ t₃ t₂' t₃' he.forallE_inv he₁.forallE_inv
    pure ⟨by
      have ⟨_, hpi⟩ := hpi.sort_uniq hE hΓ
      exact Defeq.retype hE hΓ hpi he⟩
  | (.lam t₂ b, .lam t₃ b₁) => fun he he₁ => do
    have hdom : E[Γ] ⊢ t₂ ≡ t₃ typ :=
      have ⟨_, _, _, ht₂⟩ := he.lam_inv
      have ⟨_, _, _, ht₃⟩ := he₁.lam_inv
      (TypeEq.forallE_inj hE hΓ (ht₂.symm.trans ht₃)).1
    have ht₂ := hdom.left
    let ⟨tb, hb⟩ ← inferTyped hE (hΓ.snoc ht₂) b
      (have ⟨_, _, hb, _⟩ := he.lam_inv; ⟨_, hb⟩)
    have hb₁ : E[Γ.snoc t₂] ⊢ b₁ : tb :=
      have ⟨_, _, hx, ht⟩ := he.lam_inv
      have ⟨_, _, hy, ht₁⟩ := he₁.lam_inv
      have hc := (TypeEq.forallE_inj hE hΓ (ht.symm.trans ht₁)).2.1
      (Defeq.uniqTy hE (hΓ.snoc ht₂) hx hb).conv (hc.symm.conv (Defeq.snocConvTy hdom.symm hy))
    let ⟨hbEq⟩ ← isDefEq hE (hΓ.snoc ht₂) tb b b₁ hb hb₁
    pure ⟨Defeq.retype hE hΓ (hdom.lam_congr hbEq) he⟩
  | (.const .., .const ..) => fun he he₁ => isDefEqSpine hE hΓ t (_, _) he ⟨_, he₁⟩
  | (.ind (ι := ι) η s ls ps is, .ind (ι := ι₁) η₁ s₁ ls₁ ps₁ is₁) => fun he he₁ => do
    if rfl : ι = ι₁ then
      if rfl : η = η₁ then
        if rfl : s = s₁ then
          if rfl : ls = ls₁ then
            have ⟨hpsl, hisl⟩ := Defeq.ind_typed hE he
            have ⟨hpsr, hisr⟩ := Defeq.ind_typed hE he₁
            let ⟨hps⟩ ← isDefEqParams hE hΓ η ls ps ps₁ hpsl hpsr
            let ⟨his⟩ ← isDefEqIndices hE hΓ η s ls is is₁ hps hisl hisr
            return ⟨Defeq.retype hE hΓ (.indDF hps his) he⟩
          else throw (.reject .notDefEq)
        else throw (.reject .notDefEq)
      else throw (.reject .notDefEq)
    else throw (.reject .notDefEq)
  | (.ctor (ι := ι) η s c ls ps fds recFds,
      .ctor (ι := ι₁) η₁ s₁ c₁ ls₁ ps₁ fds₁ recFds₁) => fun he he₁ => do
    if rfl : ι = ι₁ then
      if rfl : η = η₁ then
        if rfl : s = s₁ then
          if rfl : c = c₁ then
            if rfl : ls = ls₁ then
              have ⟨hpsl, hfdsl, hrecFdsl⟩ := Defeq.ctor_typed hE he
              have ⟨hpsr, hfdsr, hrecFdsr⟩ := Defeq.ctor_typed hE he₁
              have hB := (hE.entryWF η).block
              let ⟨hps⟩ ← isDefEqParams hE hΓ η ls ps ps₁ hpsl hpsr
              let ⟨hfds⟩ ← Fin.sequenceLtM (P := fun f => E[Γ] ⊢ fds f ≡ fds₁ f :
                  ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f) fun f ih =>
                have ht := (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps ih
                isDefEq hE hΓ _ (fds f) (fds₁ f) (hfdsl f) (.defeqDF ht.symm (hfdsr f))
              let ⟨hrecFds⟩ ← Fin.sequenceM fun f =>
                have ht := (hB.ctors s c).recursiveFieldExpr_congr hB.params (η := η) rfl f hps hfds
                isDefEq hE hΓ _ (recFds f) (recFds₁ f) (hrecFdsl f)
                  (.defeqDF ht.choose_spec.symm (hrecFdsr f))
              return ⟨Defeq.retype hE hΓ (.ctor_congr hB hps hfds hrecFds) he⟩
            else throw (.reject .notDefEq)
          else throw (.reject .notDefEq)
        else throw (.reject .notDefEq)
      else throw (.reject .notDefEq)
    else throw (.reject .notDefEq)
  | (.recr .., .recr ..) => fun he he₁ => isDefEqSpine hE hΓ t (_, _) he ⟨_, he₁⟩
  | (.quot η l₁ α r, .quot η₁ l₂ α₁ r₁) => fun he he₁ => do
    if rfl : l₁ = l₂ then
      if rfl : η = η₁ then
        have ⟨hαl, hrl⟩ := Defeq.quot_formation_inv he
        have ⟨hαr, hrr⟩ := Defeq.quot_formation_inv he₁
        let ⟨hα⟩ ← isDefEq hE hΓ (.sort l₁) α α₁ hαl hαr
        let ⟨hr⟩ ← isDefEq hE hΓ (Quot.relType α) r r₁ hrl
          (.defeqDF (Quot.relType_congr hα).symm hrr)
        return ⟨Defeq.retype hE hΓ (.quotDF hα hr) he⟩
      else throw (.reject .notDefEq)
    else throw (.reject .notDefEq)
  | (.quotMk η l₁ α r a, .quotMk η₁ l₂ α₁ r₁ a₁) => fun he he₁ => do
    if rfl : l₁ = l₂ then
      if rfl : η = η₁ then
        have ⟨hαl, hrl, hal⟩ := Defeq.quotMk_typed he
        have ⟨hαr, hrr, har⟩ := Defeq.quotMk_typed he₁
        let ⟨hα⟩ ← isDefEq hE hΓ (.sort l₁) α α₁ hαl hαr
        let ⟨hr⟩ ← isDefEq hE hΓ (Quot.relType α) r r₁ hrl
          (.defeqDF (Quot.relType_congr hα).symm hrr)
        let ⟨ha⟩ ← isDefEq hE hΓ α a a₁ hal (.defeqDF hα.symm har)
        return ⟨Defeq.retype hE hΓ (.quotMkDF hα hr ha) he⟩
      else throw (.reject .notDefEq)
    else throw (.reject .notDefEq)
  | (.quotLift .., .quotLift ..) => fun he he₁ => isDefEqSpine hE hΓ t (_, _) he ⟨_, he₁⟩
  | (.quotInd .., .quotInd ..) => fun he he₁ =>
    pure ⟨have .quotInd _ _ _ _ _ _ hres := he.generation
      he.quotInd_inv.symm.conv (.proofIrrel hres.right (he.quotInd_inv.conv he)
        (he.quotInd_inv.conv he₁))⟩
  | (.app .., .app ..) => fun he he₁ => isDefEqSpine hE hΓ t (_, _) he ⟨_, he₁⟩
  | _ => fun _ _ => throw (.reject .notDefEq)
partial_fixpoint

end

private theorem height_lt {i j : Nat} (h : i ≤ j) : 2 * i + 1 < 2 * (1 + j) := by
  omega

private theorem height_le {k : Nat} (es : Fin k → Expr ζ ℓ n) (i : Fin k) :
    (es i).zetaHeight (fun _ => 0) ≤ Finset.univ.sup (fun j => (es j).zetaHeight (fun _ => 0)) :=
  Finset.le_sup (f := fun j => (es j).zetaHeight (fun _ => 0)) (Finset.mem_univ i)

mutual

def infer (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → Except Failure {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | .var v => pure ⟨Γ.get v, hΓ.var v⟩
  | .sort l => pure ⟨.sort (.succ l), .sortDF⟩
  | .const η ls =>
    pure ⟨(E.get η).constType{ls}.wkClosed,
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      .constDF htype⟩
  | .ind η s ls ps is => do
    have hB := (hE.entryWF η).block
    let ⟨hps⟩ ← Fin.sequenceLtM fun p hlt =>
      checkAgainst hE hΓ (ps p) ((E.get η).block.paramType ls ps p)
        (Inductive.paramType_isType hB p hlt)
    let ⟨his⟩ ← Fin.sequenceLtM fun i hlt =>
      checkAgainst hE hΓ (is i) ((E.get η).block.indexType ls s ps is i)
        (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt)
    pure ⟨.sort (E.get η).block.level{ls},
      .indDF hps his⟩
  | .ctor η s c ls ps fds recFds => do
    have hB := (hE.entryWF η).block
    let ⟨hps⟩ ← Fin.sequenceLtM fun p hlt =>
      checkAgainst hE hΓ (ps p) ((E.get η).block.paramType ls ps p)
        (Inductive.paramType_isType hB p hlt)
    let ⟨hfds⟩ ← Fin.sequenceLtM fun f hlt =>
      checkAgainst hE hΓ (fds f)
        (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f)
        ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps hlt).left⟩
    let ⟨hrecFds⟩ ← Fin.sequenceM fun f =>
      checkAgainst hE hΓ (recFds f)
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f)
        ((hB.ctors s c).recursiveFieldExpr rfl f hΓ hps hfds)
    pure ⟨.ind η s ls ps fun index => ((E.get η).block.ctors s c).targetIndex ls ps fds index,
      .ctor_congr hB hps hfds hrecFds⟩
  | .recr η s ls l ps ms mins is maj => do
    let ⟨hrec⟩ ← guardProofOr ((E.get η).block.RecAllowed l) (.reject .recursorLevel)
    have hB := (hE.entryWF η).block
    let ⟨hps⟩ ← Fin.sequenceLtM fun p hlt =>
      checkAgainst hE hΓ (ps p) ((E.get η).block.paramType ls ps p)
        (Inductive.paramType_isType hB p hlt)
    let ⟨hms⟩ ← Fin.sequenceM fun t =>
      checkAgainst hE hΓ (ms t) ((E.get η).block.motiveType η ls ps l t)
        (Inductive.motiveType_congr hB hps).left
    let ⟨hmins⟩ ← Fin.sequenceM fun t => Fin.sequenceM fun c =>
      checkAgainst hE hΓ (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)
        (Inductive.caseFnType_congr hB hps hms).left
    let ⟨his⟩ ← Fin.sequenceLtM fun i hlt =>
      checkAgainst hE hΓ (is i) ((E.get η).block.indexType ls s ps is i)
        (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt)
    let ⟨hmaj⟩ ← checkAgainst hE hΓ maj (.ind η s ls ps is) ⟨_, .indDF hps his⟩
    pure ⟨Inductive.motiveResult (ms s) is maj,
      .recr hrec hps hms hmins his hmaj⟩
  | .quot _ l α r => do
    let ⟨hα⟩ ← checkAgainst hE hΓ α (.sort l) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    pure ⟨.sort (.max .one l), .quotDF hα hr⟩
  | .quotMk η l α r e => do
    let ⟨hα⟩ ← checkAgainst hE hΓ α (.sort l) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    let ⟨he⟩ ← checkAgainst hE hΓ e α ⟨_, hα⟩
    pure ⟨.quot η l α r, .quotMkDF hα hr he⟩
  | .quotLift η l₁ l₂ α r β f h a => do
    let ⟨hα⟩ ← checkAgainst hE hΓ α (.sort l₁) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    let ⟨hβ⟩ ← checkAgainst hE hΓ β (.sort l₂) ⟨_, .sortDF⟩
    have hβwk : E[Γ.snoc α] ⊢ β.wk : .sort l₂ := hβ.wk α
    let ⟨hf⟩ ← checkAgainst hE hΓ f (.forallE α β.wk) ⟨_, .forallEDF hα hβwk hβwk⟩
    let ⟨hcompat⟩ ← checkAgainst hE hΓ h (Quot.compatType (E.get η).eqHead l₂ α r β f)
      ⟨_, Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf⟩
    let ⟨ha⟩ ← checkAgainst hE hΓ a (.quot η l₁ α r) ⟨_, .quotDF hα hr⟩
    pure ⟨β, .quotLiftDF hα hr hβ hf hcompat ha⟩
  | .quotInd η l α r β f e => do
    let ⟨hα⟩ ← checkAgainst hE hΓ α (.sort l) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    let ⟨hβ⟩ ← checkAgainst hE hΓ β (Quot.motiveType η l α r) (Quot.motiveType_isType hα hr)
    let ⟨hf⟩ ← checkAgainst hE hΓ f (Quot.minorType η l α r β)
      ⟨_, Quot.minorType_congr hα hr hβ⟩
    let ⟨he⟩ ← checkAgainst hE hΓ e (.quot η l α r) ⟨_, .quotDF hα hr⟩
    pure ⟨.app β e, .quotIndDF hα hr hβ hf he
      (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩
  | .app e e₁ => do
    let ⟨_, hfn⟩ ← infer hE hΓ e
    let ⟨t, t', hpi⟩ ← (ensureForall hE hΓ hfn).result
    let ⟨t₁, harg⟩ ← infer hE hΓ e₁
    have hinv : E[Γ] ⊢ t typ ∧ E[Γ.snoc t] ⊢ t' typ :=
      have ⟨_, hty⟩ := hpi.regular
      hty.forallE_inv
    let ⟨hconv⟩ ← (checkTypeEq hE hΓ t₁ t harg.regular hinv.1).result
    pure ⟨t'.inst e₁, (by
      have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hinv
      exact .appDF ht ht' hpi (hconv.conv harg) (ht'.inst_congr (hconv.conv harg)))⟩
  | .lam t e' => do
    let ⟨l, ht⟩ ← checkIsType hE hΓ t
    let ⟨t', he'⟩ ← infer hE (hΓ.snoc ⟨l, ht⟩) e'
    pure ⟨.forallE t t',
      have ⟨_, ht'⟩ := he'.regular
      .lamDF ht ht' ht' he' he'⟩
  | .forallE t t' => do
    let ⟨l, ht⟩ ← checkIsType hE hΓ t
    let ⟨l₁, ht'⟩ ← checkIsType hE (hΓ.snoc ⟨l, ht⟩) t'
    pure ⟨.sort (.imax l l₁), .forallEDF ht ht' ht'⟩
  | .letE t v e' => do
    let ⟨l, ht⟩ ← checkIsType hE hΓ t
    let ⟨hv⟩ ← checkAgainst hE hΓ v t ⟨l, ht⟩
    let ⟨r, hb⟩ ← infer hE hΓ (e'.inst v)
    pure ⟨r,
      have ⟨_, hr⟩ := hb.regular
      (Defeq.zeta ht hv hr hb).left⟩
termination_by e => 2 * e.zetaHeight (fun _ => 0)
decreasing_by
  all_goals
    have h : Fin.snoc (fun _ : Var n => 0) 0 = (fun _ : Var (n + 1) => (0 : Nat)) :=
      Fin.snoc_init_self (fun _ => (0 : Nat))
    simp only [Expr.zetaHeight, Expr.zetaHeight_inst, h, Nat.add_assoc]
    try omega
  all_goals
    apply height_lt
  any_goals solve_by_elim only [Nat.le_add_right_of_le, Nat.le_add_left_of_le, height_le]
  exact Nat.le_add_left_of_le (Nat.le_add_left_of_le (Nat.le_add_right_of_le
    (Finset.le_sup_of_le (Finset.mem_univ t) (height_le (mins t) c))))

def checkIsType (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    Except Failure {l : Level ℓ // E[Γ] ⊢ t : .sort l} := do
  let ⟨_, hts⟩ ← infer hE hΓ t
  (ensureSort hE hΓ hts).result
termination_by 2 * t.zetaHeight (fun _ => 0) + 1

def checkAgainst (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (e t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t₁ typ) : Except Failure (PLift (E[Γ] ⊢ e : t₁)) := do
  let ⟨t₂, he⟩ ← infer hE hΓ e
  let ⟨hconv⟩ ← (checkTypeEq hE hΓ t₂ t₁ he.regular ht).result
  pure ⟨hconv.conv he⟩
termination_by 2 * e.zetaHeight (fun _ => 0) + 1

end

end Metalean.Checker.Slow

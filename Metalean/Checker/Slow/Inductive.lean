/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Infer
public import Metalean.Syntax.Inductive.Pre
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Slow

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

variable {P : Level ℓ → Prop} [DecidablePred P]

def checkField (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => P u ∧ E[Γ] ⊢ t : .sort u :=
  (checkIsType hE hΓ t).bind (fun {u} h => ⟨u, h.2⟩) fun u ht =>
    if hu : P u then .isTrue u ⟨hu, ht⟩
    else .isFalse fun ⟨_, hv, ht'⟩ => hu ((Defeq.uniqTy hE hΓ ht' ht).sort_inj hE hΓ ▸ hv)

def checkTele (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} :
    (Δ : Ctx ζ ℓ n m) → Decidable (TeleWF E P Γ Δ)
  | .nil => .isTrue .nil
  | .snoc Δ t =>
    match checkTele hE hΓ Δ with
    | .isFalse hn => .isFalse fun h => hn (Tele.Forall.init h)
    | .isTrue hΔ =>
      match (checkField (P := P) hE (hΔ.appendCtxWF hΓ) t).decidable with
      | .isFalse hn => .isFalse fun h => hn (Tele.Forall.last h)
      | .isTrue ht => .isTrue (.snoc hΔ ht)

def checkFields (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {k : Nat}
    (ts : (i : Fin k) → Expr ζ ℓ (n + i.val)) :
    DecidableExists fun us : Fin k → Level ℓ => ∀ i,
      P (us i) ∧ E[Γ ++ Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)] ⊢
        ts i : .sort (us i) :=
  Fin.decideFamily fun i h =>
    have hΔ : TeleWF E P Γ (Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)) :=
      .ofEntries fun j => h (j.castLE i.isLt.le) j.isLt
    checkField hE (hΔ.appendCtxWF hΓ) (ts i)

def checkIdx (hE : EnvWF E) (I : Inductive ζ ι) {m : Nat}
    {Δ : Ctx ζ ι.nlevels 0 m} (hΔ : E[Δ] ⊢ ok) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ι.nlevels)
    (ps : Fin ι.nparams → Expr ζ ι.nlevels m)
    (is : Fin (ι.nindices s) → Expr ζ ι.nlevels m) :
    Decidable (I.IdxWF E Δ s ls ps is) :=
  @Nat.decidableForallFin _ _ fun i =>
    match checkIsType hE hΔ (I.indexType ls s ps is i) with
    | .isFalse hn => .isFalse fun h => hn h.regular
    | .isTrue u ht => checkAgainst hE hΔ (is i) _ ⟨u, ht⟩

def checkRecField (hE : EnvWF E) (I : Inductive ζ ι) {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts} (ctor : Ctor ζ ι s csig)
    (hΓo : E[I.params ++ ctor.ordinaryTele] ⊢ ok) (f : Fin csig.nrecFields) :
    Decidable (RecFieldWF E I (I.params ++ ctor.ordinaryTele) (ctor.recursive f)) :=
  let fd := ctor.recursive f
  match checkTele (P := fun l => Level.imax l I.level ≤ I.level) hE hΓo fd.tele with
  | .isFalse hn => .isFalse fun h => hn h.tele
  | .isTrue htele =>
    match checkIdx hE I (htele.appendCtxWF hΓo) (csig.recursiveTarget f) Level.param
        (fun p => .var ⟨p.val, p.isLt.trans_le
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩) fd.indices with
    | .isFalse hn => .isFalse fun h => hn h.indices
    | .isTrue hidx => .isTrue ⟨htele, hidx⟩

def checkCtorDecl (hE : EnvWF E) (I : Inductive ζ ι)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hord : ∀ f, FieldWF E I (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
      ((I.ctors s c).ordinary f)) :
    Decidable (CtorWF E I (I.ctors s c)) :=
  have hΓo : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    (Ctor.wfOrdinaryTeleAux (ctor := I.ctors s c) _ le_rfl hord).appendCtxWF hΓp
  match @Nat.decidableForallFin _ _ (checkRecField hE I (I.ctors s c) hΓo) with
  | .isFalse hn => .isFalse fun h => hn h.recursive
  | .isTrue hrec =>
    match checkIdx hE I hΓo s Level.param (fun p => .var ⟨p.val, p.isLt.trans_le (Nat.le_add_right _ _)⟩)
        (I.ctors s c).targetIndices with
    | .isFalse hn => .isFalse fun h => hn h.targetIndices
    | .isTrue hidx => .isTrue ⟨hord, hrec, hidx⟩

def checkPreInductive (hE : EnvWF E) (pre : PreInductive ζ ι) :
    DecidableExists fun levels => EntryWF E (.inductive (pre.withLevels levels)) :=
  match checkTele (P := fun _ => True) hE (Γ := .nil) .nil pre.params with
  | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.params
  | .isTrue hparams =>
    have hΓp : E[pre.params] ⊢ ok := by simpa using hparams.appendCtxWF .nil
    let ordinary := Fin.decideFamily fun s : Fin ι.nsorts => fun _ =>
      Fin.decideFamily fun c : Fin (ι.nctors s) => fun _ =>
        checkFields (P := fun u => pre.level = .zero ∨ u ≤ pre.level) hE hΓp (pre.ctors s c).ordinary
    ordinary.bind (fun {levels} h => ⟨levels, fun s c f =>
      have hf := (h.block.ctors s c).ordinary f
      ⟨hf.levelOK, hf.typeExact⟩⟩) fun levels hord =>
    let I := pre.withLevels levels
    match @Nat.decidableForallFin _ _ (fun s => checkTele (P := fun _ => True) hE hΓp (I.indices s)) with
    | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.indices
    | .isTrue hindices =>
      match @Nat.decidableForallFin _ _ (fun s => @Nat.decidableForallFin _ _ fun c =>
          checkCtorDecl hE I hΓp s c fun f => ⟨(hord s c f).2, (hord s c f).1⟩) with
      | .isTrue hctors => .isTrue levels (.inductive ⟨hparams, hindices, hctors⟩)
      | .isFalse hn => .isFalse fun ⟨levels', hwf⟩ => by
        have he : levels' = levels := by
          funext s c f
          have hc := hwf.block.ctors s c
          have hΓ := (hc.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hΓp
          exact (Defeq.uniqTy hE hΓ (hc.ordinary f).typeExact (hord s c f).2).sort_inj hE hΓ
        subst levels'
        exact hn hwf.block.ctors

end Metalean.Checker.Slow

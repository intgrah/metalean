/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Basic
public import Metalean.Syntax.Lookup

@[expose] public section

namespace Metalean

inductive Entry (ζ : Sigs) : Sig → Type
  | axiom {ℓ : Nat} (t : Expr ζ ℓ 0) : Entry ζ (.const .axiom ℓ)
  | opaque {ℓ : Nat} (t : Expr ζ ℓ 0) : Entry ζ (.const .opaque ℓ)
  | def {ℓ : Nat} (t e : Expr ζ ℓ 0) : Entry ζ (.const .def ℓ)
  | inductive {ι : IndSig} (I : Inductive ζ ι) : Entry ζ (.inductive ι)
  | quot (η : Head ζ (.inductive Eq.sig)) : Entry ζ .init_quot

variable {sig sig₁ sig₂ : Sig} {ζ ζ₁ ζ₂ ζ₃ : Sigs}
  {nlevels : Nat} {ι : IndSig} {kind : ConstKind}

namespace Entry

def map (pre : Sigs.Prefix ζ₁ ζ₂) : Entry ζ₁ sig → Entry ζ₂ sig
  | .axiom t => .axiom (t.map pre)
  | .opaque t => .opaque (t.map pre)
  | .def t e => .def (t.map pre) (e.map pre)
  | .inductive I => .inductive (I.map pre)
  | .quot η => .quot (η.map pre)

@[simp] theorem map_refl (entry : Entry ζ sig) : entry.map .refl = entry := by
  cases entry <;> simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃)
    (entry : Entry ζ₁ sig) :
    (entry.map pre₁).map pre₂ = entry.map (pre₁.trans pre₂) := by
  cases entry <;> simp [map]

def constType : Entry ζ (.const kind nlevels) → Expr ζ nlevels 0
  | .axiom t | .opaque t | .def t _ => t

def defValue : Entry ζ (.const .def nlevels) → Expr ζ nlevels 0
  | .def _ e => e

def block : Entry ζ (.inductive ι) → Inductive ζ ι
  | .inductive I => I

def eqHead : Entry ζ .init_quot → Head ζ (.inductive Eq.sig)
  | .quot η => η

@[simp] theorem block_map (entry : Entry ζ₁ (.inductive ι)) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).block = entry.block.map pre := by
  cases entry
  rfl

theorem constType_map (entry : Entry ζ₁ (.const kind nlevels)) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).constType = entry.constType.map pre := by
  cases entry <;> rfl

theorem defValue_map (entry : Entry ζ₁ (.const .def nlevels)) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).defValue = entry.defValue.map pre := by
  cases entry
  rfl

theorem eqHead_map (entry : Entry ζ₁ .init_quot) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).eqHead = entry.eqHead.map pre := by
  cases entry
  rfl

end Entry

/-- Custom snoc list of `Sig` -/
inductive Env : Sigs → Type
  | nil : Env .nil
  | snoc {ζ : Sigs} {sig : Sig} :
    Env ζ → Entry ζ sig → Env (ζ.snoc sig)

namespace Env

/-- This has to be data not a Prop -/
inductive Prefix : {ζ₁ ζ₂ : Sigs} → Env ζ₁ → Env ζ₂ → Type
  | refl {ζ : Sigs} {E : Env ζ} :
    Prefix E E
  | step {ζ₁ ζ₂ : Sigs} {sig : Sig} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
      {entry : Entry ζ₂ sig} :
    Prefix E₁ E₂ → Prefix E₁ (E₂.snoc entry)

inductive Prefix.Forall (p : ∀ {ζ sig}, Entry ζ sig → Prop) :
    {ζ₁ ζ₂ : Sigs} → {E₁ : Env ζ₁} → {E₂ : Env ζ₂} → Prefix E₁ E₂ → Prop
  | refl {ζ : Sigs} {E : Env ζ} : Forall p (Prefix.refl : Prefix E E)
  | step {ζ₁ ζ₂ : Sigs} {sig : Sig} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {entry : Entry ζ₂ sig} {pre : Prefix E₁ E₂} :
    Forall p pre → p entry → Forall p (pre.step : Prefix E₁ (E₂.snoc entry))

def Prefix.sigs {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} : Prefix E₁ E₂ → Sigs.Prefix ζ₁ ζ₂
  | .refl => .refl
  | .step pre => .step pre.sigs

def Prefix.trans {ζ₁ ζ₂ ζ₃ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {E₃ : Env ζ₃} (pre : Prefix E₁ E₂) :
    Prefix E₂ E₃ → Prefix E₁ E₃
  | .refl => pre
  | .step suffix => .step (pre.trans suffix)

variable {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}

@[simp] theorem Prefix.refl_trans (pre : Prefix E₁ E₂) :
    Prefix.refl.trans pre = pre := by
  induction pre <;> simp! [*]

theorem Prefix.trans_assoc {ζ₄ : Sigs} {E₄ : Env ζ₄}
    (pre₁ : Prefix E₁ E₂) (pre₂ : Prefix E₂ E₃) (pre₃ : Prefix E₃ E₄) :
    (pre₁.trans pre₂).trans pre₃ = pre₁.trans (pre₂.trans pre₃) := by
  induction pre₃ <;> simp! [*]

@[simp] theorem Prefix.sigs_trans (pre₁ : Prefix E₁ E₂) (pre₂ : Prefix E₂ E₃) :
    (pre₁.trans pre₂).sigs = pre₁.sigs.trans pre₂.sigs := by
  induction pre₂ with
  | refl => rfl
  | step _ ih => exact congrArg Sigs.Prefix.step (ih pre₁)

theorem Prefix.length_le (pre : Prefix E₁ E₂) : ζ₁.length ≤ ζ₂.length := by
  induction pre with
  | refl => exact le_rfl
  | step _ ih => exact Nat.le_succ_of_le ih

theorem Prefix.factor (pre₁ : Prefix E₁ E) (pre₂ : Prefix E₂ E) (h : ζ₁.length ≤ ζ₂.length) :
    ∃ pre : Prefix E₁ E₂, pre.trans pre₂ = pre₁ := by
  induction pre₂ with
  | refl => exact ⟨pre₁, rfl⟩
  | step pre₂ ih =>
    cases pre₁ with
    | refl => exact (Nat.not_succ_le_self _ (h.trans pre₂.length_le)).elim
    | step pre₁ =>
      obtain ⟨pre, rfl⟩ := ih pre₁
      exact ⟨pre, rfl⟩

/-- TOTAL environment lookup -/
def get {ζ : Sigs} {sig : Sig} : Env ζ → Head ζ sig → Entry ζ sig
  | .snoc _ entry, .here => entry.map (.step .refl)
  | .snoc pre _, .there η => (pre.get η).map (.step .refl)

def find {ζ : Sigs} {sig : Sig} : Env ζ → Head ζ sig → Σ ζ', Entry ζ' sig × Sigs.Prefix ζ' ζ
  | .snoc _ entry, .here => ⟨_, entry, .step .refl⟩
  | .snoc pre _, .there η =>
    let ⟨_, entry, suffix⟩ := pre.find η
    ⟨_, entry, .step suffix⟩

def getImpl {ζ : Sigs} {sig : Sig} (E : Env ζ) (η : Head ζ sig) : Entry ζ sig :=
  let ⟨_, entry, pre⟩ := E.find η
  entry.map pre

@[csimp] theorem get_eq_getImpl : @get = @getImpl := by
  funext ζ sig E η
  induction E with
  | nil => cases η
  | snoc E entry ih =>
    cases η with
    | here => rfl
    | there η =>
      change (E.get η).map _ = (E.find η).2.1.map (.step (E.find η).2.2)
      rw [ih η]
      exact Entry.map_map (E.find η).2.2 (.step .refl) _

theorem get_map (pre : Prefix E₁ E₂) (η : Head ζ₁ sig) :
    E₂.get (η.map pre.sigs) = (E₁.get η).map pre.sigs := by
  induction pre with
  | refl => exact (Entry.map_refl _).symm
  | step pre ih =>
    change (Env.get _ (η.map pre.sigs)).map (.step .refl) = _
    rw [ih]
    exact Entry.map_map pre.sigs (.step .refl) _

end Env

end Metalean

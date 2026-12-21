/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Data.PArray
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

structure Stored where
  scope : Sigs
  sig : Sig
  entry : Entry scope sig

inductive Layout : Sigs → PArray Stored → Prop
  | nil : Layout .nil ∅
  | snoc {ζ : Sigs} {sig : Sig} {xs : PArray Stored} {entry : Entry ζ sig} :
    Layout ζ xs → Layout (ζ.snoc sig) (xs.push ⟨ζ, sig, entry⟩ (share := false))

structure Env (ζ : Sigs) where
  entries : PArray Stored
  layout : Layout ζ entries

namespace Env

def nil : Env .nil := ⟨∅, .nil⟩

def snoc (E : Env ζ) (entry : Entry ζ sig) : Env (ζ.snoc sig) :=
  ⟨E.entries.push ⟨ζ, sig, entry⟩ (share := false), .snoc E.layout⟩

theorem snoc_inj {E₁ E₂ : Env ζ} {e₁ e₂ : Entry ζ sig} (h : E₁.snoc e₁ = E₂.snoc e₂) :
    E₁ = E₂ ∧ e₁ = e₂ := by
  have ⟨hE, he⟩ := PArray.push_inj (congrArg entries h)
  exact ⟨(Env.mk.injEq ..).mpr hE, by injection he⟩

def size (E : Env ζ) : Nat := E.entries.size

theorem size_eq (E : Env ζ) : E.size = ζ.length := by
  have ⟨xs, h⟩ := E
  change xs.size = _
  clear E
  induction h with
  | nil => simp [Sigs.length]
  | snoc _ ih => simp [Sigs.length, ih]

theorem slot (E : Env ζ) (p : Nat) (hp : p < E.size) :
    Sigs.At E.entries[p].sig ζ p ∧ E.entries[p].scope.IsPrefix ζ := by
  have ⟨xs, h⟩ := E
  change p < xs.size at hp
  change Sigs.At xs[p].sig ζ p ∧ xs[p].scope.IsPrefix ζ
  clear E
  induction h with
  | nil => simp at hp
  | @snoc ζ sig xs entry h ih =>
    by_cases hlt : p < xs.size
    · rw [PArray.getElem_push_lt hlt]
      exact ⟨.there (ih hlt).1, .step (ih hlt).2⟩
    · have he : p = xs.size := by simp at hp; omega
      subst p
      rw [PArray.getElem_push_eq]
      have hlen : xs.size = ζ.length := size_eq ⟨xs, h⟩
      rw [hlen]
      exact ⟨.here, .step .refl⟩

def lookup (E : Env ζ) (p : Nat) : Option (Σ sig, Head ζ sig) :=
  if h : p < E.size then some ⟨E.entries[p].sig, p, (E.slot p h).1⟩ else none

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

def Prefix.sigs {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : Prefix E₁ E₂) : Sigs.Prefix ζ₁ ζ₂ :=
  ⟨by
    induction pre with
    | refl => exact .refl
    | step _ ih => exact .step ih⟩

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
    (pre₁.trans pre₂).sigs = pre₁.sigs.trans pre₂.sigs := rfl

theorem Prefix.length_le (pre : Prefix E₁ E₂) : ζ₁.length ≤ ζ₂.length := by
  induction pre with
  | refl => exact le_rfl
  | step _ ih => exact Nat.le_succ_of_le ih

theorem Prefix.unsnoc {E' : Env (ζ.snoc sig)} {entry : Entry ζ sig} (pre : Prefix E₁ E')
    (he : E' = E.snoc entry) (h : ζ₁.length ≤ ζ.length) :
    ∃ p : Prefix E₁ E, p.step = (he ▸ pre : Prefix E₁ (E.snoc entry)) := by
  cases pre with
  | refl => exact (Nat.not_succ_le_self _ h).elim
  | step p =>
    obtain ⟨rfl, rfl⟩ := snoc_inj he
    exact ⟨p, rfl⟩

theorem Prefix.factor (pre₁ : Prefix E₁ E) (pre₂ : Prefix E₂ E) (h : ζ₁.length ≤ ζ₂.length) :
    ∃ pre : Prefix E₁ E₂, pre.trans pre₂ = pre₁ := by
  induction pre₂ with
  | refl => exact ⟨pre₁, rfl⟩
  | step pre₂ ih =>
    have ⟨p, hp⟩ := pre₁.unsnoc rfl (h.trans pre₂.length_le)
    obtain ⟨pre, rfl⟩ := ih p
    exact ⟨pre, hp⟩

theorem bound (E : Env ζ) (η : Head ζ sig) : η.position < E.size :=
  E.size_eq.symm ▸ η.position_lt

def find (E : Env ζ) (η : Head ζ sig) : Σ ζ', Entry ζ' sig × Sigs.Prefix ζ' ζ :=
  let r := E.entries[η.position]'(E.bound η)
  have h := E.slot η.position (E.bound η)
  ⟨r.scope, (h.1.unique η.valid) ▸ r.entry, ⟨h.2⟩⟩

def get (E : Env ζ) (η : Head ζ sig) : Entry ζ sig :=
  let r := E.find η
  r.2.1.map r.2.2

theorem get_of_slot (η : Head ζ sig) (entry : Entry ζ₁ sig) (pre : Sigs.Prefix ζ₁ ζ)
    (h : E.entries[η.position]'(E.bound η) = ⟨ζ₁, sig, entry⟩) :
    E.get η = entry.map pre := by
  have aux (r : Stored) (hs : r.sig = sig) (hp : r.scope.Prefix ζ)
      (hr : r = ⟨ζ₁, sig, entry⟩) :
      (hs ▸ r.entry : Entry r.scope sig).map hp = entry.map pre := by
    subst r
    exact congrArg (fun p => entry.map p) (by cases hp; cases pre; rfl)
  have hs := E.slot η.position (E.bound η)
  exact aux _ (hs.1.unique η.valid) ⟨hs.2⟩ h

@[simp] theorem get_here (E : Env ζ) (entry : Entry ζ sig) :
    (E.snoc entry).get .here = entry.map (.step .refl) := by
  apply get_of_slot
  have h : (Head.here (ζ := ζ) (sig := sig)).position = E.entries.size := E.size_eq.symm
  simp [snoc, h]

@[simp] theorem get_there (E : Env ζ) (entry : Entry ζ sig₁) (η : Head ζ sig) :
    (E.snoc entry).get η.there = (E.get η).map (.step .refl) := by
  have hs := E.slot η.position (E.bound η)
  let r := E.entries[η.position]'(E.bound η)
  let e : Entry r.scope sig := (hs.1.unique η.valid) ▸ r.entry
  have aux (x : Stored) (he : x.sig = sig) :
      x = ⟨x.scope, sig, he ▸ x.entry⟩ := by subst sig; rfl
  have hr : r = ⟨r.scope, sig, e⟩ := aux r (hs.1.unique η.valid)
  rw [get_of_slot η e ⟨hs.2⟩ hr, Entry.map_map]
  apply get_of_slot
  exact (PArray.getElem_push_lt (E.bound η)).trans hr

theorem get_map (pre : Prefix E₁ E₂) (η : Head ζ₁ sig) :
    E₂.get (η.map pre.sigs) = (E₁.get η).map pre.sigs := by
  induction pre with
  | refl => exact (Entry.map_refl _).symm
  | step pre ih =>
    change (Env.snoc _ _).get (η.map pre.sigs).there = _
    rw [get_there, ih]
    exact Entry.map_map pre.sigs (.step .refl) _

end Env

end Metalean

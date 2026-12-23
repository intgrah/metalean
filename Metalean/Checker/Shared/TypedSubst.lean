/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Fundamental
public import Metalean.Checker.Shared.Source

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
variable {e A : Expr ζ ℓ n}
variable {m : Nat}

structure Slot (ζ : Sigs) (ℓ : Nat) where
  scope : Nat
  value : Expr ζ ℓ scope
  type : Expr ζ ℓ scope

def Slot.read (h : m ≤ n) (e : Expr ζ ℓ m) : Expr ζ ℓ n :=
  if he : m = n then he ▸ e else (Source.rename (Fin.castLE h) e).val

theorem Slot.read_eq (h : m ≤ n) (e : Expr ζ ℓ m) :
    read h e = e.rename (Fin.castLE h) := by
  unfold read
  split
  · subst n
    exact e.rename_id.symm
  · exact (Source.rename (Fin.castLE h) e).property

def Slot.sameRead (h : m ≤ n) (a : Expr ζ ℓ m) (b : Expr ζ ℓ n)
    (fuel : UInt32 := Cache.unlimited) : Option (PLift (Slot.read h a = b)) := do
  let ⟨_, hab⟩ ← unpack (Cache.sameRenamed ⟨m, le_rfl, h⟩ fuel a b)
  return ⟨by rw [Cache.Cut.ren_initial] at hab; exact (Slot.read_eq _ _).trans hab⟩

theorem Slot.read_wkN (h : m ≤ n) (e : Expr ζ ℓ m) (k : Nat) :
    read (h.trans (Nat.le_add_right n k)) e = (read h e).wkN k := by
  rw [Expr.wkN_eq_rename, read_eq, read_eq, Expr.rename_rename]
  rfl

structure Slot.Holds (s : Slot ζ ℓ) (e A : Expr ζ ℓ n) : Prop where
  fits : s.scope ≤ n
  value : read fits s.value = e
  type : read fits s.type = A

theorem Slot.here (e A : Expr ζ ℓ n) : (Slot.mk n e A).Holds e A :=
  ⟨le_rfl, by simp [read], by simp [read]⟩

theorem Slot.Holds.wkN {s : Slot ζ ℓ} (h : s.Holds e A) (k : Nat) :
    s.Holds (e.wkN k) (A.wkN k) := by
  have ⟨hs, hv, ht⟩ := h
  refine ⟨hs.trans (Nat.le_add_right n k), ?_, ?_⟩
  · rw [read_wkN hs, hv]
  · rw [read_wkN hs, ht]

structure TypedSubst (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (m : Nat) where
  slots : Vector (Slot ζ ℓ) m
  subst : Subst ζ ℓ m n
  type : Subst ζ ℓ m n
  valid : ∀ i : Fin m, slots[i.val].Holds (subst i) (type i)
  «ok» : E[Γ] ⊢ ok
  typed : ∀ v, E[Γ] ⊢ subst v : type v

namespace TypedSubst

section

variable (slots : Vector (Slot ζ ℓ) m) (σ ρ : Subst ζ ℓ m n)
  (hs : ∀ i : Fin m, slots[i.val].Holds (σ i) (ρ i))
  (hΓ : E[Γ] ⊢ ok) (ht : ∀ v, E[Γ] ⊢ σ v : ρ v)

include hs hΓ ht in
def pack : TypedSubst E Γ m :=
  ⟨slots, σ, ρ, hs, hΓ, ht⟩

include hs hΓ ht in
@[inline] def packImpl : TypedSubst E Γ m where
  slots := slots
  subst i := Slot.read (hs i).fits slots[i.val].value
  type i := Slot.read (hs i).fits slots[i.val].type
  valid i := ⟨(hs i).fits, rfl, rfl⟩
  «ok» := hΓ
  typed i := by rw [(hs i).value, (hs i).type]; exact ht i

@[csimp] theorem pack_eq_packImpl : @pack = @packImpl := by
  funext ζ E ℓ n Γ m slots σ ρ hs hΓ ht
  simp [pack, packImpl, fun i => (hs i).value, fun i => (hs i).type]

end

def id (hΓ : E[Γ] ⊢ ok) : TypedSubst E Γ n :=
  pack (Vector.ofFn fun i => ⟨n, .var i, Γ.get i⟩) Subst.id Γ.get
    (by intro i; simp [Subst.id, Slot.here]) hΓ hΓ.var

def extend (τ : TypedSubst E Γ m) (h : E[Γ] ⊢ e : A) : TypedSubst E Γ (m + 1) :=
  pack (τ.slots.push ⟨n, e, A⟩) (τ.subst.extend e) (τ.type.extend A) (by
    intro i
    cases i using Fin.lastCases with
    | last => simp [Slot.here]
    | cast i => simpa using τ.valid i) τ.ok <| by
    intro i
    cases i using Fin.lastCases with
    | last => simpa using h
    | cast i => simpa using τ.typed i

def liftN (τ : TypedSubst E Γ m) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) : TypedSubst E (Γ ++ Δ) (m + k) :=
  let slots := Vector.ofFn fun i : Fin k => Slot.mk (n + k) (.var (i.natAdd n))
    ((Γ ++ Δ).get (i.natAdd n))
  pack (τ.slots ++ slots) (τ.subst.liftN k)
    (Fin.append (fun i => (τ.type i).wkN k) (fun i => (Γ ++ Δ).get (i.natAdd n))) (by
      intro i
      cases i using Fin.addCases with
      | left i => simpa [Vector.getElem_append] using (τ.valid i).wkN k
      | right i => simp [slots, Slot.here]) (hΔ.appendCtxWF τ.ok) <| by
    intro i
    cases i using Fin.addCases with
    | left i => simpa using (τ.typed i).wkN (Δ := Δ)
    | right i => simpa using (hΔ.appendCtxWF τ.ok).var (i.natAdd n)

def lift (τ : TypedSubst E Γ m) (h : E[Γ] ⊢ A typ) :
    TypedSubst E (Γ.snoc A) (m + 1) :=
  τ.liftN (Δ := .snoc .nil A) (.snoc .nil (h.imp fun _ h => ⟨trivial, h⟩))

end TypedSubst

end Metalean.Checker.Shared

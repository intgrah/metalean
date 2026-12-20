/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Syntax.Ctx

@[expose] public section

namespace Metalean.Checker.Frontend.Intrinsic

variable {ζ : Sigs} {ℓ m n a k : Nat}

def liftMap? (ρ : Fin m → Option (Fin n)) : Fin (m + 1) → Option (Fin (n + 1)) :=
  fun v => if h : v.val < m then (ρ ⟨v.val, h⟩).map Fin.castSucc else some (Fin.last n)

def liftMapN? (ρ : Fin m → Option (Fin n)) : (k : Nat) → Fin (m + k) → Option (Fin (n + k))
  | 0 => ρ
  | k + 1 => liftMap? (liftMapN? ρ k)

mutual

def rename? {m n : Nat} (ρ : Fin m → Option (Fin n)) : Expr ζ ℓ m → Option (Expr ζ ℓ n)
  | .var v => (ρ v).map .var
  | .sort l => some (.sort l)
  | .const η ls => some (.const η ls)
  | .ind (ι := ι) η s ls ps as is => do
    some (.ind η s ls (← Fin.mapM fun p => rename? ρ (ps p))
      (← Fin.mapM fun i => rename? (liftMapN? ρ (ι.arity i)) (as i))
      (← Fin.mapM fun i => rename? ρ (is i)))
  | .ctor (ι := ι) η s c ls ps as fds recFds => do
    some (.ctor η s c ls (← Fin.mapM fun p => rename? ρ (ps p))
      (← Fin.mapM fun i => rename? (liftMapN? ρ (ι.arity i)) (as i))
      (← Fin.mapM fun f => rename? ρ (fds f))
      (← Fin.mapM fun r => rename? ρ (recFds r)))
  | .proj idx maj => .proj idx <$> rename? ρ maj
  | .recr (ι := ι) η s ls ps as vs preds sections b is maj => do
    some (.recr η s ls (← Fin.mapM fun p => rename? ρ (ps p))
      (← Fin.mapM fun i => rename? (liftMapN? ρ (ι.arity i)) (as i)) vs
      (← Fin.mapM fun i => rename? (liftMap? (liftMapN? ρ (ι.arity i))) (preds i))
      (← Fin.mapM fun i => rename? (liftMap? (liftMapN? ρ (ι.arity i))) (sections i))
      (← renameBlockElim? ρ b) (← Fin.mapM fun i => rename? ρ (is i)) (← rename? ρ maj))
  | .quot η l α r => do some (.quot η l (← rename? ρ α) (← rename? ρ r))
  | .quotMk η l α r x => do
    some (.quotMk η l (← rename? ρ α) (← rename? ρ r) (← rename? ρ x))
  | .quotLift η l₁ l₂ α r β f h x => do
    some (.quotLift η l₁ l₂ (← rename? ρ α) (← rename? ρ r) (← rename? ρ β)
      (← rename? ρ f) (← rename? ρ h) (← rename? ρ x))
  | .quotInd η l α r β f x => do
    some (.quotInd η l (← rename? ρ α) (← rename? ρ r) (← rename? ρ β)
      (← rename? ρ f) (← rename? ρ x))
  | .app e₁ e₂ => do some (.app (← rename? ρ e₁) (← rename? ρ e₂))
  | .lam domain body => do some (.lam (← rename? ρ domain) (← rename? (liftMap? ρ) body))
  | .forallE domain body => do
    some (.forallE (← rename? ρ domain) (← rename? (liftMap? ρ) body))
  | .letE type value body => do
    some (.letE (← rename? ρ type) (← rename? ρ value) (← rename? (liftMap? ρ) body))

def renameFieldElim? {m n : Nat} (ρ : Fin m → Option (Fin n)) {α : IndArity} {d : FieldSig α} :
    FieldElim ζ ℓ m d → Option (FieldElim ζ ℓ n d)
  | .skip => some .skip
  | .pi q => .pi <$> renameFieldElim? (liftMap? ρ) q
  | .leaf => some .leaf
  | .input => some .input
  | .nested (κ := κ) b es => do
    some (.nested (← renameBlockElim? ρ b)
      (← Fin.mapM fun i => renameFieldElim? (liftMapN? ρ (κ.arity i)) (es i)))

def renameBlockElim? {m n : Nat} (ρ : Fin m → Option (Fin n)) {ι : IndSig} :
    BlockElim ζ ℓ m ι → Option (BlockElim ζ ℓ n ι)
  | ⟨u, ms, mins, qs⟩ => do
    return ⟨u, ← Fin.mapM fun t => rename? ρ (ms t),
      ← Fin.mapM fun t => Fin.mapM fun c => rename? ρ (mins t c),
      ← Fin.mapM fun t => Fin.mapM fun c => Fin.mapM fun j =>
        renameFieldElim? (liftMapN? ρ (ι.ctors t c).nfields) (qs t c j)⟩

end

def permuteMap? (a j : Nat) (π : Equiv.Perm (Fin k)) (o : Fin k) :
    Fin (a + o.val) → Option (Fin (a + j)) := fun v =>
  if h : v.val < a then some ⟨v.val, by omega⟩
  else do
    let j' := π.symm ⟨v.val - a, by omega⟩
    if h' : j'.val < j then some ⟨a + j'.val, by omega⟩ else none

def permuteAux? {b : Nat} (hb : b = a + k) (π : Equiv.Perm (Fin k))
    (Δ : Ctx ζ ℓ a b) : (j : Nat) → j ≤ k → Option (Ctx ζ ℓ a (a + j))
  | 0 => fun _ => some .nil
  | j + 1 => fun hj => do
    let Γ ← permuteAux? hb π Δ j (by omega)
    let o := π ⟨j, by omega⟩
    let t := Δ.entry (p := a + o.val) (by omega) (by omega)
    let t' ← rename? (permuteMap? a j π o) t
    some (Γ.snoc t')

def permute? {b : Nat} (hb : b = a + k) (π : Equiv.Perm (Fin k))
    (Δ : Ctx ζ ℓ a b) : Option (Ctx ζ ℓ a (a + k)) :=
  permuteAux? hb π Δ k (Nat.le_refl k)

end Metalean.Checker.Frontend.Intrinsic

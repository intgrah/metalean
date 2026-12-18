/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota.Naturality
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ ℓ' n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

namespace Inductive.IsStructure

variable {I : Inductive ζ ι} {I₁ : Inductive ζ₁ ι}

private theorem wk_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (Subst.wk : Subst ζ₁ ℓ n (n + 1)).map pre = Subst.wk := rfl

private theorem wk_instL (ls : Param ℓ → Level ℓ') :
    (Subst.wk : Subst ζ ℓ n (n + 1)){ls} = Subst.wk := rfl

@[simp] theorem indices_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c) :
    Subst.map pre.sigs (h.indices : Subst ζ₁ ℓ (ι.nindices s) n) = (h.map pre).indices :=
  funext h.no_indices.elim

@[simp] theorem indices_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c) :
    (h.indices : Subst ζ ℓ (ι.nindices s) n){ls} = h.indices :=
  funext h.no_indices.elim

@[simp] theorem projectionCases_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι)
    (x : Expr ζ₁ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields))
    (t : Fin ι.nsorts) (d : Fin (ι.nctors t)) :
    (h.projectionCases a x t d).map pre.sigs =
      (h.map pre).projectionCases (a.map pre.sigs) (x.map pre.sigs) t d := by
  obtain rfl := h.sort_unique t
  obtain rfl := h.ctor_unique d
  simp [projectionCases, Inductive.map, Ctor.map]
  rfl

@[simp] theorem projectionCases_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι)
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields))
    (t : Fin ι.nsorts) (d : Fin (ι.nctors t)) :
    (h.projectionCases a x t d){ls} = h.projectionCases a{ls} x{ls} t d := by
  obtain rfl := h.sort_unique t
  obtain rfl := h.ctor_unique d
  simp [projectionCases]

@[simp] theorem projection_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι) (u : Level ℓ) (type : Expr ζ₁ ℓ (n + 1))
    (x : Expr ζ₁ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    (h.projection a u type x).map pre.sigs =
      (h.map pre).projection (a.map pre.sigs) u (type.map pre.sigs) (x.map pre.sigs) := by
  simp [projection, Eliminator.map, Inductive.map]
  rfl

@[simp] theorem projection_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι) (u : Level ℓ) (type : Expr ζ ℓ (n + 1))
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    (h.projection a u type x){ls} = h.projection a{ls} u{ls} type{ls} x{ls} := by
  change (h.projection a u type x).instL ls = _
  simp [projection, Eliminator.instL]
  funext i
  exact Level.inst_inst a.levels ls (I.inputLevels i)

@[simp] theorem projTerm_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι) (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ₁ ℓ n) :
    (h.projTerm a f maj).map pre.sigs =
      (h.map pre).projTerm (a.map pre.sigs) f (maj.map pre.sigs) := by
  induction f using WellFoundedLT.induction generalizing n with
  | ind f ih =>
    rw [projTerm_eq_recr h a f maj,
      projTerm_eq_recr (h.map pre) (a.map pre.sigs) f (maj.map pre.sigs)]
    simp [projType, Ctor.ordinaryFieldExpr, Inductive.map]
    congr 2
    have hb : (a.subst Subst.wk).map pre.sigs = (a.map pre.sigs).subst Subst.wk := by
      simp [wk_map]
    rw [← hb]
    congr 1
    funext i
    exact ih _ i.isLt _ _

@[simp] theorem projTerm_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι) (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    (h.projTerm a f maj){ls} = h.projTerm a{ls} f maj{ls} := by
  induction f using WellFoundedLT.induction generalizing n with
  | ind f ih =>
    rw [projTerm_eq_recr h a f maj, projTerm_eq_recr h a{ls} f maj{ls}]
    simp [projType, Ctor.ordinaryFieldExpr]
    congr 2
    have hb : (a.subst Subst.wk){ls} = a{ls}.subst Subst.wk := by
      simp [wk_instL]
    rw [← hb]
    congr 1
    funext i
    exact ih _ i.isLt _ _

@[simp] theorem projType_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι) (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ₁ ℓ n) :
    (h.projType a f maj).map pre.sigs =
      (h.map pre).projType (a.map pre.sigs) f (maj.map pre.sigs) := by
  simp [projType, Inductive.map]
  rfl

@[simp] theorem projType_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι) (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    (h.projType a f maj){ls} = h.projType a{ls} f maj{ls} := by
  simp [projType, InstLevel.inst_tuple]

@[simp] theorem projRecursiveType_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι) (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ₁ ℓ n) :
    (h.projRecursiveType a j maj).map pre.sigs =
      (h.map pre).projRecursiveType (a.map pre.sigs) j (maj.map pre.sigs) := by
  simp [projRecursiveType, Inductive.map]
  congr 1
  funext f
  exact h.projTerm_map pre a f maj

@[simp] theorem projRecursiveType_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι) (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) :
    (h.projRecursiveType a j maj){ls} = h.projRecursiveType a{ls} j maj{ls} := by
  simp [projRecursiveType, InstLevel.inst_tuple]

@[simp] theorem projRecursive_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι) (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ₁ ℓ n) :
    (h.projRecursive a j maj).map pre.sigs =
      (h.map pre).projRecursive (a.map pre.sigs) j (maj.map pre.sigs) := by
  have hl : (((I₁.map pre.sigs).ctors s c).recursive j).level E₂ (I₁.map pre.sigs) Level.param =
      ((I₁.ctors s c).recursive j).level E₁ I₁ Level.param :=
    RecField.level_map pre I₁ Level.param ((I₁.ctors s c).recursive j)
  simp [projRecursive, wk_map, hl, -RecField.level_instL]
  rfl

@[simp] theorem projRecursive_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι) (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) :
    (h.projRecursive a j maj){ls} = h.projRecursive a{ls} j maj{ls} := by
  simp [projRecursive, wk_instL, -RecField.level_instL]
  rfl

@[simp] theorem rebuildTerm_map (pre : E₁.Prefix E₂) (h : I₁.IsStructure E₁ s c)
    (a : IndArgs ζ₁ ℓ n ι) (maj : Expr ζ₁ ℓ n) :
    (h.rebuildTerm a maj).map pre.sigs =
      (h.map pre).rebuildTerm (a.map pre.sigs) (maj.map pre.sigs) := by
  simp [rebuildTerm]
  congr 1
  · funext f
    exact h.projTerm_map pre a f maj
  · funext j
    exact h.projRecursive_map pre a j maj

@[simp] theorem rebuildTerm_instL (ls : Param ℓ → Level ℓ') (h : I.IsStructure E s c)
    (a : IndArgs ζ ℓ n ι) (maj : Expr ζ ℓ n) :
    (h.rebuildTerm a maj){ls} = h.rebuildTerm a{ls} maj{ls} := by
  simp [rebuildTerm, InstLevel.inst_tuple]

end Inductive.IsStructure

namespace Env.IsStructure

theorem map (pre : Env.Prefix E₁ E₂) {η : Head ζ₁ (.inductive ι)}
    (h : (E₁.get η).block.IsStructure E₁ s c) :
    (E₂.get (η.map pre.sigs)).block.IsStructure E₂ s c := by
  rw [Env.get_map, Entry.block_map]
  exact h.map pre

@[simp high] theorem projTerm_map (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι)
    (h : (E₁.get a.head).block.IsStructure E₁ s c) (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ₁ ℓ n) :
    (h.projTerm a f maj).map pre.sigs =
      (map pre h).projTerm (a.map pre.sigs) f (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.projTerm_map]
  generalize map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

@[simp high] theorem projType_map (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι)
    (h : (E₁.get a.head).block.IsStructure E₁ s c) (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ₁ ℓ n) :
    (h.projType a f maj).map pre.sigs =
      (map pre h).projType (a.map pre.sigs) f (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.projType_map]
  generalize map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

@[simp high] theorem projRecursiveType_map (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι)
    (h : (E₁.get a.head).block.IsStructure E₁ s c) (j : Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ₁ ℓ n) :
    (h.projRecursiveType a j maj).map pre.sigs =
      (map pre h).projRecursiveType (a.map pre.sigs) j (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.projRecursiveType_map]
  generalize map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

@[simp high] theorem projRecursive_map (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι)
    (h : (E₁.get a.head).block.IsStructure E₁ s c) (j : Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ₁ ℓ n) :
    (h.projRecursive a j maj).map pre.sigs =
      (map pre h).projRecursive (a.map pre.sigs) j (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.projRecursive_map]
  generalize map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

@[simp high] theorem rebuildTerm_map (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι)
    (h : (E₁.get a.head).block.IsStructure E₁ s c) (maj : Expr ζ₁ ℓ n) :
    (h.rebuildTerm a maj).map pre.sigs =
      (map pre h).rebuildTerm (a.map pre.sigs) (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.rebuildTerm_map]
  generalize map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

end Env.IsStructure

end Metalean

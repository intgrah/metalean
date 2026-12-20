/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Recursor

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ ℓ' n m : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}

private theorem wk_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (Subst.wk : Subst ζ₁ ℓ n (n + 1)).map pre = Subst.wk := rfl

private theorem wk_instL (ls : Param ℓ → Level ℓ') :
    (Subst.wk : Subst ζ ℓ n (n + 1)){ls} = Subst.wk := rfl

namespace Eliminator

@[simp] theorem args_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι) :
    (F.map pre).args = F.args.map pre := rfl

@[simp] theorem args_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι) :
    F{ls}.args = F.args{ls} := rfl

@[simp] theorem level_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι) :
    (F.map pre).level = F.level := rfl

@[simp] theorem level_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι) :
    F{ls}.level = F.level{ls} := rfl

@[simp] theorem motive_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι) (s : Fin ι.nsorts) :
    (F.map pre).motive s = (F.motive s).map pre := rfl

@[simp] theorem motive_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) :
    F{ls}.motive s = (F.motive s){ls} := rfl

@[simp] theorem minor_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (F.map pre).minor s c = (F.minor s c).map pre := rfl

@[simp] theorem minor_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    F{ls}.minor s c = (F.minor s c){ls} := rfl

@[simp] theorem choices_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields) :
    (F.map pre).choices s c j = (F.choices s c j).map pre := rfl

@[simp] theorem choices_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields) :
    F{ls}.choices s c j = (F.choices s c j).instL ls := rfl

@[simp] theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m)
    (F : Eliminator ζ₁ ℓ n ι) : (F.subst σ).map pre = (F.map pre).subst (σ.map pre) := by
  simp [map, subst]

@[simp] theorem instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ n m)
    (F : Eliminator ζ ℓ n ι) : (F.subst σ){ls} = F{ls}.subst σ{ls} := by
  change (F.subst σ).instL ls = (F.instL ls).subst σ{ls}
  simp [instL, subst]

@[simp] theorem apply_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ₁ ℓ (ι.nindices s) n) (x : Expr ζ₁ ℓ n) :
    (F.apply s is x).map pre = (F.map pre).apply s (is.map pre) (x.map pre) := rfl

@[simp] theorem apply_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) (x : Expr ζ ℓ n) :
    (F.apply s is x){ls} = F{ls}.apply s is{ls} x{ls} := rfl

@[simp] theorem motiveType_map (pre : E₁.Prefix E₂) (F : Eliminator ζ₁ ℓ n ι) (s : Fin ι.nsorts) :
    (F.motiveType s E₁).map pre.sigs = (F.map pre.sigs).motiveType s E₂ := by
  simp [motiveType, Env.get_map pre]
  rfl

@[simp] theorem motiveType_instL (ls : Param ℓ → Level ℓ') (E : Env ζ) (F : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) : (F.motiveType s E){ls} = F{ls}.motiveType s E := by
  simp [motiveType]
  rfl

end Eliminator

namespace Lifting

@[simp] theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m) (a : Lifting ζ₁ ℓ n) :
    (a.subst σ).map pre = (a.map pre).subst (σ.map pre) := by
  simp [map, subst]

@[simp] theorem instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ n m) (a : Lifting ζ ℓ n) :
    (a.subst σ){ls} = a{ls}.subst σ{ls} := by
  change (a.subst σ).instL ls = (a.instL ls).subst σ{ls}
  simp [instL, subst]

@[simp] theorem const_map (pre : Sigs.Prefix ζ₁ ζ₂) (t : Expr ζ₁ ℓ n) (u : Level ℓ) :
    (const t u).map pre = const (t.map pre) u := by
  simp [const, map]

@[simp] theorem const_instL (ls : Param ℓ → Level ℓ') (t : Expr ζ ℓ n) (u : Level ℓ) :
    (const t u){ls} = const t{ls} u{ls} := by
  change (const t u).instL ls = _
  simp [const, instL]

@[simp] theorem pi_map (pre : Sigs.Prefix ζ₁ ζ₂) (t : Expr ζ₁ ℓ n) (u : Level ℓ)
    (a : Lifting ζ₁ ℓ (n + 1)) : (pi t u a).map pre = pi (t.map pre) u (a.map pre) := by
  simp [pi, map, wk_map]

@[simp] theorem pi_instL (ls : Param ℓ → Level ℓ') (t : Expr ζ ℓ n) (u : Level ℓ)
    (a : Lifting ζ ℓ (n + 1)) : (pi t u a){ls} = pi t{ls} u{ls} a{ls} := by
  change (pi t u a).instL ls = pi t{ls} u{ls} (a.instL ls)
  simp [pi, instL, wk_instL]

@[simp] theorem ofEliminator_map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ₁ ℓ (ι.nindices s) n) :
    (ofEliminator F s is).map pre = ofEliminator (F.map pre) s (is.map pre) := by
  have h : (Subst.map pre (fun i => (is i).wk)) = (fun i => ((is.map pre) i).wk) := by
    funext i
    simp
  simp [ofEliminator, map, Subst.map, wk_map, h]

@[simp] theorem ofEliminator_instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) :
    (ofEliminator F s is){ls} = ofEliminator F{ls} s is{ls} := by
  have h : ((fun i => (is i).wk) : Subst ζ ℓ (ι.nindices s) (n + 1)){ls} =
      (fun i => (is{ls} i).wk) := by
    funext i
    exact Expr.instL_wk ls (is i)
  change (ofEliminator F s is).instL ls = ofEliminator F{ls} s is{ls}
  simp [ofEliminator, instL, wk_instL, h]

end Lifting

@[simp] theorem Eliminator.ofLiftings_map (pre : Sigs.Prefix ζ₁ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ₁ ℓ ι.nparams n)
    (as : (i : Fin ι.nnestables) → Lifting ζ₁ ℓ (n + ι.arity i)) (b : BlockElim ζ₁ ℓ n ι) :
    (ofLiftings η ls ps as b).map pre =
      ofLiftings (η.map pre) ls (ps.map pre) (fun i => (as i).map pre) (b.map pre) := by
  cases b
  rfl

@[simp] theorem Eliminator.ofLiftings_instL (ls : Param ℓ → Level ℓ')
    (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n)
    (as : (i : Fin ι.nnestables) → Lifting ζ ℓ (n + ι.arity i)) (b : BlockElim ζ ℓ n ι) :
    (ofLiftings η us ps as b){ls} =
      ofLiftings η us{ls} ps{ls} (fun i => (as i){ls}) (b.instL ls) := by
  cases b
  rfl

namespace RecField

@[simp] theorem skip_map (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι) (fd : RecField ζ₁ ℓ n d) :
    (fd.skip E₁ a).map pre.sigs = (fd.map pre.sigs).skip E₂ (a.map pre.sigs) := by
  simp [skip, Env.get_map pre]

@[simp] theorem skip_instL (ls : Param ℓ → Level ℓ') (E : Env ζ) (a : IndArgs ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) : (fd.skip E a){ls} = fd{ls}.skip E a{ls} := by
  simp [skip]

@[simp] theorem interpret_map (pre : E₁.Prefix E₂) (F : Eliminator ζ₁ ℓ n ι)
    (fd : RecField ζ₁ ℓ n d) (q : FieldElim ζ₁ ℓ n d) :
    (fd.interpret E₁ F q).map pre.sigs =
      (fd.map pre.sigs).interpret E₂ (F.map pre.sigs) (q.map pre.sigs) := by
  induction fd with
  | const | leaf => cases q <;> simp [map, interpret]
  | pi t u b ih => cases q <;> simp [map, interpret, wk_map, ih]
  | input xs =>
    cases q with
    | skip => simp [map, interpret]
    | input =>
      simp [map, interpret]
      rfl
  | @nested n κ fields t ds η ls ps args is ih =>
    cases q with
    | skip => simp [map, interpret]
    | nested b es =>
      simp [map, interpret, ih]

@[simp] theorem interpret_instL (ls : Param ℓ → Level ℓ') (E : Env ζ) (F : Eliminator ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) (q : FieldElim ζ ℓ n d) :
    (fd.interpret E F q){ls} = fd{ls}.interpret E F{ls} (q.instL ls) := by
  induction fd with
  | const | leaf => cases q <;> simp [inst_eq, instL, interpret]
  | pi t u b ih => cases q <;> simp [inst_eq, instL, interpret, wk_instL, ih]
  | input xs =>
    cases q with
    | skip => simp [inst_eq, instL, interpret]
    | input =>
      simp [inst_eq, instL, interpret]
      rfl
  | @nested n κ fields t ds η us ps args is ih =>
    cases q with
    | skip => simp [inst_eq, instL, interpret]
    | nested b es =>
      simp [inst_eq, instL, interpret, ih]

end RecField

end Metalean

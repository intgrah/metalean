/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Data.Tele
public import Metalean.Syntax.Expr.Application
import Metalean.Meta.DeriveFunctor

@[expose] public section

namespace Metalean

open CategoryTheory MonoidalCategory

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m p a b d k : Nat}

abbrev Ctx (ζ : Sigs) (ℓ : Nat) := Tele (Expr ζ ℓ)

@[reducible] instance {a b c : Nat} :
    HAppend (Ctx ζ ℓ a b) (Ctx ζ ℓ b c) (Ctx ζ ℓ a c) :=
  ⟨Tele.append⟩

namespace Ctx

attribute [local instance] Level.category

def get {n : Nat} (v : Var n) : Ctx ζ ℓ 0 n → Expr ζ ℓ n
  | .nil => nomatch v
  | .snoc (b := m) Γ t =>
    if h : v.val = m then t.wk else (Ctx.get (v.castLT (by omega)) Γ).wk

def substN (σ : Subst ζ ℓ m n) : (k : Nat) →
    Ctx ζ ℓ m (m + k) → Ctx ζ ℓ n (n + k)
  | 0, _ => .nil
  | k + 1, .snoc Γ t => .snoc (Ctx.substN σ k Γ) (t.subst (σ.liftN k))

@[simp] theorem substN_zero (σ : Subst ζ ℓ m n) (Δ : Ctx ζ ℓ m (m + 0)) :
    Δ.substN σ 0 = .nil :=
  rfl

@[reducible] def substFunctor (k : Nat) : @Functor Nat (Subst.category ζ ℓ) Type _ :=
  letI := Subst.category ζ ℓ
  { obj n := Ctx ζ ℓ n (n + k)
    map σ := ↾substN σ k
    map_id := by
      intro n
      ext Δ
      induction Δ using Tele.addInduction with
      | nil => rfl
      | snoc k Δ t ih =>
        exact congrArg₂ Tele.snoc ih ((Subst.shift k ⋙ Subst.functor ζ ℓ).map_id_apply _ t)
    map_comp := by
      intro m n p σ₁ σ₂
      ext Δ
      induction Δ using Tele.addInduction with
      | nil => rfl
      | snoc k Δ t ih =>
        exact congrArg₂ Tele.snoc ih ((Subst.shift k ⋙ Subst.functor ζ ℓ).map_comp_apply σ₁ σ₂ t) }

inductive Lifts (σ : Subst ζ ℓ m n) :
    {a b : Nat} → Ctx ζ ℓ m a → Ctx ζ ℓ n b → Subst ζ ℓ a b → Prop where
  | nil : Lifts σ .nil .nil σ
  | snoc {a b : Nat} {Δ₁ : Ctx ζ ℓ m a} {Δ₂ : Ctx ζ ℓ n b} {τ : Subst ζ ℓ a b}
    {t : Expr ζ ℓ a} :
    Lifts σ Δ₁ Δ₂ τ → Lifts σ (Δ₁.snoc t) (Δ₂.snoc (t.subst τ)) τ.lift

namespace Lifts

variable {σ : Subst ζ ℓ m n} {Δ₁ : Ctx ζ ℓ m a} {Δ₂ : Ctx ζ ℓ n b} {τ : Subst ζ ℓ a b}

theorem substN {k : Nat} {Δ : Ctx ζ ℓ m (m + k)} {Θ : Ctx ζ ℓ n (n + k)}
    (h : Δ.substN σ k = Θ) :
    Lifts σ Δ Θ (σ.liftN k) := by
  subst Θ
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Δ t ih => exact .snoc ih

theorem append {Θ₁ : Ctx ζ ℓ a p} {Θ₂ : Ctx ζ ℓ b d} {υ : Subst ζ ℓ p d}
    (hΔ : Lifts σ Δ₁ Δ₂ τ) (hΘ : Lifts τ Θ₁ Θ₂ υ) :
    Lifts σ (Δ₁ ++ Θ₁) (Δ₂ ++ Θ₂) υ := by
  induction hΘ with
  | nil => exact hΔ
  | snoc _ ih => exact .snoc ih

theorem foldr (h : Lifts σ Δ₁ Δ₂ τ)
    (α : letI := Subst.category ζ ℓ; Subst.functor ζ ℓ ⊗ (Subst.shift 1 ⋙ Subst.functor ζ ℓ) ⟶ Subst.functor ζ ℓ)
    (e : Expr ζ ℓ a) :
    letI := Subst.category ζ ℓ
    (Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ₁).subst σ =
      Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) (e.subst τ) Δ₂ := by
  let _ := Subst.category ζ ℓ
  induction h with
  | nil => rfl
  | @snoc a b Δ₁ Δ₂ τ t _ ih =>
    exact (ih (α.app a ⟨t, e⟩)).trans
      (congrArg (fun e => Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ₂)
        (α.naturality_apply τ ⟨t, e⟩).symm)

end Lifts

abbrev nil : Ctx ζ ℓ a a := #t[]

abbrev snoc : Ctx ζ ℓ a b → Expr ζ ℓ b → Ctx ζ ℓ a (b + 1) :=
  Tele.snoc

@[reducible] def map (pre : ζ₁ ⟶ ζ₂) (Γ : Ctx ζ₁ ℓ a b) : Ctx ζ₂ ℓ a b :=
  Tele.map (fun _ e => e.map pre) Γ

@[reducible, functor] def functor (ℓ a b : Nat) : Sigs ⥤ Type where
  __ := Functor.pi' (Expr.functor ℓ) ⋙ Tele.functor a b
  obj ζ := Ctx ζ ℓ a b
  map pre := ↾map pre

@[simp] theorem map_append (pre : ζ₁ ⟶ ζ₂)
    (Γ : Ctx ζ₁ ℓ a b) (Δ : Ctx ζ₁ ℓ b n) :
    Ctx.map pre (Γ ++ Δ) = Γ.map pre ++ Δ.map pre :=
  @Functor.map_comp _ (Tele.category _) _ (Tele.category _) (Tele.mapFunctor fun _ => ↾Expr.map pre) _ _ _ Γ Δ

@[simp] theorem get_map (pre : ζ₁ ⟶ ζ₂) (v : Var n)
    (Γ : Ctx ζ₁ ℓ 0 n) :
    (Γ.map pre).get v = (Γ.get v).map pre := by
  induction Γ with
  | nil => exact Fin.elim0 v
  | snoc Γ t ih =>
      simp!
      split
      · simp
      · exact (congrArg Expr.wk (ih _)).trans (Expr.map_wk pre _).symm

@[reducible] def levelFunctor (ζ : Sigs) (a b : Nat) : @Functor Nat Level.category Type _ :=
  Functor.pi' (fun n => (Expr.family n).obj ζ) ⋙ Tele.functor a b

def instL (ls : Param ℓ → Level ℓ') : Ctx ζ ℓ a b → Ctx ζ ℓ' a b :=
  Tele.map fun _ e => e{ls}

instance : InstLevel (Param ℓ → Level ℓ') (Ctx ζ ℓ a b) (Ctx ζ ℓ' a b) := ⟨instL⟩

@[simp] theorem inst_nil (ls : Param ℓ → Level ℓ') :
    (Tele.nil : Ctx ζ ℓ a a){ls} = .nil := rfl

@[simp] theorem inst_snoc (ls : Param ℓ → Level ℓ')
    (Γ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) :
    (Γ.snoc t){ls} = Tele.snoc Γ{ls} t{ls} := rfl

@[simp] theorem map_instL (pre : ζ₁ ⟶ ζ₂)
    (ls : Param ℓ → Level ℓ') (Γ : Ctx ζ₁ ℓ a b) :
    Γ{ls}.map pre = (Γ.map pre){ls} := by
  induction Γ with
  | nil => rfl
  | snoc Γ t ih => exact congrArg₂ Tele.snoc ih (t.map_instL pre ls)

@[simp] theorem map_substN (pre : ζ₁ ⟶ ζ₂)
    (σ : Subst ζ₁ ℓ m n) (k : Nat) (Δ : Ctx ζ₁ ℓ m (m + k)) :
    (Δ.substN σ k).map pre = (Δ.map pre).substN (σ.map pre) k := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih => exact congrArg₂ Tele.snoc ih (by simp)

def proj : {k : Nat} → (f : Fin k) → Ctx ζ ℓ a (a + k) → Expr ζ ℓ (a + f)
  | 0, f, _ => nomatch f
  | k + 1, f, .snoc Γ t =>
      if h : f.val = k then cast (by rw [h]; rfl) t
      else Γ.proj (f.castLT (by omega))

@[simp] theorem proj_last (Γ : Ctx ζ ℓ a (a + k)) (t : Expr ζ ℓ (a + k)) :
    (Γ.snoc t).proj (Fin.last k) = t := by
  simp [proj]

@[simp] theorem proj_castSucc (Γ : Ctx ζ ℓ a (a + k)) (t : Expr ζ ℓ (a + k))
    (f : Fin k) :
    (Γ.snoc t).proj f.castSucc = Γ.proj f := by
  simp [proj, f.isLt.ne]

@[simp] theorem map_proj (pre : ζ₁ ⟶ ζ₂) (f : Fin k)
    (Γ : Ctx ζ₁ ℓ a (a + k)) :
    (Γ.proj f).map pre = (Γ.map pre).proj f := by
  induction f using Fin.lastInduction with
  | last k => cases Γ; simp
  | cast f ih => cases Γ; simp [ih]

@[reducible] def piHom (ℓ a b : Nat) :=
  Tele.foldNatTrans (Expr.functor ℓ) (Expr.functor ℓ)
    (fun n => ((flipFunctor _ _ _).map (Expr.forallHom n)).app ℓ) a b

@[reducible] def lamHom (ℓ a b : Nat) :=
  Tele.foldNatTrans (Expr.functor ℓ) (Expr.functor ℓ)
    (fun n => ((flipFunctor _ _ _).map (Expr.lamHom n)).app ℓ) a b

@[reducible] def piLevelHom (ζ : Sigs) (a b : Nat) :=
  Tele.foldNatTrans (fun n => (Expr.family n).obj ζ) (fun n => (Expr.family n).obj ζ)
    (fun n => (Expr.forallHom n).app ζ) a b

@[reducible] def lamLevelHom (ζ : Sigs) (a b : Nat) :=
  Tele.foldNatTrans (fun n => (Expr.family n).obj ζ) (fun n => (Expr.family n).obj ζ)
    (fun n => (Expr.lamHom n).app ζ) a b

@[reducible] def foldSubstHom
    (α : letI := Subst.category ζ ℓ; Subst.functor ζ ℓ ⊗ (Subst.shift 1 ⋙ Subst.functor ζ ℓ) ⟶ Subst.functor ζ ℓ)
    (k : Nat) :
    letI := Subst.category ζ ℓ
    substFunctor k ⊗ (Subst.shift k ⋙ Subst.functor ζ ℓ) ⟶ Subst.functor ζ ℓ :=
  letI := Subst.category ζ ℓ
  { app _ := ↾fun ⟨Δ, e⟩ => Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ
    naturality := by
      intro m n σ
      ext ⟨Δ, e⟩
      exact ((Lifts.substN (σ := σ) (Δ := Δ) rfl).foldr α e).symm }

abbrev pi : Expr ζ ℓ n → Ctx ζ ℓ a n → Expr ζ ℓ a := Tele.foldr Expr.forallE
abbrev lam : Expr ζ ℓ n → Ctx ζ ℓ a n → Expr ζ ℓ a := Tele.foldr Expr.lam

@[simp] theorem map_pi (pre : ζ₁ ⟶ ζ₂) (e : Expr ζ₁ ℓ n)
    (Γ : Ctx ζ₁ ℓ a n) :
    (Γ.pi e).map pre = (Γ.map pre).pi (e.map pre) :=
  ((piHom ℓ a n).naturality_apply pre ⟨Γ, e⟩).symm

@[simp] theorem map_lam (pre : ζ₁ ⟶ ζ₂) (e : Expr ζ₁ ℓ n)
    (Γ : Ctx ζ₁ ℓ a n) :
    (Γ.lam e).map pre = (Γ.map pre).lam (e.map pre) :=
  ((lamHom ℓ a n).naturality_apply pre ⟨Γ, e⟩).symm

def entry {m : Nat} : Ctx ζ ℓ b m → b ≤ p → p < m → Expr ζ ℓ p
  | .nil => by omega
  | .snoc (b := c) Δ t => fun hb hp =>
      if h : p = c then h.symm ▸ t else Δ.entry hb (by omega)

@[simp] theorem entry_snoc_self (Δ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) (hb : a ≤ b)
    (hp : b < b + 1) :
    (Δ.snoc t).entry hb hp = t := by
  simp!

@[simp] theorem entry_snoc_of_lt (Δ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) (hb : a ≤ p)
    (hp : p < b + 1) (hlt : p < b) :
    (Δ.snoc t).entry hb hp = Δ.entry hb hlt := by
  simp! [show p ≠ b by omega]

theorem ext {a k : Nat} (Δ₁ Δ₂ : Ctx ζ ℓ a (a + k))
    (h : ∀ (p : Nat) (hp : a ≤ p) (hp' : p < a + k), Δ₁.entry hp hp' = Δ₂.entry hp hp') :
    Δ₁ = Δ₂ := by
  induction k with
  | zero =>
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil => rfl
      | snoc Γ _ => exact absurd Γ.le (Nat.not_succ_le_self _)
    | snoc Γ _ => exact absurd Γ.le (Nat.not_succ_le_self _)
  | succ k ih =>
    have .snoc Γ₁ t₁ := Δ₁
    have .snoc Γ₂ t₂ := Δ₂
    have htop := h (a + k) (Nat.le_add_right a k) (by omega)
    rw [entry_snoc_self, entry_snoc_self] at htop
    refine congrArg₂ Tele.snoc (ih Γ₁ Γ₂ fun p hp hp' => ?_) htop
    have hp₂ := h p hp (by omega)
    rwa [entry_snoc_of_lt _ _ _ _ hp', entry_snoc_of_lt _ _ _ _ hp'] at hp₂

@[simp] theorem get_last (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) :
    (Γ.snoc t).get (Fin.last n) = t.wk := by
  change dite _ _ _ = _
  simp

@[simp] theorem entry_map (pre : ζ₁ ⟶ ζ₂)
    (Γ : Ctx ζ₁ ℓ a b) (ha : a ≤ p) (hp : p < b) :
    (Γ.entry ha hp).map pre = (Γ.map pre).entry ha hp := by
  induction Γ with
  | nil => omega
  | @snoc b Γ t ih =>
    by_cases h : p = b
    · subst p
      simp!
    · simp! [h, ih]

@[simp] theorem entry_instL (ls : Param ℓ → Level ℓ')
    (Γ : Ctx ζ ℓ a b) (ha : a ≤ p) (hp : p < b) :
    (Γ.entry ha hp){ls} = (Γ{ls}).entry ha hp := by
  induction Γ with
  | nil => omega
  | @snoc b Γ t ih =>
    by_cases h : p = b
    · subst p
      simp! [instL]
    · simp! [instL, h, ih]

theorem proj_eq_entry (f : Fin k) (Γ : Ctx ζ ℓ a (a + k)) :
    Γ.proj f = Γ.entry (by omega) (by omega) := by
  induction f using Fin.lastInduction with
  | last k =>
    have .snoc Γ t := Γ
    simp!
  | cast f ih =>
    have .snoc Γ t := Γ
    simpa! [f.isLt.ne] using ih Γ

@[simp] theorem entry_append_left (Γ : Ctx ζ ℓ a b)
    (Δ : Ctx ζ ℓ b d) (ha : a ≤ p) (hp : p < b) (hp' : p < d) :
    Ctx.entry (Γ ++ Δ) ha hp' = Γ.entry ha hp := by
  induction Δ with
  | nil => rfl
  | @snoc d Δ t ih =>
    have hpd : p < d := hp.trans_le (Tele.le Δ)
    simp! [hpd.ne]
    exact ih hpd

-- TODO ha is admissible via Γ.le.trans hb
theorem entry_append_right (Γ : Ctx ζ ℓ a b)
    (Δ : Ctx ζ ℓ b d) (ha : a ≤ p) (hb : b ≤ p) (hp : p < d) :
    Ctx.entry (Γ ++ Δ) ha hp = Δ.entry hb hp := by
  induction Δ with
  | nil => omega
  | @snoc d Δ t ih =>
    by_cases h : p = d
    · simp! [h]
    · simp! [h]
      exact ih (by omega)

theorem get_instL (ls : Param ℓ → Level ℓ') (Γ : Ctx ζ ℓ 0 n) (v : Var n) :
    (Γ.get v){ls} = Γ{ls}.get v := by
  induction Γ with
  | nil => exact Fin.elim0 v
  | @snoc n Γ t ih =>
    simp! [instL]
    split
    · exact Expr.instL_wk ls t
    · exact (Expr.instL_wk ls _).trans (congrArg Expr.wk (ih _))

@[simp] theorem instL_instL (ls₁ : Param ℓ → Level ℓ')
    (ls₂ : Param ℓ' → Level k)
    (Γ : Ctx ζ ℓ a b) :
    Γ{ls₁}{ls₂} = Γ{fun p => (ls₁ p){ls₂}} :=
  ((levelFunctor ζ a b).map_comp_apply ls₁ ls₂ Γ).symm

@[simp] theorem instL_substN (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ m n)
    {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) :
    (Δ.substN σ k){ls} =
      Ctx.substN σ{ls} k Δ{ls} := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
      apply congrArg₂ Tele.snoc ih
      rw [← Subst.instL_liftN]
      exact Expr.instL_subst ls (σ.liftN k) t

@[simp] theorem pi_instL (ls : Param ℓ → Level ℓ') (Δ : Ctx ζ ℓ a b)
    (e : Expr ζ ℓ b) :
    (Δ.pi e){ls} = Δ{ls}.pi e{ls} :=
  ((piLevelHom ζ a b).naturality_apply ls ⟨Δ, e⟩).symm

@[simp] theorem lam_instL (ls : Param ℓ → Level ℓ') (Δ : Ctx ζ ℓ a b)
    (e : Expr ζ ℓ b) :
    (Δ.lam e){ls} = Δ{ls}.lam e{ls} :=
  ((lamLevelHom ζ a b).naturality_apply ls ⟨Δ, e⟩).symm

@[simp] theorem instL_append (ls : Param ℓ → Level ℓ') (Γ : Ctx ζ ℓ a b)
    (Δ : Ctx ζ ℓ b k) :
    (Γ ++ Δ){ls} = Γ{ls} ++ Δ{ls} :=
  @Functor.map_comp _ (Tele.category _) _ (Tele.category _) (Tele.mapFunctor fun n => ((Expr.family n).obj ζ).map ls) _ _ _ Γ Δ

@[simp] theorem instL_param (Γ : Ctx ζ ℓ a b) :
    Γ{(Level.param : Param ℓ → Level ℓ)} = Γ :=
  (levelFunctor ζ a b).map_id_apply ℓ Γ

@[simp] def ofEntries : {k : Nat} → ((i : Fin k) → Expr ζ ℓ (n + i.val)) → Ctx ζ ℓ n (n + k)
  | 0 => fun _ => .nil
  | k + 1 => fun ts =>
    (ofEntries fun i => ts i.castSucc).snoc (ts (Fin.last k))

@[simp] theorem ofEntries_map (ts : (i : Fin k) → Expr ζ₁ ℓ (n + i.val))
    (pre : ζ₁ ⟶ ζ₂) :
    (ofEntries ts).map pre = ofEntries fun i => (ts i).map pre := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Tele.snoc · _) (ih fun i => ts i.castSucc)

@[simp] theorem ofEntries_instL (ts : (i : Fin k) → Expr ζ ℓ (n + i.val))
    (ls : Param ℓ → Level ℓ') :
    (ofEntries ts){ls} = ofEntries fun i => (ts i){ls} := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Tele.snoc · _) (ih fun i => ts i.castSucc)

@[simp] theorem entry_ofEntries (ts : (i : Fin k) → Expr ζ ℓ (n + i.val)) (f : Fin k) :
    (ofEntries ts).entry (p := n + f.val) (by omega) (by omega) = ts f := by
  induction f using Fin.lastInduction with
  | last k => simp!
  | cast f ih => simpa! [f.isLt.ne] using ih fun i => ts i.castSucc

def ofTypes (types : Fin k → Expr ζ ℓ n) : Ctx ζ ℓ n (n + k) :=
  ofEntries fun i => (types i).wkN i.val

@[simp] theorem ofTypes_map (types : Fin k → Expr ζ₁ ℓ n)
    (pre : ζ₁ ⟶ ζ₂) :
    (ofTypes types).map pre = ofTypes fun i => (types i).map pre := by
  simp [ofTypes]

@[simp] theorem ofTypes_instL (types : Fin k → Expr ζ ℓ n)
    (ls : Param ℓ → Level ℓ') :
    (ofTypes types){ls} = ofTypes types{ls} := by
  simp [ofTypes]

@[simp] theorem entry_ofTypes (types : Fin k → Expr ζ ℓ n) (f : Fin k) :
    (ofTypes types).entry (p := n + f.val) (by omega) (by omega) =
      (types f).wkN f.val :=
  entry_ofEntries _ f

@[simp] theorem get_append_ofTypes {k : Nat} (Γ : Ctx ζ ℓ 0 n)
    (types : Fin k → Expr ζ ℓ n) (f : Fin k) :
    get (Fin.natAdd n f) (Γ ++ ofTypes types) = (types f).wkN k := by
  induction f using Fin.lastInduction with
  | last k => simp! [ofTypes]
  | cast f ih =>
    simp! [ofTypes, f.isLt.ne]
    exact congrArg Expr.wk (ih fun i => types i.castSucc)

theorem ofEntries_substN (ts : (i : Fin k) → Expr ζ ℓ (n + i.val)) (σ : Subst ζ ℓ n m) :
    substN σ k (ofEntries ts) = ofEntries fun i => (ts i).subst (σ.liftN i.val) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Tele.snoc · _) (ih fun i => ts i.castSucc)

end Ctx

end Metalean

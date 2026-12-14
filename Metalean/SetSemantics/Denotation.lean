/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Env
public import Metalean.Meta.ZF
public import Metalean.SetTheory.ZFC.Aczel.Spine
public import Metalean.SetTheory.ZFC.Universe.Sort
public import Metalean.Syntax.Substitution
public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Quotient
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.SetTheory.ZFC.Erasure

@[expose] public section

namespace Metalean

open CategoryTheory ZFSet

universe u

noncomputable def quotientCarrier (n : Nat) (α r : ZFSet) : ZFSet :=
  propSet n (quotient α fun x y => [zf|r x y] = verum)

noncomputable def quotientMk (n : Nat) (α r a : ZFSet) : ZFSet :=
  propVal n (equivClosure α (fun x y => [zf|r x y] = verum) a)

noncomputable def quotientLift (n : Nat) (fn c : ZFSet) : ZFSet :=
  if n = 0 then [zf|fn c] else ZFSet.quotientLift (fun x => [zf|fn x]) c

abbrev IndSig.Key (ι : IndSig) := (s : Fin ι.nsorts) × Slots (ι.nindices s)

noncomputable def entryValue {m l n k : Nat} (s : Fin m) (c : Fin l)
    (args : Slots n × Slots k) : ZFSet :=
  pair (pair (numeral s.val) (numeral c.val)) (pair (encode args.1) (encode args.2))

structure IndSig.Interp (ι : IndSig) where
  level : Nat
  block : Slots.{u} ι.nparams → ι.Key → ZFSet.{u}
  run (level : Nat) (ps : Slots.{u} ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)) : ι.Key → ZFSet.{u} → ZFSet.{u}

abbrev Sig.levels : Sig → Nat
  | .const _ n => n
  | .inductive ι => ι.nlevels
  | .quot => 0

abbrev Sig.Value : Sig → Type (u + 1)
  | .const _ _ => ZFSet.{u}
  | .inductive ι => ι.Interp.{u}
  | .quot => PUnit

structure SemEnv (ζ : Sigs) (ℓ : Nat) where
  get {sig : Sig} (η : Head ζ sig) (ls : Fin sig.levels → Level ℓ) : sig.Value.{u}

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ ℓ' : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}

def SemEnv.instL (ε : SemEnv ζ ℓ') (ls : Param ℓ → Level ℓ') : SemEnv ζ ℓ where
  get η us := ε.get η us{ls}

def SemEnv.Agrees (pre : ζ₁ ⟶ ζ₂) (ε₁ : SemEnv ζ₁ ℓ) (ε₂ : SemEnv ζ₂ ℓ) : Prop :=
  ∀ {sig} (η : Head ζ₁ sig) ls, ε₂.get (η.map pre) ls = ε₁.get η ls

theorem SemEnv.Agrees.trans {pre₁ : ζ₁ ⟶ ζ₂} {pre₂ : ζ₂ ⟶ ζ₃}
    {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ} {ε₃ : SemEnv ζ₃ ℓ}
    (h₁ : SemEnv.Agrees pre₁ ε₁ ε₂) (h₂ : SemEnv.Agrees pre₂ ε₂ ε₃) :
    SemEnv.Agrees (pre₁ ≫ pre₂) ε₁ ε₃ := by
  intro sig η ls
  have he : η.map (pre₁ ≫ pre₂) = (η.map pre₁).map pre₂ :=
    (Head.functor sig).map_comp_apply pre₁ pre₂ η
  rw [he, h₂, h₁]

namespace Expr

set_option hygiene false in
notation:max ε:max "[" ν "; " γ "]⟦" e "⟧" => Expr.denote ε ν γ e

noncomputable def denote {n : Nat} (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Fin n → ZFSet) : Expr ζ ℓ n → ZFSet
  | .var v =>
    γ v
  | .sort l =>
    S_ (l.eval ν)
  | .const η ls =>
    ε.get η ls
  | .ind η s ls ps is =>
    (ε.get η ls).block (ε[ν; γ]⟦ps ·⟧) ⟨s, (ε[ν; γ]⟦is ·⟧)⟩
  | .ctor η s c ls _ fds recFds =>
    propVal (ε.get η ls).level (entryValue s c ((ε[ν; γ]⟦fds ·⟧), (ε[ν; γ]⟦recFds ·⟧)))
  | .recr η s ls l ps _ mins is maj =>
    (ε.get η ls).run (l.eval ν) (ε[ν; γ]⟦ps ·⟧) (ε[ν; γ]⟦mins · ·⟧)
      ⟨s, (ε[ν; γ]⟦is ·⟧)⟩ ε[ν; γ]⟦maj⟧
  | .quot _ l α r =>
    quotientCarrier (l.eval ν) ε[ν; γ]⟦α⟧ ε[ν; γ]⟦r⟧
  | .quotMk _ l α r a =>
    quotientMk (l.eval ν) ε[ν; γ]⟦α⟧ ε[ν; γ]⟦r⟧ ε[ν; γ]⟦a⟧
  | .quotLift _ l₁ l₂ _ _ _ f _ a =>
    propVal (l₂.eval ν) (quotientLift (l₁.eval ν) ε[ν; γ]⟦f⟧ ε[ν; γ]⟦a⟧)
  | .quotInd _ _ _ _ _ _ _ => proof
  | .app f a =>
    Aczel.app ε[ν; γ]⟦f⟧ ε[ν; γ]⟦a⟧
  | .lam t body =>
    Aczel.lam ε[ν; γ]⟦t⟧ fun x => ε[ν; Fin.snoc γ x]⟦body⟧
  | .forallE t body =>
    Aczel.pi ε[ν; γ]⟦t⟧ fun x => ε[ν; Fin.snoc γ x]⟦body⟧
  | .letE _ value body =>
    ε[ν; Fin.snoc γ ε[ν; γ]⟦value⟧]⟦body⟧

@[app_unexpander denote]
meta def denote_unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $ε $ν $γ $e) => `($ε[$ν; $γ]⟦$e⟧)
  | _ => throw ()

notation:max ε:max "[" γ "]⟦" e "⟧" => denote ε ![] γ e

@[simp] theorem denote_map {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ}
    (pre : ζ₁ ⟶ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ₁ ℓ n) :
    ε₂[ν; γ]⟦e.map pre⟧ = ε₁[ν; γ]⟦e⟧ := by
  unfold SemEnv.Agrees at hmap
  induction e <;> simp! [*]

@[simp] theorem denote_instL {ℓ' n : Nat} (ε : SemEnv ζ ℓ')
    (ν : Param ℓ' → Nat) (ls : Param ℓ → Level ℓ') (γ : Fin n → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e{ls}⟧ =
      (ε.instL ls)[Level.eval ν ∘ ls; γ]⟦e⟧ := by
  induction e <;> simp! [Level.eval_inst, SemEnv.instL, *]

private theorem denote_snoc_lift {m n : Nat} (γ : Fin n → ZFSet) (ρ : Ren m n) (x : ZFSet) :
    Fin.snoc γ x ∘ ρ.lift = Fin.snoc (γ ∘ ρ) x := by
  funext v
  cases v using Fin.lastCases <;> simp

@[simp] theorem denote_rename {m n : Nat} (γ : Fin n → ZFSet) (ρ : Ren m n) (e : Expr ζ ℓ m) :
    ε[ν; γ]⟦e.rename ρ⟧ = ε[ν; γ ∘ ρ]⟦e⟧ := by
  induction e generalizing n <;> simp! [denote_snoc_lift, *]

@[simp] theorem denote_wkFrom {n : Nat} (γ : Fin (n + 1) → ZFSet) (cut : Nat) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e.wkFrom cut⟧ = ε[ν; fun v => γ (Ren.wkFrom cut v)]⟦e⟧ :=
  e.denote_rename γ (Ren.wkFrom cut)

@[simp] theorem denote_wk {n : Nat} (γ : Fin n → ZFSet) (x : ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; Fin.snoc γ x]⟦e.wk⟧ = ε[ν; γ]⟦e⟧ := by
  rw [wk, denote_wkFrom]
  congr 1
  funext v
  simp

@[simp] theorem denote_wkN {n k : Nat} (γ : Fin (n + k) → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e.wkN k⟧ = ε[ν; fun v => γ (v.castAdd k)]⟦e⟧ := by
  simp [wkN_eq_rename, Ren.wkN, Function.comp_def]

@[simp] theorem denote_wkClosed {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ 0) :
    ε[ν; γ]⟦e.wkClosed⟧ = ε[ν; ![]]⟦e⟧ := by
  induction n with
  | zero => simp! [Subsingleton.elim γ ![]]
  | succ n ih =>
    rw [wkClosed, ← Fin.snoc_init_self γ, denote_wk]
    exact ih _

theorem denote_substLiftN {m n k : Nat} (γ : Fin (n + k) → ZFSet)
    (σ : Subst ζ ℓ m n) :
    (ε[ν; γ]⟦σ.liftN k ·⟧) =
      Fin.append (ε[ν; fun v => γ (v.castAdd k)]⟦σ ·⟧)
        fun v => γ (Fin.natAdd n v) := by
  funext v
  cases v using Fin.addCases <;> simp!

private theorem denote_substLift {m n : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n) (x : ZFSet) :
    (ε[ν; Fin.snoc γ x]⟦σ.lift ·⟧) = Fin.snoc (ε[ν; γ]⟦σ ·⟧) x := by
  funext v
  cases v using Fin.lastCases <;> simp!

@[simp] theorem denote_subst {m n : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    ε[ν; γ]⟦e.subst σ⟧ = ε[ν; (ε[ν; γ]⟦σ ·⟧)]⟦e⟧ := by
  induction e generalizing n <;> simp! [denote_substLift, *]

theorem denote_substLiftN_append {m n k : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n)
    (values : Fin k → ZFSet) (e : Expr ζ ℓ (m + k)) :
    ε[ν; Fin.append γ values]⟦e.subst (σ.liftN k)⟧ =
      ε[ν; Fin.append (ε[ν; γ]⟦σ ·⟧) values]⟦e⟧ := by
  rw [denote_subst, denote_substLiftN]
  simp

@[simp] theorem denote_inst {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ n)
    (e' : Expr ζ ℓ (n + 1)) :
    ε[ν; γ]⟦e'.inst e⟧ = ε[ν; Fin.snoc γ ε[ν; γ]⟦e⟧]⟦e'⟧ := by
  rw [inst, denote_subst]
  congr 1
  funext v
  cases v using Fin.lastCases <;> simp! [Subst.id]

@[simp] theorem denote_apps {k n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ n)
    (args : Fin k → Expr ζ ℓ n) :
    ε[ν; γ]⟦e.apps args⟧ = Aczel.apps ε[ν; γ]⟦e⟧
      (ε[ν; γ]⟦args ·⟧) := by
  induction args using Fin.snocInduction generalizing e with
  | elim0 => simp [Aczel.apps]
  | snoc args arg ih =>
    have h := Fin.comp_snoc (denote ε ν γ) args arg
    simp only [Function.comp_def] at h
    simp! [apps_last, ih, h]

@[simp] theorem denote_applyBound {k n : Nat} (γ : Fin (n + k) → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e.applyBound k⟧ = Aczel.apps
      ε[ν; fun v => γ (v.castAdd k)]⟦e⟧ fun v => γ (Fin.natAdd n v) := by
  simp! [applyBound_eq_apps]

end Expr

end Metalean

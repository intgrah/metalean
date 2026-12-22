/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Quotient
public import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open ZFSet

universe u

noncomputable def quotientCarrier (α r : ZFSet) : ZFSet :=
  quotient α fun x y => [zf|r x y] = verum

noncomputable def quotientMk (α r a : ZFSet) : ZFSet :=
  equivClosure α (fun x y => [zf|r x y] = verum) a

abbrev IndSig.Key (ι : IndSig) := (s : Fin ι.nsorts) × Slots (ι.nindices s)

noncomputable def entryValue {m l n k : Nat} (s : Fin m) (c : Fin l)
    (fields : Slots n) (posFields : Slots k) : ZFSet :=
  pair (pair (numeral s.val) (numeral c.val)) (pair (encode fields) (encode posFields))

noncomputable def decodeFields : ZFSet → Σ n, Slots n :=
  Function.invFun fun xs => encode xs.2

noncomputable def fieldValue (v : ZFSet) (idx : Nat) : ZFSet :=
  let fs := decodeFields (fst (snd v))
  let rs := decodeFields (snd (snd v))
  if h : idx < fs.1 + rs.1 then Fin.append fs.2 rs.2 ⟨idx, h⟩ else proof

private theorem decodeFields_encode {k : Nat} (xs : Slots.{u} k) :
    decodeFields (encode xs) = ⟨k, xs⟩ :=
  Function.leftInverse_invFun encode_sigma_injective ⟨k, xs⟩

@[simp] theorem fieldValue_proof (idx : Nat) : fieldValue (proof : ZFSet.{u}) idx = proof := by
  have h : decodeFields (∅ : ZFSet.{u}) = ⟨0, Fin.elim0⟩ := decodeFields_encode Fin.elim0
  simp [fieldValue, h]

theorem fieldValue_entryValue {m l : Nat} {σ : CtorSig} {s : Fin m} {c : Fin l}
    {fs : Slots.{u} σ.nfields} {rs : Slots.{u} σ.nposFields} (f : σ.Field) :
    fieldValue (entryValue s c fs rs) f.index = Sum.elim fs rs f := by
  rw [fieldValue, entryValue, snd_pair, fst_pair, snd_pair, decodeFields_encode, decodeFields_encode]
  cases f with
  | inl i =>
    have hi : i.val < σ.nfields + σ.nposFields := by omega
    rw [CtorSig.Field.index, dite_eq_left hi]
    exact Fin.append_left fs rs i
  | inr j =>
    have hj : σ.nfields + j.val < σ.nfields + σ.nposFields := by omega
    rw [CtorSig.Field.index, dite_eq_left hj]
    exact Fin.append_right fs rs j

inductive SemChoice : {α : IndArity} → FieldSig α → Type (u + 1) where
  | skip {α : IndArity} {d : FieldSig α} : SemChoice d
  | pi {α : IndArity} {d : FieldSig α} (body : ZFSet.{u} → SemChoice d) :
    SemChoice (.pi d)
  | leaf {α : IndArity} {s : Fin α.nsorts} : SemChoice (.leaf s)
  | input {α : IndArity} {i : Fin α.nnestables} : SemChoice (.input i)
  | nested {α κ : IndArity}
    {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ}
    {t : Fin κ.nsorts} {ds : Fin κ.nnestables → FieldSig α}
    (mins : (s : Fin κ.nsorts) → Slots.{u} (κ.nctors s))
    (qs : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → (j : Fin (κ.ctors s c).nposFields) →
      Slots.{u} (κ.ctors s c).nfields → SemChoice (fields s c j))
    (es : (i : Fin κ.nnestables) → Slots.{u} (κ.arity i) → SemChoice (ds i)) :
    SemChoice (.nested κ fields t ds)

abbrev IndSig.Inputs (ι : IndSig) :=
  (i : Fin ι.nnestables) → Slots.{u} (ι.arity i) → Set ZFSet.{u}

abbrev IndSig.Sections (ι : IndSig) :=
  (i : Fin ι.nnestables) → Slots.{u} (ι.arity i) → ZFSet.{u} → ZFSet.{u}

abbrev IndSig.Choices (ι : IndSig) :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
    Slots.{u} (ι.ctors s c).nfields → SemChoice.{u} (ι.fields s c j)

structure IndSig.Interp (ι : IndSig) where
  level : Nat
  carrier (ps : Slots.{u} ι.nparams) : ι.Inputs.{u} →o (ι.Key.{u} → Set ZFSet.{u})
  run (ps : Slots.{u} ι.nparams) (hs : ι.Sections.{u})
    (mins : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)) (qs : ι.Choices.{u}) :
    ι.Key.{u} → ZFSet.{u} → ZFSet.{u}

noncomputable def IndSig.Interp.block {ι : IndSig} (J : ι.Interp) (ps : Slots ι.nparams)
    (as : ι.Inputs) (key : ι.Key) : ZFSet :=
  (⋃₀ S_ J.level).sep fun x => x ∈ J.carrier ps as key

abbrev Sig.levels : Sig → Nat
  | .const _ n => n
  | .inductive ι => ι.nlevels
  | .init_quot => 0

abbrev Sig.Value : Sig → Type (u + 1)
  | .const _ _ => ZFSet.{u}
  | .inductive ι => ι.Interp.{u}
  | .init_quot => PUnit

structure SemEnv (ζ : Sigs) (ℓ : Nat) where
  get {sig : Sig} (η : Head ζ sig) (ls : Fin sig.levels → Level ℓ) : sig.Value.{u}

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ ℓ' : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}

def SemEnv.instL (ε : SemEnv ζ ℓ') (ls : Param ℓ → Level ℓ') : SemEnv ζ ℓ where
  get η us := ε.get η us{ls}

abbrev SemEnv.Agrees (pre : Sigs.Prefix ζ₁ ζ₂) (ε₁ : SemEnv ζ₁ ℓ) (ε₂ : SemEnv ζ₂ ℓ) : Prop :=
  ∀ {sig} (η : Head ζ₁ sig) ls, ε₂.get (η.map pre) ls = ε₁.get η ls

theorem SemEnv.Agrees.trans {pre₁ : Sigs.Prefix ζ₁ ζ₂} {pre₂ : Sigs.Prefix ζ₂ ζ₃}
    {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ} {ε₃ : SemEnv ζ₃ ℓ}
    (h₁ : SemEnv.Agrees pre₁ ε₁ ε₂) (h₂ : SemEnv.Agrees pre₂ ε₂ ε₃) :
    SemEnv.Agrees (pre₁.trans pre₂) ε₁ ε₃ := by
  intro sig η ls
  rw [← Head.map_map, h₂, h₁]


set_option hygiene false in
notation:max ε:max "[" ν "; " γ "]⟦" e "⟧" => Expr.denote ε ν γ e

mutual

noncomputable def Expr.denote {n : Nat} (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Fin n → ZFSet) : Expr ζ ℓ n → ZFSet
  | .var v =>
    γ v
  | .sort l =>
    S_ (l.eval ν)
  | .const η ls =>
    ε.get η ls
  | .ind η s ls ps as is =>
    (ε.get η ls).block (ε[ν; γ]⟦ps ·⟧)
      (fun i xs => {x | x ∈ ε[ν; Fin.append γ xs]⟦as i⟧}) ⟨s, (ε[ν; γ]⟦is ·⟧)⟩
  | .ctor η s c ls _ _ fds posFds =>
    propVal (ε.get η ls).level (entryValue s c (ε[ν; γ]⟦fds ·⟧) (ε[ν; γ]⟦posFds ·⟧))
  | .proj idx maj => fieldValue ε[ν; γ]⟦maj⟧ idx
  | .recr η s ls ps _ _ _ hs b is maj =>
    let ⟨mins, qs⟩ := b.denote ε ν γ
    (ε.get η ls).run (ε[ν; γ]⟦ps ·⟧)
      (fun i xs x => ε[ν; Fin.snoc (Fin.append γ xs) x]⟦hs i⟧) mins qs
      ⟨s, (ε[ν; γ]⟦is ·⟧)⟩ ε[ν; γ]⟦maj⟧
  | .quot _ _ α r =>
    quotientCarrier ε[ν; γ]⟦α⟧ ε[ν; γ]⟦r⟧
  | .quotMk _ _ α r a =>
    quotientMk ε[ν; γ]⟦α⟧ ε[ν; γ]⟦r⟧ ε[ν; γ]⟦a⟧
  | .quotLift _ _ _ _ _ _ f _ a =>
    quotientLift (fun x => [zf|$(ε[ν; γ]⟦f⟧) x]) ε[ν; γ]⟦a⟧
  | .quotInd _ _ _ _ _ _ _ => proof
  | .app f a =>
    Aczel.app ε[ν; γ]⟦f⟧ ε[ν; γ]⟦a⟧
  | .lam t body =>
    Aczel.lam ε[ν; γ]⟦t⟧ fun x => ε[ν; Fin.snoc γ x]⟦body⟧
  | .forallE t body =>
    Aczel.pi ε[ν; γ]⟦t⟧ fun x => ε[ν; Fin.snoc γ x]⟦body⟧
  | .letE _ value body =>
    ε[ν; Fin.snoc γ ε[ν; γ]⟦value⟧]⟦body⟧

noncomputable def FieldElim.denote {n : Nat} {α : IndArity} {d : FieldSig α}
    (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n) : FieldElim ζ ℓ n d → SemChoice d
  | .skip => .skip
  | .pi q => .pi fun x => q.denote ε ν (γ.snoc x)
  | .leaf => .leaf
  | .input => .input
  | .nested b es =>
    let ⟨mins, qs⟩ := b.denote ε ν γ
    .nested mins qs fun i xs => (es i).denote ε ν (Fin.append γ xs)

noncomputable def BlockElim.denote {n : Nat} {ι : IndSig}
    (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n) :
    BlockElim ζ ℓ n ι → ((s : Fin ι.nsorts) → Slots (ι.nctors s)) × ι.Choices
  | ⟨_, _, mins, qs⟩ =>
    ⟨(ε[ν; γ]⟦mins · ·⟧), fun s c j fs => (qs s c j).denote ε ν (Fin.append γ fs)⟩

end

theorem Subst.denote_extend {n m : Nat} (γ : Slots n)
    (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ n) :
    (ε[ν; γ]⟦σ.extend e ·⟧) = Fin.snoc (ε[ν; γ]⟦σ ·⟧) ε[ν; γ]⟦e⟧ :=
  Fin.comp_snoc (Expr.denote ε ν γ) σ e

namespace Expr

@[app_unexpander denote]
meta def denote_unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $ε $ν $γ $e) => `($ε[$ν; $γ]⟦$e⟧)
  | _ => throw ()

notation:max ε:max "[" γ "]⟦" e "⟧" => denote ε ![] γ e

@[simp] theorem denote_map {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ}
    (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ₁ ℓ n) :
    ε₂[ν; γ]⟦e.map pre⟧ = ε₁[ν; γ]⟦e⟧ := by
  induction e using Expr.rec
    (motive_3 := fun _ _ b => ∀ γ,
      (b.map pre).denote ε₂ ν γ = b.denote ε₁ ν γ)
    (motive_2 := fun _ _ _ q => ∀ γ,
      (q.map pre).denote ε₂ ν γ = q.denote ε₁ ν γ) <;>
    simp! [FieldElim.denote, BlockElim.denote, hmap, *]

@[simp] theorem denote_instL {ℓ' n : Nat} (ε : SemEnv ζ ℓ')
    (ν : Param ℓ' → Nat) (ls : Param ℓ → Level ℓ') (γ : Fin n → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e{ls}⟧ =
      (ε.instL ls)[Level.eval ν ∘ ls; γ]⟦e⟧ := by
  change ε[ν; γ]⟦e.instL ls⟧ = (ε.instL ls)[Level.eval ν ∘ ls; γ]⟦e⟧
  induction e using Expr.rec
    (motive_3 := fun _ _ b => ∀ γ,
      (b.instL ls).denote ε ν γ = b.denote (ε.instL ls) (Level.eval ν ∘ ls) γ)
    (motive_2 := fun _ _ _ q => ∀ γ,
      (q.instL ls).denote ε ν γ = q.denote (ε.instL ls) (Level.eval ν ∘ ls) γ) <;>
    simp! [FieldElim.denote, BlockElim.denote, SemEnv.instL, Level.eval_inst, *]

private theorem denote_snoc_lift {m n : Nat} (γ : Fin n → ZFSet) (ρ : Ren m n) (x : ZFSet) :
    Fin.snoc γ x ∘ ρ.lift = Fin.snoc (γ ∘ ρ) x := by
  funext v
  cases v using Fin.lastCases <;> simp

private theorem denote_append_liftN {m n k : Nat} (γ : Slots n) (ρ : Ren m n) (xs : Slots k) :
    Fin.append γ xs ∘ ρ.liftN k = Fin.append (γ ∘ ρ) xs := by
  induction xs using Fin.snocInduction with
  | elim0 => simp [Ren.liftN]
  | snoc xs x ih => simp [Fin.append_snoc, Ren.liftN, denote_snoc_lift, ih]

@[simp] theorem denote_rename {m n : Nat} (γ : Fin n → ZFSet) (ρ : Ren m n) (e : Expr ζ ℓ m) :
    ε[ν; γ]⟦e.rename ρ⟧ = ε[ν; γ ∘ ρ]⟦e⟧ := by
  induction e using Expr.rec
    (motive_3 := fun _ _ b => ∀ {n} (γ : Slots n) ρ,
      (b.rename ρ).denote ε ν γ = b.denote ε ν (γ ∘ ρ))
    (motive_2 := fun _ _ _ q => ∀ {n} (γ : Slots n) ρ,
      (q.rename ρ).denote ε ν γ = q.denote ε ν (γ ∘ ρ)) generalizing n <;>
    simp! [FieldElim.denote, BlockElim.denote, denote_snoc_lift, denote_append_liftN, *]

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

theorem denote_substLift {m n : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n) (x : ZFSet) :
    (ε[ν; Fin.snoc γ x]⟦σ.lift ·⟧) = Fin.snoc (ε[ν; γ]⟦σ ·⟧) x := by
  funext v
  cases v using Fin.lastCases <;> simp!

@[simp] theorem denote_subst {m n : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    ε[ν; γ]⟦e.subst σ⟧ = ε[ν; (ε[ν; γ]⟦σ ·⟧)]⟦e⟧ := by
  induction e using Expr.rec
    (motive_3 := fun _ _ b => ∀ {n} (γ : Slots n) σ,
      (b.subst σ).denote ε ν γ = b.denote ε ν (ε[ν; γ]⟦σ ·⟧))
    (motive_2 := fun _ _ _ q => ∀ {n} (γ : Slots n) σ,
      (q.subst σ).denote ε ν γ = q.denote ε ν (ε[ν; γ]⟦σ ·⟧)) generalizing n <;>
    simp! [FieldElim.denote, BlockElim.denote, denote_substLift, denote_substLiftN, *]

theorem denote_substLiftN_append {m n k : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n)
    (values : Fin k → ZFSet) (e : Expr ζ ℓ (m + k)) :
    ε[ν; Fin.append γ values]⟦e.subst (σ.liftN k)⟧ =
      ε[ν; Fin.append (ε[ν; γ]⟦σ ·⟧) values]⟦e⟧ := by
  rw [denote_subst, denote_substLiftN]
  simp

@[simp] theorem denote_inst {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ n)
    (e' : Expr ζ ℓ (n + 1)) :
    ε[ν; γ]⟦e'.inst e⟧ = ε[ν; Fin.snoc γ ε[ν; γ]⟦e⟧]⟦e'⟧ := by
  simp [inst, Subst.denote_extend, Subst.id, denote]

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

theorem Subst.denote_wk {n : Nat} (γ : Slots n) (x : ZFSet) :
    (ε[ν; Fin.snoc γ x]⟦Subst.wk ·⟧) = γ :=
  Fin.snoc_comp_castSucc

theorem Subst.denote_wkN {n k : Nat} (γ : Slots n) (xs : Slots k) :
    (ε[ν; Fin.append γ xs]⟦Subst.wkN k ·⟧) = γ :=
  funext (Fin.append_left γ xs)

namespace FieldElim

variable {α : IndArity} {d : FieldSig α}

@[simp] theorem denote_map {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ}
    (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {n : Nat} (γ : Slots n) (q : FieldElim ζ₁ ℓ n d) :
    (q.map pre).denote ε₂ ν γ = q.denote ε₁ ν γ := by
  induction q using FieldElim.rec
    (motive_3 := fun _ _ b => ∀ γ,
      (b.map pre).denote ε₂ ν γ = b.denote ε₁ ν γ)
    (motive_1 := fun _ e => ∀ γ, ε₂[ν; γ]⟦e.map pre⟧ = ε₁[ν; γ]⟦e⟧) <;>
    simp! [FieldElim.denote, BlockElim.denote, hmap, *]

@[simp] theorem denote_instL {ℓ' n : Nat} (ε : SemEnv ζ ℓ')
    (ν : Param ℓ' → Nat) (ls : Param ℓ → Level ℓ') (γ : Slots n) (q : FieldElim ζ ℓ n d) :
    (q.instL ls).denote ε ν γ = q.denote (ε.instL ls) (Level.eval ν ∘ ls) γ := by
  induction q using FieldElim.rec
    (motive_3 := fun _ _ b => ∀ γ,
      (b.instL ls).denote ε ν γ = b.denote (ε.instL ls) (Level.eval ν ∘ ls) γ)
    (motive_1 := fun _ e => ∀ γ, ε[ν; γ]⟦e.instL ls⟧ =
      (ε.instL ls)[Level.eval ν ∘ ls; γ]⟦e⟧) <;>
    simp! [FieldElim.denote, BlockElim.denote, SemEnv.instL, Level.eval_inst, *]

@[simp] theorem denote_rename {m n : Nat} (γ : Slots n) (ρ : Ren m n) (q : FieldElim ζ ℓ m d) :
    (q.rename ρ).denote ε ν γ = q.denote ε ν (γ ∘ ρ) := by
  induction q using FieldElim.rec
    (motive_3 := fun _ _ b => ∀ {n} (γ : Slots n) ρ,
      (b.rename ρ).denote ε ν γ = b.denote ε ν (γ ∘ ρ))
    (motive_1 := fun _ e => ∀ {n} (γ : Slots n) ρ,
      ε[ν; γ]⟦e.rename ρ⟧ = ε[ν; γ ∘ ρ]⟦e⟧) generalizing n <;>
    simp! [FieldElim.denote, BlockElim.denote, Expr.denote_snoc_lift, Expr.denote_append_liftN, *]

@[simp] theorem denote_subst {m n : Nat} (γ : Slots n) (σ : Subst ζ ℓ m n)
    (q : FieldElim ζ ℓ m d) :
    (q.subst σ).denote ε ν γ = q.denote ε ν (ε[ν; γ]⟦σ ·⟧) := by
  induction q using FieldElim.rec
    (motive_3 := fun _ _ b => ∀ {n} (γ : Slots n) σ,
      (b.subst σ).denote ε ν γ = b.denote ε ν (ε[ν; γ]⟦σ ·⟧))
    (motive_1 := fun _ e => ∀ {n} (γ : Slots n) σ,
      ε[ν; γ]⟦e.subst σ⟧ = ε[ν; (ε[ν; γ]⟦σ ·⟧)]⟦e⟧) generalizing n <;>
    simp! [FieldElim.denote, BlockElim.denote, Expr.denote_substLift, Expr.denote_substLiftN, *]

end FieldElim

end Metalean

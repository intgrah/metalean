/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Data.Fin
public import Metalean.Meta.ZF
public import Metalean.SetTheory.ZFC.Aczel.Universe
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Quotient
public import Metalean.Syntax.Inductive.Iota.Substitution
public import Metalean.Syntax.Substitution
public import Metalean.Typing.Env.Defs

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev Slots (n : Nat) : Type (u + 1) := Fin n → ZFSet.{u}

abbrev Domains (n : Nat) := (i : Fin n) → Slots.{u} i.val → ZFSet.{u}

namespace Domains

variable {n : Nat}

/-- Each component belongs to the domain determined by the preceding components. -/
def Fits (D : Domains n) (xs : Slots n) : Prop :=
  ∀ i, xs i ∈ D i (fun j => xs (j.castLE i.isLt.le))

/-- At every tuple fitting the preceding domains, the next domain belongs to `U`. -/
def Bounded (D : Domains n) (U : ZFSet) : Prop :=
  ∀ (i : Fin n) (xs : Slots i.val),
  Fits (n := i.val) (fun j => D (j.castLE i.isLt.le)) xs → D i xs ∈ U

variable {D : Domains (n + 1)} {xs : Slots (n + 1)} {level : Nat} {U : ZFSet}

theorem Fits.init (h : D.Fits xs) : Fits (Fin.init D) (Fin.init xs) :=
  fun i => h i.castSucc

theorem Fits.last (h : D.Fits xs) : xs (Fin.last n) ∈ D (Fin.last n) (Fin.init xs) :=
  h (Fin.last n)

theorem Fits.snoc {ys : Slots n} {x : ZFSet} (h : Fits (Fin.init D) ys)
    (hx : x ∈ D (Fin.last n) ys) : D.Fits (Fin.snoc ys x) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    change (Fin.snoc ys x : Slots (n + 1)) (Fin.last n) ∈
      D (Fin.last n) (Fin.init (Fin.snoc ys x : Slots (n + 1)))
    simpa using hx
  | cast i =>
    change (Fin.snoc ys x : Slots (n + 1)) i.castSucc ∈
      D i.castSucc (fun j => (Fin.snoc ys x : Slots (n + 1)) (j.castLE i.isLt.le).castSucc)
    simp only [Fin.snoc_castSucc]
    exact h i

theorem Bounded.init (h : D.Bounded U) : Bounded (Fin.init D) U :=
  fun i => h i.castSucc

theorem Bounded.last (h : D.Bounded U) {ys : Slots n} (hy : Fits (Fin.init D) ys) :
    D (Fin.last n) ys ∈ U :=
  h _ _ hy

theorem Fits.mem_type {D : Domains n} {xs : Slots n} (h : D.Fits xs) (hd : D.Bounded (U_ level))
    (i : Fin n) : xs i ∈ U_ level :=
  mem_type_of_mem (hd i (fun j => xs (j.castLE i.isLt.le))
    fun j => h (j.castLE i.isLt.le)) (h i)

theorem card_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {D : Domains.{u} n} (hd : D.Bounded (V_ κ.ord)) :
    Cardinal.mk (Subtype D.Fits) < Cardinal.lift.{u + 1} κ := by
  induction n with
  | zero =>
    have hone : Unique (Subtype D.Fits) := ⟨⟨⟨![], nofun⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hκ.lift.isRegular.aleph0_le
  | succ n ih =>
    let f (x : Subtype D.Fits) :
        (y : Subtype (Fits (Fin.init D))) × D (Fin.last n) y.val :=
      ⟨⟨Fin.init x.val, x.property.init⟩, x.val (Fin.last n), x.property.last⟩
    have hinj : Function.Injective f := by
      intro x y h
      have hi := congrArg (fun p => p.1.val) h
      have hl := congrArg (fun p => p.2.val) h
      apply Subtype.ext
      rw [← Fin.snoc_init_self x.val, ← Fin.snoc_init_self y.val]
      exact congr(Fin.snoc $hi $hl)
    apply (Cardinal.mk_le_of_injective hinj).trans_lt
    rw [Cardinal.mk_sigma]
    exact Cardinal.sum_lt_of_isRegular hκ.isRegular.lift (ih hd.init) fun y => by
      rw [ZFSet.cardinalMk_coe_sort]
      exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann hκ (hd.last y.property))

noncomputable def fold (F : ZFSet → (ZFSet → ZFSet) → ZFSet) :
    {n : Nat} → Domains n → (Slots n → ZFSet) → ZFSet
  | 0 => fun _ leaf => leaf ![]
  | n + 1 => fun D leaf =>
    fold F (Fin.init D) fun xs => F (D (Fin.last n) xs) fun x => leaf (Fin.snoc xs x)

variable {D : Domains n} {xs : Slots n} {leaf cod : Slots n → ZFSet}

theorem apps_mem {fn : ZFSet} (hf : fn ∈ D.fold Aczel.pi cod) (h : D.Fits xs) :
    Aczel.apps fn xs ∈ cod xs := by
  induction n with
  | zero => rw [Subsingleton.elim xs ![]]; exact hf
  | succ n ih =>
    have hx := Aczel.app_mem (ih (cod := fun ys =>
      Aczel.pi (D (Fin.last n) ys) fun y => cod (Fin.snoc ys y)) hf h.init) h.last
    simpa [← Aczel.apps_snoc] using hx

theorem Fits.apps_lam (h : D.Fits xs) :
    Aczel.apps (D.fold Aczel.lam leaf) xs = leaf xs := by
  induction n with
  | zero => rw [Subsingleton.elim xs ![]]; rfl
  | succ n ih =>
    have he := ih (leaf := fun ys => Aczel.lam (D (Fin.last n) ys) fun y =>
      leaf (Fin.snoc ys y)) h.init
    rw [fold, ← Fin.snoc_init_self xs, Aczel.apps_snoc, he]
    exact Aczel.app_lam h.last

theorem lam_mem_pi (h : ∀ xs, D.Fits xs → leaf xs ∈ cod xs) :
    D.fold Aczel.lam leaf ∈ D.fold Aczel.pi cod := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    rw [fold, fold]
    exact ih fun xs hxs => Aczel.lam_mem_pi fun x hx => h _ (Fits.snoc hxs hx)

theorem fold_congr (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hF : ∀ A f₁ f₂, (∀ x ∈ A, f₁ x = f₂ x) → F A f₁ = F A f₂)
    {leaf₁ leaf₂ : Slots n → ZFSet} (h : ∀ xs, D.Fits xs → leaf₁ xs = leaf₂ xs) :
    D.fold F leaf₁ = D.fold F leaf₂ := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    simp only [fold]
    exact ih fun xs hxs => hF _ _ _ fun x hx => h _ (Fits.snoc hxs hx)

theorem lam_apps {fn : ZFSet} (hf : fn ∈ D.fold Aczel.pi cod) :
    D.fold Aczel.lam (Aczel.apps fn) = fn := by
  induction n with
  | zero =>
    change Aczel.apps fn ![] = fn
    rfl
  | succ n ih =>
    rw [fold] at hf ⊢
    refine Eq.trans ?_ (ih hf)
    apply fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    intro xs hxs
    simpa using Aczel.lam_app (apps_mem hf hxs)

theorem pi_mem_truth (h : ∀ xs, cod xs ∈ truth) : D.fold Aczel.pi cod ∈ truth := by
  induction n with
  | zero => exact h ![]
  | succ n ih =>
    rw [fold]
    exact ih fun _ => Aczel.pi_mem_truth fun _ _ => h _

theorem lam_mem_type (hd : D.Bounded (U_ level)) (h : ∀ xs, D.Fits xs → leaf xs ∈ U_ level) :
    D.fold Aczel.lam leaf ∈ U_ level := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    rw [fold]
    exact ih hd.init fun xs hxs => Aczel.lam_mem_vonNeumann
      (Cardinal.inaccessible_isInaccessible level) (hd.last hxs) fun x hx => h _ (Fits.snoc hxs hx)

end Domains

section Denotation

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
  rw [fieldValue, entryValue, snd_pair, fst_pair, snd_pair, decodeFields_encode,
    decodeFields_encode]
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
    {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields →
      FieldSig κ}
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

/-- A semantic environment assigns a value to each declaration at each universe instantiation. -/
structure SemEnv (ζ : Sigs) (ℓ : Nat) where
  get {sig : Sig} (η : Head ζ sig) (ls : Fin sig.levels → Level ℓ) : sig.Value.{u}

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ ℓ' : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}

def SemEnv.instL (ε : SemEnv ζ ℓ') (ls : Param ℓ → Level ℓ') : SemEnv ζ ℓ where
  get η us := ε.get η us{ls}

abbrev SemEnv.Agrees (pre : ζ₁ ≤ ζ₂) (ε₁ : SemEnv ζ₁ ℓ) (ε₂ : SemEnv ζ₂ ℓ) : Prop :=
  ∀ {sig} (η : Head ζ₁ sig) ls, ε₂.get (η.map pre) ls = ε₁.get η ls

theorem SemEnv.Agrees.trans {pre₁ : ζ₁ ≤ ζ₂} {pre₂ : ζ₂ ≤ ζ₃}
    {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ} {ε₃ : SemEnv ζ₃ ℓ}
    (h₁ : SemEnv.Agrees pre₁ ε₁ ε₂) (h₂ : SemEnv.Agrees pre₂ ε₂ ε₃) :
    SemEnv.Agrees (pre₁.trans pre₂) ε₁ ε₃ := by
  intro sig η ls
  exact (h₂ (η.map pre₁) ls).trans (h₁ η ls)


set_option hygiene false in
notation3:max (name := Expr.denote.notation) (prettyPrint := false)
  ε:max (noWs) "[" ν "; " γ "]⟦" e "⟧" => Expr.denote ε ν γ e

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
  | .pi q => .pi fun x => q.denote ε ν (Fin.snoc γ x)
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

attribute [inherit_doc Expr.denote] Expr.denote.notation

theorem Subst.denote_extend {n m : Nat} (γ : Slots n)
    (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ n) :
    (ε[ν; γ]⟦σ.extend e ·⟧) = Fin.snoc (ε[ν; γ]⟦σ ·⟧) ε[ν; γ]⟦e⟧ :=
  Fin.comp_snoc (Expr.denote ε ν γ) σ e

namespace Expr

@[app_unexpander denote]
meta def denote_unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $ε $ν $γ $e) => `($ε[$ν; $γ]⟦$e⟧)
  | _ => throw ()

@[inherit_doc denote] notation3:max ε:max (noWs) "[" γ "]⟦" e "⟧" => denote ε ![] γ e

@[simp] theorem denote_map {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ}
    (pre : ζ₁ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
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
    (pre : ζ₁ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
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

end Denotation

section Realization

section

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n}

/--
`γ` realises `Γ` if each component belongs to the denotation of its declared type
at the preceding components.
-/
def SemCtx (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Domains.Fits (fun i xs => ε[ν; xs]⟦Γ.entry (Nat.zero_le i.val) i.isLt⟧) γ

@[inherit_doc SemCtx] notation3:65 ε:max (noWs) "[" ν "]" " ⊨ " γ " : " Γ:lead => SemCtx ε ν γ Γ

theorem SemCtx.nil {γ : Slots 0} : ε[ν] ⊨ γ : #t[] := nofun

theorem SemCtx.snoc {t : Expr ζ ℓ n} {x : ZFSet}
    (hΓ : ε[ν] ⊨ γ : Γ) (hx : x ∈ ε[ν; γ]⟦t⟧) :
    ε[ν] ⊨ Fin.snoc γ x : Γ.snoc t := by
  apply Domains.Fits.snoc
  · intro i
    simp only [Fin.init, Ctx.entry_snoc_of_lt _ _ _ _ i.isLt]
    exact hΓ i
  · simpa using hx

theorem SemCtx.get (hΓ : ε[ν] ⊨ γ : Γ) (v : Var n) :
    γ v ∈ ε[ν; γ]⟦Γ.get v⟧ := by
  rw [Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl, Expr.denote_rename]
  exact hΓ v

/--
At `ε`, `ν` and `γ`, the two terms have the same denotation and it belongs to the
denotation of their common type.
-/
structure SemDefeq (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : ε[ν; γ]⟦e₁⟧ = ε[ν; γ]⟦e₂⟧
  mem : ε[ν; γ]⟦e₁⟧ ∈ ε[ν; γ]⟦t⟧

@[inherit_doc SemDefeq] notation3:65 ε:max (noWs) "[" ν "; " γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead =>
    SemDefeq ε ν γ e₁ e₂ t
@[inherit_doc SemDefeq] notation3:65 ε:max (noWs) "[" γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead =>
    SemDefeq ε ![] γ e₁ e₂ t

/-- Every derivable term equality holds at every realisation of its context for `ε` and `ν`. -/
def SemSound (E : Env ζ) (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) : Prop :=
  ∀ {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}, E[Γ] ⊢ e₁ ≡ e₂ : t →
  ∀ γ, ε[ν] ⊨ γ : Γ → ε[ν; γ] ⊨ e₁ ≡ e₂ : t

end

variable {ζ : Sigs} {ℓ : Nat}
  {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {a k : Nat} {Γ : Ctx ζ ℓ 0 a}

open scoped Classical in
noncomputable def Ctx.domains (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (Γ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots a) : Domains k :=
  fun i xs => if ε[ν] ⊨ γ : Γ then ε[ν; Fin.append γ xs]⟦Δ.proj i⟧ else ∅

open scoped Classical in
theorem Ctx.domains_init (Δ : Ctx ζ ℓ a (a + k)) (t : Expr ζ ℓ (a + k)) (γ : Slots a) :
    Fin.init (Ctx.domains ε ν Γ (Δ.snoc t) γ) = Ctx.domains ε ν Γ Δ γ := by
  funext i xs
  simp [Ctx.domains, Fin.init]

theorem SemCtx.append {Δ : Ctx ζ ℓ a (a + k)} {γ : Slots a} {xs : Slots k}
    (hγ : ε[ν] ⊨ γ : Γ) (h : (Ctx.domains ε ν Γ Δ γ).Fits xs) :
    ε[ν] ⊨ Fin.append γ xs : (Γ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => simpa using hγ
  | snoc k Δ t ih =>
    have hp := h.init
    rw [Ctx.domains_init] at hp
    have hx := h.last
    simp only [Ctx.domains, Ctx.proj_last, ite_eq_left hγ] at hx
    rw [← Fin.snoc_init_self xs, Fin.append_snoc]
    exact (ih hp).snoc hx

section

variable {ζ₁ : Sigs} {ℓ₁ : Nat} {ε₁ : SemEnv ζ₁ ℓ} {pre : ζ₁ ≤ ζ}
  {Γ₁ : Ctx ζ₁ ℓ 0 a}

theorem Ctx.denotes_fold_subst {n count : Nat}
    (Δ : Ctx ζ₁ ℓ₁ a (a + count)) (ls : Param ℓ₁ → Level ℓ)
    (hmap : SemEnv.Agrees pre ε₁ ε)
    (K : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ (n + 1) → Expr ζ ℓ n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε[ν; γ]⟦K t e⟧ = F ε[ν; γ]⟦t⟧ (fun x => ε[ν; Fin.snoc γ x]⟦e⟧))
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : ε₁[ν] ⊨ δ : Γ₁) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    {e : Expr ζ ℓ (n + count)} {leaf : Slots count → ZFSet}
    (he : ∀ values : Slots count, ε[ν; Fin.append γ values]⟦e⟧ = leaf values) :
    ε[ν; γ]⟦Tele.foldr K e (Ctx.substN σ count (Δ.map pre){ls})⟧ =
      (Ctx.domains ε₁ ν Γ₁ Δ{ls} δ).fold F leaf := by
  induction Δ using Tele.addInduction with
  | nil =>
    change ε[ν; γ]⟦e⟧ = leaf ![]
    simpa using he ![]
  | snoc count Δ t ih =>
    simp only [Domains.fold, Ctx.inst_snoc, Ctx.domains_init]
    apply ih (e := K ((t.map pre){ls}.subst (σ.liftN count)) e)
    intro values
    rw [hK, Expr.denote_substLiftN_append, hσ, ← Expr.map_instL, Expr.denote_map _ hmap]
    simp only [Ctx.domains, Ctx.proj_last, ite_eq_left hδ]
    congr 1
    funext x
    simpa [Fin.append_snoc] using he (Fin.snoc values x)

theorem Ctx.denote_pi_subst {n count : Nat}
    (Δ : Ctx ζ₁ ℓ₁ a (a + count)) (ls : Param ℓ₁ → Level ℓ)
    (hmap : SemEnv.Agrees pre ε₁ ε)
    (σ : Subst ζ ℓ a n) (γ : Slots n) (δ : Slots a)
    (hδ : ε₁[ν] ⊨ δ : Γ₁) (hσ : (ε[ν; γ]⟦σ ·⟧) = δ)
    (e : Expr ζ ℓ (n + count)) :
    ε[ν; γ]⟦(Ctx.substN σ count (Δ.map pre){ls}).pi e⟧ =
      (Ctx.domains ε₁ ν Γ₁ Δ{ls} δ).fold Aczel.pi fun values => ε[ν; Fin.append γ values]⟦e⟧ :=
  Ctx.denotes_fold_subst Δ ls hmap Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    σ γ δ hδ hσ (e := e) (leaf := fun values => ε[ν; Fin.append γ values]⟦e⟧) (fun _ => rfl)

end

theorem Expr.denote_pi_ofTypes {count : Nat} (types : Fin count → Expr ζ ℓ a)
    (e : Expr ζ ℓ (a + count)) (γ : Slots a) :
    ε[ν; γ]⟦(Ctx.ofTypes types).pi e⟧ =
      Domains.fold Aczel.pi (n := count) (fun i _ => ε[ν; γ]⟦types i⟧)
        (fun values => ε[ν; Fin.append γ values]⟦e⟧) := by
  induction count with
  | zero => simp [Ctx.pi, Ctx.ofTypes, Domains.fold]
  | succ count ih =>
    change ε[ν; γ]⟦(Ctx.ofTypes fun i : Fin count => types i.castSucc).pi
      (.forallE ((types (Fin.last count)).wkN count) e)⟧ = _
    rw [ih, Domains.fold]
    congr 1
    funext values
    simp [Expr.denote, Fin.append_snoc]

theorem TeleWF.domsIn {E : Env ζ} {Δ : Ctx ζ ℓ a (a + k)} {level : Nat}
    (hsound : SemSound E ε ν) (hΔ : E[Γ] ⊢ Δ ctx[fun l => l.eval ν ≤ level + 1])
    (γ : Slots a) : (Ctx.domains ε ν Γ Δ γ).Bounded (U_ level) := by
  induction Δ using Tele.addInduction with
  | nil => nofun
  | snoc k Δ t ih =>
    have .snoc hp ht := hΔ
    intro i
    cases i using Fin.lastCases with
    | cast i =>
      have hi := ih hp
      rw [← Ctx.domains_init Δ t] at hi
      exact hi i
    | last =>
      intro xs hxs
      change Domains.Fits (Fin.init (Ctx.domains ε ν Γ (Δ.snoc t) γ)) xs at hxs
      rw [Ctx.domains_init] at hxs
      have ⟨l, hl, ht⟩ := ht
      simp only [Ctx.domains, Ctx.proj_last]
      split
      · next hγ => exact mem_type_of_mem_sort hl (hsound ht _ (hγ.append hxs)).mem
      · exact empty_mem_type

end Realization

section Context

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m k : Nat} {ν : Param ℓ → Nat}
  {ε : SemEnv.{u} ζ ℓ} {ε₁ : SemEnv.{u} ζ₁ ℓ} {ε₂ : SemEnv.{u} ζ₂ ℓ}
  {Γ : Ctx ζ ℓ 0 n} {γ : Slots.{u} n} {Δ : Ctx ζ ℓ n (n + k)} {xs : Slots.{u} k}

theorem SemCtx.map (pre : ζ₁ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {Γ : Ctx ζ₁ ℓ 0 n} :
    ε₂[ν] ⊨ γ : Γ.map pre ↔ ε₁[ν] ⊨ γ : Γ := by
  unfold SemCtx Domains.Fits
  simp [← Ctx.entry_map, Expr.denote_map pre hmap]

theorem Ctx.domains_map (pre : ζ₁ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    (Γ : Ctx ζ₁ ℓ 0 n) (Δ : Ctx ζ₁ ℓ n (n + k)) :
    Ctx.domains ε₂ ν (Γ.map pre) (Δ.map pre) γ = Ctx.domains ε₁ ν Γ Δ γ := by
  funext i ys
  have h : (ε₂[ν] ⊨ γ : Γ.map pre) ↔ ε₁[ν] ⊨ γ : Γ := SemCtx.map pre hmap
  by_cases hγ : ε₁[ν] ⊨ γ : Γ
  · simp [Ctx.domains, hγ, h.mpr hγ, ← Ctx.map_proj, Expr.denote_map pre hmap]
  · simp [Ctx.domains, hγ, mt h.mp hγ]

theorem SemCtx.substN {Ξ : Ctx ζ ℓ 0 m} {δ : Slots.{u} m}
    (σ : Subst ζ ℓ n m) (hσ : (ε[ν; δ]⟦σ ·⟧) = γ)
    (hγ : ε[ν] ⊨ γ : Γ) (hδ : ε[ν] ⊨ δ : Ξ)
    (hxs : (Ctx.domains ε ν Γ Δ γ).Fits xs) :
    ε[ν] ⊨ Fin.append δ xs : (Ξ ++ Δ.substN σ k) := by
  apply hδ.append
  intro i
  have h := hxs i
  simp only [Ctx.domains, ite_eq_left hγ] at h
  simp only [Ctx.domains, ite_eq_left hδ]
  rw [Ctx.proj_substN, Expr.denote_substLiftN_append, hσ]
  exact h

variable {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Subst ζ ℓ ι.nparams n}

theorem SemCtx.params (hp : ∀ p, ε[ν; γ]⟦ps p⟧ ∈ ε[ν; γ]⟦I.paramType ls ps p⟧) :
    ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls} := by
  intro p
  have h := hp p
  rw [Inductive.paramType, Expr.denote_subst, Ctx.entry_instL] at h
  exact h

theorem SemCtx.input {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) n}
    (hp : ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls})
    (hx : ∀ j, ε[ν; γ]⟦xs j⟧ ∈ ε[ν; γ]⟦I.inputType ls ps i xs j⟧) :
    (Ctx.domains ε ν I.params{ls} (I.inputs i){ls} (ε[ν; γ]⟦ps ·⟧)).Fits (ε[ν; γ]⟦xs ·⟧) := by
  intro j
  simp only [Ctx.domains, ite_eq_left hp]
  rw [Ctx.proj_instL]
  have h := hx j
  rw [Inductive.inputType, Expr.denote_subst, Fin.append_comp] at h
  exact h

theorem SemCtx.ordinary {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {C : Ctor ζ ι s c}
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    (hp : ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls})
    (hf : ∀ f, ε[ν; γ]⟦fs f⟧ ∈ ε[ν; γ]⟦C.ordinaryFieldExpr ls ps fs f⟧) :
    (Ctx.domains ε ν I.params{ls} C.ordinaryTele{ls} (ε[ν; γ]⟦ps ·⟧)).Fits (ε[ν; γ]⟦fs ·⟧) := by
  intro f
  simp only [Ctx.domains, ite_eq_left hp]
  rw [Ctx.proj_instL, Ctx.proj_ofEntries]
  have h := hf f
  rw [Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.denote_subst, Fin.append_comp] at h
  exact h

end Context

section Lifting

variable {ζ : Sigs} {ℓ n k : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {γ : Slots n} {f : ZFSet}

theorem Ctx.apps_mem (Δ : Ctx ζ ℓ n (n + k)) {xs : Slots k} {e : Expr ζ ℓ (n + k)}
    (hf : f ∈ ε[ν; γ]⟦Δ.pi e⟧)
    (hx : ∀ i, xs i ∈ ε[ν; Fin.append γ (fun j => xs (j.castLE i.isLt.le))]⟦Δ.proj i⟧) :
    Aczel.apps f xs ∈ ε[ν; Fin.append γ xs]⟦e⟧ := by
  induction Δ using Tele.addInduction with
  | nil => simpa [Ctx.pi, Aczel.apps] using hf
  | snoc k Δ t ih =>
    have hp := ih (xs := Fin.init xs) (e := .forallE t e) hf
      (fun i => by simpa [Fin.init] using hx i.castSucc)
    have hlast := hx (Fin.last k)
    rw [Ctx.proj_last] at hlast
    rw [← Fin.snoc_init_self xs, Aczel.apps_snoc, Fin.append_snoc]
    exact Aczel.app_mem hp hlast

theorem Ctx.apps_lam (Δ : Ctx ζ ℓ n (n + k)) {xs : Slots k} (e : Expr ζ ℓ (n + k))
    (hx : ∀ i, xs i ∈ ε[ν; Fin.append γ (fun j => xs (j.castLE i.isLt.le))]⟦Δ.proj i⟧) :
    Aczel.apps ε[ν; γ]⟦Δ.lam e⟧ xs = ε[ν; Fin.append γ xs]⟦e⟧ := by
  induction Δ using Tele.addInduction with
  | nil => simp [Ctx.lam, Aczel.apps]
  | snoc k Δ t ih =>
    have hp := ih (xs := Fin.init xs) (.lam t e)
      (fun i => by simpa [Fin.init] using hx i.castSucc)
    have hlast := hx (Fin.last k)
    rw [Ctx.proj_last] at hlast
    rw [← Fin.snoc_init_self xs, Aczel.apps_snoc, Fin.append_snoc, Ctx.lam, Tele.foldr_snoc]
    exact (congrArg (Aczel.app · (xs (Fin.last k))) hp).trans (Aczel.app_lam hlast)

theorem Lifting.interleave_mem (as : Fin k → Lifting ζ ℓ n) {xs ys : Slots k}
    (hx : ∀ j, xs j ∈ ε[ν; γ]⟦(as j).type⟧)
    (hy : ∀ j, ys j ∈ ε[ν; Fin.snoc γ (xs j)]⟦(as j).predicate⟧) :
    ∀ i : Fin (2 * k), Fin.interleave xs ys i ∈
      ε[ν; Fin.append γ (fun j => Fin.interleave xs ys (j.castLE i.isLt.le))]⟦(Lifting.tele as).proj
        i⟧ := by
  intro i
  cases i using Fin.interleaveCases with
  | left j => simpa [tele_proj_field, Subst.denote_wkN] using hx j
  | right j =>
    rw [Fin.interleave_right, Lifting.tele_proj_hyp]
    let zs : Slots (2 * j.val + 1) := fun p => Fin.interleave xs ys (p.castLE (by omega))
    change ys j ∈ ε[ν; Fin.append γ zs]⟦(as j).predicate.subst (Subst.wkN (2 * j.val)).lift⟧
    have hlast : zs (Fin.last (2 * j.val)) = xs j := Fin.interleave_left xs ys j
    rw [← Fin.snoc_init_self zs, Fin.append_snoc, Expr.denote_subst, Expr.denote_substLift,
      Subst.denote_wkN, hlast]
    exact hy j

theorem Lifting.apps_mem (as : Fin k → Lifting ζ ℓ n)
    {xs ys : Slots k} {e : Expr ζ ℓ (n + 2 * k)}
    (hf : f ∈ ε[ν; γ]⟦(Lifting.tele as).pi e⟧)
    (hx : ∀ j, xs j ∈ ε[ν; γ]⟦(as j).type⟧)
    (hy : ∀ j, ys j ∈ ε[ν; Fin.snoc γ (xs j)]⟦(as j).predicate⟧) :
    Aczel.apps f (Fin.interleave xs ys) ∈ ε[ν; Fin.append γ (Fin.interleave xs ys)]⟦e⟧ :=
  Ctx.apps_mem (Lifting.tele as) hf (Lifting.interleave_mem as hx hy)

end Lifting

section Quotient

universe v

noncomputable def quotientCompat (equality : ZFSet → ZFSet → ZFSet → ZFSet)
    (α r β fn : ZFSet) : ZFSet :=
  [zf|(a₁ a₂ : α) → r a₁ a₂ → $(equality β [zf|fn a₁] [zf|fn a₂])]

def EqualitySeparates (equality : ZFSet → ZFSet → ZFSet → ZFSet) : Prop :=
  ∀ β x y w, w ∈ equality β x y → x = y

theorem quotientCompat_respects {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h : ZFSet}
    (hseparates : EqualitySeparates equality)
    (hh : h ∈ quotientCompat equality α r β fn) :
    ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂] := by
  intro a₁ hx a₂ hy hr
  have hrel : proof ∈ [zf|r a₁ a₂] := hr ▸ proof_mem_verum
  have heq := Aczel.app_mem (Aczel.app_mem (Aczel.app_mem hh hx) hy) hrel
  exact hseparates β _ _ _ heq

theorem quotientMk_mem {α r a : ZFSet} (hx : a ∈ α) :
    quotientMk α r a ∈ quotientCarrier α r :=
  mem_quotient.mpr ⟨a, hx, rfl⟩

theorem quotientCarrier_mem_sort {n : Nat} {α r : ZFSet} (ha : α ∈ S_ n) :
    quotientCarrier α r ∈ S_ (max 1 n) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show max 1 n ≠ 0 by omega)
  rw [hk]
  have hα := mem_type_of_mem_sort (k := k) (by omega) ha
  refine mem_type_of_subset (powerset_mem_type hα) fun c hc => ?_
  obtain ⟨x, _, rfl⟩ := mem_quotient.mp hc
  exact mem_powerset.mpr equivClosure_subset

theorem quotientIndResult_mem {α r motive minor c : ZFSet}
    (hmotive : motive ∈ [zf|$(quotientCarrier α r) → $(S_ 0)])
    (hminor : minor ∈ [zf|(a : α) → motive $(quotientMk α r a)])
    (hc : c ∈ quotientCarrier α r) :
    proof ∈ [zf|motive c] := by
  have ⟨a, hx, hc⟩ := mem_quotient.mp hc
  have hm := Aczel.app_mem hmotive (quotientMk_mem (r := r) hx)
  have h := Aczel.app_mem hminor hx
  rw [hc]
  change proof ∈ [zf|motive $(quotientMk α r a)]
  rw [eq_verum_of_mem hm h]
  exact proof_mem_verum

theorem quotientLiftResult_mem {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h c : ZFSet}
    (hseparates : EqualitySeparates equality)
    (hf : fn ∈ [zf|α → β]) (hh : h ∈ quotientCompat equality α r β fn)
    (hc : c ∈ quotientCarrier α r) :
    quotientLift (fun x => [zf|fn x]) c ∈ β := by
  obtain ⟨a, hx, rfl⟩ := mem_quotient.mp hc
  rw [quotientLift_equivClosure hx (quotientCompat_respects hseparates hh)]
  exact Aczel.app_mem hf hx

variable {ζ : Sigs} {ε : SemEnv.{v} ζ 0}

theorem denote_compatType {n : Nat} (γ : Slots n) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[γ]⟦Quot.compatType eqHead l α r β f⟧ =
      quotientCompat (fun b x y => (ε.get eqHead (fun _ => l)).block ![b, x]
        (fun i => i.elim0) ⟨0, ![y]⟩)
        ε[γ]⟦α⟧ ε[γ]⟦r⟧ ε[γ]⟦β⟧ ε[γ]⟦f⟧ := by
  have he (as : Eq.sig.Inputs.{v}) : as = fun i => i.elim0 := funext nofun
  simp! [quotientCompat, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one, he]

end Quotient

noncomputable section Field

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
  {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {γ : Slots.{u} n}

theorem IndSig.Interp.block_mono (J : ι.Interp) (ps : Slots ι.nparams)
    {as₁ as₂ : ι.Inputs} (ha : as₁ ≤ as₂) (i : ι.Key) :
    J.block ps as₁ i ⊆ J.block ps as₂ i := by
  intro x hx
  have ⟨hv, h⟩ := mem_sep.mp hx
  exact mem_sep.mpr ⟨hv, (J.carrier ps).mono ha i h⟩

def PosField.values (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (X : ι.Key.{u} → Set ZFSet.{u}) (as : ι.Inputs.{u})
    {n : Nat} (γ : Slots n) {d : FieldSig ι.toIndArity} : PosField ζ ℓ n d → Set ZFSet.{u}
  | .const t _ => {x | x ∈ ε[ν; γ]⟦t⟧}
  | .pi t _ b =>
    {x | ∃ f, (∀ z ∈ ε[ν; γ]⟦t⟧, f z ∈ b.values ε ν X as (Fin.snoc γ z)) ∧ x =
      Aczel.lam ε[ν; γ]⟦t⟧ f}
  | .leaf (t := s) is => X ⟨s, (ε[ν; γ]⟦is ·⟧)⟩
  | .input (i := i) xs => as i (ε[ν; γ]⟦xs ·⟧)
  | .nested (t := t) η ls ps args is =>
    {x | x ∈ (ε.get η ls).block (ε[ν; γ]⟦ps ·⟧)
      (fun i xs => (args i).values ε ν X as (Fin.append γ xs))
      ⟨t, (ε[ν; γ]⟦is ·⟧)⟩}

theorem PosField.values_mono {X₁ X₂ : ι.Key.{u} → Set ZFSet.{u}} {as₁ as₂ : ι.Inputs}
    (fd : PosField ζ ℓ n d) (hx : X₁ ≤ X₂) (ha : as₁ ≤ as₂) :
    fd.values ε ν X₁ as₁ γ ⊆ fd.values ε ν X₂ as₂ γ := by
  induction fd with
  | const => exact Set.Subset.rfl
  | pi t u b ih =>
    intro x ⟨f, hf, he⟩
    exact ⟨f, fun z hz => ih (hf z hz), he⟩
  | leaf => exact hx _
  | input => exact ha _ _
  | nested η ls ps args is ih =>
    exact fun _ h => (ε.get η ls).block_mono _ (fun i xs => ih i) _ h

def PosField.hyp (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (r : ι.Key.{u} → ZFSet.{u} → ZFSet.{u}) (hs : ι.Sections.{u})
    {n : Nat} (γ : Slots n) {d : FieldSig ι.toIndArity} :
    PosField ζ ℓ n d → SemChoice.{u} d → ZFSet.{u} → ZFSet.{u}
  | _, .skip => id
  | .pi t _ b, .pi q => fun x =>
    Aczel.lam ε[ν; γ]⟦t⟧ fun z => b.hyp ε ν r hs (Fin.snoc γ z) (q z) (Aczel.app x z)
  | .leaf (t := s) is, .leaf => r ⟨s, (ε[ν; γ]⟦is ·⟧)⟩
  | .input (i := i) xs, .input => hs i (ε[ν; γ]⟦xs ·⟧)
  | .nested (t := t) η ls ps args is, .nested mins qs es =>
    (ε.get η ls).run (ε[ν; γ]⟦ps ·⟧)
      (fun i xs => (args i).hyp ε ν r hs (Fin.append γ xs) (es i xs))
      mins qs ⟨t, (ε[ν; γ]⟦is ·⟧)⟩

@[simp] theorem PosField.hyp_skip (fd : PosField ζ ℓ n d)
    (r : ι.Key → ZFSet → ZFSet) (hs : ι.Sections) :
    fd.hyp ε ν r hs γ .skip = id := by
  rw [hyp]

def IndArgs.denoteInputs (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
    (a : IndArgs ζ ℓ n ι) : ι.Inputs.{u} :=
  fun i xs => {x | x ∈ ε[ν; Fin.append γ xs]⟦a.inputs i⟧}

def IndArgs.denote (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
    (a : IndArgs ζ ℓ n ι) (key : ι.Key) : Set ZFSet.{u} :=
  {x | x ∈ (ε.get a.head a.levels).block (ε[ν; γ]⟦a.params ·⟧) (a.denoteInputs ε ν γ) key}

def Eliminator.denoteSections (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (F : Eliminator ζ ℓ n ι) : ι.Sections.{u} :=
  fun i xs x => ε[ν; Fin.snoc (Fin.append γ xs) x]⟦F.sections i⟧

def Eliminator.denoteChoices (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (F : Eliminator ζ ℓ n ι) : ι.Choices.{u} :=
  fun s c j fs => (F.choices s c j).denote ε ν (Fin.append γ fs)

def Eliminator.denote (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (F : Eliminator ζ ℓ n ι) : ι.Key.{u} → ZFSet.{u} → ZFSet.{u} :=
  (ε.get F.args.head F.args.levels).run (ε[ν; γ]⟦F.args.params ·⟧)
    (F.denoteSections ε ν γ) (ε[ν; γ]⟦F.minor · ·⟧) (F.denoteChoices ε ν γ)

end Field

section FieldMap

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
  {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {γ : Slots.{u} n}
  {ε₁ : SemEnv.{u} ζ₁ ℓ} {ε₂ : SemEnv.{u} ζ₂ ℓ}
  {as : ι.Inputs.{u}} {X : ι.Key.{u} → Set ZFSet.{u}}
  {hs : ι.Sections.{u}} {r : ι.Key.{u} → ZFSet.{u} → ZFSet.{u}}

theorem PosField.values_map (pre : ζ₁ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    (fd : PosField ζ₁ ℓ n d) :
    (fd.map pre).values ε₂ ν X as γ = fd.values ε₁ ν X as γ := by
  induction fd <;> simp [PosField.map, PosField.values, Expr.denote_map pre hmap, *]

theorem PosField.hyp_map (pre : ζ₁ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    (fd : PosField ζ₁ ℓ n d) (q : SemChoice d) :
    (fd.map pre).hyp ε₂ ν r hs γ q = fd.hyp ε₁ ν r hs γ q := by
  fun_induction PosField.hyp ε₁ ν r hs γ fd q <;>
    simp [PosField.map, PosField.hyp, Expr.denote_map pre hmap, *]

@[simp] theorem PosField.values_subst (fd : PosField ζ ℓ m d) (σ : Subst ζ ℓ m n) :
    (fd.subst σ).values ε ν X as γ = fd.values ε ν X as (ε[ν; γ]⟦σ ·⟧) := by
  induction fd generalizing n <;>
    simp [PosField.subst, PosField.values, Expr.denote_substLift, Expr.denote_substLiftN, *]

@[simp] theorem PosField.hyp_subst (fd : PosField ζ ℓ m d) (σ : Subst ζ ℓ m n)
    (q : SemChoice d) :
    (fd.subst σ).hyp ε ν r hs γ q = fd.hyp ε ν r hs (ε[ν; γ]⟦σ ·⟧) q := by
  induction fd generalizing n with
  | _ => cases q <;>
    simp [PosField.subst, PosField.hyp, Expr.denote_substLift, Expr.denote_substLiftN, *]

end FieldMap

section Interpretation

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
  {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {γ : Slots.{u} n}

@[simp] theorem IndArgs.denoteInputs_subst (a : IndArgs ζ ℓ m ι) (σ : Subst ζ ℓ m n) :
    (a.subst σ).denoteInputs ε ν γ = a.denoteInputs ε ν (ε[ν; γ]⟦σ ·⟧) := by
  funext i xs
  change {x | x ∈ ε[ν; Fin.append γ xs]⟦(a.inputs i).subst (σ.liftN _)⟧} = _
  rw [Expr.denote_substLiftN_append]
  rfl

@[simp] theorem IndArgs.denote_subst (a : IndArgs ζ ℓ m ι) (σ : Subst ζ ℓ m n) :
    (a.subst σ).denote ε ν γ = a.denote ε ν (ε[ν; γ]⟦σ ·⟧) := by
  unfold IndArgs.denote
  rw [IndArgs.denoteInputs_subst]
  simp

@[simp] theorem Eliminator.denoteSections_subst (F : Eliminator ζ ℓ m ι)
    (σ : Subst ζ ℓ m n) :
    (F.subst σ).denoteSections ε ν γ = F.denoteSections ε ν (ε[ν; γ]⟦σ ·⟧) := by
  funext i xs x
  simp [Eliminator.denoteSections, Expr.denote_substLift, Expr.denote_substLiftN]

@[simp] theorem Eliminator.denoteChoices_subst (F : Eliminator ζ ℓ m ι)
    (σ : Subst ζ ℓ m n) :
    (F.subst σ).denoteChoices ε ν γ = F.denoteChoices ε ν (ε[ν; γ]⟦σ ·⟧) := by
  funext s c j fs
  simp [Eliminator.denoteChoices, Expr.denote_substLiftN]

@[simp] theorem Eliminator.denote_subst (F : Eliminator ζ ℓ m ι) (σ : Subst ζ ℓ m n) :
    (F.subst σ).denote ε ν γ = F.denote ε ν (ε[ν; γ]⟦σ ·⟧) := by
  unfold Eliminator.denote
  rw [Eliminator.denoteSections_subst, Eliminator.denoteChoices_subst]
  simp

theorem PosField.denote_type (fd : PosField ζ ℓ n d) (a : IndArgs ζ ℓ n ι) :
    {x | x ∈ ε[ν; γ]⟦fd.type a⟧} = fd.values ε ν (a.denote ε ν γ) (a.denoteInputs ε ν γ) γ := by
  induction fd with
  | const => rfl
  | @pi n d t u b ih =>
    have he (z y : ZFSet) :
        y ∈ ε[ν; Fin.snoc γ z]⟦b.type (a.subst Subst.wk)⟧ ↔
          y ∈ b.values ε ν (a.denote ε ν γ) (a.denoteInputs ε ν γ) (Fin.snoc γ z) := by
      change y ∈ {x | x ∈ ε[ν; Fin.snoc γ z]⟦b.type (a.subst Subst.wk)⟧} ↔ _
      rw [ih, IndArgs.denote_subst, IndArgs.denoteInputs_subst, Subst.denote_wk]
    ext x
    simp [type, Expr.denote, Aczel.mem_pi, values, he]
  | leaf => rfl
  | input xs => simp [type, values, IndArgs.denoteInputs, Fin.append_comp, Subst.id, Expr.denote]
  | nested _ _ _ _ _ ih =>
    simp [type, values, Expr.denote, ih, Subst.denote_wkN]

theorem Lifting.denote_pi_subst (x z : ZFSet) :
    (ε[ν; Fin.snoc (Fin.snoc γ x) z]⟦Subst.wk.lift.extend ((Expr.var (Fin.last n)).applyBound 1) ·⟧)
      =
      Fin.snoc (Fin.snoc γ z) (Aczel.app x z) := by
  simp [Subst.denote_extend, Expr.denote_substLift, Subst.denote_wk, Expr.applyBound, Expr.denote]

theorem Lifting.denote_pi (t : Expr ζ ℓ n) (u : Level ℓ) (L : Lifting ζ ℓ (n + 1))
    (x : ZFSet) :
    ε[ν; Fin.snoc γ x]⟦(Lifting.pi t u L).value⟧ =
      Aczel.lam ε[ν; γ]⟦t⟧ fun z => ε[ν; Fin.snoc (Fin.snoc γ z) (Aczel.app x z)]⟦L.value⟧ := by
  simp [pi, Expr.denote, denote_pi_subst]

theorem Lifting.denote_ofEliminator (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (x : ZFSet) :
    ε[ν; Fin.snoc γ x]⟦(Lifting.ofEliminator F s is).value⟧ =
      F.denote ε ν γ ⟨s, (ε[ν; γ]⟦is ·⟧)⟩ x := by
  change (F.subst Subst.wk).denote ε ν (Fin.snoc γ x)
    ⟨s, fun i => ε[ν; Fin.snoc γ x]⟦(is i).wk⟧⟩ ((Fin.snoc γ x : Slots (n + 1)) (Fin.last n)) = _
  simp [Subst.denote_wk]

theorem PosField.denote_interpret (E : Env ζ) (F : Eliminator ζ ℓ n ι)
    (fd : PosField ζ ℓ n d) (q : FieldElim ζ ℓ n d) (x : ZFSet) :
    ε[ν; Fin.snoc γ x]⟦(fd.interpret E F q).value⟧ =
      fd.hyp ε ν (F.denote ε ν γ) (F.denoteSections ε ν γ) γ (q.denote ε ν γ) x := by
  fun_induction interpret E F fd q generalizing x with
  | case1 => simp [FieldElim.denote, skip, Lifting.const, Expr.denote]
  | case2 => simp [Lifting.denote_pi, FieldElim.denote, hyp, Subst.denote_wk, *]
  | case3 _ F _ is => exact Lifting.denote_ofEliminator F _ is x
  | case4 n F i xs =>
    change ε[ν; Fin.snoc γ x]⟦(F.sections i).subst (Subst.lift (Fin.append Subst.id xs))⟧ = _
    rw [Expr.denote_subst, Expr.denote_substLift, Fin.append_comp]
    rfl
  | case5 n F κ fields t ds η ls ps args is b es ih =>
    have ⟨v, ms, cs, qs⟩ := b
    let L := fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)
    let G := Eliminator.ofLiftings η ls ps L ⟨v, ms, cs, qs⟩
    change ε[ν; Fin.snoc γ x]⟦(Lifting.ofEliminator G t is).value⟧ = _
    rw [Lifting.denote_ofEliminator]
    have hs : G.denoteSections ε ν γ = fun i xs y =>
        (args i).hyp ε ν (F.denote ε ν γ) (F.denoteSections ε ν γ)
          (Fin.append γ xs) ((es i).denote ε ν (Fin.append γ xs)) y := by
      funext i xs y
      change ε[ν; Fin.snoc (Fin.append γ xs) y]⟦(L i).value⟧ = _
      unfold L
      rw [ih i, Eliminator.denote_subst, Eliminator.denoteSections_subst, Subst.denote_wkN]
    rw [Eliminator.denote, hs]
    rfl

end Interpretation

end Metalean

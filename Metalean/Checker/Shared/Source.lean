/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Fin
public import Metalean.Syntax.Substitution.Basic

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ ζ₀ : Sigs} {ℓ ℓ₀ n m : Nat}

inductive Source (ζ : Sigs) (ℓ : Nat) : Sigs → Nat → Type where
  | localType : Source ζ ℓ ζ ℓ
  | rebase {ζ₀ : Sigs} (pre : Sigs.Prefix ζ₀ ζ) : Source ζ ℓ ζ₀ ℓ
  | constant {ζ₀ : Sigs} {ℓ₀ : Nat} (pre : Sigs.Prefix ζ₀ ζ) (ls : Param ℓ₀ → Level ℓ) :
    Source ζ ℓ ζ₀ ℓ₀

namespace Source

def instantiate : Source ζ ℓ ζ₀ ℓ₀ → Expr ζ₀ ℓ₀ n → Expr ζ ℓ n
  | .localType => id
  | .rebase pre => Expr.map pre
  | .constant pre ls => fun t => (t.map pre){ls}

def head {sig : Sig} : Source ζ ℓ ζ₀ ℓ₀ → Head ζ₀ sig → Head ζ sig
  | .localType => id
  | .rebase pre => Head.map pre
  | .constant pre _ => fun η => η.map pre

def levels : Source ζ ℓ ζ₀ ℓ₀ → (Fin m → Level ℓ₀) → Fin m → Level ℓ
  | .localType | .rebase _ => id
  | .constant _ ls => fun us => us{ls}

def level : Source ζ ℓ ζ₀ ℓ₀ → Level ℓ₀ → Level ℓ
  | .localType | .rebase _ => id
  | .constant _ ls => fun u => u{ls}

def field {α : IndArity} {d : FieldSig α} {ζ₀ : Sigs} {ℓ₀ : Nat} :
    Source ζ ℓ ζ₀ ℓ₀ → FieldElim ζ₀ ℓ₀ n d → FieldElim ζ ℓ n d
  | .localType => id
  | .rebase (ζ₀ := ζ₀) pre => FieldElim.map pre
  | .constant (ζ₀ := ζ₀) (ℓ₀ := ℓ₀) pre ls => fun q => (q.map pre).instL ls

@[noinline, nospecialize] def delay {α : Type} {β : α → Type} (f : ∀ a, β a) (x : α) : Thunk (β x) :=
  ⟨fun _ => f x⟩

@[specialize] def table {α : Fin m → Type} (f : ∀ i, α i) :
    {h : ∀ i, α i // h = f} :=
  if h : m = 2 then by
    subst m
    let x := delay f 0
    let y := delay f 1
    exact ⟨fun i => if hi : i = 0 then hi.symm ▸ x.get else (show (1 : Fin 2) = i by omega) ▸ y.get,
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
  else
    let xs := delay (Fin.tabulate (γ := fun i => Thunk (α i))) fun i => Thunk.mk fun _ => f i
    ⟨fun i => (xs.get.val i).get, by rw [xs.get.property]; rfl⟩

@[specialize] def arguments {α : Fin m → Type} {f : ∀ i, α i}
    (g : ∀ i, {e // e = f i}) : {h : ∀ i, α i // h = f} :=
  if h : m = 0 then by subst m; exact ⟨nofun, Subsingleton.elim _ _⟩
  else if h : m = 1 then by
    subst m
    let x := Thunk.mk fun _ => (g 0).val
    exact ⟨fun i => (Subsingleton.elim 0 i : (0 : Fin 1) = i) ▸ x.get,
      funext (Fin.forall_fin_one.mpr (g 0).property)⟩
  else
    let xs := table fun i => (g i).val
    ⟨xs.val, xs.property.trans (funext fun i => (g i).property)⟩

@[specialize] def typeArgs {α : Type} {f : Fin m → α}
    (g : ∀ i, {e // e = f i}) : {h // h = f} :=
  if h : m = 1 then by
    subst m
    let x := (g 0).val
    exact ⟨fun _ => x, funext (Fin.forall_fin_one.mpr (g 0).property)⟩
  else if h : m = 2 then by
    subst m
    let x := (g 0).val
    let y := (g 1).val
    exact ⟨fun i => if i.val == 0 then x else y,
      funext (Fin.forall_fin_two.mpr ⟨(g 0).property, (g 1).property⟩)⟩
  else arguments g

def levelArgs : (s : @& Source ζ ℓ ζ₀ ℓ₀) → (us : Fin m → Level ℓ₀) → {vs // vs = s.levels us}
  | .localType | .rebase _ => fun us => ⟨us, rfl⟩
  | .constant _ ls => fun us => typeArgs fun i => ⟨(us i){ls}, rfl⟩

def extend (σ : Subst ζ ℓ m n) (a : Thunk (Expr ζ ℓ n)) :
    {τ // τ = σ.extend a.get} :=
  ⟨fun i => if h : i.val < m then σ ⟨i.val, h⟩ else a.get, by
    funext i
    cases i using Fin.lastCases <;> simp⟩

inductive Lifted (ζ : Sigs) (ℓ : Nat) : Nat → Nat → Type where
  | mk {m n : Nat} (σ : Subst ζ ℓ m n) (k : Nat)
    (next : ∀ j, {τ // τ = σ.liftN (j + 1)})
    (values : {τ // τ = σ.liftN k}) : Lifted ζ ℓ (m + k) (n + k)

def Lifted.lift : Lifted ζ ℓ m n → Lifted ζ ℓ (m + 1) (n + 1)
  | ⟨σ, k, next, _⟩ => .mk σ (k + 1) next (next k)

@[inline] def Lifted.subst : Lifted ζ ℓ m n → Subst ζ ℓ m n
  | ⟨_, _, _, v⟩ => v.val

theorem Lifted.subst_lift (ρ : Lifted ζ ℓ m n) : ρ.lift.subst = ρ.subst.lift := by
  cases ρ with
  | mk σ k next v =>
    change (next k).val = v.val.lift
    rw [v.property]
    exact (next k).property

def Lifted.liftN (ρ : Lifted ζ ℓ m n) : (k : Nat) → Lifted ζ ℓ (m + k) (n + k)
  | 0 => ρ
  | k + 1 => (ρ.liftN k).lift

theorem Lifted.subst_liftN (ρ : Lifted ζ ℓ m n) (k : Nat) :
    (ρ.liftN k).subst = ρ.subst.liftN k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [liftN, subst_lift, ih, Subst.liftN]

structure Substitution (ζ₀ : Sigs) (ℓ₀ m : Nat) where
  {ζ : Sigs}
  {ℓ n : Nat}
  source : Source ζ ℓ ζ₀ ℓ₀
  args : Lifted ζ ℓ m n

abbrev Substitution.lift (σ : Substitution ζ₀ ℓ₀ m) : Substitution ζ₀ ℓ₀ (m + 1) :=
  ⟨σ.source, σ.args.lift⟩

abbrev Substitution.liftN (σ : Substitution ζ₀ ℓ₀ m) (k : Nat) : Substitution ζ₀ ℓ₀ (m + k) :=
  ⟨σ.source, σ.args.liftN k⟩

def run {ζ₀ : @& Sigs} {ℓ₀ m : @& Nat} (σ : @& Substitution ζ₀ ℓ₀ m) :
    (e : @& Expr ζ₀ ℓ₀ m) → {t // t = (σ.source.instantiate e).subst σ.args.subst}
  | .var i => ⟨σ.args.subst i, by cases σ with | mk s _ => cases s <;> rfl⟩
  | .const η us =>
    let ⟨vs, hv⟩ := σ.source.levelArgs us
    ⟨.const (σ.source.head η) vs, by rw [hv]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .ind η t us ps as is =>
    let ⟨vs, hv⟩ := σ.source.levelArgs us
    let ⟨ps', hp⟩ := arguments fun i => run σ (ps i)
    let ⟨is', hi⟩ := arguments fun i => run σ (is i)
    let ⟨as', ha⟩ := arguments fun i => run (σ.liftN _) (as i)
    ⟨.ind (σ.source.head η) t vs ps' as' is', by
      rw [hv, hp, ha, hi]
      simp only [Substitution.liftN, Lifted.subst_liftN]
      cases σ with | mk s _ => cases s <;> rfl⟩
  | .ctor η t c us ps as fs rs =>
    let ⟨vs, hv⟩ := σ.source.levelArgs us
    let ⟨ps', hp⟩ := arguments fun i => run σ (ps i)
    let ⟨fs', hf⟩ := arguments fun i => run σ (fs i)
    let ⟨rs', hr⟩ := arguments fun i => run σ (rs i)
    let ⟨as', ha⟩ := arguments fun i => run (σ.liftN _) (as i)
    ⟨.ctor (σ.source.head η) t c vs ps' as' fs' rs', by
      rw [hv, hp, ha, hf, hr]
      simp only [Substitution.liftN, Lifted.subst_liftN]
      cases σ with | mk s _ => cases s <;> rfl⟩
  | .recr η t us ps as vs ds es ⟨u, ms, cs, qs⟩ is x =>
    let ⟨us', hu⟩ := σ.source.levelArgs us
    let ⟨vs', hv⟩ := σ.source.levelArgs vs
    let ⟨ps', hp⟩ := arguments fun i => run σ (ps i)
    let ⟨as', ha⟩ := arguments fun i => run (σ.liftN _) (as i)
    let ⟨ds', hd⟩ := arguments fun i => run (σ.liftN _).lift (ds i)
    let ⟨es', he⟩ := arguments fun i => run (σ.liftN _).lift (es i)
    let ⟨ms', hm⟩ := arguments fun i => run σ (ms i)
    let ⟨cs', hc⟩ := arguments fun i => arguments fun j => run σ (cs i j)
    let ⟨is', hi⟩ := arguments fun i => run σ (is i)
    let ⟨x', hx⟩ := run σ x
    let b := BlockElim.mk (σ.source.level u) ms' cs' fun i j k =>
      (σ.source.field (qs i j k)).subst (σ.args.liftN _).subst
    ⟨.recr (σ.source.head η) t us' ps' as' vs' ds' es' b is' x', by
      unfold b
      rw [hu, hp, ha, hv, hd, he, hm, hc, hi, hx]
      simp only [Substitution.lift, Substitution.liftN, Lifted.subst_lift, Lifted.subst_liftN]
      cases σ with | mk s _ => cases s <;> rfl⟩
  | .quot η u α r =>
    let ⟨α', hα⟩ := run σ α
    let ⟨r', hr⟩ := run σ r
    ⟨.quot (σ.source.head η) (σ.source.level u) α' r', by rw [hα, hr]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .quotMk η u α r a =>
    let ⟨α', hα⟩ := run σ α
    let ⟨r', hr⟩ := run σ r
    let ⟨a', ha⟩ := run σ a
    ⟨.quotMk (σ.source.head η) (σ.source.level u) α' r' a', by rw [hα, hr, ha]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .quotLift η u v α r β f h a =>
    let ⟨α', hα⟩ := run σ α
    let ⟨r', hr⟩ := run σ r
    let ⟨β', hβ⟩ := run σ β
    let ⟨f', hf⟩ := run σ f
    let ⟨h', hh⟩ := run σ h
    let ⟨a', ha⟩ := run σ a
    ⟨.quotLift (σ.source.head η) (σ.source.level u) (σ.source.level v) α' r' β' f' h' a', by
      rw [hα, hr, hβ, hf, hh, ha]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .quotInd η u α r β f a =>
    let ⟨α', hα⟩ := run σ α
    let ⟨r', hr⟩ := run σ r
    let ⟨β', hβ⟩ := run σ β
    let ⟨f', hf⟩ := run σ f
    let ⟨a', ha⟩ := run σ a
    ⟨.quotInd (σ.source.head η) (σ.source.level u) α' r' β' f' a', by
      rw [hα, hr, hβ, hf, ha]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .app f a =>
    let ⟨g, hf⟩ := run σ f
    let ⟨b, ha⟩ := run σ a
    ⟨g.app b, by rw [hf, ha]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .proj i e =>
    let ⟨v, he⟩ := run σ e
    ⟨v.proj i, by rw [he]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .lam A b =>
    let ⟨T, hA⟩ := run σ A
    let ⟨v, hb⟩ := run σ.lift b
    ⟨.lam T v, by rw [hA, hb, σ.args.subst_lift]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .forallE A B =>
    let ⟨T, hA⟩ := run σ A
    let ⟨U, hB⟩ := run σ.lift B
    ⟨.forallE T U, by rw [hA, hB, σ.args.subst_lift]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .letE A a b =>
    let ⟨T, hA⟩ := run σ A
    let ⟨v, ha⟩ := run σ a
    let ⟨w, hb⟩ := run σ.lift b
    ⟨.letE T v w, by rw [hA, ha, hb, σ.args.subst_lift]; cases σ with | mk s _ => cases s <;> rfl⟩
  | .sort u => ⟨.sort (σ.source.level u), by cases σ with | mk s _ => cases s <;> rfl⟩

def Lifted.append (σ : Subst ζ ℓ m n) (k : Nat)
    (xs : {τ // τ = σ.rename (Ren.wkN k)}) : {τ // τ = σ.liftN k} :=
  ⟨fun i => if h : i.val < m then xs.val (i.castLT h)
    else .var ⟨n + (i.val - m), by omega⟩, by
    rw [xs.property]
    funext i
    cases i using Fin.addCases with
    | left i => simp [Subst.rename, Expr.wkN_eq_rename]
    | right i => simp [Nat.not_lt_of_ge (Nat.le_add_right m i.val)]; rfl⟩

def rename (ρ : Ren m n) : (e : Expr ζ ℓ m) → {t // t = e.rename ρ}
  | .var i => ⟨.var (ρ i), rfl⟩
  | .sort u => ⟨.sort u, rfl⟩
  | .const η ls => ⟨.const η ls, rfl⟩
  | e =>
    let σ : Subst ζ ℓ m n := fun i => .var (ρ i)
    let next := fun k => Lifted.append σ (k + 1) ⟨fun i => .var ((ρ i).castAdd _), rfl⟩
    let ⟨t, ht⟩ := run ⟨.localType, .mk σ 0 next ⟨σ, rfl⟩⟩ e
    ⟨t, ht.trans (Expr.subst_vars ρ e)⟩

def Lifted.values (σ : Subst ζ ℓ m n) (k : Nat) : {τ // τ = σ.liftN (k + 1)} :=
  append σ (k + 1) (arguments fun i => rename (Ren.wkN (k + 1)) (σ i))

def applyBound (e : Expr ζ ℓ n) : (k : Nat) → Expr ζ ℓ (n + k)
  | 0 => e
  | k + 1 => (rename (Ren.wkN (k + 1)) e).val.apps fun i => .var (i.natAdd n)

@[csimp] theorem applyBound_eq : @Expr.applyBound = @applyBound := by
  funext ζ ℓ n e k
  cases k with
  | zero => rfl
  | succ k => rw [Expr.applyBound_eq_apps, Expr.wkN_eq_rename, applyBound, (rename _ _).property]

def apply (s : Source ζ ℓ ζ₀ ℓ₀) (σ : Subst ζ ℓ m n) (e : Expr ζ₀ ℓ₀ m) :=
  (s.instantiate e).subst σ

def applyImpl (s : Source ζ ℓ ζ₀ ℓ₀) (σ : Subst ζ ℓ m n) : Expr ζ₀ ℓ₀ m → Expr ζ ℓ n
  | .var i => σ i
  | .sort u => .sort (s.level u)
  | .const η ls => .const (s.head η) (s.levelArgs ls).val
  | e => (run ⟨s, .mk σ 0 (Lifted.values σ) ⟨σ, rfl⟩⟩ e).val

@[csimp] theorem apply_eq_applyImpl : @apply = @applyImpl := by
  funext ζ ζ₀ ℓ ℓ₀ n m s σ e
  unfold applyImpl
  split
  · cases s <;> rfl
  · cases s <;> rfl
  · rw [(s.levelArgs _).property]
    cases s <;> rfl
  · exact (run ⟨s, .mk σ 0 (Lifted.values σ) ⟨σ, rfl⟩⟩ _).property.symm

end Source

end Metalean.Checker.Shared

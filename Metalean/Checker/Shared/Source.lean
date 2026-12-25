/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Init.Data.Erased
public import Metalean.Checker.Shared.Cache
public import Metalean.Checker.Shared.Equality
public import Metalean.Fin
public import Metalean.Syntax.Substitution.Basic

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ ζ₀ : Sigs} {ℓ ℓ₀ n m : Nat}

inductive Source (ζ : Sigs) (ℓ : Nat) : Sigs → Nat → Type where
  | localType : Source ζ ℓ ζ ℓ
  | rebase {ζ₀ : Sigs} (pre : ζ₀ ≤ ζ) : Source ζ ℓ ζ₀ ℓ
  | constant {ζ₀ : Sigs} {ℓ₀ : Nat} (pre : ζ₀ ≤ ζ) (ls : Param ℓ₀ → Level ℓ) :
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

def block {ι : IndSig} :
    Source ζ ℓ ζ₀ ℓ₀ → BlockElim ζ₀ ℓ₀ n ι → BlockElim ζ ℓ n ι
  | .localType => id
  | .rebase pre => BlockElim.map pre
  | .constant pre ls => fun b => (b.map pre).instL ls

structure Argument where
  type : Type
  value : Thunk type

@[noinline, nospecialize] def delayedArgs {α : Fin m → Type} (f : ∀ i, α i) :
    {g : ∀ i, α i // g = f} :=
  let xs := Thunk.mk fun _ => Vector.ofFn fun i => Argument.mk (α i) ⟨fun _ => f i⟩
  have hx (i : Fin m) : xs.get[i] = ⟨α i, ⟨fun _ => f i⟩⟩ := by simp [xs, Thunk.get]
  ⟨fun i => (cast (congrArg Thunk (Argument.mk.inj (hx i)).1) xs.get[i].value).get, by
    funext i
    exact congrArg Thunk.get (eq_of_heq ((cast_heq _ _).trans (Argument.mk.inj (hx i)).2))⟩

@[specialize] def table {α : Fin m → Type} (f : ∀ i, α i) :
    {h : ∀ i, α i // h = f} :=
  if h : m = 2 then by
    subst m
    let x := Thunk.mk fun _ => f 0
    let y := Thunk.mk fun _ => f 1
    exact ⟨fun i => if hi : i = 0 then hi.symm ▸ x.get else (show (1 : Fin 2) = i by omega) ▸ y.get,
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
  else delayedArgs f

@[specialize] def nonemptyArgs {α : Fin m → Type} {f : ∀ i, α i}
    (g : ∀ i, {e // e = f i}) : {h : ∀ i, α i // h = f} :=
  if h : m = 1 then by
    subst m
    let x := Thunk.mk fun _ => (g 0).val
    exact ⟨fun i => (Subsingleton.elim 0 i : (0 : Fin 1) = i) ▸ x.get,
      funext (Fin.forall_fin_one.mpr (g 0).property)⟩
  else
    let xs := table fun i => (g i).val
    ⟨xs.val, xs.property.trans (funext fun i => (g i).property)⟩

@[inline] def arguments {α : Fin m → Type} {f : ∀ i, α i}
    (g : ∀ i, {e // e = f i}) : {h : ∀ i, α i // h = f} :=
  if h : m = 0 then by subst m; exact ⟨nofun, Subsingleton.elim _ _⟩
  else nonemptyArgs g

@[specialize] def rows {α : Type} {k : Fin m → Nat} {f : ∀ i, Fin (k i) → α}
    (g : ∀ i j, {e // e = f i j}) : {h // h = f} :=
  let row := fun i => Vector.ofFn fun j => Thunk.mk fun _ => (g i j).val
  let xs := arguments (f := row) fun i => ⟨row i, rfl⟩
  ⟨fun i j => (xs.val i)[j].get, by
    rw [xs.property]
    funext i j
    simp [row, Thunk.get, (g i j).property]⟩

@[specialize] def typeArgs {α : Type} (f : Fin m → α) : {h // h = f} :=
  if h : m = 0 then by subst m; exact ⟨nofun, Subsingleton.elim _ _⟩
  else if h : m = 1 then by
    subst m
    let x := f 0
    exact ⟨fun _ => x, funext (Fin.forall_fin_one.mpr rfl)⟩
  else if h : m = 2 then by
    subst m
    let x := f 0
    let y := f 1
    exact ⟨fun i => if i.val == 0 then x else y,
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
  else delayedArgs f

def levelArgs : (s : @& Source ζ ℓ ζ₀ ℓ₀) → (us : Fin m → Level ℓ₀) → {vs // vs = s.levels us}
  | .localType | .rebase _ => fun us => ⟨us, rfl⟩
  | .constant _ ls => fun us => typeArgs fun i => (us i){ls}

def extend (σ : Subst ζ ℓ m n) (a : Thunk (Expr ζ ℓ n)) :
    {τ // τ = σ.extend a.get} :=
  ⟨fun i => if h : i.val < m then σ ⟨i.val, h⟩ else a.get, by
    funext i
    cases i using Fin.lastCases <;> simp⟩

inductive Lifted (ζ : Sigs) (ℓ : Nat) : Nat → Nat → Type where
  | ren {m n : Nat} (ρ : Ren m n) (k : Nat) : Lifted ζ ℓ (m + k) (n + k)
  | deferred {m n : Nat} (σ : Erased (Subst ζ ℓ m n)) (k : Nat)
    (next : ∀ j, {τ // τ = σ.out.liftN (j + 1)})
    (values : {τ // τ = σ.out.liftN k}) : Lifted ζ ℓ (m + k) (n + k)

def Lifted.lift : Lifted ζ ℓ m n → Lifted ζ ℓ (m + 1) (n + 1)
  | .ren ρ k => .ren ρ (k + 1)
  | .deferred σ k next _ => .deferred σ (k + 1) next (next k)

@[inline] def Lifted.append (σ : Subst ζ ℓ m n) (k : Nat)
    (xs : {τ // τ = σ.rename (Ren.wkN k)}) : {τ // τ = σ.liftN k} :=
  ⟨fun i => if h : i.val < m then xs.val (i.castLT h)
    else .var ⟨n + (i.val - m), by omega⟩, by
    rw [xs.property]
    funext i
    cases i using Fin.addCases with
    | left i => simp [Subst.rename, Expr.wkN_eq_rename]
    | right i => simp [Nat.not_lt_of_ge (Nat.le_add_right m i.val)]; rfl⟩

@[inline] def Lifted.vars (ρ : Ren m n) (k : Nat) :
    {τ // τ = Subst.liftN (fun i => Expr.var (ρ i) : Subst ζ ℓ m n) k} :=
  append _ k ⟨fun i => .var ((ρ i).castAdd k), rfl⟩

@[inline] def Lifted.subst : Lifted ζ ℓ m n → Subst ζ ℓ m n
  | .ren ρ k => (vars ρ k).val
  | .deferred _ _ _ v => v.val

theorem Lifted.subst_lift (ρ : Lifted ζ ℓ m n) : ρ.lift.subst = ρ.subst.lift := by
  cases ρ with
  | ren ρ k => rw [lift, subst, subst, (vars ρ k).property, (vars ρ (k + 1)).property, Subst.liftN]
  | deferred σ k next v =>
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

structure Scope where
  {ζ ζ₀ : Sigs}
  {ℓ ℓ₀ : Nat}
  source : Source ζ ℓ ζ₀ ℓ₀

namespace Scope

mutual

def run (σ : @& Scope) {m n : @& Nat} (ρ : @& Lifted σ.ζ σ.ℓ m n) :
    (e : @& Expr σ.ζ₀ σ.ℓ₀ m) → {t // t = (σ.source.instantiate e).subst ρ.subst}
  | .var i => ⟨ρ.subst i, by cases σ with | mk s => cases s <;> rfl⟩
  | .const η us =>
    let ⟨vs, hv⟩ := σ.source.levelArgs us
    ⟨.const (σ.source.head η) vs, by rw [hv]; cases σ with | mk s => cases s <;> rfl⟩
  | .ind η t us ps as is =>
    let ⟨vs, hv⟩ := σ.source.levelArgs us
    let ⟨ps', hp⟩ := arguments fun i => run σ ρ (ps i)
    let ⟨is', hi⟩ := arguments fun i => run σ ρ (is i)
    let ⟨as', ha⟩ := arguments fun i => run σ (ρ.liftN _) (as i)
    ⟨.ind (σ.source.head η) t vs ps' as' is', by
      rw [hv, hp, ha, hi]
      simp only [Lifted.subst_liftN]
      cases σ with | mk s => cases s <;> rfl⟩
  | .ctor η t c us ps as fs rs =>
    let ⟨vs, hv⟩ := σ.source.levelArgs us
    let ⟨ps', hp⟩ := arguments fun i => run σ ρ (ps i)
    let ⟨fs', hf⟩ := arguments fun i => run σ ρ (fs i)
    let ⟨rs', hr⟩ := arguments fun i => run σ ρ (rs i)
    let ⟨as', ha⟩ := arguments fun i => run σ (ρ.liftN _) (as i)
    ⟨.ctor (σ.source.head η) t c vs ps' as' fs' rs', by
      rw [hv, hp, ha, hf, hr]
      simp only [Lifted.subst_liftN]
      cases σ with | mk s => cases s <;> rfl⟩
  | .recr η t us ps as vs ds es b is x =>
    let ⟨us', hu⟩ := σ.source.levelArgs us
    let ⟨vs', hv⟩ := σ.source.levelArgs vs
    let ⟨ps', hp⟩ := arguments fun i => run σ ρ (ps i)
    let ⟨as', ha⟩ := arguments fun i => run σ (ρ.liftN _) (as i)
    let ⟨ds', hd⟩ := arguments fun i => run σ (ρ.liftN _).lift (ds i)
    let ⟨es', he⟩ := arguments fun i => run σ (ρ.liftN _).lift (es i)
    let ⟨b', hb⟩ := runBlock σ ρ b
    let ⟨is', hi⟩ := arguments fun i => run σ ρ (is i)
    let ⟨x', hx⟩ := run σ ρ x
    ⟨.recr (σ.source.head η) t us' ps' as' vs' ds' es' b' is' x', by
      rw [hu, hp, ha, hv, hd, he, hb, hi, hx]
      simp only [Lifted.subst_lift, Lifted.subst_liftN]
      cases σ with | mk s => cases s <;> rfl⟩
  | .quot η u α r =>
    let ⟨α', hα⟩ := run σ ρ α
    let ⟨r', hr⟩ := run σ ρ r
    ⟨.quot (σ.source.head η) (σ.source.level u) α' r', by rw [hα, hr]; cases σ with | mk s =>
      cases s <;> rfl⟩
  | .quotMk η u α r a =>
    let ⟨α', hα⟩ := run σ ρ α
    let ⟨r', hr⟩ := run σ ρ r
    let ⟨a', ha⟩ := run σ ρ a
    ⟨.quotMk (σ.source.head η) (σ.source.level u) α' r' a', by
      rw [hα, hr, ha]; cases σ with | mk s => cases s <;> rfl⟩
  | .quotLift η u v α r β f h a =>
    let ⟨α', hα⟩ := run σ ρ α
    let ⟨r', hr⟩ := run σ ρ r
    let ⟨β', hβ⟩ := run σ ρ β
    let ⟨f', hf⟩ := run σ ρ f
    let ⟨h', hh⟩ := run σ ρ h
    let ⟨a', ha⟩ := run σ ρ a
    ⟨.quotLift (σ.source.head η) (σ.source.level u) (σ.source.level v) α' r' β' f' h' a', by
      rw [hα, hr, hβ, hf, hh, ha]; cases σ with | mk s => cases s <;> rfl⟩
  | .quotInd η u α r β f a =>
    let ⟨α', hα⟩ := run σ ρ α
    let ⟨r', hr⟩ := run σ ρ r
    let ⟨β', hβ⟩ := run σ ρ β
    let ⟨f', hf⟩ := run σ ρ f
    let ⟨a', ha⟩ := run σ ρ a
    ⟨.quotInd (σ.source.head η) (σ.source.level u) α' r' β' f' a', by
      rw [hα, hr, hβ, hf, ha]; cases σ with | mk s => cases s <;> rfl⟩
  | .app f a =>
    let ⟨g, hf⟩ := run σ ρ f
    let ⟨b, ha⟩ := run σ ρ a
    ⟨g.app b, by rw [hf, ha]; cases σ with | mk s => cases s <;> rfl⟩
  | .proj i e =>
    let ⟨v, he⟩ := run σ ρ e
    ⟨v.proj i, by rw [he]; cases σ with | mk s => cases s <;> rfl⟩
  | .lam A b =>
    let ⟨T, hA⟩ := run σ ρ A
    let ⟨v, hb⟩ := run σ ρ.lift b
    ⟨.lam T v, by rw [hA, hb, ρ.subst_lift]; cases σ with | mk s => cases s <;> rfl⟩
  | .forallE A B =>
    let ⟨T, hA⟩ := run σ ρ A
    let ⟨U, hB⟩ := run σ ρ.lift B
    ⟨.forallE T U, by rw [hA, hB, ρ.subst_lift]; cases σ with | mk s => cases s <;> rfl⟩
  | .letE A a b =>
    let ⟨T, hA⟩ := run σ ρ A
    let ⟨v, ha⟩ := run σ ρ a
    let ⟨w, hb⟩ := run σ ρ.lift b
    ⟨.letE T v w, by rw [hA, ha, hb, ρ.subst_lift]; cases σ with | mk s => cases s <;> rfl⟩
  | .sort u => ⟨.sort (σ.source.level u), by cases σ with | mk s => cases s <;> rfl⟩

def runBlock (σ : @& Scope) {m n : @& Nat} (ρ : @& Lifted σ.ζ σ.ℓ m n) {ι : IndSig} :
    (b : @& BlockElim σ.ζ₀ σ.ℓ₀ m ι) → {t // t = (σ.source.block b).subst ρ.subst}
  | ⟨u, ms, cs, qs⟩ =>
    let ⟨ms', hm⟩ := arguments fun i => run σ ρ (ms i)
    let ⟨cs', hc⟩ := rows fun i j => run σ ρ (cs i j)
    ⟨.mk (σ.source.level u) ms' cs' (fun i j k => (runField σ (ρ.liftN _) (qs i j k)).val), by
      rw [hm, hc]
      simp only [(runField σ _ _).property, Lifted.subst_liftN]
      cases σ with | mk s => cases s <;> rfl⟩

def runField (σ : @& Scope) {m n : @& Nat} (ρ : @& Lifted σ.ζ σ.ℓ m n)
    {α : IndArity} {f : FieldSig α} :
    (q : @& FieldElim σ.ζ₀ σ.ℓ₀ m f) → {t // t = (σ.source.field q).subst ρ.subst}
  | .skip => ⟨.skip, by cases σ with | mk s => cases s <;> rfl⟩
  | .leaf => ⟨.leaf, by cases σ with | mk s => cases s <;> rfl⟩
  | .input => ⟨.input, by cases σ with | mk s => cases s <;> rfl⟩
  | .pi q =>
    let ⟨q', hq⟩ := runField σ ρ.lift q
    ⟨.pi q', by rw [hq, ρ.subst_lift]; cases σ with | mk s => cases s <;> rfl⟩
  | .nested b es =>
    let ⟨b', hb⟩ := runBlock σ ρ b
    let ⟨es', he⟩ := arguments fun i => runField σ (ρ.liftN _) (es i)
    ⟨.nested b' es', by
      rw [hb, he]
      simp only [Lifted.subst_liftN]
      cases σ with | mk s => cases s <;> rfl⟩

end

end Scope

@[inline] def run (s : Source ζ ℓ ζ₀ ℓ₀) (ρ : Lifted ζ ℓ m n)
    (e : Expr ζ₀ ℓ₀ m) : {t // t = (s.instantiate e).subst ρ.subst} :=
  Scope.run ⟨s⟩ ρ e

def rename (ρ : Ren m n) : (e : Expr ζ ℓ m) → {t // t = e.rename ρ}
  | .var i => ⟨.var (ρ i), rfl⟩
  | .sort u => ⟨.sort u, rfl⟩
  | .const η ls => ⟨.const η ls, rfl⟩
  | e =>
    let ⟨t, ht⟩ := run .localType (.ren ρ 0) e
    ⟨t, by
      rw [Lifted.subst, (Lifted.vars ρ 0).property, Subst.liftN] at ht
      exact ht.trans (Expr.subst_vars ρ e)⟩

abbrev Renamed (ρ : Ren m n) (e : Expr ζ ℓ m) := {t // t = e.rename ρ}

def renameShared {m n : Nat} (ρ : Ren m n) :
    (e : Expr ζ ℓ m) → StateM (Cache.Table (Renamed (ζ := ζ) (ℓ := ℓ) ρ)) (Renamed ρ e)
  | .app f a => do
    let e := f.app a
    let key := Cache.fingerprint 6 e
    if let some ⟨x, r⟩ := (← get)[key]? then
      if let some ⟨hx⟩ := same x e then return (hx ▸ r : Renamed ρ e)
    let ⟨g, hg⟩ ← renameShared ρ f
    let ⟨b, hb⟩ ← renameShared ρ a
    let r : Renamed ρ e := ⟨.app g b, congr(Expr.app $hg $hb)⟩
    modify (·.insert key ⟨e, r⟩)
    return r
  | .lam A b => do
    let ⟨B, hB⟩ ← renameShared ρ A
    let ⟨c, hc⟩ := (renameShared ρ.lift b).run' ∅
    return ⟨.lam B c, congr(Expr.lam $hB $hc)⟩
  | .letE A v b => do
    let ⟨B, hB⟩ ← renameShared ρ A
    let ⟨w, hw⟩ ← renameShared ρ v
    let ⟨c, hc⟩ := (renameShared ρ.lift b).run' ∅
    return ⟨.letE B w c, congr(Expr.letE $hB $hw $hc)⟩
  | .ind η s ls ps as is => do
    let ps' ← Fin.mapM fun i => renameShared ρ (ps i)
    let is' ← Fin.mapM fun i => renameShared ρ (is i)
    let as' := arguments fun i => rename (ρ.liftN _) (as i)
    return ⟨.ind η s ls (fun i => (ps' i).val) as'.val (fun i => (is' i).val), by
      simp [as', (arguments _).property, (ps' _).property, (is' _).property]⟩
  | e => pure (rename ρ e)

def renameFuel {m : Nat} (k : Nat) : Expr ζ ℓ m → Nat
  | .app f a => if k == 0 then 0 else renameFuel (renameFuel (k - 1) f) a
  | .lam _ b => if k == 0 then 0 else renameFuel (k - 1) b
  | .letE _ v b => if k == 0 then 0 else renameFuel (renameFuel (k - 1) v) b
  | .ind _ _ _ ps _ is =>
    if k == 0 then 0 else
      let k := Fin.foldl _ (fun k i => renameFuel k (is i)) (k - 1)
      Fin.foldl _ (fun k i => renameFuel k (ps i)) k
  | _ => k - 1

def Lifted.values (σ : Subst ζ ℓ m n) (share : Bool) (k : Nat) :
    {τ // τ = σ.liftN (k + 1)} :=
  append σ (k + 1) (arguments fun i =>
    let e := σ i
    let ρ := Ren.wkN (n := n) (k + 1)
    if share && (e matches .lam ..) && renameFuel 32768 e == 0 then
      (renameShared ρ e).run' ∅
    else rename ρ e)

@[noinline, nospecialize] def Lifted.atDepth {α : Nat → Type} {d : Nat}
    (f : ∀ i, α i) (xs : (i : Fin d) → α i.val) (k : Nat) : α k :=
  if h : k < d then xs ⟨k, h⟩ else f k

@[noinline, nospecialize] def Lifted.prefix {α : Nat → Type} (d : Nat)
    (f : ∀ i, α i) : {g // g = f} :=
  if d == 0 then ⟨f, rfl⟩
  else
    let xs := arguments (f := fun i : Fin d => f i.val) fun i => ⟨f i.val, rfl⟩
    ⟨atDepth f xs.val, by rw [xs.property]; funext k; unfold atDepth; split <;> rfl⟩

def Lifted.start (σ : Subst ζ ℓ m n) (depth : Nat) (share : Bool := false) : Lifted ζ ℓ m n :=
  let next := (Lifted.prefix (if m == 0 then 0 else depth) (values σ share)).val
  .deferred (.mk σ) 0 ((Erased.out_mk σ).symm ▸ next) ⟨σ, (Erased.out_mk σ).symm⟩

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
  | e@(.recr ..) => (run s (.start σ 1 true) e).val
  | e => (run s (.start σ 1) e).val

@[csimp] theorem apply_eq_applyImpl : @apply = @applyImpl := by
  funext ζ ζ₀ ℓ ℓ₀ n m s σ e
  unfold applyImpl
  split
  · cases s <;> rfl
  · cases s <;> rfl
  · rw [(s.levelArgs _).property]
    cases s <;> rfl
  · exact (run s (.start σ 1 true) _).property.symm
  · exact (run s (.start σ 1) _).property.symm

end Source

end Metalean.Checker.Shared

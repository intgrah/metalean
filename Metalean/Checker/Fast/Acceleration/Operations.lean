/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Spec
public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Failure)

variable {ζ : Sigs}

structure FEq (E : Env ζ) (a b t : FExpr) : Prop where
  noProjLeft : a.NoProj
  noProjRight : b.NoProj
  noProjType : t.NoProj
  defeq : ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx ζ ℓ 0 n),
    ∃ ea eb et : Expr ζ ℓ n,
      FExpr.Denotes ⟨ζ, E⟩ 0 a ea ∧ FExpr.Denotes ⟨ζ, E⟩ 0 b eb ∧
        FExpr.Denotes ⟨ζ, E⟩ 0 t et ∧ E[Γ] ⊢ ea ≡ eb : et

abbrev LiteralInput :=
  (F : FEnv) → (ℓ : Nat) → (G : FCtx) → (e : FExpr) → Option { r : FExpr // RedSpec F ℓ G e r }

class Literal (α : Type) where
  sig : IndSig
  type (pos : Nat) : FExpr
  encode (pos : Nat) (x : α) : FExpr
  decode (pos : Nat) (e : FExpr) : Option { x : α // e = encode pos x }
  canonical (pos : Nat) : LiteralInput := fun _ _ _ e =>
    if (decode pos e).isSome then some ⟨e, RedSpec.refl _⟩ else none

instance : Literal Bool where
  sig := Bool.sig
  type := FExpr.bool
  encode := FExpr.boolLit
  decode p e :=
    if h : e = FExpr.boolLit p true then some ⟨true, h⟩
    else if h : e = FExpr.boolLit p false then some ⟨false, h⟩
    else none

inductive Signature : Type → Type 1 where
  | result {α : Type} (c : Literal α) : Signature α
  | arg {α β : Type} (c : Literal α) (s : Signature β) : Signature (α → β)

class Represented (α : Type) where
  signature : Signature α

variable {α β : Type}

instance [c : Literal α] : Represented α := ⟨.result c⟩

instance [c : Literal α] [s : Represented β] : Represented (α → β) :=
  ⟨.arg c s.signature⟩

namespace Signature

def Layout {α : Type} : Signature α → Type
  | .result _ => Nat
  | .arg _ s => Nat × s.Layout

def layoutDecEq {α : Type} : (s : Signature α) → DecidableEq s.Layout
  | .result _ => inferInstanceAs (DecidableEq Nat)
  | .arg _ s =>
    letI := s.layoutDecEq
    inferInstanceAs (DecidableEq (Nat × s.Layout))

def Guard {α : Type} : Signature α → Type
  | .result _ => Except Failure Unit
  | .arg (α := δ) _ s => δ → s.Guard

def unrestricted {α : Type} : (s : Signature α) → s.Guard
  | .result _ => pure ()
  | .arg _ s => fun _ => s.unrestricted

def inputs {α : Type} : (s : Signature α) → s.Layout → List LiteralInput
  | .result _ => fun _ => []
  | .arg c s => fun ps => c.canonical ps.1 :: s.inputs ps.2

def Simulates {α : Type} (E : Env ζ) : (s : Signature α) → s.Layout → FExpr → α → Prop
  | .result c => fun p e x => FEq E e (c.encode p x) (c.type p)
  | .arg c s => fun ps e f => ∀ x, s.Simulates E ps.2 (.app e (c.encode ps.1 x)) (f x)

inductive Valid (F : FEnv) : {α : Type} → (s : Signature α) → s.Layout → Prop where
  | result {α : Type} {c : Literal α} {p : Nat} :
    (∃ I, F[p]? = some (.inductive c.sig I)) →
    Valid F (.result c) p
  | arg {α β : Type} {c : Literal α} {s : Signature β} {p : Nat} {ps : s.Layout} :
    (∃ I, F[p]? = some (.inductive c.sig I)) →
    Valid F s ps →
    Valid F (.arg c s) (p, ps)

def run {α : Type} : (s : Signature α) → s.Layout → s.Guard → (Unit → α) →
    List FExpr → Except Failure (Option FExpr)
  | .result c => fun p check f args => do
    if !args.isEmpty then return none
    check
    return some (c.encode p (f ()))
  | .arg c s => fun ps check f args => do
    let a :: rest := args | return none
    let some ⟨x, _⟩ := c.decode ps.1 a | return none
    s.run ps.2 (check x) (fun _ => f () x) rest

end Signature

variable (F : FEnv)

structure OpSpec [s : Represented α] (f : α) (ps : s.signature.Layout) (pos : Nat) : Prop where
  valid : s.signature.Valid F ps
  opDef : ∃ t v, F[pos]? = some (.def 0 t v)
  eq : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    s.signature.Simulates E ps (.const pos #[]) f

structure Op [s : Represented α] (f : α) where
  layout : s.signature.Layout
  pos : Nat
  spec : OpSpec F f layout pos

structure Accelerator where
  inputs : List LiteralInput
  run (args : List FExpr) : Except Failure (Option FExpr)

def Accelerator.Sound (pos : Nat) (op : Accelerator) : Prop :=
  ∀ args r, op.run args = .ok (some r) →
    ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    ∃ t, FEq E (.appList (.const pos #[]) args) r t

structure Accel where
  entries : Std.HashMap Nat Accelerator := ∅
  sound : ∀ pos (op : Accelerator), entries[pos]? = some op → op.Sound F pos := by simp

variable {F} {ℓ : Nat}

theorem Signature.run_sound {E : Env ζ} {s : Signature α} {ps : s.Layout} {e : FExpr}
    {f : Unit → α} {check : s.Guard} {args : List FExpr} {r : FExpr}
    (h : s.Simulates E ps e (f ())) (hr : s.run ps check f args = .ok (some r)) :
    ∃ t, FEq E (.appList e args) r t := by
  induction s generalizing e args with
  | result c =>
    cases args with
    | nil =>
      cases check with
      | error err => contradiction
      | «ok» u =>
        obtain rfl : c.encode ps (f ()) = r := Option.some.inj (Except.ok.inj hr)
        exact ⟨_, h⟩
    | cons => cases (show (none : Option FExpr) = some r from Except.ok.inj hr)
  | arg c s ih =>
    cases args with
    | nil => cases (show (none : Option FExpr) = some r from Except.ok.inj hr)
    | cons a args =>
      simp only [Signature.run] at hr
      cases ha : c.decode ps.1 a with
      | none =>
        rw [ha] at hr
        cases (show (none : Option FExpr) = some r from Except.ok.inj hr)
      | some v =>
        rw [ha] at hr
        have ⟨x, hx⟩ := v
        subst a
        exact ih (e := .app e (c.encode ps.1 x)) (args := args) (ps := ps.2)
          (f := fun _ => f () x) (check := check x) (h x) hr

def Accel.register [s : Represented α] {f : α} (accel : Accel F) (op : Op F f)
    (check : s.signature.Guard := s.signature.unrestricted) : Accel F where
  entries := accel.entries.insert op.pos
    ⟨s.signature.inputs op.layout, s.signature.run op.layout check (fun _ => f)⟩
  sound := by
    intro pos entry he
    rw [Std.HashMap.getElem?_insert] at he
    split at he
    · rename_i hp
      obtain rfl := eq_of_beq hp
      obtain rfl := Option.some.inj he
      intro args r hr ζ E hF hE
      exact Signature.run_sound (f := fun _ => f) (check := check) (op.spec.eq hF hE) hr
    · exact accel.sound _ _ he


theorem Accelerator.Sound.reduce {pos : Nat} {op : Accelerator} {G : FCtx} {args : List FExpr}
    {r : FExpr} (h : op.Sound F pos) (hr : op.run args = .ok (some r)) :
    RedSpec F ℓ G (.appList (.const pos #[]) args) r := by
  intro ζ E n Γ e t hS hd he
  have ⟨_, eq⟩ := h args r hr hS.env hS.wf
  have ⟨_, _, _, ha, hb, _, d⟩ := eq.defeq Γ
  obtain rfl := ha.unique hd eq.noProjLeft
  exact ⟨_, hb, Defeq.retype hS.wf hS.ctxWF d he⟩

theorem RedSpec.zeroLit {G : FCtx} {p : Nat} {I : FInductive}
    (hfe : F[p]? = some (.inductive Nat.sig I)) :
    RedSpec F ℓ G (.ctor p 0 0 #[] #[] #[] #[]) (.natLit p 0) := by
  intro ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  rw [hd.unique (FExpr.Denotes.zero hη) (.ctor (by simp) (by simp) (by simp))] at he ⊢
  exact ⟨_, .natLit hη, he⟩

def natLitExt (F : FEnv) (ℓ : Nat) (G : FCtx) : (fe₁ : FExpr) →
    Option ((nat num : Nat) × PLift (RedSpec F ℓ G fe₁ (.natLit nat num)))
  | .natLit nat num => some ⟨nat, num, ⟨RedSpec.refl _⟩⟩
  | .ctor pos s c ls ps fds recFds =>
    if hzero : FExpr.ctor pos s c ls ps fds recFds = .ctor pos 0 0 #[] #[] #[] #[] then
      match hfe : F[pos]? with
      | some (.inductive ι _) =>
        if hι : ι = Nat.sig then
          some ⟨pos, 0, ⟨by subst hι; rw [hzero]; exact RedSpec.zeroLit hfe⟩⟩
        else none
      | _ => none
    else none
  | _ => none

instance : Literal Nat where
  sig := Nat.sig
  type := FExpr.nat
  encode := FExpr.natLit
  decode p
    | .natLit q n => if h : q = p then some ⟨n, by subst q; rfl⟩ else none
    | _ => none
  canonical p F ℓ G e := do
    let ⟨q, n, ⟨h⟩⟩ ← natLitExt F ℓ G e
    guard (p == q)
    return ⟨.natLit q n, h⟩

theorem RedSpec.succLit {G : FCtx} {p : Nat} {I : FInductive}
    (hfe : F[p]? = some (.inductive Nat.sig I)) (num : Nat) :
    RedSpec F ℓ G (.ctor p 0 1 #[] #[] #[] #[.natLit p num]) (.natLit p (num + 1)) := by
  intro ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  rw [hd.unique (FExpr.Denotes.succLit hη)
    (.ctor (by simp) (by simp) fun r hr => by
      obtain rfl : r = .natLit p num := by simpa using hr
      exact .natLit p num)] at he ⊢
  exact ⟨_, .natLit hη, he⟩

theorem RedSpec.succArg {G : FCtx} {p : Nat} {I : FInductive} {x y : FExpr}
    (hfe : F[p]? = some (.inductive Nat.sig I)) :
    RedSpec F ℓ G x y →
    RedSpec F ℓ G (.ctor p 0 1 #[] #[] #[] #[x])
      (.ctor p 0 1 #[] #[] #[] #[y]) := by
  intro h ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  have .ctor (s' := s') (c' := c') (ls' := ls') (ps' := ps') (fds' := fds') (recFds' := recFds')
    _ _ _ _ hη₂ hs hc _ _ _ hrecFdsd := hd
  cases hη.symm.trans hη₂
  obtain rfl : s' = 0 := Fin.ext hs
  obtain rfl : c' = 1 := Fin.ext (by simpa using hc)
  have hls0 : (fun i => (⟦ls' i⟧ : Level ℓ)) = ![] := funext nofun
  have hps0 : ps' = ![] := funext nofun
  have hfds0 : fds' = ![] := funext nofun
  have hrec0 : recFds' = ![recFds' ⟨0, by decide⟩] := funext fun ⟨0, _⟩ => rfl
  have heq : (Expr.ctor ηNat 0 1 (⟦ls' ·⟧) ps' fds' recFds' : Expr ζ ℓ n) =
      Expr.succ ηNat (recFds' ⟨0, by decide⟩) := by
    rw [hls0, hps0, hfds0]
    exact congr(Expr.ctor ηNat 0 1 ![] ![] ![] $hrec0)
  rw [heq] at he ⊢
  have ⟨ps₁, fds₁, _, _, _, hrecTy, _⟩ := he.ctor_inv
  obtain rfl : ps₁ = ![] := funext nofun
  obtain rfl : fds₁ = ![] := funext nofun
  have hty : ∀ f : Fin (Nat.sig.ctors 0 1).nrecFields,
      ((((E.get ηNat).block.ctors 0 1).recursive f).instantiatedType ηNat ![] ![]
        (Fin.append ![] ![]) : Expr ζ ℓ n) = Expr.nat ηNat := fun ⟨0, _⟩ => by
    simp [RecField.instantiatedType, RecField.instantiatedTelescope, Matrix.empty_eq,
      Expr.nat]
  have hx : E[Γ] ⊢ recFds' ⟨0, by decide⟩ : Expr.nat ηNat := by
    have h₀ := (hrecTy ⟨0, by decide⟩).right
    rw [hty ⟨0, by decide⟩] at h₀
    exact h₀
  have ⟨_, hy', hc'⟩ := h hS (by simpa using hrecFdsd ⟨0, by decide⟩) hx
  exact ⟨_, FExpr.Denotes.succ hη hy',
    Defeq.retype hS.wf hS.ctxWF (Expr.succ_congr hc') he⟩

end Metalean.Checker.Fast

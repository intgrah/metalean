/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Spec
public import Std.Data.HashMap.Lemmas

import Metalean.Meta.Judgement
import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs}

judgement FEq (E : Env ζ) (a b t : FExpr) : Prop where
  FExpr.Denotes E 0 a ea
  FExpr.Denotes E 0 b eb
  FExpr.Denotes E 0 t et
  E[.nil] ⊢ ea ≡ eb : et
  ──────────────────── intro {ea eb et : Expr ζ 0 0}
  FEq E a b t

theorem FEq.at {E : Env ζ} {a b t : FExpr} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    FEq E a b t →
    ∃ ea eb et : Expr ζ ℓ n,
      FExpr.Denotes E 0 a ea ∧ FExpr.Denotes E 0 b eb ∧
      FExpr.Denotes E 0 t et ∧ E[Γ] ⊢ ea ≡ eb : et := by
  intro ⟨ha, hb, ht, d⟩
  exact ⟨_, _, _, (ha.levelFree ℓ).wkClosed n, (hb.levelFree ℓ).wkClosed n,
    (ht.levelFree ℓ).wkClosed n, (d.instLevel fun p => (p.elim0 : Level ℓ)).wkClosed⟩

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

class inductive Signature : Type → Type 1 where
  | result {α : Type} (c : Literal α) : Signature α
  | arg {α β : Type} (c : Literal α) (s : Signature β) : Signature (α → β)

variable {α β : Type}

instance [c : Literal α] : Signature α := .result c

instance [c : Literal α] [s : Signature β] : Signature (α → β) := .arg c s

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
  | .result _ => Option Unit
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
    List FExpr → Option (Option FExpr)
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

structure OpSpec [s : Signature α] (f : α) (ps : s.Layout) (pos : Nat) : Prop where
  valid : s.Valid F ps
  opDef : ∃ t v, F[pos]? = some (.def 0 t v)
  eq : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    s.Simulates E ps (.const pos #[]) f

structure Op [s : Signature α] (f : α) where
  layout : s.Layout
  pos : Nat
  spec : OpSpec F f layout pos

structure Accelerator where
  inputs : List LiteralInput
  run (args : List FExpr) : Option (Option FExpr)

def Accelerator.Sound (pos : Nat) (op : Accelerator) : Prop :=
  ∀ args r, op.run args = some (some r) →
    ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    ∃ t, FEq E (.appList (.const pos #[]) args) r t

structure StringProjection where
  pos : Nat
  str : StrPos
  bytes : ByteArrayPos
  Valid : String → Prop
  check (s : String) : OptionT BaseIO (PLift (Valid s))

def StringProjection.Sound (p : StringProjection) : Prop :=
  ∀ s, p.Valid s →
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
  FEq E (.proj p.pos 0 0 (FExpr.strLitExpand p.str s))
    (.byteArrayLit p.bytes s.toByteArray) (FExpr.byteArray p.bytes)

structure Accel where
  entries : Std.HashMap Nat Accelerator := ∅
  sound : ∀ pos (op : Accelerator), entries[pos]? = some op → op.Sound F pos := by simp
  string? : Option {p : StringProjection // p.Sound F} := none

variable {F} {ℓ : Nat}

theorem Signature.run_sound {E : Env ζ} {s : Signature α} {ps : s.Layout} {e : FExpr}
    {f : Unit → α} {check : s.Guard} {args : List FExpr} {r : FExpr}
    (h : s.Simulates E ps e (f ())) (hr : s.run ps check f args = some (some r)) :
    ∃ t, FEq E (.appList e args) r t := by
  induction s generalizing e args with
  | result c =>
    cases args with
    | nil =>
      cases check with
      | none => contradiction
      | some u =>
        obtain rfl : c.encode ps (f ()) = r := Option.some.inj (Option.some.inj hr)
        exact ⟨_, h⟩
    | cons => cases (show (none : Option FExpr) = some r from Option.some.inj hr)
  | arg c s ih =>
    cases args with
    | nil => cases (show (none : Option FExpr) = some r from Option.some.inj hr)
    | cons a args =>
      simp only [Signature.run] at hr
      cases ha : c.decode ps.1 a with
      | none =>
        rw [ha] at hr
        cases (show (none : Option FExpr) = some r from Option.some.inj hr)
      | some v =>
        rw [ha] at hr
        have ⟨x, hx⟩ := v
        subst a
        exact ih (e := .app e (c.encode ps.1 x)) (args := args) (ps := ps.2)
          (f := fun _ => f () x) (check := check x) (h x) hr

def Accel.register [s : Signature α] {f : α} (accel : Accel F) (op : Op F f)
    (check : s.Guard := s.unrestricted) : Accel F where
  string? := accel.string?
  entries := accel.entries.insert op.pos
    ⟨s.inputs op.layout, s.run op.layout check (fun _ => f)⟩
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

theorem StringProjection.Sound.reduce {p : StringProjection} {G : FCtx} {s : String}
    (h : p.Sound F) (hs : p.Valid s) :
    RedSpec F ℓ G (.proj p.pos 0 0 (.strLit p.str s)) (.byteArrayLit p.bytes s.toByteArray) := by
  intro ζ E n Γ e t hS (.proj hd) he
  have ⟨_, _, _, ha, hb, _, d⟩ := (h s hs hS.env hS.wf).at Γ
  obtain rfl := ha.unique (.proj hd.ofStrLit)
  exact ⟨_, hb, Defeq.retype hS.wf hS.ctxWF d he⟩

theorem Accelerator.Sound.reduce {pos : Nat} {op : Accelerator} {G : FCtx} {args : List FExpr}
    {r : FExpr} (h : op.Sound F pos) (hr : op.run args = some (some r)) :
    RedSpec F ℓ G (.appList (.const pos #[]) args) r := by
  intro ζ E n Γ e t hS hd he
  have ⟨_, eq⟩ := h args r hr hS.env hS.wf
  have ⟨_, _, _, ha, hb, _, d⟩ := eq.at Γ
  obtain rfl := ha.unique hd
  exact ⟨_, hb, Defeq.retype hS.wf hS.ctxWF d he⟩

theorem RedSpec.zeroLit {G : FCtx} {p : Nat} {I : FInductive Nat.sig}
    (hfe : F[p]? = some (.inductive Nat.sig I)) :
    RedSpec F ℓ G (FExpr.zero p) (.natLit p 0) := by
  intro ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  rw [hd.unique (.zero hη)] at he ⊢
  exact ⟨_, .natLit hη, he⟩

def natLitExt (F : FEnv) (ℓ : Nat) (G : FCtx) : (fe₁ : FExpr) →
    Option ((nat num : Nat) × PLift (RedSpec F ℓ G fe₁ (.natLit nat num)))
  | .natLit nat num => some ⟨nat, num, ⟨RedSpec.refl _⟩⟩
  | .ctor pos s c ls ps as fds recFds =>
    if hzero : FExpr.ctor pos s c ls ps as fds recFds = FExpr.zero pos then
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

theorem RedSpec.succLit {G : FCtx} {p : Nat} {I : FInductive Nat.sig}
    (hfe : F[p]? = some (.inductive Nat.sig I)) (num : Nat) :
    RedSpec F ℓ G (FExpr.succ p (.natLit p num)) (.natLit p (num + 1)) := by
  intro ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  rw [hd.unique (.succLit hη)] at he ⊢
  exact ⟨_, .natLit hη, he⟩

theorem RedSpec.succArg {G : FCtx} {p : Nat} {I : FInductive Nat.sig} {x y : FExpr}
    (hfe : F[p]? = some (.inductive Nat.sig I)) :
    RedSpec F ℓ G x y →
    RedSpec F ℓ G (FExpr.succ p x) (FExpr.succ p y) := by
  intro h ζ E n Γ e t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  unfold FExpr.succ at hd
  cases hd with
  | @ctor _ _ _ _ _ ι η s c _ ls _ _ _ _ as ps fs rs hls hps has hfs hrs
      hη' hs hc hl hp ha hu hf hr =>
    cases hη.symm.trans hη'
    obtain rfl : s = 0 := Fin.ext hs
    obtain rfl : c = 1 := Fin.ext hc
    let a : IndArgs ζ ℓ n Nat.sig := ⟨ηNat, (⟦ls ·⟧), ps, as⟩
    have ⟨_, _, _, hrec⟩ := Defeq.ctor_typed (a := a) (s := 0) (c := 1) hS.wf hS.ctxWF he
    have ⟨b, hb, hh⟩ := h hS (hr 0) (hrec 0)
    have heq : E[Γ] ⊢ a.ctor 0 1 fs rs ≡ a.ctor 0 1 fs ![b] : a.ind 0 ![] := by typing
    have hd' : FExpr.Denotes E 0 (FExpr.succ p y) (a.ctor 0 1 fs ![b]) :=
      .ctor hls hps has hfs hrs hη hs hc hl hp ha hu hf (fun ⟨0, _⟩ => hb)
    exact ⟨_, hd', Defeq.retype hS.wf hS.ctxWF heq he⟩

end Metalean.Checker.Fast

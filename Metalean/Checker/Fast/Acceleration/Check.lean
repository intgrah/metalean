/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Interpretation
public import Metalean.Checker.Acceleration.Rule

@[expose] public section

namespace Metalean.Checker.Fast

section

open Export (ExprRef)

def FConst.signature (F : FEnv) (c : FConst) : Option Sig :=
  match c.entry with
  | .def .. => some (.const .def c.nlevels)
  | .opaque => some (.const .opaque c.nlevels)
  | .axiom => some (.const .axiom c.nlevels)
  | .inductive i => do
    let I ← F.families[i]?
    guard (I.sort == 0)
    return .inductive I.sig
  | _ => none

def FEnv.DefAt (F : FEnv) (p : Nat) : Prop :=
  ∃ name t v h, F.get? p = some ⟨name, [], t, .def v h⟩

def constDef (F : FEnv) (p : Nat) : Option (PLift (F.DefAt p)) := do
  let ⟨⟨name, [], t, .def v h⟩, he⟩ ← (F.get? p).attach | none
  return ⟨name, t, v, h, he⟩

structure Resolved (F : FEnv) (sig : Sig) where
  pos : Nat
  valid : (F.get? pos).bind (FConst.signature F) = some sig

variable {F : FEnv} {sig : Sig}

def FEnv.resolve (F : FEnv) (sig : Sig) (name : Lean.Name) : Option (Resolved F sig) := do
  let p ← F.lookup name
  if h : (F.get? p).bind (FConst.signature F) = some sig then return ⟨p, h⟩
  none

theorem Resolved.atPosition {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ}
    (q : Resolved F sig) (h : D.Valid F E) : Sigs.At sig ζ (D.position q.pos) := by
  have ⟨⟨name, lps, t, entry⟩, hc, hs⟩ := Option.bind_eq_some_iff.mp q.valid
  have ⟨_, _, e, u, _, _, _, he⟩ := h.entries _ _ hc
  cases he with
  | @«axiom» η hp _ _ | @«opaque» η hp _ _ | @«def» η _ _ _ hp _ _ _ =>
    rw [hp, ← Option.some.inj hs]
    exact η.valid
  | @«inductive» i I ι η s hI hι hp _ _ _ _ _ _ _ _ =>
    simp only [FConst.signature, hI, beq_iff_eq, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, hι] at hs
    have ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hs
    rw [hp, ← Option.some.inj he]
    exact η.valid
  | ctor | recr | quot | pending => contradiction

def FEnv.DefAt.resolve {p : Nat} (h : F.DefAt p) : Resolved F (.const .def 0) :=
  ⟨p, by
    have ⟨_, _, _, _, he⟩ := h
    rw [he]
    rfl⟩

theorem FEnv.inductiveOf_signature {name : Lean.Name} {ι : IndSig} {ctors : Array Lean.Name}
    {p : Nat} (h : F.inductiveOf name ι ctors = some p) :
    F.lookup name = some p ∧ (F.get? p).bind (FConst.signature F) = some (.inductive ι) := by
  have ⟨hp, I, hi, hs, hι, _⟩ := FEnv.inductiveOf_eq_some_iff.mp h
  have ⟨c, hc, hI⟩ := Option.bind_eq_some_iff.mp hi
  rw [hc, Option.bind_some]
  unfold FConst.signature
  split at hI
  · next i he =>
    rw [he]
    simp [hI, hs, hι, hp]
  cases hI

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ}

theorem Interpretation.Valid.inductiveOf (hv : D.Valid F E) {name : Lean.Name}
    {ι : IndSig} {ctors : Array Lean.Name} {p : Nat} (hp : F.inductiveOf name ι ctors = some p) :
    ∃ η : Head ζ (.inductive ι), D.head name = some ⟨_, η⟩ := by
  have ⟨h, hc⟩ := FEnv.inductiveOf_signature hp
  have ⟨_, c, hget, he⟩ := FEnv.lookup_eq_some_iff.mp h
  have ⟨_, hhead, _⟩ := hv.entries p c hget
  have hr := Resolved.atPosition ⟨p, hc⟩ hv
  exact ⟨_, he ▸ hhead.trans hr.lookup⟩

theorem Interpretation.Valid.nat (hv : D.Valid F E) (h : F.Naturals) (hn : F.nat.isSome) :
    ∃ η : Head ζ (.inductive Nat.sig), D.head ``Nat = some ⟨_, η⟩ := by
  have ⟨p, hp⟩ := Option.isSome_iff_exists.mp hn
  exact hv.inductiveOf (h.nat p hp)

theorem Interpretation.Valid.bool (hv : D.Valid F E) (hb : F.bool.isSome) :
    ∃ η : Head ζ (.inductive Bool.sig), D.head ``Bool = some ⟨_, η⟩ := by
  have ⟨_, hp⟩ := Option.isSome_iff_exists.mp hb
  exact hv.inductiveOf hp

end

structure Fragment (F : FEnv) (n : Nat) where
  source : ExprRef
  valid : ∀ {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ}, D.Valid F E →
    ∃ e : Expr ζ 0 n, F.Reads D [] source e

namespace Fragment

variable {n : Nat}

def ofDef (F : FEnv) (p : Nat) : Option (Fragment F 0) := do
  let ⟨⟨_, [], _, .def v _⟩, hv⟩ ← (F.get? p).attach | none
  return ⟨v.value, by
    intro ζ D E h
    have ⟨_, _, _, _, _, _, _, he⟩ := h.entries p _ hv
    cases he with
    | «def» _ _ hr _ => exact ⟨_, hr⟩⟩

def app (x : Fragment F n) : Option (Fragment F n × Fragment F n) :=
  match h : F.source.get? x.source with
  | some (.app f a) =>
    have both : ∀ {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ}, D.Valid F E →
        (∃ e : Expr ζ 0 n, F.Reads D [] f e) ∧ (∃ e : Expr ζ 0 n, F.Reads D [] a e) := by
      intro ζ D E hd
      have ⟨_, he⟩ := x.valid hd
      have ⟨_, _, _, hf, ha⟩ := he.of_app h
      exact ⟨⟨_, hf⟩, ⟨_, ha⟩⟩
    some (⟨f, fun h => (both h).1⟩, ⟨a, fun h => (both h).2⟩)
  | _ => none

def lam (x : Fragment F n) : Option (Fragment F (n + 1)) :=
  match h : F.source.get? x.source with
  | some (.lam _ b) =>
    some ⟨b, by
      intro ζ D E hd
      have ⟨_, he⟩ := x.valid hd
      have ⟨_, _, _, _, hb⟩ := he.of_lam h
      exact ⟨_, hb⟩⟩
  | _ => none

end Fragment

end

open Acceleration

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}

theorem FEnv.Inductives.natCode {η : Head ζ (.inductive Nat.sig)}
    (hi : F.Inductives D) (hv : D.Valid F E) (hn : F.Naturals)
    (h : F.nat.isSome) (hη : D.head ``Nat = some ⟨_, η⟩) :
    ∃ p q r, F.lookup ``Nat = some p ∧ F.lookup ``Nat.zero = some q ∧ F.lookup ``Nat.succ = some r ∧
      D.code p 0 = some (.nat η) ∧ D.code q 0 = some (.zero η) ∧
      D.Declares r (.succ η (.var 0) : Expr ζ 0 1) := by
  have ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  have ⟨hn, B, cs, hc, hf⟩ := hi.inductiveOf hv (hn.nat p hp) hη 0 rfl
  have ⟨q, hq, h₀⟩ := hf.ctor 0 (.inl rfl) (.inl rfl)
  have ⟨r, hr, h₁⟩ := hf.ctor 1 (.inl rfl) (.inl rfl)
  have hzero : F.lookup ``Nat.zero = some q := hc 0 q hq
  have hsucc : F.lookup ``Nat.succ = some r := hc 1 r hr
  refine ⟨p, q, r, hn, hzero, hsucc, (hf.ind (.inl rfl)).closed.trans ?_, h₀.closed.trans ?_, ?_⟩
  · dsimp [FInductive.ind, IndArgs.ind, Expr.nat]
    congr 2 <;> exact Subsingleton.elim ..
  · dsimp [FInductive.ctor, IndArgs.ctor, Expr.zero]
    congr 2 <;> exact Subsingleton.elim ..
  convert h₁ using 1
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.succ]
  congr 1 <;> try exact Subsingleton.elim ..
  exact funext (Fin.forall_fin_one.mpr rfl)

theorem FEnv.Inductives.boolCode {η : Head ζ (.inductive Bool.sig)}
    (hi : F.Inductives D) (hv : D.Valid F E)
    (h : F.bool.isSome) (hη : D.head ``Bool = some ⟨_, η⟩) :
    ∃ p q r, F.lookup ``Bool = some p ∧ F.lookup ``Bool.false = some q ∧
      F.lookup ``Bool.true = some r ∧ D.code p 0 = some (.bool η) ∧
      D.code q 0 = some (.boolFalse η) ∧ D.code r 0 = some (.boolTrue η) := by
  have ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  have ⟨hn, B, cs, hc, hf⟩ := hi.inductiveOf hv hp hη 0 rfl
  have ⟨q, hq, h₀⟩ := hf.ctor 0 (.inl rfl) (.inl rfl)
  have ⟨r, hr, h₁⟩ := hf.ctor 1 (.inl rfl) (.inl rfl)
  refine ⟨p, q, r, hn, hc 0 q hq, hc 1 r hr, (hf.ind (.inl rfl)).closed.trans ?_,
    h₀.closed.trans ?_, h₁.closed.trans ?_⟩
  · dsimp [FInductive.ind, IndArgs.ind, Expr.bool]
    congr 2 <;> exact Subsingleton.elim ..
  · dsimp [FInductive.ctor, IndArgs.ctor, Expr.boolFalse]
    congr 2 <;> exact Subsingleton.elim ..
  dsimp [FInductive.ctor, IndArgs.ctor, Expr.boolTrue]
  congr 2 <;> exact Subsingleton.elim ..

theorem Interpretation.Declares.application
    {ℓ k m n p : Nat} {e : Expr ζ ℓ k} (h : D.Declares p e) (hE : E ⊢ ok)
    (ls : Param ℓ → Level m) (xs : Metalean.Subst ζ m k n) :
    ∃ f, D.code p ℓ = some f ∧ Step E (f{ls}.wkClosed.apps xs) (e{ls}.subst xs) := by
  have ⟨Γ, hf⟩ := h
  exact ⟨_, hf, by simpa using Step.lam_apps hE Γ{ls} e{ls} xs⟩

theorem Resolved.constCode {k : ConstKind} {ℓ : Nat} {f : Head ζ (.const k ℓ)}
    (q : Resolved F (.const k ℓ)) (hv : D.Valid F E) (hf : f.position = D.position q.pos) :
    D.code q.pos ℓ = some (.const f Level.param) := by
  have ⟨⟨name, lps, t, entry⟩, hc, hs⟩ := Option.bind_eq_some_iff.mp q.valid
  have ⟨_, _, _, _, he, _, _, hd⟩ := hv.entries _ _ hc
  cases hd with
  | @«axiom» η hp h _
  | @«opaque» η hp h _
  | @«def» η _ _ _ hp h _ _ =>
    cases Option.some.inj hs
    have hη : f = η := congr(Head.mk $(hf.trans hp) _)
    rw [hη]
    exact he.trans (congrArg some h)
  | «inductive» hI _ _ _ _ _ _ _ _ _ _ =>
    simp [FConst.signature, hI, Option.bind_eq_some_iff] at hs
  | ctor | recr | quot | pending => contradiction

theorem FEnv.DefAt.code {p : Nat} {f : Head ζ (.const .def 0)}
    (h : F.DefAt p) (hv : D.Valid F E) (hf : f.position = D.position p) :
    D.code p 0 = some (.const f ![]) := by
  rw [show (![] : Param 0 → Level 0) = Level.param from Subsingleton.elim ..]
  exact h.resolve.constCode hv hf

theorem ExprId.Denotes.const_nil {a : LocalArena} {ρ : Nat → Option Nat} {ℓ n k p : Nat}
    {i : ExprId} {u : Expr ζ 0 0} (hn : a.node? i = some (.const p #[]))
    (h : D.code p 0 = some u) :
    Denotes a D ρ k i (u{(![] : Param 0 → Level ℓ)}.wkClosed : Expr ζ ℓ n) := by
  have hs : (fun i : Fin 0 => (⟦(Fin.elim0 i : RawLevel ℓ)⟧ : Level ℓ)) =
      ![] := Subsingleton.elim _ _
  rw [← hs]
  exact const_of_size (ρ := ρ) (k := k) (n := n)
    (us := fun i => Fin.elim0 i) hn h rfl (fun i => Fin.elim0 i)

theorem Interpretation.WF.typed {ℓ p : Nat} {e : Expr ζ ℓ 0}
    (hw : D.WF F E) (h : D.code p ℓ = some e) : ∃ t, E[.nil] ⊢ e : t := by
  have ⟨c, hc, hl⟩ := hw.supported.code _ _ _ h
  subst ℓ
  have ⟨_, _, _, _, hd, _, ht, _⟩ := hw.valid.entries _ _ hc
  cases Option.some.inj (hd.symm.trans h)
  exact ⟨_, ht⟩

theorem Interpretation.Declares.typed {ζ' : Sigs} {D' : Interpretation ζ'} {E' : Env ζ'}
    {ℓ n p : Nat} {e : Expr ζ ℓ n} (h : D.Declares p e)
    (hw : D.WF F E) (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) :
    ∀ f, D'.code p ℓ = some f → ∃ t, E'[.nil] ⊢ f : t := by
  intro f hf
  have ⟨_, hc⟩ := h
  cases Option.some.inj ((hd.code _ _ _ hc).symm.trans hf)
  have ⟨_, ht⟩ := hw.typed hc
  exact ⟨_, ht.map pre⟩

end Metalean.Checker.Fast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.ByteArray.Operations
public import Metalean.Checker.Acceleration.Literal.Primitive
public import Metalean.Control.Guard

@[expose] public section

namespace Metalean.Checker.Acceleration.ByteArray

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ n : Nat}
  {η : Head ζ (.inductive Nat.sig)}

abbrev source (f : Head ζ (.const .def 0)) (project : Bool) : Expr ζ ℓ n :=
  if project then .proj 0 (.const f ![]) else .const f ![]

def Code.Value (C : Code ζ) (E : Env ζ) (p : Nat) (v : Bool × ByteArray) : Prop :=
  ∃ f : Head ζ (.const .def 0), f.position = p ∧
    ∃ t, E[#t[]] ⊢ source f v.1 ≡ C.lit v.2 : t

structure Table (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) where
  code : Code ζ
  head : code.nat = η
  values : Registry (fun p (t : Thunk (Option (Bool × ByteArray))) =>
    ∀ v, t.get = some v → code.Value E p v) := {}
  size : Option {op // code.Size op E} := none
  get : Option {op // code.Get op E} := none

namespace Table

variable (r : Table E η)

def map (pre : Env.Prefix E E') : Table E' (η.map pre.sigs) where
  code := r.code.map pre.sigs
  head := congrArg (Head.map pre.sigs) r.head
  values := r.values.imp <| by
    intro p a ha v hv
    have ⟨f, hp, t, he⟩ := ha v hv
    refine ⟨f.map pre.sigs, hp, t.map pre.sigs, ?_⟩
    cases v with
    | mk b bs => cases b <;>
      simpa [source, Code.lit, Code.map, Expr.byteArrayLit] using! he.map pre
  size := r.size.map fun ⟨op, h⟩ => ⟨op.map pre.sigs, by
    intro bs
    simpa [Code.lit, Code.map, Expr.byteArrayLit, Expr.op₁, ↓Nat.nat_map] using! (h bs).map pre⟩
  get := r.get.map fun ⟨op, h⟩ => ⟨op.map pre.sigs, by
    intro bs i
    simpa [Code.lit, Code.map, Expr.byteArrayLit, Expr.op₂, Expr.appList, ↓Nat.nat_map]
      using! (h bs i).map pre⟩

def push (f : Head ζ (.const .def 0)) (bs : ByteArray) (hE : E ⊢ ok)
    (hv : (E.get f).defValue = r.code.lit bs) : Table E η :=
  { r with
    values := r.values.insert f.position (Thunk.pure (some (false, bs))) <| by
      intro v h
      obtain rfl := Option.some.inj (show some (false, bs) = some v from h)
      have ⟨_, ht⟩ := (hE.entryWF f).constType (Γ := (#t[] : Ctx ζ 0 0 0)) ![]
      refine ⟨f, rfl, Expr.wkClosed (E.get f).constType{(![] : Fin 0 → Level 0)}, ?_⟩
      simpa [hv, source] using! WHRed.delta_defeq hE (.constDF ht) }

def pushString (check : Rule.Check E Option) (f : Head ζ (.const .def 0)) (s : String) :
    Table E η :=
  let encode : Thunk (Option {v // r.code.Value E f.position v}) := Thunk.mk fun _ => do
    let bs := s.toByteArray
    let ⟨h⟩ ← check .nil (source f true) (r.code.lit bs) (.byteArray r.code.bytes)
    return ⟨(true, bs), f, rfl, _, h.defeq⟩
  { r with
    values := r.values.insert f.position (encode.map (Option.map Subtype.val)) <| by
      intro v hv
      have ⟨⟨_, h⟩, _, he⟩ := Option.map_eq_some_iff.mp
        (show encode.get.map Subtype.val = some v from hv)
      exact he ▸ h }

def read (f : Head ζ (.const .def 0)) (project : Bool) :
    Option {bs // ∃ t, E[#t[]] ⊢ source f project ≡ r.code.lit bs : t} := do
  let ⟨a, ha⟩ ← r.values.lookup f.position
  let ⟨⟨b, bs⟩, hv⟩ ← a.get.attach
  have h := ha _ hv
  let ⟨hproj⟩ ← guardProof (b = project)
  return ⟨bs, by
    subst b
    have ⟨g, hp, he⟩ := h
    obtain rfl := Sigs.lookup_head_eq (η₁ := g) (η₂ := f)
      (Sigs.lookup_position g) (hp.symm ▸ Sigs.lookup_position f)
    exact he⟩

variable (hE : E ⊢ ok)

abbrev expand (C : Code ζ) (bs : ByteArray) : Expr ζ ℓ n :=
  (C.lit bs){(![] : Fin 0 → Level ℓ)}.wkClosed

include hE in
theorem closed {f : Head ζ (.const .def 0)} {b : Bool} {bs : ByteArray}
    (h : ∃ t, E[#t[]] ⊢ source f b ≡ r.code.lit bs : t) :
    Step E (source f b : Expr ζ ℓ n) (expand r.code bs) := by
  have ⟨t, he⟩ := h
  constructor
  intro Γ u hΓ hx
  have hc := (he.instLevel (![] : Fin 0 → Level ℓ)).wkClosed (Γ := Γ)
  have hs : (source f b : Expr ζ 0 0){(![] : Fin 0 → Level ℓ)} =
      (source f b : Expr ζ ℓ 0) := by
    cases b <;> simp [source, InstLevel.inst, Expr.instL, funext_iff]
  rw [hs, Expr.wkClosed_of_rename (f := fun _ => source f b)
    (by intro _ _ _; cases b <;> rfl) n] at hc
  exact Defeq.retype hE hΓ hc hx

def bytes : Rewrite (fun (x : Expr ζ ℓ n) bs => Step E x (expand r.code bs))
  | .const (kind := .def) (nlevels := 0) f ls => do
    let ⟨bs, h⟩ ← r.read f false
    pure ⟨bs, by rw [Matrix.empty_eq ls]; exact r.closed hE h⟩
  | .proj 0 (.const (kind := .def) (nlevels := 0) f ls) => do
    let ⟨bs, h⟩ ← r.read f true
    pure ⟨bs, by rw [Matrix.empty_eq ls]; exact r.closed hE h⟩
  | _ => none

def eval {M : Type → Type} [Alternative M] [Bind M]
    (next : RewriteM M (fun (x : Expr ζ ℓ n) i => Step E x (.natLit η i)))
    (op : Head ζ (.const .def 0)) :
    (args : List (Expr ζ ℓ n)) → M {k // Step E (.appList (.const op ![]) args) (.natLit η k)}
  | [x] => do
    let ⟨f, h⟩ ← r.size.getM
    let ⟨hf⟩ ← guardProof (op = f)
    let ⟨bs, hb⟩ ← (r.bytes hE x).getM
    return ⟨bs.size, (Step.refl.app hb).trans ⟨fun {Γ t} hΓ hx => by
      have he := ((h bs).instLevel (![] : Fin 0 → Level ℓ)).wkClosed (Γ := Γ)
      simp only [Expr.op₁, ← hf, Expr.instL_app, Expr.inst_const, InstLevel.inst_vecEmpty,
        Expr.byteArrayMk_instL, r.head, Expr.byteList_instL, Expr.wkClosed_app,
        Expr.wkClosed_const, Expr.natLit_instL, Expr.natLit_wkClosed, Expr.inst_ind,
        Fin.isValue] at he
      simp only [expand, Expr.byteArrayMk_instL, r.head, Expr.byteList_instL] at hx ⊢
      exact Defeq.retype hE hΓ he hx⟩⟩
  | [x, y] => do
    let ⟨f, h⟩ ← r.get.getM
    let ⟨hf⟩ ← guardProof (op = f)
    let ⟨bs, hb⟩ ← (r.bytes hE x).getM
    let ⟨i, hi⟩ ← next y
    return ⟨getAsNat bs i, ((Step.refl.app hb).app hi).trans ⟨fun {Γ t} hΓ hx => by
      have he := ((h bs i).instLevel (![] : Fin 0 → Level ℓ)).wkClosed (Γ := Γ)
      simp only [Expr.op₂, Expr.appList, ← hf, r.head, List.foldl_cons, List.foldl_nil,
        Expr.instL_app, Expr.inst_const, InstLevel.inst_vecEmpty, Expr.byteArrayMk_instL,
        Expr.byteList_instL, Expr.natLit_instL, Expr.wkClosed_app, Expr.wkClosed_const,
        Expr.natLit_wkClosed, Expr.inst_ind, Fin.isValue] at he
      simp only [expand, Expr.byteArrayMk_instL, r.head, Expr.byteList_instL] at hx ⊢
      exact Defeq.retype hE hΓ he hx⟩⟩
  | _ => failure

end Table

end Metalean.Checker.Acceleration.ByteArray

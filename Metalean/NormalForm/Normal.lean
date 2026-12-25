/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/--
A recursor can remain neutral on a neutral term of a non-structure data type or on
a proof whose proposition admits no well-typed constructor application.
-/
judgement Scrutinee {n : Nat} (Γ : Ctx ζ ℓ 0 n) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Nf E ℓ n)
    (as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i))
    (is : Fin (ι.nindices s) → Nf E ℓ n) : Nf E ℓ n → Prop where

  (E.get η).block.level{ls} ≠ .zero
  ∀ c, ¬IsStructure ι s c
  ──────────────────── neutral {a}
  Scrutinee Γ η s ls ps as is (.ne a)

  (E.get η).block.level{ls} = .zero
  ∀ c fs rs, ¬E[Γ] ⊢ .ctor η s c ls (fun p => (ps p).denote Γ)
      (fun i => (as i).denote (Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i))
        fs rs :
    (Form.ind η s ls ps as is).denote Γ
  ──────────────────── proof
  Scrutinee Γ η s ls ps as is (.proof (.ind η s ls ps as is))

/-- A neutral, quotient or non-structure inductive type admits a neutral normal form. -/
judgement Rigid {n : Nat} : Nf E ℓ n → Prop where

  ──────────────────── ne {z : _}
  Rigid (.ne z)

  ──────────────────── quot {η u α r : _}
  Rigid (.quot η u α r)

  ∀ c, ¬IsStructure ι s c
  ──────────────────── ind {ι} {η : Head ζ (.inductive ι)} {s ls ps as is}
  Rigid (.ind η s ls ps as is)

set_option hygiene false in
scoped notation:65 (name := Normal.notation) (priority := low)
  E "[" Γ "]" " ⊢ " x:66 " nf" => Normal E Γ x

attribute [scoped term_parser] Normal.notation

set_option hygiene false in
scoped notation:65 (name := ChoiceNormal.notation) (priority := low)
  E "[" Γ "]" " ⊢ " "[" fd "] " x:66 " nf" => ChoiceNormal E Γ fd x

attribute [scoped term_parser] ChoiceNormal.notation

mutual

/--
`E[Γ] ⊢ x nf` means that `x` is normal in `Γ`, including the conditions on neutral
eliminations and η-expansion.
-/
judgement Normal (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {k : Kind} → Form E ℓ n k → Prop where

  E[Γ] ⊢ p nf
  E[Γ] ⊢ p.denote Γ : .prop
  ∃ a, E[Γ] ⊢ a : p.denote Γ
  ──────────────────── proof {n} {Γ : Ctx ζ ℓ 0 n} {p}
  E[Γ] ⊢ .proof p nf

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {u}
  E[Γ] ⊢ .sort u nf

  E[Γ] ⊢ a nf
  E[Γ.snoc (a.denote Γ)] ⊢ b nf
  ──────────────────── forallE {n} {Γ : Ctx ζ ℓ 0 n} {a b}
  E[Γ] ⊢ .forallE a b nf

  E[Γ] ⊢ a nf
  E[Γ.snoc (a.denote Γ)] ⊢ b nf
  u ≠ Level.zero
  E[Γ] ⊢ A : .sort u
  E[Γ] ⊢ (Form.lam a b).denote Γ : A
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {a b A u}
  E[Γ] ⊢ .lam a b nf

  ∀ p, E[Γ] ⊢ ps p nf
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i] ⊢ as i nf
  ∀ i, E[Γ] ⊢ is i nf
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls ps as is}
  E[Γ] ⊢ .ind η s ls ps as is nf

  (E.get η).block.level{ls} ≠ .zero
  ∀ p, E[Γ] ⊢ ps p nf
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i] ⊢ as i nf
  ∀ f, E[Γ] ⊢ fs f nf
  ∀ r, E[Γ] ⊢ rs r nf
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps as fs rs}
  E[Γ] ⊢ .ctor η s c ls ps as fs rs nf

  E[Γ] ⊢ α nf
  E[Γ] ⊢ r nf
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η u α r}
  E[Γ] ⊢ .quot η u α r nf

  E[Γ] ⊢ α nf
  E[Γ] ⊢ r nf
  E[Γ] ⊢ a nf
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η u α r a}
  E[Γ] ⊢ .quotMk η u α r a nf

  E[Γ] ⊢ a nf
  E[Γ] ⊢ d nf
  Rigid d ∨ ∃ v, d = .sort v
  u ≠ Level.zero
  E[Γ] ⊢ d.denote Γ : .sort u
  E[Γ] ⊢ a.denote Γ : d.denote Γ
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a d u}
  E[Γ] ⊢ .ne a nf

  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  E[Γ] ⊢ .var i nf

  ──────────────────── const {n} {Γ : Ctx ζ ℓ 0 n} {k kind} {η : Head ζ (.const kind k)} {ls h}
  E[Γ] ⊢ .const η ls h nf

  E[Γ] ⊢ f nf
  E[Γ] ⊢ a nf
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a}
  E[Γ] ⊢ .app f a nf

  E[Γ] ⊢ a nf
  u ≠ .zero
  E[Γ] ⊢ A : .sort u
  E[Γ] ⊢ a.denote Γ : A
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {idx a A u}
  E[Γ] ⊢ .proj idx a nf

  u ≠ .zero
  (E.get η).block.LargeElim E
  ∀ p, E[Γ] ⊢ ps p nf
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i] ⊢ as i nf
  ∀ i, let Δ := Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i
    E[Δ.snoc ((as i).denote Δ)] ⊢ preds i nf
  ∀ i, let Δ := Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i
    E[Δ.snoc ((as i).denote Δ)] ⊢ sections i nf
  ∀ t, E[Γ] ⊢ ms t nf
  ∀ t c, E[Γ] ⊢ cs t c nf
  ∀ t c j,
    let ctor := (E.get η).block.ctors t c
    let ps' := fun p => (ps p).denote Γ
    E[Γ ++ ctor.ordinaryFieldTele ls ps'] ⊢
      [(ctor.positive j){ls}.subst (Subst.liftN ps' _)] qs t c j nf
  ∀ i, E[Γ] ⊢ is i nf
  E[Γ] ⊢ a nf
  Scrutinee Γ η s ls ps as is a
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls ps as vs preds sections u ms cs qs is a}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a nf

  v ≠ .zero
  E[Γ] ⊢ α nf
  E[Γ] ⊢ r nf
  E[Γ] ⊢ β nf
  E[Γ] ⊢ f nf
  E[Γ] ⊢ h nf
  E[Γ] ⊢ a nf
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a}
  E[Γ] ⊢ .quotLift η u v α r β f h a nf

/-- The elimination choice is normal under the binders of its positive field. -/
judgement ChoiceNormal (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {α : IndArity} → {d : FieldSig α} →
    PosField ζ ℓ n d → Form.Choice E ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {α} {d : FieldSig α} {fd : PosField ζ ℓ n d}
  E[Γ] ⊢ [fd] .skip nf

  E[Γ.snoc t] ⊢ [fd] q nf
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {α} {d : FieldSig α}
    {t u} {fd : PosField ζ ℓ (n + 1) d} {q}
  E[Γ] ⊢ [.pi t u fd] .pi q nf

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {α : IndArity} {t} {is :
    Subst ζ ℓ (α.nindices t) n}
  E[Γ] ⊢ [.leaf is] .leaf nf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {α : IndArity} {i} {xs : Subst ζ ℓ (α.arity i) n}
  E[Γ] ⊢ [.input xs] .input nf

  ∀ s, E[Γ] ⊢ ms s nf
  ∀ s c, E[Γ] ⊢ cs s c nf
  ∀ s c j,
    let ctor := (E.get η).block.ctors s c
    E[Γ ++ ctor.ordinaryFieldTele ls ps] ⊢ [(ctor.positive j){ls}.subst (ps.liftN _)] qs s c j nf
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ [args i] es i nf
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {α κ : IndArity} {fields t}
    {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig α}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es}
  E[Γ] ⊢ [.nested η ls ps args is] .nested ⟨u, ms, cs, qs⟩ es nf

end

attribute [inherit_doc Normal] Normal.notation
attribute [inherit_doc ChoiceNormal] ChoiceNormal.notation

end Metalean.Normalisation

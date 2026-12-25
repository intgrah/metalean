/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

set_option hygiene false in
notation:65 (name := FieldElim.Rel.notation)
  E "[" Γ "]" " ⊢[" R "] " "[" F₁ "; " fd₁ "] " q₁:66 " ≡ " "[" F₂ "; " fd₂ "] " q₂:66 =>
  FieldElim.Rel E R Γ F₁ F₂ fd₁ fd₂ q₁ q₂

/--
The choices agree at fields of the same shape, using `R` to compare terms in nested
elimination data.
-/
judgement FieldElim.Rel {ζ : Sigs} (E : Env ζ) {ℓ : Nat}
    (R : ∀ {n}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → PosField ζ ℓ n d → PosField ζ ℓ n d →
    FieldElim ζ ℓ n d → FieldElim ζ ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ ℓ n d}
  E[Γ] ⊢[R] [F₁; fd₁] .skip ≡ [F₂; fd₂] .skip

  E[Γ.snoc t₁] ⊢[R] [F₁.subst Subst.wk; b₁] q₁ ≡ [F₂.subst Subst.wk; b₂] q₂
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t₁ t₂ u} {b₁ b₂ : PosField ζ ℓ (n + 1) d} {q₁ q₂}
  E[Γ] ⊢[R] [F₁; .pi t₁ u b₁] .pi q₁ ≡ [F₂; .pi t₂ u b₂] .pi q₂

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {s} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
  E[Γ] ⊢[R] [F₁; .leaf is₁] .leaf ≡ [F₂; .leaf is₂] .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {i} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n}
  E[Γ] ⊢[R] [F₁; .input xs₁] .input ≡ [F₂; .input xs₂] .input

  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢[R]
    [F₁.subst (Subst.wkN _); args₁ i] es₁ i ≡
    [F₂.subst (Subst.wkN _); args₂ i] es₂ i
  (E.get η).block.RecAllowed E u
  ∀ s, R Γ (ms₁ s) (ms₂ s)
    ((Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁,
        cs₁, qs₁⟩).motiveType s E)
  ∀ s c, R Γ (cs₁ s c) (cs₂ s c)
    ((Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁,
        cs₁, qs₁⟩).caseFnType E s c)
  ∀ s c j,
    let G₁ := Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, cs₁, qs₁⟩
    let G₂ := Eliminator.ofLiftings η ls ps₂
      (fun i => (args₂ i).interpret E (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, cs₂, qs₂⟩
    E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps₁] ⊢[R]
      [G₁.subst (Subst.wkN _); G₁.args.posField E s c j] qs₁ s c j ≡
      [G₂.subst (Subst.wkN _); G₂.args.posField E s c j] qs₂ s c j
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args₁ args₂ : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps₁ ps₂} {is₁ is₂ : Subst ζ ℓ (κ.nindices t) n} {u ms₁ ms₂ cs₁ cs₂ qs₁ qs₂ es₁ es₂}
  E[Γ] ⊢[R]
    [F₁; .nested η ls ps₁ args₁ is₁] .nested ⟨u, ms₁, cs₁, qs₁⟩ es₁ ≡
    [F₂; .nested η ls ps₂ args₂ is₂] .nested ⟨u, ms₂, cs₂, qs₂⟩ es₂

attribute [inherit_doc FieldElim.Rel] FieldElim.Rel.notation

variable {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ ℓ m d} {q₁ q₂ : FieldElim ζ ℓ m d}

variable {R : ∀ {n}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop}

theorem FieldElim.Rel.choiceEq
    (forget : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a b A}, R Γ a b A → E[Γ] ⊢ a ≡ b : A)
    (h : E[Γ] ⊢[R] [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂) :
    E[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ := by
  induction h with
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr hm hc _ ie iq =>
    exact .nested ie hr (fun s => forget (hm s)) (fun s c => forget (hc s c)) iq

theorem ChoiceEq.rel (h : E[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂) :
    E[Γ] ⊢[fun {_} => Defeq E] [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ := by
  induction h using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True) with
  | skip => exact .skip
  | leaf => exact .leaf
  | input => exact .input
  | pi _ ih => exact .pi ih
  | nested _ hr hm hc _ ie _ _ iq => exact .nested ie hr hm hc iq
  | _ => trivial

section

variable
    (S : ∀ {n m}, Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 m → Subst ζ ℓ n m → Subst ζ ℓ n m → Prop)
    (lift : ∀ {n m k} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ n (n + k)} {σ τ},
      E[Γ] ⊢ Ξ ctx → S Γ Δ σ τ →
      S (Γ ++ Ξ) (Δ ++ Ξ.substN σ k) (σ.liftN k) (τ.liftN k))
    (sub : ∀ {n m} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ τ a b A},
      E[Γ] ⊢ ok → S Γ Δ σ τ → R Γ a b A → R Δ (a.subst σ) (b.subst τ) (A.subst σ))
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)

include lift sub hE hΓ

theorem FieldElim.Rel.substitution
    {k p : Nat} {Ξ : Ctx ζ ι.nlevels 0 k} {ps : Subst ζ ι.nlevels ι.nparams k}
    {fd : PosField ζ ι.nlevels k d} {ξ : Subst ζ ℓ k m}
    {Θ : Ctx ζ ℓ 0 p} {ψ₁ ψ₂ : Subst ζ ℓ m p}
    (hd : E[Ξ] ⊢[(E.get F₁.args.head).block; ps] fd pos)
    (hξ : E[Γ] ⊢ ξ ⊣ Ξ{F₁.args.levels})
    (he : fd{F₁.args.levels}.subst ξ = fd₁)
    (h : E[Γ] ⊢[R] [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂)
    (hψ : S Γ Θ ψ₁ ψ₂) :
    E[Θ] ⊢[R] [F₁.subst ψ₁; fd₁.subst ψ₁] q₁.subst ψ₁ ≡
      [F₂.subst ψ₂; fd₂.subst ψ₂] q₂.subst ψ₂ := by
  induction h generalizing k p with
  | skip => exact .skip
  | leaf => exact .leaf
  | input => exact .input
  | @pi m Γ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ _ ih =>
    cases hd with
    | @pi _ _ _ t _ _ _ ht hb =>
      cases he
      have ht' := ht.instLevel F₁.args.levels
      have hdom := ht'.substitution hξ
      let Ψ : Ctx ζ ℓ m (m + 1) := .snoc .nil (t{F₁.args.levels}.subst ξ)
      have hΨ : E[Γ] ⊢ Ψ ctx := .snoc .nil ⟨_, trivial, hdom⟩
      have hh := ih (hΓ.snoc ⟨_, hdom⟩) hb (SubstEq.lift ⟨_, ht'⟩ hξ) rfl (lift hΨ hψ)
      exact .pi (by simpa [Ψ, Ctx.substN, Subst.liftN] using! hh)
  | @nested m Γ ι F₁ F₂ κ fields t θ ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ mins₁ mins₂
      qs₁ qs₂ es₁ es₂ _ hr hm hc _ ihe ihq =>
    cases hd with
    | @nested _ _ _ _ _ _ _ _ args us qs is hqs hargs _ _ =>
      cases he
      let ls := F₁.args.levels
      let ps₁ := Subst.comp qs{ls} ξ
      have hB := (hE.entryWF θ).block
      have hp (i : Fin κ.nparams) : E[Γ] ⊢ ps₁ i : (E.get θ).block.paramType us{ls} ps₁ i := by
        simpa [ps₁] using! ((hqs i).instLevel ls).substitution hξ
      have hinputs (i : Fin κ.nnestables) := by
        have hΞ := hB.inputTele i hp
        have h := ihe i (hΞ.appendCtxWF hΓ) (hargs i) (hB.liftInput i hqs hξ) rfl (lift hΞ hψ)
        rw [Inductive.inputTele_subst (E.get θ).block us{ls} ps₁ i ψ₁] at h
        simp only [Eliminator.wkN_subst] at h
        exact h
      have hchoices (s : Fin κ.nsorts) (c : Fin (κ.nctors s))
          (i : Fin (κ.ctors s c).nposFields) := by
        have hC := hB.ctors s c
        have hΩ := hC.ordinaryTele us{ls}
        have hξ' := (Inductive.paramSubstEq hp).liftN hΩ
        rw [← Ctx.instL_append] at hξ'
        have hΞ := hC.ordinaryFieldTele hp
        have h := ihq s c i (hΞ.appendCtxWF hΓ) (hC.positive i) hξ' rfl (lift hΞ hψ)
        rw [Ctor.ordinaryFieldTeleAux_subst ((E.get θ).block.ctors s c) us{ls} ps₁ _ le_rfl ψ₁,
          IndArgs.posField_subst, IndArgs.posField_subst] at h
        simp only [Eliminator.wkN_subst] at h
        exact h
      exact .nested (fun i => by simpa using! hinputs i) hr
        (fun s => by simpa using! sub hΓ hψ (hm s))
        (fun s c => by simpa using! sub hΓ hψ (hc s c))
        (fun s c i => by
          have h := hchoices s c i
          simp [ls, ps₁, Subst.comp_assoc, IndArgs.posField] at h ⊢
          simpa [Eliminator.ofLiftings, Subst.comp_assoc] using! h)

theorem FieldElim.Rel.choices_substitution {p : Nat} {Θ : Ctx ζ ℓ 0 p} {σ τ : Subst ζ ℓ m p}
    (hσ : S Γ Θ σ τ)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (hq : ∀ s c j,
      E[Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels
        F₁.args.params] ⊢[R]
      [F₁.subst (Subst.wkN _); F₁.args.posField E s c j] F₁.choices s c j ≡
      [F₂.subst (Subst.wkN _); F₂.args.posField E s c j] F₂.choices s c j)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    let G₁ := F₁.subst σ
    let G₂ := F₂.subst τ
    E[Θ ++ ((E.get G₁.args.head).block.ctors s c).ordinaryFieldTele
      G₁.args.levels G₁.args.params] ⊢[R]
      [G₁.subst (Subst.wkN _); G₁.args.posField E s c j] G₁.choices s c j ≡
      [G₂.subst (Subst.wkN _); G₂.args.posField E s c j] G₂.choices s c j := by
  intro G₁ G₂
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  have hΞ := hC.ordinaryFieldTele hp
  have hΩ := hC.ordinaryTele F₁.args.levels
  have hξ := (Inductive.paramSubstEq hp).liftN hΩ
  rw [← Ctx.instL_append] at hξ
  have h := FieldElim.Rel.substitution
    (F₁ := F₁.subst (Subst.wkN (ι.ctors s c).nfields))
    (fd₁ := F₁.args.posField E s c j)
    S lift sub hE (hΞ.appendCtxWF hΓ) (hC.positive j) hξ rfl (hq s c j) (lift hΞ hσ)
  rw [Ctor.ordinaryFieldTeleAux_subst, IndArgs.posField_subst E F₁.args s c j σ,
    IndArgs.posField_subst E F₂.args s c j τ] at h
  simp only [Eliminator.wkN_subst] at h
  exact h

end

theorem ChoiceEq.substitution_congr (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    {k p : Nat} {Ξ : Ctx ζ ι.nlevels 0 k} {ps : Subst ζ ι.nlevels ι.nparams k}
    {fd : PosField ζ ι.nlevels k d} {ξ : Subst ζ ℓ k m}
    {Θ : Ctx ζ ℓ 0 p} {ψ₁ ψ₂ : Subst ζ ℓ m p}
    (hd : E[Ξ] ⊢[(E.get F₁.args.head).block; ps] fd pos)
    (hξ : E[Γ] ⊢ ξ ⊣ Ξ{F₁.args.levels})
    (he : fd{F₁.args.levels}.subst ξ = fd₁)
    (h : E[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂)
    (hψ : E[Θ] ⊢ ψ₁ ≡ ψ₂ ⊣ Γ) :
    E[Θ] ⊢ [F₁.subst ψ₁; fd₁.subst ψ₁] q₁.subst ψ₁ ≡ [F₂.subst ψ₂; fd₂.subst ψ₂] q₂.subst ψ₂ :=
  (h.rel.substitution (fun Γ Δ σ τ => E[Δ] ⊢ σ ≡ τ ⊣ Γ) SubstEq.liftN
    (fun hΓ hψ ht => ht.substitution_congr (.ofEq hΓ hψ)) hE hΓ hd hξ he hψ).choiceEq id

end Metalean

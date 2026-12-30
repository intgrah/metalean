/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Change
public import Metalean.Checker.Fast.Declaration.Recursor

import Metalean.Checker.Fast.Correctness

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Std.WP

set_option experimental.vcgen true

section

open Frontend (Declaration)

def checkInductive (F T H : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length) :
    CheckM Unit := do
  Template.checkBlock F S
  let G ← checkSorts F I S
  checkConstructors F T H S G

def translateInductive (F : FEnv) (I : EInductive ExprRef) : Option (FEnv × CheckM Unit) := do
  let S ← Frontend.shapeBlock F.table I F.source.expr F.definitions
  let (_, recs, blocks, elim, level) ←
    Frontend.deriveBlock F.table F.definitions F.decls.size S.block I.recs.length
  let (T, H) ← stageInductive F I S
  let (next, task) ← translateRecursors H F.decls.size S I.recs recs blocks elim level
  return (next, do
    checkInductive F T H I S
    task)

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F T H : FEnv}
  {I : EInductive ExprRef} {S : Declaration I.types.length}

theorem checkInductive_spec (h : F.Valid D E) (hr : F.Registrations D E)
    (hst : stageInductive F I S = some (T, H)) (post : Unit → Caches → Prop) :
    ⦃ fun t => t.Valid F D E ∧
      ∀ (J : Inductive ζ S.sig) (D' : Interpretation (ζ.snoc (.inductive S.sig))) t',
        H.Valid D' (E.snoc (.inductive J)) → H.Registrations D' (E.snoc (.inductive J)) →
        H.DeclaresBlock D' (E.snoc (.inductive J)) F.decls.size S .here →
        t'.Valid H D' (E.snoc (.inductive J)) → post () t' ⦄
    checkInductive F T H I S
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hp⟩
  rw [checkInductive, MonadicWP.wp_bind_eq]
  refine (Template.checkBlock_spec h.inference h hr S _).le_wp t ⟨ht, ?_⟩
  intro t₁ ht₁ _ hn J hw hg
  rw [MonadicWP.wp_bind_eq]
  refine (checkSorts_spec h.inference h.conversion hg.toGeneratesHeader _).le_wp t₁ ⟨ht₁, ?_⟩
  intro G t₂ ht₂ _ π hπ hid Γ hΓ hparam ρ used hb hs
  have ⟨D₁, hd₁, hf, hv, hdecl, hk⟩ :=
    stageInductive_valid h hr hst J hw hg π hπ hid (fun _ => Γ) hs
  have pre : E.Prefix (E.snoc (.inductive J)) := .step .refl
  refine (checkConstructors_spec h hr hn hd₁ hf hv hg hdecl hΓ hparam ρ G used H
    hπ post).le_wp t₂ ⟨ht₂.map pre hd₁ hf, hb.map hd₁, ?_⟩
  intro t₃ ht₃ _ hc
  have ⟨D₂, hd₂, _, hv₂, hr₂, hb₂, hsrc, hlookup⟩ := hk hc
  apply hp J D₂ t₃ hv₂ hr₂ hb₂
  exact ⟨ht₃.translations.mono hsrc hlookup, fun i m hm => (ht₃.memo i m hm).map .refl hd₂,
    fun i m hm p hp => (ht₃.related i m hm p hp).map .refl hd₂⟩

theorem translateInductive_valid {s₁ s₂ : Caches} {next : FEnv} {verify : CheckM Unit}
    (h : F.Valid D E) (hr : F.Registrations D E) (hs : s₁.Valid F D E)
    (hc : translateInductive F I = some (next, verify))
    (hv : verify.run s₁ = .ok () s₂) :
    ∃ (ζ' : Sigs) (E' : Env ζ') (D' : Interpretation ζ'),
      next.Valid D' E' ∧ next.Registrations D' E' ∧ s₂.Valid next D' E' := by
  simp only [translateInductive, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  have ⟨S, _, ⟨_, recs, blocks, elim, u⟩, _, ⟨T, H⟩, hst, ⟨G, task⟩, hrec, he⟩ := hc
  cases he
  change (checkInductive F T H I S >>= fun _ => task).run s₁ = .ok () s₂ at hv
  rw [EStateM.run_bind] at hv
  split at hv
  · next t ht =>
    refine checkedTask (checkInductive_spec h hr hst) ht ⟨hs, ?_⟩
    rintro J D' t' hv' hr' hb ht' rfl
    have ⟨D'', hd, hf, he, hv'', hs'⟩ := translateRecursors_valid hv' hr' hb hrec ht' hv
    exact ⟨_, _, D'', hv'', hr'.map .refl hd hf he, hs'⟩
  cases hv

end

variable (F : FEnv)

def stepInductive (I : EInductive ExprRef) : Option Change := do
  let (next, verify) ← translateInductive F I
  return ⟨next, verify⟩

end Metalean.Checker.Fast

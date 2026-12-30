/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Recursor.Lifts

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Checker.Fast.Correctness
import Metalean.Data.Array

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

namespace FRecursor

open Frontend (Declaration Specialization)

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {P : Caches → Prop} {m start i : Nat} {S : Declaration m} {a : Arguments S}
  {blocks : Array Specialization} {elim : Frontend.Elimination} {u : ELevel} {B : Specialization}
  {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
  {b : Elimination ζ lps.length elim.common.toArray.size}
  {r : Assignment ζ lps.length elim.common.toArray.size}
  {R : Eliminator ζ lps.length elim.common.toArray.size S.sig}
  {generated : Array ERecursor} {p : Parameters}

def checkMinor (F : FEnv) (lps : List Lean.Name) (G : FCtx) (S : Declaration m)
    (a : Arguments S) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (ls : Fin (S.sig.ctors s c).nposFields → Lift)
    (elim : Frontend.Elimination) (B : Specialization) : CheckM Unit := do
  let j := Elimination.minorPos S.sig B s c
  if hj : j < elim.minors.size then
    let t ← caseFnType S a s c ls (motiveVar elim B s.val)
    let i ← Template.read F lps G t
    discard (Template.against F lps G (adapter elim ⟨j, hj⟩) i)
  else failure

def checkedCandidate (F : FEnv) (lps : List Lean.Name) (S : Declaration m) (a : Arguments S)
    (s : Fin S.sig.nsorts)
    (ls : (c : Fin (S.sig.nctors s)) → Fin (S.sig.ctors s c).nposFields → Lift)
    (generated : Array ERecursor) (elim : Frontend.Elimination) (B : Specialization) :
    CheckM (Candidate generated) := do
  let minors ← (Fin.mapM fun c : Fin (S.sig.nctors s) =>
    let j := Elimination.minorPos S.sig B s c
    if hj : j < elim.minors.size then some (raw elim ⟨j, hj⟩) else none : Option _)
  candidate F lps S a s elim.common.toArray (motiveVar elim B s.val) minors ls generated
    (B.motiveStart + s.val)

private theorem minorAt (hctx : Context F D E lps blocks elim u Γ b)
    (hblock : b.Block .id i R.blockElim) (hB : blocks[i]? = some B)
    (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (hj : Elimination.minorPos S.sig B s c < elim.minors.size) :
    let j : Fin elim.minors.size := ⟨_, hj⟩
    ∃ e, F.Generates D lps (adapter elim j) e ∧ R.minor s c = minor Γ e ∧
      F.GeneratesUniform D E lps (raw elim j) (R.minor s c) := by
  have ⟨e, he, hm, hg⟩ := hctx.adapters ⟨_, hj⟩
  have ⟨t, ht, h⟩ := hblock.minor (S := B) (by rw [hctx.blocks]; exact hB) s c
  have h : R.minor s c = minor Γ e :=
    h.trans (Expr.subst_id t) |>.trans (Option.some.inj (ht.symm.trans hm))
  exact ⟨e, he, h, h ▸ hg⟩

theorem checkMinor_spec (h : Inference F D E P) (hE : E ⊢ ok)
    (hctx : Context F D E lps blocks elim u Γ b) (hb : F.DeclaresBlock D E start S R.args.head)
    (hblock : b.Block .id i R.blockElim) (hB : blocks[i]? = some B)
    (ha : a.Generates F D E lps R.args) (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64)
    (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (ls : Fin (S.sig.ctors s c).nposFields → Lift)
    (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
      ((∀ j, (ls j).Generates F D E lps (R.field E s c j)) →
        E[Γ] ⊢ R.minor s c : R.caseFnType E s c) → post () t' ⦄
    checkMinor F lps G S a s c ls elim B
    ⦃ post; fun _ _ => True ⦄ := by
  have hm := motiveVar_spec hctx hblock hB s
  constructor
  intro t ⟨ht, hg, hp⟩
  unfold checkMinor
  dsimp only
  split
  next hj =>
    have ⟨e, he, hr, _⟩ := minorAt hctx hblock hB s c hj
    rw [MonadicWP.wp_bind_eq]
    apply (liftOption_spec _ _).le_wp t
    intro ty hty
    rw [MonadicWP.wp_bind_eq]
    refine (Template.read_spec h Γ ρ G used ty _).le_wp t ⟨ht, hg, ?_⟩
    intro i t₁ h₁ he₁ hf hd
    have hw := Template.against_linked_spec h hctx.ctx ρ G used (adapter elim ⟨_, hj⟩) i
      (F.Generates D lps ty)
    vcgen [hw]
    all_goals try assumption
    case vc2 => exact hg.mono he₁
    case vc4 he hw hl => exact hd he hw hl
    case vc5 hx ht' _ he' _ hv =>
      cases he.unique he'
      refine hp _ ‹P _› (by arena_mono) ?_
      intro hls
      have ⟨_, ht'', hgen⟩ := caseFnType_spec hE hb ha s c hls hm
      cases Option.some.inj (ht''.symm.trans hty)
      have ⟨_, ht'⟩ := ht'
      have hty' := (TypeEq.ofDefEq ((hgen.step.of_generates hx).eq hctx.ctx ht')).conv hv
      exact hr ▸ (minor_eq hE hctx.ctx hty').left
  exact (failure_spec _).le_wp t trivial

theorem checkedCandidate_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hE : E ⊢ ok) (hctx : Context F D E lps blocks elim u Γ b)
    (hb : F.DeclaresBlock D E start S R.args.head)
    (hblock : b.Block .id i R.blockElim) (hB : blocks[i]? = some B)
    (ha : a.Generates F D E lps R.args) (hR : Typed E Γ R) (s : Fin S.sig.nsorts)
    {ls : (c : Fin (S.sig.nctors s)) → Fin (S.sig.ctors s c).nposFields → Lift}
    (hls : ∀ c j, (ls c j).Generates F D E lps (R.field E s c j))
    (hvals : ∀ {G : FEnv} {D' : Interpretation ζ}, G.Extends F → D'.Extends le_rfl D →
      Declared G D' r blocks generated → ∀ c j,
      G.GeneratesUniform D' E lps (ls c j).value (R.field E s c j).value)
    (post : Candidate generated → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ c t', P t' → t'.arena.Extends t.arena →
      c.index.val = B.motiveStart + s.val → c.For F D E lps r blocks generated R s → post c t' ⦄
    checkedCandidate F lps S a s ls generated elim B
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ht
  rw [checkedCandidate, MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp t
  intro minors hm
  have hminor (c : Fin (S.sig.nctors s)) :
      (∃ e, R.minor s c = minor Γ e) ∧ F.GeneratesUniform D E lps (minors c) (R.minor s c) := by
    have ⟨hj, he⟩ := Option.dite_none_right_eq_some.mp (mapM_some hm c)
    have ⟨e, _, heq, hg⟩ := minorAt hctx hblock hB s c hj
    exact ⟨⟨_, heq⟩, Option.some.inj he ▸ hg⟩
  exact (candidate_spec h hc hE hb ha s hctx.ctx hR hctx.common
    (by simpa using hctx.tele) (motiveVar_spec hctx hblock hB s)
    (fun c => (hminor c).2) hls hvals (fun c => (hminor c).1) _ post).le_wp t ht

def checkMinors (F : FEnv) (lps : List Lean.Name) (G : FCtx) (S : Declaration m)
    (i : Nat) (p : Parameters) (blocks : Array Specialization) (elim : Frontend.Elimination)
    (generated : Array ERecursor) (B : Specialization) : CheckM Unit := do
  let a ← p.render F S
  Template.checkAll fun s => Template.checkAll fun c => do
    let ls ← lifts F lps S i p blocks elim generated B s c
    checkMinor F lps G S a s c ls elim B

def makeCandidates (F : FEnv) (lps : List Lean.Name) (S : Declaration m)
    (i : Nat) (p : Parameters) (blocks : Array Specialization) (elim : Frontend.Elimination)
    (generated : Array ERecursor) (B : Specialization) : CheckM (Array (Candidate generated)) := do
  let a ← p.render F S
  let mut entries := #[]
  for s in List.finRange S.sig.nsorts do
    let ls ← (Fin.mapM (lifts F lps S i p blocks elim generated B s) : Option _)
    entries := entries.push (← checkedCandidate F lps S a s ls generated elim B)
  return entries

theorem checkMinors_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (h : Inference F D E P) (hctx : Context F D E lps blocks elim u Γ b)
    (hb : F.DeclaresBlock D E start S R.args.head) (hB : blocks[i]? = some B)
    (hhead : Header F D E lps Γ b r i p R)
    (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64)
    (generated : Array ERecursor)
    (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
      ((∀ s c ls, lifts F lps S i p blocks elim generated B s c = some ls →
        ∀ j, (ls j).Generates F D E lps (R.field E s c j)) →
      ∀ s c, E[Γ] ⊢ R.minor s c : R.caseFnType E s c) → post () t' ⦄
    checkMinors F lps G S i p blocks elim generated B
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨a, ha, hg⟩ := Parameters.render_spec hv hr hhead.denotes
  constructor
  intro t ⟨ht, hb₁, hp⟩
  rw [checkMinors, ha, MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp t
  intro v hv'
  cases hv'
  let Q := fun s c =>
    (∀ ls, lifts F lps S i p blocks elim generated B s c = some ls →
      ∀ j, (ls j).Generates F D E lps (R.field E s c j)) →
    E[Γ] ⊢ R.minor s c : R.caseFnType E s c
  refine (Template.checkBinders_spec (lps := lps) Γ ρ G used _ P (fun s => ∀ c, Q s c)
    (fun s => Template.checkBinders_spec (lps := lps) Γ ρ G used _ P (Q s) ?_)
    post).le_wp t ⟨ht, hb₁, fun t' ht' ha' hm =>
      hp t' ht' ha' fun hls s c => hm s c (hls s c)⟩
  intro c post
  constructor
  intro t ⟨ht, hb₂, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp t
  intro ls hl
  exact (checkMinor_spec h hv.wf.env hctx hb hhead.block hB hg G ρ used s c ls post).le_wp t
    ⟨ht, hb₂, fun t' ht' ha' hm => hp t' ht' ha' fun hls => hm (hls ls hl)⟩

theorem makeCandidates_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (h : Inference F D E P) (hc : Conversion F D E P)
    (hctx : Context F D E lps blocks elim u Γ b) (hb : F.DeclaresBlock D E start S R.args.head)
    (hB : blocks[i]? = some B) (hhead : Header F D E lps Γ b r i p R)
    (hR : Typed E Γ R) (generated : Array ERecursor)
    (hls : ∀ s c ls, lifts F lps S i p blocks elim generated B s c = some ls →
      ∀ j, (ls j).Generates F D E lps (R.field E s c j))
    (hvals : ∀ {G : FEnv} {D' : Interpretation ζ}, G.Extends F → D'.Extends le_rfl D →
      Declared G D' r blocks generated →
      ∀ s c ls, lifts F lps S i p blocks elim generated B s c = some ls →
      ∀ j, G.GeneratesUniform D' E lps (ls j).value (R.field E s c j).value)
    (post : Array (Candidate generated) → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ entries t', P t' → t'.arena.Extends t.arena →
      (∀ c ∈ entries, ∃ s,
        c.index.val = B.motiveStart + s.val ∧ c.For F D E lps r blocks generated R s) →
      (∀ s : Fin S.sig.nsorts, ∃ c ∈ entries, c.index.val = B.motiveStart + s.val) →
      post entries t' ⦄
    makeCandidates F lps S i p blocks elim generated B
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨a, ha, hg⟩ := Parameters.render_spec hv hr hhead.denotes
  constructor
  intro t ⟨ht, hp⟩
  rw [makeCandidates, ha, MonadicWP.wp_bind_eq]
  apply (liftOption_spec _ _).le_wp t
  intro v hv'
  cases hv'
  have step (s : Fin S.sig.nsorts) ls post := CheckM.spec_of_imp
    (Fin.mapM (lifts F lps S i p blocks elim generated B s) = some ls) fun hl =>
      checkedCandidate_spec (ls := ls) h hc hv.wf.env hctx hb hhead.block hB hg hR s
        (fun c => hls s c _ (mapM_some hl c))
        (fun hf hd hdcl c => hvals hf hd hdcl s c _ (mapM_some hl c)) post
  vcgen [step] invariants
  | inv1 => fun pref _ entries t' =>
    P t' ∧ t'.arena.Extends t.arena ∧
    List.Forall₂ (fun c s =>
      c.index.val = B.motiveStart + s.val ∧ c.For F D E lps r blocks generated R s)
      entries.toList pref
  all_goals try assumption
  case vc2 => exact .refl _
  case vc3 => exact .nil
  case vc4 ht' he hv =>
    have ⟨hs, hf⟩ := Array.forall₂_ofFn.mp hv
    refine hp _ _ ht' he ?_ ?_
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
      exact ⟨_, hf ⟨i, hs ▸ hi⟩⟩
    intro s
    exact ⟨_, Array.getElem_mem (i := s.val) (by rw [hs]; exact s.isLt), (hf s).1⟩
  case vc8 => arena_mono
  case vc9 hv _ _ _ _ _ hi hf =>
    rw [Array.toList_push]
    exact List.rel_append hv (.cons ⟨hi, hf⟩ .nil)

end

section

variable {blocks : Array Specialization} {i j : Nat} {S T : Specialization}

def unique (blocks : Array Specialization) : Bool :=
  decide (∀ i (hi : i < blocks.size - 1),
    let S := blocks[i]'(by omega)
    S.motiveStart + S.block.sig.nsorts ≤ (blocks[i + 1]'(by omega)).motiveStart)

private theorem unique_lt (hu : unique blocks)
    (hi : blocks[i]? = some S) (hj : blocks[j]? = some T) (h : i < j) :
    S.motiveStart + S.block.sig.nsorts ≤ T.motiveStart := by
  have hs := of_decide_eq_true hu
  rw [Array.getElem?_eq_some_iff] at hi hj
  rcases hi with ⟨hi, rfl⟩
  rcases hj with ⟨hj, rfl⟩
  change i + 1 ≤ j at h
  induction j, h using Nat.le_induction with
  | base => exact hs i (by omega)
  | succ j h ih =>
    exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (hs j (by omega)))

private theorem unique_eq (hu : unique blocks)
    (hi : blocks[i]? = some S) (hj : blocks[j]? = some T)
    {s t : Nat} (hs : s < S.block.sig.nsorts) (ht : t < T.block.sig.nsorts)
    (he : S.motiveStart + s = T.motiveStart + t) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := unique_lt hu hi hj h
    omega
  · exact h
  have := unique_lt hu hj hi h
  omega

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F : FEnv}
  {lps : List Lean.Name} {n : Nat} {r : Assignment ζ lps.length n}
  {generated : Array ERecursor} {entries : Array (Candidate generated)}

theorem collect
    (h₁ : ∀ c ∈ entries, ∃ i ι, ∃ (R : Eliminator ζ lps.length n ι)
      (S : Specialization) (s : Fin ι.nsorts),
      r i = some ⟨ι, R⟩ ∧ blocks[i]? = some S ∧ c.index.val = S.motiveStart + s.val ∧
      c.For F D E lps r blocks generated R s)
    (h₂ : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
      ∀ S, blocks[i]? = some S → ∀ s : Fin ι.nsorts, ∃ c ∈ entries,
        c.index.val = S.motiveStart + s.val)
    (h₃ : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
      ∀ S, blocks[i]? = some S → ι.nsorts = S.block.sig.nsorts)
    (hu : unique blocks) :
    Candidates F D E generated entries := by
  let C : Candidate generated → Certificate ζ := fun c _ _ s R =>
    ∀ {D' : Interpretation ζ} {p}, D'.Declares p (term R s) →
      ∀ i {κ} (Q : Eliminator ζ lps.length n κ), r i = some ⟨κ, Q⟩ →
        ∀ S, blocks[i]? = some S → ∀ t : Fin κ.nsorts,
          c.index.val = S.motiveStart + t.val → D'.Declares p (term Q t)
  refine ⟨C, ?_, ?_⟩
  · intro c hc
    have ⟨i, ι, R, S, s, hr, hs, hi, hf⟩ := h₁ c hc
    have ⟨R', Δ, ty, hn, hk, hg, ht, hd⟩ := hf.1
    refine ⟨ι, s, R', Δ, ty, hn, hk, hg, ht, ?_⟩
    intro D' p hp j κ Q hq T ht' t hj
    obtain rfl := unique_eq hu hs ht' (by rw [← h₃ i R hr S hs]; exact s.isLt)
      (by rw [← h₃ j Q hq T ht']; exact t.isLt) (hi.symm.trans hj)
    cases hs.symm.trans ht'
    cases hr.symm.trans hq
    obtain rfl : s = t := Fin.ext (Nat.add_left_cancel (hi.symm.trans hj))
    exact hd hp
  intro G D' he hd hv h
  have hdecl : Declared G D' r blocks generated := by
    intro i ι R hr S hs s e he'
    have ⟨c, hc, hi⟩ := h₂ i R hr S hs s
    rw [← hi, Array.getElem?_eq_getElem c.index.isLt] at he'
    cases he'
    have ⟨_, _, _, hcert, p, hp, hd⟩ := h c hc
    exact ⟨p, hp, hcert hd i R hr S hs s hi⟩
  intro c hc P hh hconv
  have ⟨i, ι, R, S, s, hr, hs, hi, hf⟩ := h₁ c hc
  have ⟨p, hp, hd'⟩ := hdecl i R hr S hs s generated[c.index]
    (by rw [← hi]; exact Array.getElem?_eq_getElem c.index.isLt)
  exact hf.2 G D' he hd hv hdecl p hp hd' hh hconv

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {P : Caches → Prop} {m : Nat}
  {blocks : Array Specialization} {elim : Frontend.Elimination} {u : ELevel}
  {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
  {b : Elimination ζ lps.length elim.common.toArray.size}
  {r : Assignment ζ lps.length elim.common.toArray.size}
  {ps : List (Nat × Parameters)} {generated : Array ERecursor}

def inspect (F : FEnv) (lps : List Lean.Name) (G : FCtx) (blocks : Array Specialization)
    (elim : Frontend.Elimination) (generated : Array ERecursor) (ps : List (Nat × Parameters)) :
    CheckM Unit := do
  for (i, p) in ps do
    let I ← F.inductive? p.pos
    let B ← blocks[i]?
    checkNeeds F lps I.shape i p B elim ps
    checkMinors F lps G I.shape i p blocks elim generated B

def entries (F : FEnv) (lps : List Lean.Name) (blocks : Array Specialization)
    (elim : Frontend.Elimination) (generated : Array ERecursor) (ps : List (Nat × Parameters)) :
    CheckM (Array (Candidate generated)) := do
  let mut result := #[]
  for (i, p) in ps do
    let I ← F.inductive? p.pos
    let B ← blocks[i]?
    let xs ← makeCandidates F lps I.shape i p blocks elim generated B
    result := result ++ xs
  return result

private theorem Registry.check {α : Type} {x : CheckM α} {post : α → Caches → Prop}
    (reg : Registry F D E lps Γ b ps r) (hv : F.Valid D E) (hr : F.Registrations D E)
    (blocks : Array Specialization) (i : Nat) (p : Parameters) (I : FInductive) (B : Specialization)
    {pre : Eliminator ζ lps.length elim.common.toArray.size I.shape.sig → Caches → Prop}
    (h : ∀ R, ps.lookup i = some p → F.inductive? p.pos = some I → blocks[i]? = some B →
      r i = some ⟨I.shape.sig, R⟩ → F.DeclaresBlock D E I.block I.shape R.args.head →
      Header F D E lps Γ b r i p R → ⦃ pre R ⦄ x ⦃ post; fun _ _ => True ⦄) :
    ⦃ fun t => (i, p) ∈ ps ∧ F.inductive? p.pos = some I ∧ blocks[i]? = some B ∧
      ∀ R, r i = some ⟨I.shape.sig, R⟩ → pre R t ⦄
    x
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hp, hI, hB, ht⟩
  have hl := reg.distinct i p hp
  have ⟨ι, R, hR, hh⟩ := reg.lookup i p hl
  have ⟨η, hb, hη⟩ := hr.declaration hv hI
  obtain ⟨rfl, rfl⟩ := hh.denotes.head.unique hη
  exact (h R hl hI hB hR hb hh).le_wp t (ht R hR)

private theorem inspect_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (h : Inference F D E P) (hctx : Context F D E lps blocks elim u Γ b)
    (hreg : Registry F D E lps Γ b ps r) (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64)
    (generated : Array ERecursor) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
        Inspected F D E lps Γ r ps blocks elim generated → post () t' ⦄
    inspect F lps G blocks elim generated ps
    ⦃ post; fun _ _ => True ⦄ := by
  have hm i p I B post := hreg.check (elim := elim) hv hr blocks i p I B fun R _ _ hB _ hb hh =>
    checkMinors_spec hv hr h hctx hb hB hh G ρ used generated post
  let Q (i : Nat) (p : Parameters) : Prop :=
    ∀ I, F.inductive? p.pos = some I → ∀ B, blocks[i]? = some B →
      ∀ R : Eliminator ζ lps.length elim.common.toArray.size I.shape.sig,
      r i = some ⟨I.shape.sig, R⟩ →
      Needs F D lps I.shape i p B elim ps ∧
      ((∀ s c ls, lifts F lps I.shape i p blocks elim generated B s c = some ls →
        ∀ j, (ls j).Generates F D E lps (R.field E s c j)) →
          ∀ s c, E[Γ] ⊢ R.minor s c : R.caseFnType E s c)
  constructor
  intro t ⟨ht, hg, hp⟩
  vcgen [inspect, checkNeeds_spec h, hm] invariants
  | inv1 => fun pref _ _ t' =>
    P t' ∧ t'.arena.Extends t.arena ∧ ∀ i p, (i, p) ∈ pref → Q i p
  all_goals try assumption
  case vc2 => exact .refl _
  case vc3 h => cases h
  case vc4 ht he hq =>
    apply hp _ ht he
    intro i p hl
    have ⟨_, _, he, _⟩ := List.lookup_eq_some_iff.mp hl
    exact hq i p (by rw [he]; simp)
  case vc6 he _ _ _ _ _ _ _ _ _ _ _ => rw [he]; simp
  case vc10 => exact hg.mono (by arena_mono)
  case vc12 => arena_mono
  case vc13 hq hI hB _ _ _ hn Q hQ _ _ _ hm i p hmem =>
    rcases List.mem_append.mp hmem with h | h
    · exact hq i p h
    cases List.mem_singleton.mp h
    intro J hJ T hT R hR
    cases hJ.symm.trans hI
    cases hT.symm.trans hB
    cases hQ.symm.trans hR
    exact ⟨hn, hm⟩

private theorem entries_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (h : Inference F D E P) (hc : Conversion F D E P)
    (hctx : Context F D E lps blocks elim u Γ b)
    (hreg : Registry F D E lps Γ b ps r) (hu : unique blocks)
    (hf : Finished F D E lps Γ r ps blocks elim generated)
    (post : Array (Candidate generated) → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ xs t', P t' → t'.arena.Extends t.arena →
      Candidates F D E generated xs → post xs t' ⦄
    entries F lps blocks elim generated ps
    ⦃ post; fun _ _ => True ⦄ := by
  have hm i p I B post := hreg.check (elim := elim) hv hr blocks i p I B fun R hp hI hB hR hb hh =>
    let ht := hf i p hp I hI B hB R hR
    makeCandidates_spec hv hr h hc hctx hb hB hh ht.1 generated
      (fun s c ls he j => (ht.2 s c ls he j).1)
      (fun hg hd he s c ls hls j => (ht.2 s c ls hls j).2 hg hd he) post
  constructor
  intro t ⟨ht, hp⟩
  vcgen [entries, hm] invariants
  | inv1 => fun pref _ xs t' =>
    P t' ∧ t'.arena.Extends t.arena ∧
      (∀ c ∈ xs, ∃ i ι, ∃ (R : Eliminator ζ lps.length elim.common.toArray.size ι)
        (B : Specialization) (s : Fin ι.nsorts),
        r i = some ⟨ι, R⟩ ∧ blocks[i]? = some B ∧ c.index.val = B.motiveStart + s.val ∧
        c.For F D E lps r blocks generated R s) ∧
      ∀ i p, (i, p) ∈ pref → ∀ {ι} (R : Eliminator ζ lps.length elim.common.toArray.size ι),
        r i = some ⟨ι, R⟩ → ∀ B, blocks[i]? = some B → ∀ s : Fin ι.nsorts,
          ∃ c ∈ xs, c.index.val = B.motiveStart + s.val
  all_goals try assumption
  case vc2 => exact .refl _
  case vc3 hc => simp [result] at hc
  case vc4 hm _ _ _ _ _ _ => cases hm
  case vc5 ht he hs hc =>
    refine hp _ _ ht he (collect hs ?_ ?_ hu)
    · intro i ι R hr B hB s
      have ⟨p, hl, _⟩ := hreg.complete i R hr
      have ⟨_, _, he, _⟩ := List.lookup_eq_some_iff.mp hl
      exact hc i p (by rw [he]; simp) R hr B hB s
    intro i ι R hr B hB
    have ⟨_, _, hh⟩ := hreg.complete i R hr
    exact hh.size B (by rw [hctx.blocks]; exact hB)
  case vc6 he _ _ _ _ _ _ _ _ => rw [he]; simp
  case vc11 => arena_mono
  case vc12 hs _ _ hB R hr _ _ _ hc _ c hm =>
    rcases Array.mem_append.mp hm with h | h
    · exact hs c h
    have ⟨s, he, hv⟩ := hc c h
    exact ⟨_, _, R, B, s, hr, hB, he, hv⟩
  case vc13 hc _ hB R hr _ _ _ _ hs i p hm ι Q hq T hT s =>
    rcases List.mem_append.mp hm with h | h
    · have ⟨c, hm, he⟩ := hc i p h Q hq T hT s
      exact ⟨_, Array.mem_append.mpr (.inl hm), he⟩
    cases List.mem_singleton.mp h
    cases hq.symm.trans hr
    cases hT.symm.trans hB
    have ⟨c, hm, he⟩ := hs s
    exact ⟨_, Array.mem_append.mpr (.inr hm), he⟩

def candidates (F : FEnv) (start : Nat) {m : Nat} (S : Declaration m)
    (generated : Array ERecursor) (blocks : Array Specialization)
    (elim : Frontend.Elimination) (u : ELevel) : CheckM (Array (Candidate generated)) := do
  let e ← generated[0]?
  let lps := e.levelParams
  guard (decide lps.Nodup)
  guard (unique blocks)
  let ps ← gather F start S blocks elim
  let G ← context F lps elim u
  headers F lps G blocks elim u ps
  inspect F lps G blocks elim generated ps
  entries F lps blocks elim generated ps

variable {start : Nat} {S : Declaration m} {η : Head ζ (.inductive S.sig)}

theorem candidates_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (_ : F.DeclaresBlock D E start S η) (h : Inference F D E P) (hc : Conversion F D E P)
    (generated : Array ERecursor) (blocks : Array Specialization) (elim : Frontend.Elimination)
    (u : ELevel) (post : Array (Candidate generated) → Caches → Prop) :
    ⦃ fun a => P a ∧ ∀ entries b, P b → b.arena.Extends a.arena →
      Candidates F D E generated entries → post entries b ⦄
    candidates F start S generated blocks elim u
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hp⟩
  vcgen [candidates] until context _ _ _ _
  next _ hn hu _ =>
    refine (context_spec h _ blocks elim u _).le_wp t ⟨ht, ?_⟩
    intro G t₁ ht₁ _ Γ b hctx ρ used hg
    rw [MonadicWP.wp_bind_eq]
    refine (headers_spec hv hr h hctx G ρ used ps _).le_wp t₁ ⟨ht₁, hg, ?_⟩
    rintro t₂ ht₂ he₂ ⟨r, hreg⟩
    rw [MonadicWP.wp_bind_eq]
    refine (inspect_spec hv hr h hctx hreg G ρ used generated _).le_wp t₂
      ⟨ht₂, hg.mono he₂, ?_⟩
    intro t₃ ht₃ _ hi
    have hf := finish hv hr (of_decide_eq_true hn) hctx hreg generated hi
    refine (entries_spec hv hr h hc hctx hreg hu hf post).le_wp t₃ ⟨ht₃, ?_⟩
    exact fun xs t' ht' _ => hp xs t' ht' (by arena_mono)

def prepare (F : FEnv) (start : Nat) {n : Nat} (S : Frontend.Declaration n)
    (generated : Array ERecursor) (blocks : Array Frontend.Specialization)
    (elim : Frontend.Elimination) (u : ELevel) : CheckM (FEnv → CheckM Unit) := do
  let entries ← candidates F start S generated blocks elim u
  checkCoverage generated entries
  return execute entries

theorem prepare_spec (h : F.Valid D E) (hr : F.Registrations D E)
    (hb : F.DeclaresBlock D E start S η) (hi : Inference F D E P) (he : Conversion F D E P)
    (generated : Array ERecursor) (blocks : Array Specialization) (elim : Frontend.Elimination)
    (u : ELevel) (post : (FEnv → CheckM Unit) → Caches → Prop) :
    ⦃ fun a => P a ∧ ∀ action b, P b → b.arena.Extends a.arena →
      Ready F D E generated action → post action b ⦄
    prepare F start S generated blocks elim u
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hp⟩
  have hh := candidates_spec h hr hb hi he generated blocks elim u
  vcgen [prepare, hh, checkCoverage_spec]
  · exact hs
  next ht ha hcheck hcov => exact hp _ _ ht ha (hcheck.ready hcov)

end FRecursor

open Export (ExprRef)
open FRecursor

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F G H : FEnv}
  {rs : List (ERecursor ExprRef)} {generated : Array ERecursor}
  {n start : Nat} {S : Frontend.Declaration n} {η : Head ζ (.inductive S.sig)}
  {blocks : Array Frontend.Specialization} {elim : Frontend.Elimination} {u : ELevel}
  {task : CheckM Unit} {s₁ s₂ : Caches}

theorem FRecursor.Installed.caches (h : Installed F G H rs) (hv : s₁.Valid G D E) :
    s₁.Valid H D E :=
  ⟨hv.translations.mono (by rw [h.source]; exact .refl _) (fun _ _ hn => h.lookup.trans hn),
    hv.memo, hv.related⟩

def translateRecursors (F : FEnv) {n : Nat} (start : Nat) (S : Frontend.Declaration n)
    (rs : List (ERecursor ExprRef)) (generated : Array ERecursor)
    (blocks : Array Frontend.Specialization) (elim : Frontend.Elimination) (u : ELevel) :
    Option (FEnv × CheckM Unit) := do
  let (G, H) ← rs.foldlM install (F, F)
  return (H, do
    let action ← prepare F start S generated blocks elim u
    checkRecursors G rs generated
    action G)

theorem translateRecursors_valid
    (h : F.Valid D E) (hr : F.Registrations D E) (hb : F.DeclaresBlock D E start S η)
    (ht : translateRecursors F start S rs generated blocks elim u = some (H, task))
    (hs : s₁.Valid F D E) (hv : task.run s₁ = .ok () s₂) :
    ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧ H.Extends F ∧ H.table = F.table ∧
      H.Valid D' E ∧ s₂.Valid H D' E := by
  simp only [translateRecursors, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at ht
  have ⟨⟨G, H'⟩, hf, he⟩ := ht
  cases he
  have hi := installed hf
  let post (_ : Unit) (t : Caches) := ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧
    H'.Extends F ∧ H'.table = F.table ∧ H'.Valid D' E ∧ t.Valid H' D' E
  refine (CheckM.spec_iff (P := Caches.Valid F D E) (Q := post)).mp ?_ s₁ hs () s₂ hv
  constructor
  intro t ht
  rw [MonadicWP.wp_bind_eq]
  refine (prepare_spec h hr hb h.inference h.conversion generated blocks elim u _).le_wp t ⟨ht, ?_⟩
  intro action t₁ ht₁ _ ha
  rw [MonadicWP.wp_bind_eq]
  refine (checkRecursors_spec (generated := generated) (G := G) hi.distinct _).le_wp t₁
    ⟨ht₁.translations.mono hi.pending.source hi.pending.lookup, ?_⟩
  intro t₂ he₂ hm
  have ⟨D', hd, hsup, hp, hcheck⟩ := hi.prepare h.wf.supported hm ha
  have hg := hi.valid h hm hd hsup hp (.inl rfl)
  refine (hcheck hg hg.inference hg.conversion post).le_wp t₂
    ⟨(ht₁.map .refl hd hi.pending).extend he₂, ?_⟩
  intro t₃ ht₃ _ hv'
  exact ⟨D', hd, hi.final, hi.table, hi.valid h hm hd hsup hp (.inr ⟨rfl, hv'⟩),
    hi.caches ht₃⟩

end Metalean.Checker.Fast

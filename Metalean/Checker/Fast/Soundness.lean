/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Inductive
public import Metalean.Checker.Fast.Declaration.Definition
public import Metalean.Checker.Fast.Declaration.Quotient

import Metalean.Checker.Fast.Correctness
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Driver (Declaration)

variable (F : FEnv)

def change (d : Declaration) : Option Change :=
  Frontend.dispatch (fun c => addConst F c .axiom (checkAxiom F c))
    (stepDef F) (checkOpaque F) (stepQuot F) (stepInductive F) d.decl

theorem change_valid {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F : FEnv}
    {s₁ s₂ : Caches} {d : Declaration} {δ : Change}
    (h : F.Valid D E) (hr : F.Registrations D E) (hs : s₁.Valid F D E)
    (hc : change F d = some δ) (hv : δ.verify.run s₁ = .ok () s₂) :
    ∃ (ζ' : Sigs) (E' : Env ζ') (D' : Interpretation ζ'),
      δ.next.Valid D' E' ∧ δ.next.Registrations D' E' ∧ s₂.Valid δ.next D' E' := by
  have hi := h.inference
  unfold change Frontend.dispatch at hc
  split at hc
  case h_1 c _ =>
    exact h.pushConst hr (addConst_eq hc).1 (addAxiom_sound hi h.wf c hs hc hv) (by simp)
  case h_2 c v hints _ => exact stepDef_valid h hr hs hi c v hints hc hv
  case h_3 c v _ | h_4 c v _ =>
    exact h.pushConst hr (addConst_eq hc).1 (checkOpaque_sound hi h.wf c v _ hs hc hv) (by simp)
  case h_5 k c _ => exact stepQuot_valid h hr hs hi c k hc hv
  case h_6 =>
    have ⟨⟨next, verify⟩, hi, he⟩ := Option.bind_eq_some_iff.mp hc
    cases he
    exact translateInductive_valid h hr hs hi hv
  all_goals cases hc

judgement FEnv.Checked : FEnv → Caches → Prop where

  ──────────────────── nil (source : Export.Source) (names : Std.HashMap Lean.Name Nat)
  FEnv.Checked { source, names } .empty

  FEnv.Checked F s
  source.Extends F.source
  ∀ (name : Lean.Name) (p : Nat), F.names[name]? = some p → names[name]? = some p
  ──────────────────── publish {F : FEnv} {s} {source : Export.Source}
    {names : Std.HashMap Lean.Name Nat}
  FEnv.Checked { F with source, names } s

  FEnv.Checked F s₁
  change F d = some c
  c.verify.run s₁ = .ok () s₂
  ──────────────────── snoc {F : FEnv} {d : Declaration} {c : Change} {s₁ s₂}
  FEnv.Checked c.next s₂

  FEnv.Checked F s
  ──────────────────── reset {F : FEnv} {s}
  FEnv.Checked F .empty

theorem FEnv.Checked.valid {s : Caches} (h : F.Checked s) :
    ∃ (ζ : Sigs) (E : Env ζ) (D : Interpretation ζ),
      F.Valid D E ∧ F.Registrations D E ∧ s.Valid F D E := by
  induction h with
  | nil source names =>
    refine ⟨.nil, .nil, _, .empty source names, ?_, .empty⟩
    intro name b hb
    simp at hb
  | @publish F s source names _ hs hn ih =>
    have ⟨ζ, E, D, h, hr, hv⟩ := ih
    have hf : FEnv.Extends { F with source, names } F :=
      ⟨hs, hn, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
    exact ⟨ζ, E, D, h.update hs hn (fun _ _ _ _ _ => rfl), hr.map .refl (.refl D) hf rfl,
      hv.map .refl (.refl D) hf⟩
  | reset _ ih =>
    have ⟨ζ, E, D, h, hr, _⟩ := ih
    exact ⟨ζ, E, D, h, hr, .empty⟩
  | snoc _ hc hv ih =>
    have ⟨_, _, _, h, hr, hs⟩ := ih
    exact change_valid h hr hs hc hv

theorem FEnv.Checked.sound {F : FEnv} {s : Caches} (h : F.Checked s) : F.Sound := by
  have ⟨ζ, E, D, hv, _, _⟩ := h.valid
  exact ⟨ζ, E, hv.wf.env, D, hv.wf.valid⟩

end Metalean.Checker.Fast

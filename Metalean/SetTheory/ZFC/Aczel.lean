/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Function
public import Metalean.SetTheory.ZFC.Truth

@[expose] public noncomputable section

universe u

namespace ZFSet

namespace Aczel

def app (fn x : ZFSet) : ZFSet :=
  range fun p : ↥(fn.sep fun p => fst p = x) => snd p.val

def lam (a : ZFSet) (fn : ZFSet → ZFSet) : ZFSet :=
  ⋃ x : a, range fun y : fn x.val => pair x.val y.val

@[no_expose] def pi (a : ZFSet) (b : ZFSet → ZFSet) : ZFSet :=
  (powerset (lam a fun x => ⋃₀ b x)).sep fun z =>
    ∃ f, (∀ x ∈ a, f x ∈ b x) ∧ z = lam a f

theorem pi_subset (a : ZFSet) (b : ZFSet → ZFSet) :
    pi a b ⊆ powerset (lam a fun x => ⋃₀ b x) :=
  sep_subset

theorem mem_app {fn x z : ZFSet} : z ∈ app fn x ↔ ∃ p ∈ fn, fst p = x ∧ z = snd p := by
  simp [app, Subtype.exists, and_assoc, eq_comm]

theorem mem_lam {a z : ZFSet} {fn : ZFSet → ZFSet} :
    z ∈ lam a fn ↔ ∃ x ∈ a, ∃ y ∈ fn x, z = pair x y := by
  simp [lam, Subtype.exists, eq_comm]

theorem app_lam {a x : ZFSet} {fn : ZFSet → ZFSet} (hx : x ∈ a) :
    app (lam a fn) x = fn x := by
  ext z
  rw [mem_app]
  constructor
  · rintro ⟨p, hp, hfst, rfl⟩
    obtain ⟨x', hx', y, hy, rfl⟩ := mem_lam.mp hp
    rw [fst_pair] at hfst
    subst hfst
    simpa using hy
  · intro hz
    exact ⟨pair x z, mem_lam.mpr ⟨x, hx, z, hz, rfl⟩, by simp, by simp⟩

theorem lam_congr {a : ZFSet} {f g : ZFSet → ZFSet}
    (h : ∀ x ∈ a, f x = g x) : lam a f = lam a g := by
  ext z
  rw [mem_lam, mem_lam]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

theorem mem_pi {a z : ZFSet} {b : ZFSet → ZFSet} :
    z ∈ pi a b ↔ ∃ f, (∀ x ∈ a, f x ∈ b x) ∧ z = lam a f := by
  rw [pi, mem_sep]
  refine ⟨And.right, fun h => ⟨mem_powerset.mpr ?_, h⟩⟩
  obtain ⟨f, hf, rfl⟩ := h
  intro p hp
  have ⟨x, hx, y, hy, he⟩ := mem_lam.mp hp
  exact mem_lam.mpr ⟨x, hx, y, mem_sUnion.mpr ⟨_, hf x hx, hy⟩, he⟩

theorem pi_congr {a : ZFSet} {f g : ZFSet → ZFSet}
    (h : ∀ x ∈ a, f x = g x) : pi a f = pi a g := by
  ext z
  rw [mem_pi, mem_pi]
  exact exists_congr fun _ => and_congr_left' (forall_congr' fun x =>
    forall_congr' fun hx => by rw [h x hx])

theorem lam_mem_pi {a : ZFSet} {f b : ZFSet → ZFSet}
    (h : ∀ x ∈ a, f x ∈ b x) : lam a f ∈ pi a b :=
  mem_pi.mpr ⟨f, h, rfl⟩

theorem exists_mem_pi {a : ZFSet} {b : ZFSet → ZFSet}
    (h : ∀ x ∈ a, ∃ y, y ∈ b x) :
    ∃ f, f ∈ pi a b :=
  ⟨lam a (fun x => Classical.epsilon (· ∈ b x)), lam_mem_pi fun x hx =>
    Classical.epsilon_spec (h x hx)⟩

theorem app_mem {a fn x : ZFSet} {b : ZFSet → ZFSet}
    (hf : fn ∈ pi a b) (hx : x ∈ a) : app fn x ∈ b x := by
  obtain ⟨g, hg, rfl⟩ := mem_pi.mp hf
  rw [app_lam hx]
  exact hg x hx

theorem app_empty (x : ZFSet) : app ∅ x = ∅ :=
  (eq_empty _).2 fun z hz => by
    have ⟨p, hp, _⟩ := mem_app.mp hz
    simp at hp

theorem lam_app {a fn : ZFSet} {b : ZFSet → ZFSet} (hf : fn ∈ pi a b) :
    lam a (app fn) = fn := by
  obtain ⟨g, _, rfl⟩ := mem_pi.mp hf
  exact lam_congr fun _ hx => app_lam hx

theorem lam_eq_empty {a : ZFSet} {fn : ZFSet → ZFSet} (h : ∀ x ∈ a, fn x = ∅) :
    lam a fn = ∅ :=
  (eq_empty _).2 fun _ hz =>
    have ⟨x, hx, _, hy, _⟩ := mem_lam.mp hz
    notMem_empty _ (h x hx ▸ hy)

theorem pi_mem_truth {a : ZFSet} {b : ZFSet → ZFSet} (hb : ∀ x ∈ a, b x ∈ truth) :
    pi a b ∈ truth := by
  apply mem_powerset.mpr
  intro w hw
  obtain ⟨f, hf, rfl⟩ := mem_pi.mp hw
  exact mem_verum.mpr (lam_eq_empty fun x hx =>
    mem_verum.mp (mem_powerset.mp (hb x hx) (hf x hx)))

theorem pi_truth_id_eq_falsum : pi truth (fun x => x) = falsum :=
  (eq_empty _).2 fun _ hz => notMem_empty _ (app_mem hz falsum_mem_truth)

end Aczel

def squash (s : ZFSet) : ZFSet := range fun _ : s => proof

theorem mem_squash {s z : ZFSet} : z ∈ squash s ↔ ∃ w, w ∈ s ∧ z = proof := by
  rw [squash, mem_range]
  exact ⟨fun ⟨w, h⟩ => ⟨w, w.property, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h.symm⟩⟩

theorem proof_mem_squash {s x : ZFSet} (hx : x ∈ s) : proof ∈ squash s :=
  mem_squash.mpr ⟨x, hx, rfl⟩

theorem squash_mem_truth (s : ZFSet) : squash s ∈ truth :=
  mem_powerset.mpr fun _ hw =>
    have ⟨_, _, hz⟩ := mem_squash.mp hw
    mem_verum.mpr hz

end ZFSet

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Constructor

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev Codes (ι : IndSig) :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → CtorCode ι (ι.ctors s c)

variable {ι : IndSig} {level : Nat} {γ : Slots ι.nparams} {codes : Codes ι}
  {block : ι.Key → ZFSet}

noncomputable def entryValue {m l n k : Nat} (s : Fin m) (c : Fin l)
    (args : Slots n × Slots k) : ZFSet :=
  pair (pair (numeral s.val) (numeral c.val)) (pair (encode args.1) (encode args.2))

inductive Generated (codes : Codes ι) (level : Nat) (γ : Slots ι.nparams) :
    ι.Key → ZFSet → Prop where
  | ctor {s c} {values : Slots (ι.ctors s c).nfields}
    {children : (codes s c).Branch (Fin.append γ values) → ZFSet} :
    ((codes s c).ordinary γ).Fits values →
    (∀ p, Generated codes level γ ((codes s c).childKey p) (children p)) →
    Generated codes level γ ((codes s c).target (Fin.append γ values))
      (propVal level (entryValue s c ((codes s c).pack γ values children)))

namespace Generated

structure Frame (codes : Codes ι) (block : ι.Key → ZFSet) (γ : Slots ι.nparams) where
  s : Fin ι.nsorts
  c : Fin (ι.nctors s)
  args : (ι.ctors s c).Args
  valid : (codes s c).Valid block γ args

namespace Frame

noncomputable def node (level : Nat) (a : Frame codes block γ) : ι.Key × ZFSet :=
  ((codes a.s a.c).targetIndex γ a.args, propVal level (entryValue a.s a.c a.args))

inductive Child (codes : Codes ι) (level : Nat) (block : ι.Key → ZFSet) (γ : Slots ι.nparams) :
    ι.Key × ZFSet → ι.Key × ZFSet → Prop where
  | intro (a : Frame codes block γ) (p : (codes a.s a.c).Branch (Fin.append γ a.args.1)) :
    Child codes level block γ
      ((codes a.s a.c).childKey p, (codes a.s a.c).child a.args.2 p) (a.node level)

variable (hi : Function.Injective (node (codes := codes) (block := block) (γ := γ) level))
  (hm : ∀ key x, x ∈ block key ↔ Generated codes level γ key x)

include hi hm in
theorem wellFounded : WellFounded (Child codes level block γ) := by
  have acc {key x} (hx : Generated codes level γ key x) : Acc (Child codes level block γ) (key, x) := by
    induction hx with
    | @ctor s c values children hv hc ih =>
      let a : Frame codes block γ := ⟨s, c, (codes s c).pack γ values children,
        CtorCode.valid_pack hv fun p => (hm _ _).mpr (hc p)⟩
      change Acc _ (a.node level)
      constructor
      intro y hy
      generalize he : a.node level = z at hy
      have .intro b p := hy
      obtain rfl := hi he
      exact ((codes s c).child_pack children p).symm ▸ ih p
  constructor
  rintro ⟨key, x⟩
  constructor
  intro y hy
  have .intro a p := hy
  exact acc ((hm _ _).mp (a.valid.child_mem p))

variable (minors : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet)

open scoped Classical in
noncomputable def run
    (hi : Function.Injective (node (codes := codes) (block := block) (γ := γ) level))
    (hm : ∀ key x, x ∈ block key ↔ Generated codes level γ key x)
    (key : ι.Key) (x : ZFSet) : ZFSet :=
  (wellFounded hi hm).fix (C := fun _ => ZFSet) (fun p rec =>
    Function.extend (node level) (fun a : Frame codes block γ =>
      (codes a.s a.c).applyMinor
        (fun k v => if h : Child codes level block γ (k, v) p then rec (k, v) h else ∅)
        γ (minors a.s a.c) a.args) (fun _ => ∅) p) (key, x)

theorem run_eq (a : Frame codes block γ) :
    run minors hi hm (a.node level).1 (a.node level).2 =
      (codes a.s a.c).applyMinor (run minors hi hm) γ (minors a.s a.c) a.args := by
  classical
  unfold run
  rw [Prod.mk.eta, WellFounded.fix_eq, hi.extend_apply]
  apply CtorCode.applyMinor_congr
  intro p
  exact dite_eq_left (Child.intro a p)

end Frame

end Generated

noncomputable def IndSig.applyMotive (ι : IndSig) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... value]

end Metalean

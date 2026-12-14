/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Universe

@[expose] public section

universe u

namespace Metalean

open ZFSet

namespace StrongInductiveModel

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel.{u} E₁ I ls)
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ps : Slots ι.nparams}

noncomputable def foldRec (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet) : ZFSet :=
  (model.recursive s c f δ).fold F fun xs => leaf (model.index s c f δ xs) xs

structure Valid (model : StrongInductiveModel.{u} E₁ I ls) (ps : Slots ι.nparams)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (args : (ι.ctors s c).Args) : Prop where
  ordinary : (model.ordinary s c ps).Fits args.1
  recursive : ∀ f, args.2 f ∈ model.foldRec s c f (Fin.append ps args.1) Aczel.pi
    (fun key _ => model.block ps key)

theorem entry_mem_block {args : (ι.ctors s c).Args} (ha : model.Valid ps s c args) :
    propVal (I.level{ls}.eval ![]) (entryValue s c args) ∈
      model.block ps ⟨s, model.targetValues s c (Fin.append ps args.1)⟩ := by
  let children (p : model.Branch s c (Fin.append ps args.1)) := Aczel.apps (args.2 p.1) p.2.val
  have he : model.pack s c ps args.1 children = args := by
    refine Prod.ext rfl (funext fun f => ?_)
    refine Eq.trans ?_ (Domains.lam_apps (ha.recursive f))
    apply Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    intro xs hxs
    simp [hxs, children]
  apply model.mem_block.mpr
  rw [← he]
  exact .ctor ha.ordinary fun p =>
    model.mem_block.mp (Domains.apps_mem (ha.recursive p.1) p.2.property)

theorem block_induction {P : ι.Key → ZFSet → Prop} {key : ι.Key} {x : ZFSet}
    (hx : x ∈ model.block ps key)
    (ctor : ∀ s c args, model.Valid ps s c args →
      (∀ f xs, (model.recursive s c f (Fin.append ps args.1)).Fits xs →
        P (model.index s c f (Fin.append ps args.1) xs) (Aczel.apps (args.2 f) xs)) →
      P ⟨s, model.targetValues s c (Fin.append ps args.1)⟩
        (propVal (I.level{ls}.eval ![]) (entryValue s c args))) :
    P key x := by
  replace hx := model.mem_block.mp hx
  induction hx with
  | @ctor s c values children hv hc ih =>
    refine ctor s c (model.pack s c ps values children) ⟨hv, fun f => ?_⟩ ?_
    · unfold foldRec pack
      apply Domains.lam_mem_pi
      intro xs hxs
      simpa [hxs] using model.mem_block.mpr (hc ⟨f, xs, hxs⟩)
    · intro f xs hxs
      simp only [pack] at hxs ⊢
      rw [hxs.apps_lam, dite_eq_left hxs]
      exact ih ⟨f, xs, hxs⟩

structure Frame (model : StrongInductiveModel.{u} E₁ I ls) (ps : Slots ι.nparams) where
  s : Fin ι.nsorts
  c : Fin (ι.nctors s)
  args : (ι.ctors s c).Args
  valid : model.Valid ps s c args

noncomputable def Frame.node {model : StrongInductiveModel.{u} E₁ I ls}
    (a : model.Frame ps) : ι.Key × ZFSet :=
  (⟨a.s, model.targetValues a.s a.c (Fin.append ps a.args.1)⟩,
    propVal (I.level{ls}.eval ![]) (entryValue a.s a.c a.args))

noncomputable def applyMinor (ps : Slots ι.nparams) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (args : (ι.ctors s c).Args) (minor : ZFSet) (run : ι.Key → ZFSet → ZFSet) : ZFSet :=
  [zf|minor $(args.1)... $(args.2)...
    $(fun f => model.foldRec s c f (Fin.append ps args.1) Aczel.lam
      fun key xs => run key (Aczel.apps (args.2 f) xs))...]

inductive Eval (model : StrongInductiveModel.{u} E₁ I ls) (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) : ι.Key × ZFSet → ZFSet → Prop where
  | ctor (a : model.Frame ps) (run : ι.Key → ZFSet → ZFSet) :
    (∀ f xs, (model.recursive a.s a.c f (Fin.append ps a.args.1)).Fits xs →
      let key := model.index a.s a.c f (Fin.append ps a.args.1) xs
      let x := Aczel.apps (a.args.2 f) xs
      Eval model ps mins (key, x) (run key x)) →
    Eval model ps mins a.node (model.applyMinor ps a.s a.c a.args (mins a.s a.c) run)

variable {model : StrongInductiveModel.{u} E₁ I ls}
  {mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)}

theorem Eval.unique (hi : Function.Injective (Frame.node (model := model) (ps := ps)))
    {p : ι.Key × ZFSet} {y₁ y₂ : ZFSet}
    (h₁ : model.Eval ps mins p y₁) (h₂ : model.Eval ps mins p y₂) : y₁ = y₂ := by
  induction h₁ generalizing y₂ with
  | ctor a run _ ih =>
    generalize he : a.node = p at h₂
    have .ctor b _ h := h₂
    obtain rfl := hi he
    unfold applyMinor
    congr 1
    funext f
    exact Domains.fold_congr Aczel.lam (fun _ _ _ e => Aczel.lam_congr e)
      fun xs hxs => ih f xs hxs (h f xs hxs)

noncomputable def run (model : StrongInductiveModel.{u} E₁ I ls) (level : Nat) (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) (key : ι.Key) (x : ZFSet) : ZFSet :=
  propVal level (Classical.epsilon (model.Eval ps mins (key, x)))

noncomputable def meaning (model : StrongInductiveModel.{u} E₁ I ls) : ι.Interp :=
  ⟨I.level{ls}.eval ![], model.block, model.run⟩

end StrongInductiveModel

end Metalean

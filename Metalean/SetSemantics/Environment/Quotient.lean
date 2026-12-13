/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Quotient
public import Metalean.SetSemantics.Soundness

public section

universe v

namespace Metalean

open CategoryTheory ZFSet

variable {ζ ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
  {ε : Atom ζ 0 → ZFSet.{v}} {ε₂ : Atom ζ₂ 0 → ZFSet.{v}}
  {η : Head ζ .quot}

structure Quot.RulesSound (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{v}) (η : Head ζ .quot) : Prop where
  separates : ∀ l, EqualitySeparates (l.eval ![]) fun b x y =>
    ε (.ind (E.get η).eqHead 0 (fun _ => l) ![b, x] ![y])
  quotAtom : ∀ l a r, ε (.quot η l a r) = quotientCarrier (l.eval ![]) a r
  quotMkAtom : ∀ l a r x, ε (.quotMk η l a r x) = quotientMk (l.eval ![]) a r x
  liftAtom : ∀ l₁ l₂ a r b f h c, ε (.quotLift η l₁ l₂ a r b f h c) =
    quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f c
  indAtom : ∀ l a r b f c, ε (.quotInd η l a r b f c) = proof

theorem Quot.RulesSound.map (h : Quot.RulesSound E ε η)
    (pre : E.as ⟶ E₂.as) (ha : AtomsMap pre.sigs ε ε₂) :
    Quot.RulesSound E₂ ε₂ (η.map pre.sigs) where
  separates l b hb x hx y hy w hw := by
    apply h.separates l b hb x hx y hy w
    rw [← ha]
    simpa! [dsimp% (Env.lookup .quot).naturality_apply pre η,
      dsimp% Entry.eqHeadNatTrans.naturality_apply] using hw
  quotAtom l a r := (congrFun ha _).trans (h.quotAtom l a r)
  quotMkAtom l a r x := (congrFun ha _).trans (h.quotMkAtom l a r x)
  liftAtom l k a r b f p c := (congrFun ha _).trans (h.liftAtom l k a r b f p c)
  indAtom l a r b f c := (congrFun ha _).trans (h.indAtom l a r b f c)

private theorem denote_compatType {n : Nat} (γ : Slots n) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[γ]⟦Quot.compatType eqHead l α r β f⟧ =
      quotientCompat (fun b x y => ε (.ind eqHead 0 (fun _ => l) ![b, x] ![y]))
        ε[γ]⟦α⟧ ε[γ]⟦r⟧ ε[γ]⟦β⟧ ε[γ]⟦f⟧ := by
  simp! [quotientCompat, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]

theorem Quot.RulesSound.rules (h : Quot.RulesSound E ε η) :
    Quot.SemRules ε ![] η (E.get η).eqHead where
  quot hα hr := by
    refine ⟨by simp! [hα.eq, hr.eq], ?_⟩
    simpa! [h.quotAtom] using quotientCarrier_mem_sort (r := _) hα.mem
  quotMk hα hr ha := by
    refine ⟨by simp! [hα.eq, hr.eq, ha.eq], ?_⟩
    simp only [Expr.denote, h.quotMkAtom, h.quotAtom]
    exact quotientMk_mem ha.mem
  quotLift hα hr hβ hf hh ha := by
    refine ⟨by simp! [hα.eq, hr.eq, hβ.eq, hf.eq, hh.eq, ha.eq], ?_⟩
    have hp := hh.mem
    rw [denote_compatType] at hp
    simp only [Expr.denote, h.liftAtom]
    exact quotientLiftResult_mem (h.separates _) hα.mem hβ.mem
      (by simpa! [quotientArrow] using hf.mem) hp (by simpa! [h.quotAtom] using ha.mem)
  quotInd hα hr hβ hf ha := by
    refine ⟨by simp! [hα.eq, hr.eq, hβ.eq, hf.eq, ha.eq], ?_⟩
    simp only [Expr.denote, h.indAtom]
    have hm := hβ.mem
    have hn := hf.mem
    have hx := ha.mem
    simp! [Quot.motiveType, Quot.minorType, Quot.minorQuotMk, h.quotAtom, h.quotMkAtom] at hm hn hx
    exact quotientIndResult_mem hm hn hx
  quotIota hα _ hβ hf hh ha hlift _ := by
    refine ⟨?_, hlift.mem⟩
    have hp := hh.mem
    rw [denote_compatType] at hp
    simp only [Expr.denote, h.quotMkAtom, h.liftAtom]
    exact quotientLiftResult_mk (h.separates _) hα.mem hβ.mem
      (by simpa! [quotientArrow] using hf.mem) hp ha.mem

end Metalean

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Env
public import Metalean.SetSemantics.Consistency.Environment

public section

universe u

namespace Metalean.ClassicalEnv

open ZFSet

variable {ζ : Sigs} {E : Env ζ}

open Aczel (lam_mem_pi)

section

variable {η : Head ζ (.inductive Nonempty.sig)}

noncomputable def classicalChoiceValue (ε : Atom ζ 0 → ZFSet.{u})
    (η : Head ζ (.inductive Nonempty.sig)) (l : Level 0) : ZFSet.{u} :=
  [zf|fun (α : $(S_ (l.eval ![]))) (_h : $(ε (.ind η 0 (fun _ => l) ![α] ![]))) =>
    $(Classical.epsilon (· ∈ α))]

theorem classicalChoice_valid (m : Env.Model.{u} E) (hblock : (E.get η).block = Nonempty.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.atoms[![]]⟦(classicalChoiceType η){ls}⟧ := by
  refine ⟨classicalChoiceValue m.atoms η (ls 0), ?_⟩
  simp! [classicalChoiceType, classicalChoiceValue, Fin.fun_vecCons, Fin.fun_vecEmpty,
    Fin.const_fin_one]
  refine lam_mem_pi fun α hα => lam_mem_pi fun witness hwitness => Classical.epsilon_spec ?_
  have ⟨c, δ, hbase, hfields, _⟩ := (m.inductiveModel η ![ls 0]).invert hblock
    (ps := ![α]) (by simpa! [Ctx.instL] using (.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc hα) hwitness
  obtain rfl := Fin.eq_zero c
  have hparam : δ 0 = α := hbase 0
  unfold Ctor.ordinaryTele Ctor.ordinaryTeleAux at hfields
  exact ⟨δ 1, by simpa! [Ctx.instL, Expr.wk, hparam] using hfields 1⟩

end

private theorem eq_refl {η : Head ζ (.inductive Eq.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = Eq.block)
    {l : Level 0} {α x : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) (hx : x ∈ α) :
    proof ∈ m.atoms (.ind η 0 (fun _ => l) ![α, x] ![x]) := by
  have h := m.inductiveModel η fun _ => l
  have hp (p : Fin 2) : m.atoms[![α, x]] ⊨
      (Expr.var p : Expr ζ 0 2) ≡ .var p :
      (E.get η).block.paramType (fun _ => l) Expr.var p := by
    rw [hblock]
    refine Fin.cases ?_ ?_ p
    · exact ⟨rfl, hα⟩
    · intro p
      obtain rfl := Fin.eq_zero p
      exact ⟨rfl, hx⟩
  have hctor := h.ctor (γ := ![α, x]) (s := 0) (c := 0)
    (ps₁ := Expr.var) (ps₂ := Expr.var)
    (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![]) hp nofun nofun
  have .intro (I := I) _ _ _ hb _ hc _ := h
  have hl : I.level = .zero := congrArg Inductive.level (hb.symm.trans hblock)
  have he := hc 0 0 ![α, x] ![] ![]
  rw [hl] at he
  rw [← show m.atoms (.ctor η 0 0 (fun _ => l) ![α, x] ![] ![]) = proof from he]
  simpa! [hblock, Eq.ctorDecl, Ctor.targetIndex, Fin.fun_vecEmpty, Fin.const_fin_one] using hctor.mem

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}

noncomputable def quotSoundValue (l : Level 0) : ZFSet.{u} :=
  [zf|fun (α : $(S_ (l.eval ![]))) (r : $(quotientRel α)) (a₁ a₂ : α) (_h : r a₁ a₂) => proof]

theorem quotSound_valid (m : Env.Model.{u} E) (heq : (E.get ηeq).block = Eq.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.atoms[![]]⟦(quotSoundType ηeq ηquot){ls}⟧ := by
  refine ⟨quotSoundValue (ls 0), ?_⟩
  have hquot := m.quotientRules ηquot
  simp! [quotSoundType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one,
    hquot.quotAtom, hquot.quotMkAtom]
  refine lam_mem_pi fun α hα => lam_mem_pi fun r hr => lam_mem_pi fun a ha =>
    lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have hra := Aczel.app_mem hr ha
  have hrab := Aczel.app_mem hra hb
  rw [quotientMk_eq_of_rel ha hb (eq_verum_of_mem hrab hwitness)]
  simpa [Fin.const_fin_one] using
    eq_refl m heq (quotientCarrier_mem_sort (r := r) hα) (quotientMk_mem hb)

end

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}

noncomputable def propextValue (ε : Atom ζ 0 → ZFSet.{u}) (ηiff : Head ζ (.inductive Iff.sig)) : ZFSet.{u} :=
  [zf|fun (a₁ a₂ : $(S_ 0)) (_h : $(ε <| .ind ηiff 0 ![] ![a₁, a₂] ![])) => proof]

theorem propext_valid (m : Env.Model.{u} E) (hiff : (E.get ηiff).block = Iff.block)
    (heq : (E.get ηeq).block = Eq.block) (ls : Fin 0 → Level 0) :
    ∃ v, v ∈ m.atoms[![]]⟦(propextType ηeq ηiff){ls}⟧ := by
  refine ⟨propextValue m.atoms ηiff, ?_⟩
  simp! [propextType, propextValue, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]
  refine lam_mem_pi fun a ha => lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have ⟨c, δ, hbase, hfields, _⟩ := (m.inductiveModel ηiff ![]).invert hiff
    (ps := ![a, b]) (by
      simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb) hwitness
  obtain rfl := Fin.eq_zero c
  unfold Ctor.ordinaryTele Ctor.ordinaryTeleAux at hfields
  have hfirst : δ 0 = a := hbase 0
  have hsecond : δ 1 = b := hbase 1
  have hforward : δ 2 ∈ [zf|a → b] := by
    simpa! [Ctx.instL, Expr.wk, Fin.snoc, hfirst, hsecond] using hfields ⟨2, by decide⟩
  have hbackward : δ 3 ∈ [zf|b → a] := by
    simpa! [Ctx.instL, Expr.wk, hfirst, hsecond] using hfields ⟨3, by decide⟩
  have hab : a = b := by
    ext x
    constructor
    · intro hx
      rwa [eq_verum_of_mem hb (Aczel.app_mem hforward hx), ← eq_verum_of_mem ha hx]
    · intro hx
      rwa [eq_verum_of_mem ha (Aczel.app_mem hbackward hx), ← eq_verum_of_mem hb hx]
  rw [hab]
  simpa! [Fin.const_fin_one] using
    eq_refl m heq (l := .succ .zero) (α := S_ 0) (by simpa using sort_mem_succ 0) hb

end

end Metalean.ClassicalEnv

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Normalise

public section

namespace Metalean.Checker.Slow

open Normalisation Program Query

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A T : Expr ζ ℓ n} {x : Form E ℓ n .normal} {z : Form E ℓ n .neutral}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ms : Fin ι.nsorts → Expr ζ ℓ n} {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}

abbrev Runs {α : Type} (p : Program (Query E ℓ) α) (a : α) := Returns body p a

private theorem not_structure (h : SingletonCase (E := E) η (s := s) c) :
    ∀ j, ¬(E.get η).block.IsStructure s j := by
  intro j
  rw [h.unique j]
  exact h.nonstruct

private theorem dataRecr_ne {α : Type} (stop : Program (Query E ℓ) α)
    (next : Expr ζ ℓ n → Program (Query E ℓ) α) (h : E[Γ] ⊢ a whne) :
    dataRecr η s ls u ps ms cs is stop next a = stuckRecr η s ls u ps ms cs is stop next a := by
  cases h <;> rfl

private theorem readType_ne (h : E[Γ] ⊢ a whne)
    (hn : Runs (ask (.neutral Γ a)) (z, T))
    (ht : Runs (E := E) (ask (.head Γ T)) (.sort u)) :
    Runs (readType Γ a) (.ne z, u) := by
  cases h <;> exact .bind hn (.bind ht .done)

private theorem readData_ne (h : E[Γ] ⊢ a whne) (hn : Runs (ask (.neutral Γ a)) (z, T)) :
    Runs (readData Γ a) (.ne z) := by
  cases h <;> exact .bind hn .done

private theorem canonical_ne (h : E[Γ] ⊢ a whne)
    (hp : ∀ D C, A ≠ Expr.forallE D C)
    (hs : ∀ {ι} (η : Head ζ (.inductive ι)) s ls ps is c,
      A = .ind η s ls ps is → ¬(E.get η).block.IsStructure s c)
    (hn : Runs (ask (.neutral Γ a)) (z, T))
    (ht : ∀ u, A = .sort u → Runs (E := E) (ask (.head Γ T)) (.sort u)) :
    Runs (Query.canonical Γ a A) (.ne z) := by
  cases A with
  | sort u => exact .bind (readType_ne h hn (ht u rfl)) .done
  | forallE => exact (hp _ _ rfl).elim
  | ind => rw [Query.canonical, select_no (fun c => hs _ _ _ _ _ c rfl)]; exact readData_ne h hn
  | _ => exact readData_ne h hn

private theorem neutral (h : Runs (readNeutral Γ a) (z, T)) :
    Runs (ask (.neutral Γ a)) (z, T) :=
  .ask h

private theorem canonical_sort (h : Runs (readType Γ a) (x, u)) :
    Runs (Query.canonical Γ a (.sort u)) x ∧
    ∀ v, Expr.sort u = (Expr.sort v : Expr ζ ℓ n) → Runs (readType Γ a) (x, v) := by
  refine ⟨.bind h .done, ?_⟩
  intro v he
  cases he
  exact h

theorem executes (h : E[Γ] ⊢ a ⇓ x : A) :
    Runs (ask (.term Γ a A)) x ∧
    ∀ u, A = .sort u → Runs (ask (.type Γ a)) (x, u) ∧
      ∀ b, E[Γ] ⊢ a ↠ b : .sort u → Runs (E := E) (ask (.head Γ a)) b := by
  apply Normalises.rec
    (motive_1 := fun {n} Γ a b _ => ∀ (stop : Program (Query E ℓ) (Expr ζ ℓ n)) next y,
      Runs (next b) y → Runs (reduce Γ stop next a) y)
    (motive_2 := fun {n} Γ a _ => ∀ (stop : Program (Query E ℓ) (Expr ζ ℓ n)) next y,
      Runs stop y → Runs (reduce Γ stop next a) y)
    (motive_3 := fun {n} Γ a _ => ∀ (stop : Program (Query E ℓ) (Expr ζ ℓ n)) next y,
      Runs stop y → Runs (reduce Γ stop next a) y)
    (motive_4 := fun Γ a b _ _ => Runs (E := E) (ask (.head Γ a)) b)
    (motive_5 := fun Γ a x A _ => Runs (ask (.term Γ a A)) x ∧
      ∀ u, A = .sort u → Runs (ask (.type Γ a)) (x, u) ∧
        ∀ b, E[Γ] ⊢ a ↠ b : .sort u → Runs (E := E) (ask (.head Γ a)) b)
    (motive_6 := fun Γ a z A _ => Runs (ask (.neutral Γ a)) (z, A))
    (motive_7 := fun Γ a x A _ => Runs (Query.canonical Γ a A) x ∧
      ∀ u, A = .sort u → Runs (readType Γ a) (x, u)) (t := h)
  all_goals intros
  case beta hy | zeta hy | delta hy => exact hy
  case app ih stop next y hy => rw [reduce]; exact ih _ _ _ hy
  case quotLift hz _ ih stop next y hy => rw [reduce, ite_eq_right hz]; exact ih _ _ _ hy
  case quotIota hz stop next y hy => rw [reduce, ite_eq_right hz]; exact hy
  case quotLiftProp stop next y hy => rw [reduce, ite_eq_left rfl]; exact hy
  case recr hz _ ih stop next y hy => rw [reduce, ite_eq_right hz]; exact ih _ _ _ hy
  case iota hz stop next y hy =>
    simpa [reduce, hz, dataRecr] using hy
  case eta hs hz hn hf ih stop next y hy =>
    rw [reduce, ite_eq_right hz]
    apply ih
    rw [dataRecr_ne _ _ hn, stuckRecr, select_yes hs (fun j _ => hs.ctor_unique j)]
    simpa [not_exists.mpr hf] using hy
  case proofStruct hs hz stop next y hy =>
    rw [reduce, ite_eq_left hz, proofRecr, select_yes hs (fun j _ => hs.ctor_unique j)]
    exact hy
  case transport fs rs js _ hz hc _ _ he ii ij stop next y hy =>
    obtain rfl := he
    obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
    obtain rfl : rs = hc.recursive.elim := funext hc.recursive.elim
    rw [reduce, ite_eq_left hz, proofRecr, select_no (not_structure hc), select_yes hc (fun j _ => hc.unique j)]
    refine .bind (.mapM fun i => (ii i).1) (.bind (.mapM fun i => (ij i).1) ?_)
    simpa using hy
  case sort hy | pi hy | lam hy | ind hy | ctor hy | quot hy | quotMk hy => exact hy
  case ne ih stop next y hy => exact ih _ _ _ hy
  case var hy => exact hy
  case const kind _ _ _ hk stop next y hy =>
    cases kind <;> try exact hy
    exact (hk rfl).elim
  case app hf ih stop next y hy =>
    rw [reduce]
    apply ih
    cases hf <;> exact hy
  case quotLift hz ha ih stop next y hy =>
    rw [reduce, ite_eq_right hz]
    apply ih
    cases ha <;> exact hy
  case recr hz ha hp ih stop next y hy =>
    rw [reduce, ite_eq_right hz]
    apply ih
    simp only [dataRecr_ne _ _ ha, stuckRecr, select]
    split
    case isTrue hex =>
      simp only [ite_eq_left (hp _ (Fin.find_spec hex))]
      exact hy
    exact hy
  case empty hz he stop next y hy =>
    rw [reduce, ite_eq_left hz, proofRecr, select_no (fun j _ => he.elim j), select_no (fun j _ => he.elim j)]
    exact hy
  case mismatch fs js _ _ hz hc _ _ he hn ii ij stop next y hy =>
    obtain rfl := he
    obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
    rw [reduce, ite_eq_left hz, proofRecr, select_no (not_structure hc), select_yes hc (fun j _ => hc.unique j)]
    refine .bind (.mapM fun i => (ii i).1) (.bind (.mapM fun i => (ij i).1) ?_)
    simpa [hn] using hy
  case refl ih => exact .ask (ih _ _ _ .done)
  case step ih hr => exact .ask (ih _ _ _ hr)
  case proof ht hc iht ih =>
    refine ⟨.ask (.bind iht (.bind (ih.2 _ rfl) ?_)), ?_⟩
    · simp; exact .done
    intro u he
    subst_vars
    exact (Level.succ_ne_zero u ((normal_sort _ _ u).level_unique (ht.normal_type hc))).elim
  case term hu ht _ ha _ iht ic ia ih =>
    constructor
    · refine .ask (.bind iht (.bind (ic.2 _ rfl) ?_))
      simp only [ite_eq_right hu]
      exact .bind ia ih.1
    intro u he
    subst_vars
    obtain rfl := ht.unique (.refl .sort ht.defeq.left)
    exact ⟨.ask (.bind ia (ih.2 u rfl)), fun b hb => ha.unique hb ▸ ia⟩
  case var => exact .ask .done
  case const hk _ =>
    apply neutral
    rw [readNeutral, dite_eq_left hk]
    exact .done
  case app ihf iht iha => exact .ask (.bind ihf (.bind iht (.bind iha.1 .done)))
  case quotLift id ir ib ifn ih ia =>
    exact .ask (.bind (id.2 _ rfl).1 (.bind ir.1 (.bind (ib.2 _ rfl).1
      (.bind ifn.1 (.bind ih.1 (.bind ia .done))))))
  case proj hs _ _ _ _ _ he ip ia =>
    apply neutral
    rw [readNeutral, readRecr, select_yes hs (fun j _ => hs.ctor_unique j),
      select_yes he (fun j hj => proj_injective hs _ _ _ (hj.symm.trans he))]
    exact .bind (.mapM fun i => (ip i).1) (.bind ia .done)
  case recr hn _ _ _ _ _ _ _ ip im ic ii ia =>
    apply neutral
    rw [readNeutral, readRecr, select_no hn]
    exact .bind (.mapM fun i => (ip i).1) (.bind (.mapM fun t => (im t).1)
      (.bind (.mapM fun t => .mapM fun j => (ic t j).1) (.bind (.mapM fun i => (ii i).1)
        (.bind ia.1 .done))))
  case sort => exact canonical_sort .done
  case pi id ic => exact canonical_sort (.bind (id.2 _ rfl).1 (.bind (ic.2 _ rfl).1 .done))
  case lam _ id ib => exact ⟨.bind (id.2 _ rfl).1 (.bind ib.1 .done), nofun⟩
  case quot id ir => exact canonical_sort (.bind (id.2 _ rfl).1 (.bind ir.1 .done))
  case quotMk id ir ia =>
    exact ⟨.bind (id.2 _ rfl).1 (.bind ir.1 (.bind ia.1 .done)), nofun⟩
  case ind ip ii =>
    exact canonical_sort (.bind (.mapM fun i => (ip i).1) (.bind (.mapM fun i => (ii i).1) .done))
  case ctor hn _ _ _ _ ip iff ir =>
    refine ⟨?_, nofun⟩
    rw [Query.canonical, select_no hn, readData]
    exact .bind (.mapM fun i => (ip i).1) (.bind (.mapM fun f => (iff f).1)
      (.bind (.mapM fun r => (ir r).1) .done))
  case eta hs _ _ _ _ _ _ ip iff =>
    refine ⟨?_, nofun⟩
    rw [Query.canonical, select_yes hs (fun j _ => hs.ctor_unique j)]
    exact .bind (.mapM fun i => (ip i).1) (.bind (.mapM fun f => (iff f).1) .done)
  case ne hp hs hn _ _ _ _ _ ih it =>
    refine ⟨canonical_ne hn hp hs ih it, fun u he => readType_ne hn ih (it u he)⟩

end Metalean.Checker.Slow

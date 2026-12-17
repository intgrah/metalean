/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Syntax.Eq
import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Quot

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

variable {α α' : Expr ζ ℓ n} {u : Level ℓ}

theorem relType_congr :
    E[Γ] ⊢ α ≡ α' : .sort u →
    E[Γ] ⊢ relType α ≡ relType α' : .sort (.imax u (.imax u .one)) := by
  intro hα
  typing

variable {η : Head ζ .quot} {l : Level ℓ} {α r β f : Expr ζ ℓ n}

theorem minorType_congr {α' r' β' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort l →
    E[Γ] ⊢ r ≡ r' : relType α →
    E[Γ] ⊢ β ≡ β' : motiveType η l α r →
    E[Γ] ⊢ minorType η l α r β ≡ minorType η l α' r' β' : .prop := by
  intro hα hr hβ
  typing

theorem compatType_congr {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block) {u l : Level ℓ} {α r β f α' r' β' f' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort u →
    E[Γ] ⊢ r ≡ r' : relType α →
    E[Γ] ⊢ β ≡ β' : .sort l →
    E[Γ] ⊢ f ≡ f' : .forallE α β.wk →
    E[Γ] ⊢ compatType ηeq l α r β f ≡ compatType ηeq l α' r' β' f' : .prop := by
  intro hα hr hβ hf
  typing

variable {P q : Expr ζ ℓ n}

theorem rep_typed :
    E[Γ] ⊢ P : .prop →
    E[Γ] ⊢ r : relType P →
    E[Γ] ⊢ q : .quot η .zero P r →
    E[Γ] ⊢ rep η P r q : P := by
  intro hP hr hq
  have hd := Defeq.quotDF (η := η) hP hr
  have hb := hP.wk (.quot η .zero P r)
  have hm : E[Γ] ⊢ .lam (.quot η .zero P r) P.wk : motiveType η .zero P r :=
    .lamDF hd .sortDF .sortDF hb hb
  have hv : E[Γ.snoc P] ⊢ .var (Fin.last n) : P.wk := by
    rw [← Ctx.get_last Γ P]
    exact .var (by rw [Ctx.get_last]; exact hP.wk P)
  have hk : E[Γ.snoc P] ⊢ minorQuotMk η .zero P r : .quot η .zero P.wk r.wk :=
    .quotMkDF (hP.wk P) (by simpa [relType, Expr.wk] using hr.wk P) hv
  have he : E[Γ.snoc P] ⊢ .app (Expr.lam (.quot η .zero P r) P.wk).wk
      (minorQuotMk η .zero P r) ≡ P.wk : .prop := by
    have h := ((hP.wk P).wk _).beta_inst hk
    rw [Expr.inst_wk] at h
    simpa [Expr.wk, Expr.prop, Expr.inst] using h
  have hi := he.symm.defeqDF hv
  have ht : E[Γ] ⊢ .app (.lam (.quot η .zero P r) P.wk) q ≡ P : .prop := by
    simpa using hb.beta_inst hq
  exact .defeqDF ht (.quotIndDF hP hr hm (.lamDF hP he.left he.left hi hi) hq ht.left)

theorem liftProp {v : Level ℓ} {h : Expr ζ ℓ n} :
    E[Γ] ⊢ P : .prop →
    E[Γ] ⊢ r : relType P →
    E[Γ] ⊢ β : .sort v →
    E[Γ] ⊢ f : .forallE P β.wk →
    E[Γ] ⊢ h : compatType (E.get η).eqHead v P r β f →
    E[Γ] ⊢ q : .quot η .zero P r →
    E[Γ] ⊢ .quotLift η .zero v P r β f h q ≡ .app f (rep η P r q) : β := by
  intro hP hr hβ hf hh hq
  have ha := rep_typed hP hr hq
  have he := Defeq.proofIrrel (.quotDF hP hr) hq (.quotMkDF hP hr ha)
  have hl := Defeq.quotLiftDF hP hr hβ hf hh he
  have ht : E[Γ] ⊢ .app f (rep η P r q) : β := by
    simpa using Defeq.appDF hP (hβ.wk P) hf ha (by simpa using hβ)
  exact hl.trans (.quotIota hP hr hβ hf hh ha hl.right ht)

end Metalean.Quot

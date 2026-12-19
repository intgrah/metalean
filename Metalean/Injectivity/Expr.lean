/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Quot
public import Metalean.Injectivity.Recursor

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m : Nat} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def family (A : Expr ζ ℓ n) (d : V ζ ℓ n) (f : Body ζ ℓ n) : Body ζ ℓ n :=
  bind E Γ A fun t => .ofFun fun x => f t (project E Γ t (d, x))

@[fun_prop] theorem ωScottContinuous_family (A : Expr ζ ℓ n) {d : X → V ζ ℓ n} {f : X → Body ζ ℓ n}
    (hd : ωScottContinuous d) (hf : ωScottContinuous f) :
    ωScottContinuous fun x => family E Γ A (d x) (f x) := by fun_prop [family]

def constant (r : Evaluation ζ ℓ n) {k : Nat} {kind : ConstKind}
    (η : Head ζ (.const kind k)) (ls : Fin k → Level ℓ) :
    Entry ζ (.const kind k) → V ζ ℓ n
  | .axiom _ | .opaque _ => pack (.ne (.const η ls))
  | .def _ v => r 0 v{ls} Fin.elim0 ⊥

def Layer.projection (idx : Nat) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ctor (ι := ι) _ s c _ _ xs ys =>
    match (ι.ctors s c).field? idx with
    | some f => Sum.elim xs ys f
    | none => ⊥
  | _ => ⊥

@[simp] theorem Layer.projection_ctor {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs gs xs ys} (f : (ι.ctors s c).Field) :
    Layer.projection f.index (.ctor b s c fs gs xs ys) = Sum.elim xs ys f := by
  simp [projection]

def projectionValue (idx : Nat) (x : V ζ ℓ n) : V ζ ℓ n :=
  (unpack (unpack x).components).projection idx

@[simp] theorem projectionValue_bot (idx : Nat) : projectionValue idx (⊥ : V ζ ℓ n) = ⊥ := by
  simp only [projectionValue, unpack_bot]
  rw [show (⊥ : Layer ζ ℓ n (V ζ ℓ n)).components = ⊥ from pack_bot, unpack_bot]
  rfl

@[fun_prop] theorem ωScottContinuous_projectionValue (idx : Nat) :
    ωScottContinuous (projectionValue (ζ := ζ) (ℓ := ℓ) (n := n) idx) := by
  refine ωScottContinuous.comp (g := Layer.projection idx) ?_ (by fun_prop)
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> simp only [Layer.projection]
  case hc =>
    split
    · cases ‹CtorSig.Field _› <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    · fun_prop
  all_goals fun_prop

def evaluate (r : Evaluation ζ ℓ n) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    Expr ζ ℓ m → V ζ ℓ n
  | .var i => ρ i
  | .sort u => pack (.sort u)
  | .const η ls =>
    let A := (E.get η).constType{ls}
    project E Γ (name E Γ A.wkClosed (.const η ls)) (r 0 A Fin.elim0 ⊥, constant r η ls (E.get η))
  | .ind η s ls ps as is =>
    let b : IndArgs ζ ℓ m _ := ⟨η, ls, ps, as⟩
    inductiveCode E Γ (b.subst σ) s (Subst.comp is σ) r (fun p => r _ (ps p) σ ρ)
      (fun c j => r _ (fieldFamily E b s c j) σ ρ)
  | .ctor η s c ls ps as fs gs =>
    let b : IndArgs ζ ℓ m _ := ⟨η, ls, ps, as⟩
    constructorValue E Γ (b.subst σ) s c (Subst.comp fs σ) (Subst.comp gs σ)
      (fun i => r _ (fs i) σ ρ) (fun i => r _ (gs i) σ ρ)
  | .proj idx a => projectionValue idx (r _ a σ ρ)
  | .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a =>
    let F : Eliminator ζ ℓ m _ := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    recursor E Γ s (fun c => r _ (caseBody E F s c) σ ρ) (F.subst σ) (Subst.comp is σ)
      (a.subst σ) (r _ (Inductive.motiveResult (ms s) is a) σ ρ) (r _ a σ ρ)
  | .quot η u α p => pack (.quot η u (name E Γ (.sort u) (α.subst σ))
    (name E Γ (Quot.relType (α.subst σ)) (p.subst σ)))
  | .quotMk _ _ α _ a => pack (.quotMk (name E Γ (α.subst σ) (a.subst σ)) (r _ a σ ρ))
  | .quotLift η u v α p β f h a =>
    let t := (Expr.quotLift η u v α p β f h a).subst σ
    let k := liftSpine E Γ η u v (α.subst σ) (p.subst σ) (β.subst σ) (f.subst σ) (h.subst σ)
    project E Γ (name E Γ (β.subst σ) t)
      (r _ β σ ρ, liftAt k (r _ f σ ρ) (unpack (r _ a σ ρ)))
  | .quotInd .. => ⊥
  | .app f a => app (r _ f σ ρ) (a.subst σ) (r _ a σ ρ)
  | .lam A t =>
    let a := typeName E Γ (A.subst σ)
    lam a (family E Γ a (r _ A σ ρ) fun u => .ofFun fun x => r _ t (σ.extend u) (Fin.snoc ρ x))
  | .forallE A B =>
    let a := typeName E Γ (A.subst σ)
    let b := typeName E (Γ.snoc a) (B.subst σ.lift)
    pi a b (r _ A σ ρ)
      (family E Γ a (r _ A σ ρ) fun u => .ofFun fun x => r _ B (σ.extend u) (Fin.snoc ρ x))
  | .letE _ v t => r _ t (σ.extend (v.subst σ)) (Fin.snoc ρ (r _ v σ ρ))

@[fun_prop] theorem ωScottContinuous_constant {r : X → Evaluation ζ ℓ n} {k : Nat}
    {kind : ConstKind} (η : Head ζ (.const kind k)) (ls : Fin k → Level ℓ)
    (e : Entry ζ (.const kind k)) (hr : ωScottContinuous r) :
    ωScottContinuous fun x => constant (r x) η ls e := by
  cases e <;> simp only [constant] <;> fun_prop

@[fun_prop] theorem ωScottContinuous_evaluate {r : X → Evaluation ζ ℓ n} (σ : Subst ζ ℓ m n)
    {ρ : X → Val ζ ℓ n m} (e : Expr ζ ℓ m) (hr : ωScottContinuous r) (hρ : ωScottContinuous ρ) :
    ωScottContinuous fun x => evaluate E Γ (r x) σ (ρ x) e := by
  cases e with
  | recr _ _ _ _ _ _ _ _ b =>
    cases b
    fun_prop [evaluate]
  | _ => fun_prop [evaluate]

def evalStep : Evaluation ζ ℓ n →𝒄 Evaluation ζ ℓ n :=
  .ofFun fun r _ e σ => .ofFun fun ρ => evaluate E Γ r σ ρ e

def eval (e : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) : Val ζ ℓ n m →𝒄 V ζ ℓ n :=
  ContinuousHom.leastFix (evalStep E Γ) m e σ

theorem eval_eq (e : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ e σ ρ = evaluate E Γ (fun _ => eval E Γ) σ ρ e :=
  congrArg (fun r : Evaluation ζ ℓ n => r m e σ ρ) (ContinuousHom.leastFix_eq (evalStep E Γ))

end Metalean

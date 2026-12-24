/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Domain

import Metalean.Syntax.Structure.Projection

@[expose] public noncomputable section

namespace Metalean

section Propositions

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat}

def restrict (E : Env ζ) (r : V ζ ℓ n →𝒄 V ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne z | .propNe z => pack (.propNe z)
  | .pi A B d f => pi A B d fun t => r.comp (f t)
  | .ind b s is f g =>
    if (E.get b.head).block.level{b.levels}.rel then ⊥ else pack (.ind b s is f g)
  | _ => ⊥

def propStep (E : Env ζ) : (V ζ ℓ n →𝒄 V ζ ℓ n) →𝒄 V ζ ℓ n →𝒄 V ζ ℓ n :=
  .ofFun (fun r => .ofFun (fun v => restrict E r (unpack v)) (by
    refine ωScottContinuous.comp (g := restrict E r) ?_ (by fun_prop)
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
    all_goals simp only [restrict]
    all_goals try split
    all_goals fun_prop)) (by
      apply ContinuousHom.ωScottContinuous_of_apply₂
      intro v
      simp only [ContinuousHom.ofFun_apply]
      cases unpack v <;> fun_prop [restrict])

def decodeProp (E : Env ζ) : V ζ ℓ n →𝒄 V ζ ℓ n := ContinuousHom.leastFix (propStep E)

theorem decodeProp_unfold (E : Env ζ) (v : V ζ ℓ n) :
    decodeProp E v = restrict E (decodeProp E) (unpack v) :=
  congrArg (fun r : V ζ ℓ n →𝒄 V ζ ℓ n => r v) (ContinuousHom.leastFix_eq (propStep E))

@[simp] theorem decodeProp_ne (E : Env ζ) (z : Layer.Spine ζ ℓ n) :
    decodeProp E (pack (.ne z)) = pack (.propNe z) := by
  rw [decodeProp_unfold, unpack_pack]
  rfl

@[simp] theorem decodeProp_pi (E : Env ζ) (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1))
    (d : V ζ ℓ n) (f : Body ζ ℓ n) :
    decodeProp E (pi A B d f) = pi A B d (fun t => (decodeProp E).comp (f t)) := by
  rw [decodeProp_unfold]
  simp [pi, restrict]

@[simp] theorem decodeProp_bot (E : Env ζ) : decodeProp E (⊥ : V ζ ℓ n) = ⊥ := by
  rw [decodeProp_unfold, unpack_bot]
  rfl

@[simp] theorem decodeProp_idempotent (E : Env ζ) (v : V ζ ℓ n) :
    decodeProp E (decodeProp E v) = decodeProp E v := by
  revert v
  apply ContinuousHom.leastFix_induction (propStep E)
    (P := fun r => ∀ v, r (r v) = r v)
  · exact fun _ => rfl
  · intro r ih v
    simp only [propStep, ContinuousHom.ofFun_apply]
    cases unpack v with
    | pi A B d f =>
      simp only [restrict, pi, unpack_pack]
      apply congrArg (fun g => pack (.pi A B d g))
      ext t x : 2
      exact ih _
    | ind b s is f g =>
      by_cases h : (E.get b.head).block.level{b.levels} = .zero <;> simp [restrict, h]
    | _ => simp [restrict]
  · intro c ih v
    exact ContinuousHom.eq_ωSup (f := .ofFun fun r : V ζ ℓ n →𝒄 V ζ ℓ n => r (r v))
      (g := .ofFun fun r => r v) c fun i => ih i v

end Propositions

section Fields

open OmegaCompletePartialOrder

abbrev Projection (ζ : Sigs) (ℓ n : Nat) :=
  Expr ζ ℓ n → V ζ ℓ n × V ζ ℓ n →𝒄 V ζ ℓ n

variable {ζ : Sigs} {ℓ n k : Nat} {X : Type} [OmegaCompletePartialOrder X]

def Layer.field (i : Fin k) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne z => p z
  | .ctor _ _ _ _ _ xs _ => if h : i.val < _ then xs ⟨i.val, h⟩ else ⊥
  | _ => ⊥

def field (v : V ζ ℓ n) (i : Fin k) : V ζ ℓ n := (unpack v).field i ⊥

@[simp] theorem Layer.field_ne (z : Layer.Spine ζ ℓ n) (i : Fin k)
    (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    Layer.field i p (.ne z) = p z := rfl

@[simp] theorem Layer.field_ctor {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs gs) (xs : Fin (ι.ctors s c).nfields → V ζ ℓ n)
    (ys) (i : Fin (ι.ctors s c).nfields) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    Layer.field i p (.ctor b s c fs gs xs ys) = xs i := by
  simp [Layer.field, i.isLt]

@[simp] theorem field_ctor {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs gs) (xs : Fin (ι.ctors s c).nfields → V ζ ℓ n)
    (ys) (i : Fin (ι.ctors s c).nfields) :
    field (pack (.ctor b s c fs gs xs ys)) i = xs i := by
  simp [field]

@[fun_prop] theorem Layer.ωScottContinuous_field (i : Fin k) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    ωScottContinuous (Layer.field i p) := by
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
  all_goals simp only [Layer.field]
  case' hc => split
  all_goals fun_prop

@[fun_prop] theorem ωScottContinuous_field {v : X → V ζ ℓ n} (i : Fin k) (h : ωScottContinuous v) :
    ωScottContinuous fun x => field (v x) i := by
  fun_prop [field]

def Layer.posField (j : Fin k) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne z => p z
  | .ctor _ _ _ _ _ _ ys => if h : j.val < _ then ys ⟨j.val, h⟩ else ⊥
  | _ => ⊥

def posField (v : V ζ ℓ n) (j : Fin k) : V ζ ℓ n := (unpack v).posField j ⊥

@[simp] theorem Layer.posField_ne (z : Layer.Spine ζ ℓ n) (j : Fin k)
    (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    Layer.posField j p (.ne z) = p z := rfl

@[simp] theorem Layer.posField_ctor {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs gs xs) (ys : Fin (ι.ctors s c).nposFields → V ζ ℓ n)
    (j : Fin (ι.ctors s c).nposFields) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    Layer.posField j p (.ctor b s c fs gs xs ys) = ys j := by
  simp [Layer.posField, j.isLt]

@[simp] theorem posField_ctor {ι : IndSig} (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs gs xs) (ys : Fin (ι.ctors s c).nposFields → V ζ ℓ n)
    (j : Fin (ι.ctors s c).nposFields) :
    posField (pack (.ctor b s c fs gs xs ys)) j = ys j := by
  simp [posField]

@[fun_prop] theorem Layer.ωScottContinuous_posField (j : Fin k) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    ωScottContinuous (Layer.posField j p) := by
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;>
    simp only [Layer.posField] <;> (try split) <;> fun_prop

@[fun_prop] theorem ωScottContinuous_posField {v : X → V ζ ℓ n} (j : Fin k) (h : ωScottContinuous v) :
    ωScottContinuous fun x => posField (v x) j := by
  fun_prop [posField]

def projectField (r : Projection ζ ℓ n) (ts : Fin k → Expr ζ ℓ n)
    (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (xs : Fin k → V ζ ℓ n) (i : Fin k) : V ζ ℓ n :=
  let prev := fun j : Fin i.val => projectField r ts c xs (j.castLE i.isLt.le)
  r (ts i) (c i prev, xs i)
termination_by i.val

@[fun_prop] theorem ωScottContinuous_projectField {r : X → Projection ζ ℓ n}
    (ts : Fin k → Expr ζ ℓ n) {c : X → (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n}
    {xs : X → Fin k → V ζ ℓ n} (i : Fin k)
    (hr : ωScottContinuous r) (hc : ωScottContinuous c) (hx : ωScottContinuous xs) :
    ωScottContinuous fun w => projectField (r w) ts (c w) (xs w) i := by
  induction i using Fin.strong_induction_on with
  | ind i ih =>
    unfold projectField
    have h (j : Fin i.val) := ih (j.castLE i.isLt.le) j.isLt
    fun_prop

theorem projectField_eq_self_iff (r : Projection ζ ℓ n)
    (ts : Fin k → Expr ζ ℓ n) (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (xs : Fin k → V ζ ℓ n) :
    projectField r ts c xs = xs ↔
      ∀ i, r (ts i) (c i (fun j => xs (j.castLE i.isLt.le)), xs i) = xs i := by
  constructor
  · intro h i
    have e := congrFun h i
    rw [projectField, h] at e
    exact e
  intro h
  funext i
  induction i using Fin.strong_induction_on with
  | ind i ih =>
    have e := funext fun j : Fin i.val => ih (j.castLE i.isLt.le) j.isLt
    rw [projectField, e, h]

theorem projectField_idempotent (r : Projection ζ ℓ n)
    (h : ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
    (ts : Fin k → Expr ζ ℓ n) (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (xs : Fin k → V ζ ℓ n) :
    projectField r ts c (projectField r ts c xs) = projectField r ts c xs := by
  apply (projectField_eq_self_iff ..).mpr
  intro i
  rw [projectField.eq_1 r ts c xs i, h]

end Fields

section Reflector

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat}

variable (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

open scoped Classical in
def reflect (r : Projection ζ ℓ n) (s : Expr ζ ℓ n) (x : V ζ ℓ n) :
    Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne _ => x
  | .sort l => if l.rel then x else decodeProp E x
  | .pi A B d f => lam A (bind E Γ A fun t => .ofFun fun y =>
    let a := r t (d, y)
    r (name E Γ (B.inst t) (.app s t)) (f t a, app x t a))
  | .ind (ι := ι) b i _ f g =>
    let I := (E.get b.head).block
    if I.level{b.levels}.rel then
      if h : ∃ c, Projectible _ i c then
        let p := h.choose_spec
        let fs := fun j : Fin (ι.ctors i h.choose).nfields => Expr.proj j.val s
        let ts := fun j => name E Γ (p.projType E b j s) (fs j)
        let us := fun j => name E Γ (p.projPositiveType E b j s)
          (.proj ((ι.ctors i h.choose).nfields + j.val) s)
        let types := fun j => f h.choose j (fun k => fs (k.castLE j.isLt.le))
        let xs := fun j => (unpack (unpack x).components).field j fun z => pack (.ne (.proj j.val z))
        let ys := fun j => (unpack (unpack x).components).posField j fun z =>
          pack (.ne (.proj ((ι.ctors i h.choose).nfields + j.val) z))
        let vs := projectField r ts types xs
        withFields i h.choose (unpack x).major
          (pack (.ctor b i h.choose ts us vs fun j => r (us j) (g h.choose j fs vs, ys j)))
      else x
    else ⊥
  | .quot .. => x
  | _ => ⊥

def next (r : Projection ζ ℓ n) (s : Expr ζ ℓ n) (c x : V ζ ℓ n) : V ζ ℓ n :=
  reflect E Γ r s x (unpack c)

@[fun_prop] theorem ωScottContinuous_next {W : Type} [OmegaCompletePartialOrder W]
    (s : Expr ζ ℓ n) {r : W → Projection ζ ℓ n} {c v : W → V ζ ℓ n}
    (hr : ωScottContinuous r) (hc : ωScottContinuous c) (hv : ωScottContinuous v) :
    ωScottContinuous fun w => next E Γ (r w) s (c w) (v w) := by
  refine (ωScottContinuous.fromProd
    (f := fun p : W × Layer ζ ℓ n (V ζ ℓ n) => reflect E Γ (r p.1) s (v p.1) p.2) ?_ ?_).comp
    (f := fun w => (w, unpack (c w))) (by fun_prop)
  · intro w
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
    all_goals simp only [reflect]
    all_goals repeat' split
    all_goals fun_prop
  · intro l
    cases l <;> simp only [reflect]
    all_goals repeat' split
    all_goals fun_prop

def advance : Projection ζ ℓ n →𝒄 Projection ζ ℓ n :=
  .ofFun fun r s => .ofFun fun p => next E Γ r s p.1 p.2

def project : Projection ζ ℓ n := ContinuousHom.leastFix (advance E Γ)

theorem project_unfold (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    project E Γ s (c, x) = next E Γ (project E Γ) s c x :=
  congrArg (fun r : Projection ζ ℓ n => r s (c, x)) (ContinuousHom.leastFix_eq (advance E Γ))

@[simp] theorem project_ne (s : Expr ζ ℓ n) (z : Layer.Spine ζ ℓ n) (x : V ζ ℓ n) :
    project E Γ s (pack (.ne z), x) = x := by
  rw [project_unfold, next, unpack_pack]
  rfl

private theorem next_idempotent (r : Projection ζ ℓ n)
    (h : ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
    (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    next E Γ r s c (next E Γ r s c x) = next E Γ r s c x := by
  unfold next
  cases unpack c with
  | pi A B d f =>
    apply congrArg (lam A)
    apply bind_ext
    intro t ht hn y
    simp [reflect, bind_typed _ ht, hn, h]
  | ind b i is f g =>
    simp only [reflect]
    split
    · split
      · simp only [withFields]
        split <;> simp [Layer.components, Layer.major, projectField_idempotent r h, h]
      · rfl
    · rfl
  | sort => simp only [reflect]; split <;> simp
  | _ => rfl

@[simp] theorem project_idempotent (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    project E Γ s (c, project E Γ s (c, x)) = project E Γ s (c, x) := by
  revert s c x
  apply ContinuousHom.leastFix_induction (advance E Γ)
    (P := fun r => ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
  · exact fun _ _ _ => rfl
  · exact next_idempotent E Γ
  · intro a ih s c x
    exact ContinuousHom.eq_ωSup (f := .ofFun fun r : Projection ζ ℓ n => r s (c, r s (c, x)))
      (g := .ofFun fun r => r s (c, x)) a fun i => ih i s c x

theorem project_decodeProp (s : Expr ζ ℓ n) (c x : V ζ ℓ n) :
    project E Γ s (decodeProp E c, x) = ⊥ := by
  revert s c x
  apply ContinuousHom.leastFix_induction (advance E Γ)
    (P := fun r => ∀ s c x, r s (decodeProp E c, x) = ⊥)
  · exact fun _ _ _ => rfl
  · intro r ih s c x
    simp only [advance, ContinuousHom.ofFun_apply, next]
    rw [decodeProp_unfold E c]
    cases unpack c with
    | pi A B d f =>
      rw [restrict, pi, unpack_pack, reflect]
      refine Eq.trans (congrArg (lam A) ?_) (lam_bot A)
      ext t y : 2
      unfold bind
      split
      · exact ih _ _ _
      · rfl
    | ind b i is f g =>
      by_cases h : (E.get b.head).block.level{b.levels} = .zero <;> simp [restrict, reflect, h]
    | _ => simp [restrict, reflect]
  · intro a ih s c x
    exact ContinuousHom.eq_ωSup (f := .ofFun fun r : Projection ζ ℓ n => r s (decodeProp E c, x))
      (g := .const ⊥) a fun i => ih i s c x

end Reflector

section Quot

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat} {X : Type} [OmegaCompletePartialOrder X]

def liftSpine (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .init_quot) (u v : Level ℓ)
    (α r β f h : Expr ζ ℓ n) : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n :=
  Layer.Spine.quotLift η u v (name E Γ (.sort u) α) (name E Γ (Quot.relType α) r)
    (name E Γ (.sort v) β) (name E Γ (.forallE α β.wk) f)
    (name E Γ (Quot.compatType (E.get η).eqHead v α r β f) h)

def liftAt (k : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n) (f : V ζ ℓ n) :
    Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .quotMk t x => app f t x
  | .ne z => pack (.ne (k z))
  | _ => ⊥

@[fun_prop] theorem ωScottContinuous_liftAt {f : X → V ζ ℓ n} {a : X → Layer ζ ℓ n (V ζ ℓ n)}
    (k : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n)
    (hf : ωScottContinuous f) (ha : ωScottContinuous a) :
    ωScottContinuous fun x => liftAt k (f x) (a x) := by
  refine (ωScottContinuous.fromProd (f := fun p : V ζ ℓ n × Layer ζ ℓ n (V ζ ℓ n) =>
    liftAt k p.1 p.2) ?_ ?_).comp (Prod.ωScottContinuous.prodMk hf ha)
  · intro v
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [liftAt]
  · intro v
    cases v <;> fun_prop [liftAt]

end Quot

section Inductive

open OmegaCompletePartialOrder

abbrev Val (ζ : Sigs) (ℓ n m : Nat) := Fin m → V ζ ℓ n

abbrev Evaluation (ζ : Sigs) (ℓ n : Nat) :=
  ∀ m, Expr ζ ℓ m → Subst ζ ℓ m n → Val ζ ℓ n m →𝒄 V ζ ℓ n

variable {ζ : Sigs} {ℓ n m k : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def apps (d : V ζ ℓ n) (ts : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) : V ζ ℓ n :=
  Fin.foldl k (fun f i => app f (ts i) (xs i)) d

theorem apps_last (d : V ζ ℓ n) (ts : Fin (k + 1) → Expr ζ ℓ n) (xs : Val ζ ℓ n (k + 1)) :
    apps d ts xs = app (apps d (Fin.init ts) (Fin.init xs)) (ts (Fin.last k)) (xs (Fin.last k)) :=
  Fin.foldl_succ_last ..

@[fun_prop] theorem ωScottContinuous_apps {d : X → V ζ ℓ n}
    (ts : Fin k → Expr ζ ℓ n) {xs : X → Val ζ ℓ n k}
    (hd : ωScottContinuous d) (hx : ωScottContinuous xs) :
    ωScottContinuous fun w => apps (d w) ts (xs w) := by
  induction k with
  | zero => simpa [apps]
  | succ k ih =>
    simp only [apps_last]
    have h := ih (Fin.init ts) (xs := fun w => Fin.init (xs w)) (by fun_prop [Fin.init])
    fun_prop

def fieldFamily (b : IndArgs ζ ℓ m ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields) : Expr ζ ℓ m :=
  let C := (E.get b.head).block.ctors s c
  (C.ordinaryFieldTele b.levels b.params).lam
    ((b.posField E s c j).type (b.subst (Subst.wkN _)))

variable (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)

def inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (r : Evaluation ζ ℓ n) (xs : Val ζ ℓ n ι.nparams)
    (gs : (c : Fin (ι.nctors s)) → Fin (ι.ctors s c).nposFields → V ζ ℓ n) : V ζ ℓ n :=
  let a := indArgsName E Γ b
  pack (.ind a s (indexNames E Γ b s is)
    (fun c i ts => .ofFun fun ys => r _ (((E.get b.head).block.ctors s c).ordinary i).type{b.levels}
      (Fin.append a.params ts) (Fin.append xs ys))
    fun c j ts => .ofFun fun ys => apps (gs c j) ts ys)

@[fun_prop] theorem ωScottContinuous_inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    {r : X → Evaluation ζ ℓ n} {xs : X → Val ζ ℓ n ι.nparams}
    {gs : X → (c : Fin (ι.nctors s)) → Fin (ι.ctors s c).nposFields → V ζ ℓ n}
    (hr : ωScottContinuous r) (hx : ωScottContinuous xs) (hg : ωScottContinuous gs) :
    ωScottContinuous fun w => inductiveCode E Γ b s is (r w) (xs w) (gs w) := by
  simp only [inductiveCode]
  apply ωScottContinuous.comp (g := pack) (by fun_prop)
  apply Layer.ωScottContinuous_ind
  · fun_prop
  · apply ωScottContinuous.of_apply₂
    intro c
    apply ωScottContinuous.of_apply₂
    intro j
    fun_prop

variable (c : Fin (ι.nctors s)) (fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
  (gs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ n)

def constructorValue (xs : Val ζ ℓ n (ι.ctors s c).nfields)
    (ys : Val ζ ℓ n (ι.ctors s c).nposFields) : V ζ ℓ n :=
  let I := (E.get b.head).block
  let C := I.ctors s c
  if I.level{b.levels}.rel then
    let v := pack (.ctor (indArgsName E Γ b) s c
      (fun i => name E Γ (C.ordinaryFieldExpr b.levels b.params fs i) (fs i))
      (fun i => name E Γ (C.positiveFieldExpr b fs i) (gs i)) xs ys)
    withFields s c v v
  else ⊥

@[fun_prop] theorem ωScottContinuous_constructorValue
    {xs : X → Val ζ ℓ n (ι.ctors s c).nfields} {ys : X → Val ζ ℓ n (ι.ctors s c).nposFields}
    (hx : ωScottContinuous xs) (hy : ωScottContinuous ys) :
    ωScottContinuous fun w => constructorValue E Γ b s c fs gs (xs w) (ys w) := by
  simp only [constructorValue]
  split <;> fun_prop

end Inductive

section Recursor

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def choiceName {n : Nat} (Γ : Ctx ζ ℓ 0 n) {α : IndArity} {fields}
    (F : Eliminator ζ ℓ n ⟨α, fields⟩) {d : FieldSig α} :
    PosField ζ ℓ n d → FieldElim ζ ℓ n d → FieldElim ζ ℓ n d
  | _, .skip => .skip
  | .pi t _ fd, .pi q => .pi (choiceName (Γ.snoc t) (F.subst Subst.wk) fd q)
  | .leaf .., .leaf => .leaf
  | .input .., .input => .input
  | .nested η ls ps args _, .nested ⟨u, ms, cs, qs⟩ es =>
    let I := (E.get η).block
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    .nested ⟨u, fun s => name E Γ (G.motiveType s E) (ms s),
      fun s c => name E Γ (G.caseFnType E s c) (cs s c),
      fun s c j => choiceName (Γ ++ (I.ctors s c).ordinaryFieldTele ls ps)
        (G.subst (Subst.wkN _)) (G.args.posField E s c j) (qs s c j)⟩
      fun i => choiceName (Γ ++ I.inputTele ls ps i) (F.subst (Subst.wkN _)) (args i) (es i)

def canonical (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ n ι :=
  let a := F.args
  let I := (E.get a.head).block
  let Δ i := (Γ ++ I.inputTele a.levels a.params i).snoc (a.inputs i)
  { F with
    args := indArgsName E Γ a
    predicates i := name E (Δ i) (.sort (F.predLevels i)) (F.predicates i)
    sections i := name E (Δ i) (F.predicates i) (F.sections i)
    motive s := name E Γ (F.motiveType s E) (F.motive s)
    minor s c := name E Γ (F.caseFnType E s c) (F.minor s c)
    choices s c j := choiceName E (Γ ++ (I.ctors s c).ordinaryFieldTele a.levels a.params)
      (F.subst (Subst.wkN _)) (a.posField E s c j) (F.choices s c j) }

def caseBody (F : Eliminator ζ ℓ m ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Expr ζ ℓ m :=
  let χ := ι.ctors s c
  let G := F.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nposFields))
  (((E.get F.args.head).block.ctors s c).fieldTele F.args).lam
    (G.iotaRhs E s c χ.fieldOrdinary χ.fieldPositive)

variable (s : Fin ι.nsorts) (cases : Fin (ι.nctors s) → V ζ ℓ n)

open scoped Classical in
def runAt (b : Σ κ : IndSig, Fin κ.nsorts) :
    (c : Fin (b.1.nctors b.2)) → V ζ ℓ n :=
  if h : b = ⟨ι, s⟩ then by subst b; exact cases else ⊥

def dataCase (z : Layer.Spine ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne _ => pack (.ne z)
  | .ctor _ i c fs gs xs ys => apps (apps (runAt s cases ⟨_, i⟩ c) fs xs) gs ys
  | _ => ⊥

structure ConstructorArgs (ζ : Sigs) (ℓ n : Nat) {ι : IndSig} (s : Fin ι.nsorts) where
  c : Fin (ι.nctors s)
  fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n
  gs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ n

def Matches (b : IndArgs ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : ConstructorArgs ζ ℓ n s) : Prop :=
  ∃ d : IndArgs ζ ℓ n ι,
    let js := ((E.get d.head).block.ctors s a.c).targetIndex d.levels d.params a.fs
    E[Γ] ⊢ d.ctor s a.c a.fs a.gs : d.ind s js ∧ indName E Γ d s js = b.ind s is

open scoped Classical in
def eliminate (F : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : Expr ζ ℓ n) (x : V ζ ℓ n) : V ζ ℓ n :=
  let z := Layer.Spine.recr F s is a
  if (E.get F.args.head).block.level{F.args.levels}.rel then
    dataCase s cases z (unpack (unpack x).major)
  else if h : ∃ v, Matches E Γ s F.args is v then
    let v := h.choose
    apps (apps (cases v.c) v.fs ⊥) v.gs ⊥
  else pack (.ne z)

def recursor (F : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : Expr ζ ℓ n) (d x : V ζ ℓ n) : V ζ ℓ n :=
  let t := Inductive.motiveResult (F.motive s) is a
  project E Γ (name E Γ t (F.apply s is a))
    (d, eliminate E Γ s cases (canonical E Γ F) (indexNames E Γ F.args s is)
      (name E Γ (F.args.ind s is) a) x)

variable {cases : X → Fin (ι.nctors s) → V ζ ℓ n}

@[fun_prop] theorem ωScottContinuous_runAt (b : Σ κ : IndSig, Fin κ.nsorts)
    (c : Fin (b.1.nctors b.2)) (hc : ωScottContinuous cases) :
    ωScottContinuous fun w => runAt s (cases w) b c := by
  by_cases h : b = ⟨ι, s⟩
  · subst b
    simp only [runAt, dite_true]
    fun_prop
  · simp [runAt, h]

@[fun_prop] theorem ωScottContinuous_dataCase (z : Layer.Spine ζ ℓ n)
    {v : X → Layer ζ ℓ n (V ζ ℓ n)} (hc : ωScottContinuous cases) (hv : ωScottContinuous v) :
    ωScottContinuous fun w => dataCase s (cases w) z (v w) := by
  refine (ωScottContinuous.fromProd (f := fun p : X × Layer ζ ℓ n (V ζ ℓ n) =>
    dataCase s (cases p.1) z p.2) ?_ ?_).comp (Prod.ωScottContinuous.prodMk ωScottContinuous.id hv)
  · intro w
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [dataCase]
  · intro a
    cases a <;> fun_prop [dataCase]

@[fun_prop] theorem ωScottContinuous_recursor (F : Eliminator ζ ℓ n ι)
    (is : Subst ζ ℓ (ι.nindices s) n) (a : Expr ζ ℓ n) {d x : X → V ζ ℓ n}
    (hc : ωScottContinuous cases) (hd : ωScottContinuous d) (hx : ωScottContinuous x) :
    ωScottContinuous fun w => recursor E Γ s (cases w) F is a (d w) (x w) := by
  simp only [recursor, eliminate]
  split
  · fun_prop
  · split <;> fun_prop

end Recursor

section Expr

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

end Expr

section Substitution

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k : Nat} (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

theorem eval_proj {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {idx : Nat}
    {maj : Expr ζ ℓ m} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} :
    eval E Δ (.proj idx maj) σ ρ = projectionValue idx (eval E Δ maj σ ρ) :=
  eval_eq ..

@[simp] theorem fieldFamily_subst {ι : IndSig} (b : IndArgs ζ ℓ m ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields)
    (τ : Subst ζ ℓ m k) :
    (fieldFamily E b s c j).subst τ = fieldFamily E (b.subst τ) s c j := by
  simp [fieldFamily]

@[simp] theorem caseBody_subst {ι : IndSig} (F : Eliminator ζ ℓ m ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (τ : Subst ζ ℓ m k) :
    (caseBody E F s c).subst τ = caseBody E (F.subst τ) s c := by
  let χ := ι.ctors s c
  simp only [caseBody, (((E.get F.args.head).block.ctors s c).fieldTele_subst (a := F.args) τ).lam,
    Eliminator.iotaRhs_subst, Eliminator.subst_subst, Subst.comp_assoc, Subst.wkN_comp_liftN]
  congr 2
  · rw [← Subst.comp_assoc, Subst.wkN_comp_liftN, Subst.comp_assoc]
  · exact Expr.boundVars_subst τ χ.nfields χ.nposFields
  · exact Expr.boundVars_subst (τ.liftN χ.nfields) χ.nposFields 0

private theorem eval_subst_of_lift
    (P : ∀ {m k}, Subst ζ ℓ m k → Prop)
    (hl : ∀ {m k} {τ : Subst ζ ℓ m k}, P τ → P τ.lift)
    (hv : ∀ {m k} {τ : Subst ζ ℓ m k}, P τ →
      ∀ (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) (t : Expr ζ ℓ n) (x : V ζ ℓ n),
      (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
        Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x)
    (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) (hτ : P τ) :
    eval E Γ (e.subst τ) σ ρ = eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) := by
  let Q (r : Evaluation ζ ℓ n) : Prop :=
    ∀ {m k : Nat} (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k)
      (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k), P τ →
      r k (e.subst τ) σ ρ ≤ eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) ∧
      r m e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) ≤ eval E Γ (e.subst τ) σ ρ
  have mono {X Y : Type} [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y]
      {x₁ x₂ y₁ y₂ : X} (h : x₁ ≤ y₁ ∧ x₂ ≤ y₂) (g : X → Y)
      (hg : ωScottContinuous g := by fun_prop) :
      g x₁ ≤ g y₁ ∧ g x₂ ≤ g y₂ := ⟨hg.monotone h.1, hg.monotone h.2⟩
  have ap {X Y : Type} [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y]
      {f₁ f₂ g₁ g₂ : X → Y} {x₁ x₂ y₁ y₂ : X}
      (hf : f₁ ≤ g₁ ∧ f₂ ≤ g₂) (hx : x₁ ≤ y₁ ∧ x₂ ≤ y₂)
      (hg₁ : ωScottContinuous g₁ := by fun_prop) (hg₂ : ωScottContinuous g₂ := by fun_prop) :
      f₁ x₁ ≤ g₁ y₁ ∧ f₂ x₂ ≤ g₂ y₂ :=
    ⟨(hf.1 x₁).trans (hg₁.monotone hx.1), (hf.2 x₂).trans (hg₂.monotone hx.2)⟩
  have pointwise {α : Type} {β : α → Type} [∀ i, LE (β i)] {x₁ x₂ y₁ y₂ : ∀ i, β i}
      (h : ∀ i, x₁ i ≤ y₁ i ∧ x₂ i ≤ y₂ i) :
      x₁ ≤ y₁ ∧ x₂ ≤ y₂ := ⟨fun i => (h i).1, fun i => (h i).2⟩
  suffices h : Q (fun _ => eval E Γ) from (h e τ σ ρ hτ).elim le_antisymm
  apply ContinuousHom.leastFix_induction_le (evalStep E Γ) (P := Q)
  · exact fun _ _ _ _ _ => ⟨bot_le, bot_le⟩
  · intro r _ hr h m k e τ σ ρ hτ'
    let ρ' := fun i => eval E Γ (τ i) σ ρ
    have hh e := h e τ σ ρ hτ'
    have hlift b t x := h b τ.lift (σ.extend t) (Fin.snoc ρ x) (hl hτ')
    simp only [Subst.lift_comp_extend, hv hτ'] at hlift
    have htuple {j : Nat} (xs : Fin j → Expr ζ ℓ m) := pointwise fun i => hh (xs i)
    have hbody (b : Expr ζ ℓ (m + 1)) :
        (fun t => .ofFun fun x => r _ (b.subst τ.lift) (σ.extend t) (Fin.snoc ρ x) : Body ζ ℓ n) ≤
          (fun t => .ofFun fun x => eval E Γ b ((τ.comp σ).extend t) (Fin.snoc ρ' x)) ∧
        (fun t => .ofFun fun x => r _ b ((τ.comp σ).extend t) (Fin.snoc ρ' x) : Body ζ ℓ n) ≤
          (fun t => .ofFun fun x => eval E Γ (b.subst τ.lift) (σ.extend t) (Fin.snoc ρ x)) :=
      ⟨fun t x => (hlift b t x).1, fun t x => (hlift b t x).2⟩
    change r ≤ (fun _ => eval E Γ) at hr
    have he : _ ∧ _ := ⟨hr, hr⟩
    simp only [evalStep, ContinuousHom.ofFun_apply]
    cases e with
    | var i =>
      rw [eval_eq E Γ (.var i)]
      exact ⟨((evalStep E Γ).monotone hr _ (τ i) σ ρ).trans_eq (eval_eq E Γ _ σ ρ).symm, le_rfl⟩
    | sort u =>
      simp [Expr.subst, eval_eq E Γ (.sort u), evaluate]
    | const η ls =>
      rw [Expr.subst, eval_eq E Γ (.const η ls), eval_eq E Γ (.const η ls)]
      exact mono he fun r => evaluate E Γ r σ ρ (.const η ls)
    | @ind m ι η s ls ps as is =>
      let b : IndArgs ζ ℓ m ι := ⟨η, ls, ps, as⟩
      have hf := pointwise fun c => htuple (fieldFamily E b s c)
      have hd := ap (ap (mono he
        (inductiveCode E Γ (b.subst (τ.comp σ)) s (Subst.comp is (τ.comp σ)))) (htuple ps)) hf
      simp only [Expr.subst, eval_eq E Γ (.ind ..), evaluate]
      simpa [← IndArgs.subst_subst, ← Subst.comp_assoc] using hd
    | @ctor m ι η s c ls ps as fs gs =>
      let b : IndArgs ζ ℓ m ι := ⟨η, ls, ps, as⟩
      have hd := ap (mono (htuple fs) (constructorValue E Γ (b.subst (τ.comp σ)) s c
        (Subst.comp fs (τ.comp σ)) (Subst.comp gs (τ.comp σ)))) (htuple gs)
      simp only [Expr.subst, eval_eq E Γ (.ctor ..), evaluate]
      simpa [← IndArgs.subst_subst, ← Subst.comp_assoc] using hd
    | proj idx a =>
      simp only [Expr.subst, eval_eq E Γ (.proj ..), evaluate]
      exact mono (hh a) (projectionValue idx)
    | @recr m ι η s ls ps as vs preds sections b is a =>
      have ⟨u, ms, cs, qs⟩ := b
      let G : Eliminator ζ ℓ m ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
      have hd := ap (ap (mono (htuple (caseBody E G s)) fun cs =>
        recursor E Γ s cs (G.subst (τ.comp σ)) (Subst.comp is (τ.comp σ)) (a.subst (τ.comp σ)))
        (hh (Inductive.motiveResult (ms s) is a))) (hh a)
      simp only [Expr.subst, BlockElim.subst, eval_eq E Γ (.recr ..), evaluate]
      simpa [← Eliminator.subst_subst, ← Subst.comp_assoc] using hd
    | quot η u α p =>
      simp [Expr.subst, eval_eq E Γ (.quot _ _ _ _), evaluate]
    | quotMk η u α p a =>
      simp only [Expr.subst, eval_eq E Γ (.quotMk _ _ _ _ _), evaluate, Expr.subst_subst]
      exact mono (hh a) fun v =>
        pack (.quotMk (name E Γ (α.subst (τ.comp σ)) (a.subst (τ.comp σ))) v)
    | quotLift η u v α p β g h a =>
      let t := (Expr.quotLift η u v α p β g h a).subst (τ.comp σ)
      let d := β.subst (τ.comp σ)
      let sp := liftSpine E Γ η u v (α.subst (τ.comp σ)) (p.subst (τ.comp σ)) d
        (g.subst (τ.comp σ)) (h.subst (τ.comp σ))
      simp only [Expr.subst, eval_eq E Γ (.quotLift _ _ _ _ _ _ _ _ _), evaluate, Expr.subst_subst]
      have ht := ap (ap (mono (hh β) fun y f x =>
        project E Γ (name E Γ d t) (y, liftAt sp f (unpack x))) (hh g)) (hh a)
      simpa [t, d, sp, Expr.subst_subst, Expr.subst] using! ht
    | quotInd η u α p β g a =>
      simp [Expr.subst, eval_eq E Γ (.quotInd _ _ _ _ _ _ _), evaluate]
    | app g a =>
      simp only [Expr.subst, eval_eq E Γ (.app _ _), evaluate, Expr.subst_subst]
      exact ap (mono (hh g) fun f x => app f (a.subst (τ.comp σ)) x) (hh a)
    | lam A b =>
      let a := typeName E Γ (A.subst (τ.comp σ))
      simpa [Expr.subst, eval_eq E Γ (.lam _ _), evaluate] using!
        ap (mono (hh A) fun d f => lam a (family E Γ a d f)) (hbody b)
    | forallE A B =>
      let a := typeName E Γ (A.subst (τ.comp σ))
      let b := typeName E (Γ.snoc a) (B.subst (τ.comp σ).lift)
      simpa [Expr.subst, eval_eq E Γ (.forallE _ _), evaluate] using!
        ap (mono (hh A) fun d f => pi a b d (family E Γ a d f)) (hbody B)
    | letE A v b =>
      let t := v.subst (τ.comp σ)
      let x₁ := r _ (v.subst τ) σ ρ
      have hm : ωScottContinuous fun x => (Fin.snoc ρ' x : Val ζ ℓ n (m + 1)) := by fun_prop
      simp only [Expr.subst, eval_eq E Γ (.letE _ _ _), evaluate, Expr.subst_subst]
      exact ⟨(hlift b t x₁).1.trans
          ((eval E Γ b ((τ.comp σ).extend t)).monotone (hm.monotone (hh v).1)),
        ((r _ b ((τ.comp σ).extend t)).monotone (hm.monotone (hh v).2)).trans
          (hlift b t (eval E Γ (v.subst τ) σ ρ)).2⟩
  · intro c h m k e τ σ ρ ht
    simp only [Pi.ωSup_apply, ContinuousHom.ωSup_def, ContinuousHom.ωSup_apply, ωSup_le_iff]
    exact ⟨fun i => (h i e τ σ ρ ht).1, fun i => (h i e τ σ ρ ht).2⟩

theorem eval_rename (e : Expr ζ ℓ m) (ξ : Ren m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) :
    eval E Γ (e.rename ξ) σ ρ = eval E Γ e (σ.precomp ξ) (ρ ∘ ξ) := by
  let P {m k : Nat} (τ : Subst ζ ℓ m k) : Prop := ∃ ξ : Ren m k, τ = fun i => .var (ξ i)
  have hl {m k : Nat} {τ : Subst ζ ℓ m k} (hτ : P τ) : P τ.lift := by
    obtain ⟨ξ', rfl⟩ := hτ
    exact ⟨ξ'.lift, Subst.lift_vars ξ'⟩
  have hv {m k : Nat} {τ : Subst ζ ℓ m k} (hτ : P τ)
      (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
      (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
        Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x := by
    obtain ⟨ξ', rfl⟩ := hτ
    rw [Subst.lift_vars]
    funext i
    cases i using Fin.lastCases <;> simp [eval_eq, evaluate]
  let τ : Subst ζ ℓ m k := fun i => .var (ξ i)
  have h := eval_subst_of_lift E Γ P hl hv e τ σ ρ ⟨ξ, rfl⟩
  have hρ : (fun i => eval E Γ (τ i) σ ρ) = ρ ∘ ξ := by
    funext i
    exact eval_eq E Γ (τ i) σ ρ
  rw [show e.rename ξ = e.subst τ from (Expr.subst_vars ξ e).symm, h, hρ]
  rfl

theorem eval_wk (e : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    eval E Γ e.wk (σ.extend t) (Fin.snoc ρ x) = eval E Γ e σ ρ := by
  rw [Expr.wk, Expr.wkFrom, eval_rename]
  have h : (σ.extend t).precomp (Ren.wkFrom m) = σ := by
    funext v
    simp [Subst.precomp, v.isLt]
  rw [h]
  apply congrArg (eval E Γ e σ)
  funext v
  simp [v.isLt]

theorem lift_valuation (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
      Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [eval_eq E Γ (.var _), evaluate]
  | cast => simp [eval_wk]

theorem eval_subst (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) :
    eval E Γ (e.subst τ) σ ρ = eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) :=
  eval_subst_of_lift E Γ (fun _ => True) (fun _ => trivial)
    (fun _ => lift_valuation E Γ _) e τ σ ρ trivial

@[simp] theorem eval_id (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) (i : Var m) :
    eval E Γ (Subst.id i) σ ρ = ρ i :=
  eval_eq ..

theorem eval_inst (e : Expr ζ ℓ (m + 1)) (t : Expr ζ ℓ m)
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ (e.inst t) σ ρ = eval E Γ e (σ.extend (t.subst σ)) (Fin.snoc ρ (eval E Γ t σ ρ)) := by
  rw [Expr.inst, eval_subst]
  apply congrArg₂ (fun σ ρ => eval E Γ e σ ρ)
  · exact Fin.comp_snoc (Expr.subst σ) Subst.id t
  · simpa [Function.comp_def, Subst.extend] using Fin.comp_snoc (fun a => eval E Γ a σ ρ) Subst.id t

theorem eval_closed (e : Expr ζ ℓ 0) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ e.wkClosed σ ρ = eval E Γ e Fin.elim0 ⊥ := by
  rw [← Expr.subst_closed e Fin.elim0, eval_subst]
  exact congrArg₂ (fun σ ρ => eval E Γ e σ ρ) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end Substitution

end Metalean

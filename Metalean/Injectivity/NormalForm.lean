/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Spine
public import Metalean.NormalForm.Normal

import Metalean.Meta.Judgement
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs}

mutual

judgement Image (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Form E ℓ n .normal → Prop where

  E[Γ] ⊢ a : A
  E[Γ] ⊢ A : .prop
  Image E Γ (name E Γ .prop A) p
  ──────────────────── proof {n} {Γ : Ctx ζ ℓ 0 n} {a A p}
  Image E Γ a (.proof p)

  E[Γ] ⊢ a : .forallE A B
  E[Γ] ⊢ .forallE A B : .sort u
  u ≠ .zero
  E[Γ] ⊢ x.denote Γ typ
  Image E Γ (typeName E Γ A) x
  Image E (Γ.snoc (x.denote Γ)) (.app a.wk (.var (Fin.last n))) y
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {a A B u} {x : Form E ℓ n .normal} {y}
  Image E Γ a (.lam x y)

  ValueImage E Γ a (unpack (value E Γ a)) x
  ──────────────────── rigid {n} {Γ : Ctx ζ ℓ 0 n} {a x}
  Image E Γ a x

judgement ValueImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Layer ζ ℓ n (V ζ ℓ n) → Form E ℓ n .normal → Prop where

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {a u}
  ValueImage E Γ a (.sort u) (.sort u)

  E[Γ] ⊢ x.denote Γ typ
  Image E Γ A x
  Image E (Γ.snoc (x.denote Γ)) B y
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {a A B d f} {x : Form E ℓ n .normal} {y}
  ValueImage E Γ a (.pi A B d f) (.forallE x y)

  IndArgsImage E Γ b ps as
  ∀ i, Image E Γ (is i) (is' i)
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {a s is f g ps as is'}
  ValueImage E Γ a (.ind b s is f g) (.ind b.head s b.levels ps as is')

  IndArgsImage E Γ b ps as
  ∀ f, Image E Γ (fs f) (fs' f)
  ∀ r, Image E Γ (rs r) (rs' r)
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {a s c fs rs vs ws ps as fs' rs'}
  ValueImage E Γ a (.ctor b s c fs rs vs ws) (.ctor b.head s c b.levels ps as fs' rs')

  Image E Γ α x
  Image E Γ r y
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {a η u α r x y}
  ValueImage E Γ a (.quot η u α r) (.quot η u x y)

  E[Γ] ⊢ a : A
  unpack (value E Γ A) = .quot η u α r
  Image E Γ α x
  Image E Γ r y
  Image E Γ t z
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {a A η u α r t d x y z}
  ValueImage E Γ a (.quotMk t d) (.quotMk η u x y z)

  SpineImage E Γ z x
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a z x}
  ValueImage E Γ a (.ne z) (.ne x)

  E[Γ] ⊢ a : .prop
  SpineImage E Γ z x
  ──────────────────── propNe {n} {Γ : Ctx ζ ℓ 0 n} {a z x}
  ValueImage E Γ a (.propNe z) (.ne x)

judgement SpineImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Layer.Spine ζ ℓ n → Form E ℓ n .neutral → Prop where

  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  SpineImage E Γ (.var i) (.var i)

  ──────────────────── const {n k kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind k)} {ls h}
  SpineImage E Γ (.const η ls) (.const η ls h)

  SpineImage E Γ f x
  Image E Γ a y
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a x y}
  SpineImage E Γ (.app f a) (.app x y)

  IndArgsImage E Γ b ps as
  SpineImage E Γ a x
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {s c f a ps as x} {h : (E.get b.head).block.IsStructure E s c}
  SpineImage E Γ (.proj b s c f a) (.proj b.head h b.levels ps as f x)

  IndArgsImage E Γ b ps as
  SpineImage E Γ a x
  ──────────────────── projRecursive {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {s c j a ps as x} {h : (E.get b.head).block.IsStructure E s c}
  SpineImage E Γ (.projRecursive b s c j a) (.projRecursive b.head h b.levels ps as j x)

  IndArgsImage E Γ F.args ps as
  ∀ i, let Δ := Γ ++ (E.get F.args.head).block.inputTele F.args.levels (fun p => (ps p).denote Γ) i
    Image E (Δ.snoc ((as i).denote Δ)) (F.predicates i) (preds i)
  ∀ i, let Δ := Γ ++ (E.get F.args.head).block.inputTele F.args.levels (fun p => (ps p).denote Γ) i
    Image E (Δ.snoc ((as i).denote Δ)) (F.sections i) (sections i)
  ∀ t, Image E Γ (F.motive t) (ms t)
  ∀ t c, Image E Γ (F.minor t c) (cs t c)
  ∀ t c j,
    let C := (E.get F.args.head).block.ctors t c
    let ps' := fun p => (ps p).denote Γ
    ChoiceImage E (Γ ++ C.ordinaryFieldTele F.args.levels ps')
      ((C.recursive j){F.args.levels}.subst (Subst.liftN ps' _)) (F.choices t c j) (qs t c j)
  ∀ i, Image E Γ (is i) (is' i)
  Image E Γ a x
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {s ps as preds sections ms cs qs is is' a x}
  SpineImage E Γ (.recr F s is a)
    (.recr F.args.head s F.args.levels ps as F.predLevels preds sections ⟨F.level, ms, cs, qs⟩ is' x)

  Image E Γ α α'
  Image E Γ r r'
  Image E Γ β β'
  Image E Γ f f'
  Image E Γ h h'
  SpineImage E Γ a a'
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a α' r' β' f' h' a'}
  SpineImage E Γ (.quotLift η u v α r β f h a) (.quotLift η u v α' r' β' f' h' a')

judgement IndArgsImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → IndArgs ζ ℓ n ι →
    (Fin ι.nparams → Form E ℓ n .normal) →
    ((i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal) → Prop where

  ∀ p, Image E Γ (b.params p) (ps p)
  ∀ i, let Δ := Γ ++ (E.get b.head).block.inputTele b.levels (fun p => (ps p).denote Γ) i
    E[Δ] ⊢ ok
  ∀ i, let Δ := Γ ++ (E.get b.head).block.inputTele b.levels (fun p => (ps p).denote Γ) i
    E[Δ] ⊢ (as i).denote Δ typ
  ∀ i, let Δ := Γ ++ (E.get b.head).block.inputTele b.levels (fun p => (ps p).denote Γ) i
    Image E Δ (b.inputs i) (as i)
  ──────────────────── intro {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι} {ps as}
  IndArgsImage E Γ b ps as

judgement ChoiceImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {α : IndArity} → {d : FieldSig α} →
    RecField ζ ℓ n d → FieldElim ζ ℓ n d → Form.Choice E ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {α} {d : FieldSig α} {fd : RecField ζ ℓ n d}
  ChoiceImage E Γ fd .skip .skip

  ChoiceImage E (Γ.snoc t) fd q x
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {α} {d : FieldSig α}
    {t u} {fd : RecField ζ ℓ (n + 1) d} {q x}
  ChoiceImage E Γ (.pi t u fd) (.pi q) (.pi x)

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {α : IndArity} {t} {is : Subst ζ ℓ (α.nindices t) n}
  ChoiceImage E Γ (.leaf is) .leaf .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {α : IndArity} {i} {xs : Subst ζ ℓ (α.arity i) n}
  ChoiceImage E Γ (.input xs) .input .input

  E[Γ] ⊢ ok
  ∀ s, Image E Γ (ms s) (ms' s)
  ∀ s c, Image E Γ (cs s c) (cs' s c)
  ∀ s c j,
    let C := (E.get η).block.ctors s c
    ChoiceImage E (Γ ++ C.ordinaryFieldTele ls ps)
      ((C.recursive j){ls}.subst (ps.liftN _)) (qs s c j) (qs' s c j)
  ∀ i, ChoiceImage E (Γ ++ (E.get η).block.inputTele ls ps i) (args i) (es i) (es' i)
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {α κ : IndArity} {fields t}
    {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig α}
    {args : (i : Fin κ.nnestables) → RecField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es ms' cs' qs' es'}
  ChoiceImage E Γ (.nested η ls ps args is) (.nested ⟨u, ms, cs, qs⟩ es)
    (.nested ⟨u, ms', cs', qs'⟩ es')

end

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u : Level ℓ} {a b A : Expr ζ ℓ n} {x y : Form E ℓ n .normal} {z : Form E ℓ n .neutral}

private theorem ValueImage.notProof (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a : A) (hA : E[Γ] ⊢ A : .prop)
    (h : ValueImage E Γ a (unpack (value E Γ a)) x) : False := by
  have he : value E Γ a = ⊥ := (sound hE ha).empty (sound hE hA) (admissible hΓ)
  rw [he, unpack_bot] at h
  cases h

private theorem ValueImage.notLam {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : .forallE A B)
    (h : ValueImage E Γ a (unpack (value E Γ a)) x) : False := by
  have he := (sound hE ha).fixed (admissible hΓ)
  rw [eval_pi, project_pi] at he
  unfold value at h
  rw [← he] at h
  unfold lam at h
  split at h
  · rw [unpack_bot] at h
    cases h
  · rw [unpack_pack] at h
    cases h

theorem Image.unique (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h₁ : Image E Γ a x) (h₂ : Image E Γ a y) : x = y :=
  Image.rec
    (motive_1 := fun Γ a x _ => E[Γ] ⊢ ok → ∀ {y}, Image E Γ a y → x = y)
    (motive_2 := fun Γ a d x _ => E[Γ] ⊢ ok → ∀ {y}, ValueImage E Γ a d y → x = y)
    (motive_3 := fun Γ z x _ => E[Γ] ⊢ ok → ∀ {y}, SpineImage E Γ z y → x = y)
    (motive_4 := fun {_} Γ {_} b ps as _ => E[Γ] ⊢ ok → ∀ {qs bs},
      IndArgsImage E Γ b qs bs → ps = qs ∧ as = bs)
    (motive_5 := fun {_} Γ {_} {_} fd q x _ => ∀ {y}, ChoiceImage E Γ fd q y → x = y)
    (fun ha hA _ ih hΓ _ h₂ => by
      cases h₂ with
      | proof hb hB hp =>
        have he := (Defeq.uniqTy hE hΓ ha hb).sortEq hE hΓ hA
        rw [← name_eq (.ofDefEq .sortDF) he] at hp
        rw [ih hΓ hp]
      | lam hb hB hz => exact (hz ((Defeq.uniqTy hE hΓ hb ha).level_eq hE hΓ hB hA)).elim
      | rigid hv => exact (hv.notProof hE hΓ ha hA).elim)
    (fun ha hA hz ht _ _ ih₁ ih₂ hΓ _ h₂ => by
      cases h₂ with
      | proof hb hB => exact (hz ((Defeq.uniqTy hE hΓ ha hb).level_eq hE hΓ hA hB)).elim
      | lam hb _ _ _ hd hc =>
        have ⟨he, _, _⟩ := (Defeq.uniqTy hE hΓ ha hb).forallE_inj hE hΓ
        rw [← typeName_eq he] at hd
        obtain rfl := ih₁ hΓ hd
        rw [ih₂ (hΓ.snoc ht) hc]
      | rigid hv => exact (hv.notLam hE hΓ ha).elim)
    (fun hv ih hΓ _ h₂ => by
      cases h₂ with
      | proof ha hA => exact (hv.notProof hE hΓ ha hA).elim
      | lam ha => exact (hv.notLam hE hΓ ha).elim
      | rigid hw => exact ih hΓ hw)
    (fun _ _ h₂ => by cases h₂; rfl)
    (fun hA _ _ ih₁ ih₂ hΓ _ h₂ => by
      have .pi _ hd hc := h₂
      obtain rfl := ih₁ hΓ hd
      rw [ih₂ (hΓ.snoc hA) hc])
    (fun _ _ ihb ihi hΓ _ h₂ => by
      have .ind hb hi := h₂
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      rw [funext fun i => ihi i hΓ (hi i)])
    (fun _ _ _ ihb ihf ihr hΓ _ h₂ => by
      have .ctor hb hf hr := h₂
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      rw [funext fun f => ihf f hΓ (hf f), funext fun r => ihr r hΓ (hr r)])
    (fun _ _ ihα ihr hΓ _ h₂ => by
      have .quot hα hr := h₂
      rw [ihα hΓ hα, ihr hΓ hr])
    (fun ha hA _ _ _ ihα ihr iht hΓ _ h₂ => by
      have .quotMk hb hB hα hr ht := h₂
      rw [← typeValue_eq hE hΓ (Defeq.uniqTy hE hΓ ha hb), hA] at hB
      cases hB
      rw [ihα hΓ hα, ihr hΓ hr, iht hΓ ht])
    (fun _ ih hΓ _ h₂ => by
      have .ne h := h₂
      rw [ih hΓ h])
    (fun _ _ ih hΓ _ h₂ => by
      have .propNe _ h := h₂
      rw [ih hΓ h])
    (fun _ _ h₂ => by cases h₂; rfl)
    (fun _ _ h₂ => by cases h₂; rfl)
    (fun _ _ ihf iha hΓ _ h₂ => by
      have .app hf ha := h₂
      rw [ihf hΓ hf, iha hΓ ha])
    (fun _ _ ihb iha hΓ _ h₂ => by
      have .proj hb ha := h₂
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      rw [iha hΓ ha])
    (fun _ _ ihb iha hΓ _ h₂ => by
      have .projRecursive hb ha := h₂
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      rw [iha hΓ ha])
    (fun hb _ _ _ _ _ _ _ ihb ihp ihs ihm ihc ihq ihi iha hΓ _ h₂ => by
      have .intro _ hΔ hA _ := hb
      have .recr hb hp hs hm hc hq hi ha := h₂
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      have hw i := (hΔ i).snoc (hA i)
      rw [funext fun i => ihp i (hw i) (hp i), funext fun i => ihs i (hw i) (hs i),
        funext fun t => ihm t hΓ (hm t), funext₂ fun t c => ihc t c hΓ (hc t c),
        funext₃ fun t c j => ihq t c j (hq t c j),
        funext fun i => ihi i hΓ (hi i), iha hΓ ha])
    (fun _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha hΓ _ h₂ => by
      have .quotLift hα hr hβ hf hh ha := h₂
      rw [ihα hΓ hα, ihr hΓ hr, ihβ hΓ hβ, ihf hΓ hf, ihh hΓ hh, iha hΓ ha])
    (fun _ hΔ _ _ ihp iha hΓ _ _ h₂ => by
      have .intro hp _ _ ha := h₂
      obtain rfl := funext fun p => ihp p hΓ (hp p)
      exact ⟨rfl, funext fun i => iha i (hΔ i) (ha i)⟩)
    (fun h₂ => by cases h₂; rfl)
    (fun _ ih _ h₂ => by
      have .pi h := h₂
      exact congrArg Form.Choice.pi (ih h))
    (fun h₂ => by cases h₂; rfl)
    (fun h₂ => by cases h₂; rfl)
    (fun hΓ _ _ _ _ ihm ihc ihq ihe _ h₂ => by
      have .nested _ hm hc hq he := h₂
      rw [funext fun s => ihm s hΓ (hm s),
        funext₂ fun s c => ihc s c hΓ (hc s c),
        funext₃ fun s c j => ihq s c j (hq s c j),
        funext fun i => ihe i (he i)])
    h₁ hΓ h₂

private theorem Image.ne_value (h : Image E Γ a (.ne z)) (hp : ¬E[Γ] ⊢ a : .prop) :
    ∃ s, value E Γ a = pack (.ne s) := by
  have .rigid hv := h
  generalize e : unpack (value E Γ a) = v at hv
  cases hv with
  | ne => exact ⟨_, by simpa using congrArg pack e⟩
  | propNe ha => exact (hp ha).elim

private noncomputable def denoteIndArgs {ι : IndSig} (Γ : Ctx ζ ℓ 0 n)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal) :
    IndArgs ζ ℓ n ι :=
  let qs := fun p => (ps p).denote Γ
  ⟨η, ls, qs, fun i => (as i).denote (Γ ++ (E.get η).block.inputTele ls qs i)⟩

private theorem imageOfNeutral (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {s : Layer.Spine ζ ℓ n} (h : Reflects E Γ (valuation E Γ) a s (x.denote Γ))
    (hs : SpineImage E Γ s z) (hx : Rigid x ∨ ∃ v, x = .sort v)
    (hu : u ≠ .zero) (ht : E[Γ] ⊢ x.denote Γ : .sort u) (hi : Image E Γ (x.denote Γ) x)
    (he : E[Γ] ⊢ a ≡ b : A) : Image E Γ b (.ne z) := by
  have hv : value E Γ a =
      project E Γ (name E Γ (x.denote Γ) a) (value E Γ (x.denote Γ), pack (.ne s)) := h.eq
  apply Image.rigid
  rw [← value_eq hE hΓ he]
  rcases hx with hx | ⟨v, rfl⟩
  · suffices value E Γ a = pack (.ne s) by
      rw [this, unpack_pack]
      exact .ne hs
    cases hx with
    | ne =>
      have ⟨_, hA⟩ := hi.ne_value fun hp => hu ((Defeq.uniqTy hE hΓ ht hp).sort_inj hE hΓ)
      rw [hv, hA, project_ne]
    | quot => rw [hv, Form.denote, value, eval_eq, evaluate, project_unfold, next, unpack_pack, reflect]
    | @ind ι η s ls ps as is hn =>
      let d := denoteIndArgs Γ η ls ps as
      have e := (Defeq.ind_result (a₂ := d) ht).sort_inj hE hΓ
      rw [hv, Form.denote, value, eval_eq, evaluate, inductiveCode, project_unfold, next, unpack_pack, reflect]
      change u = (E.get η).block.level{ls} at e
      simp [indArgsName, ← e, hu, hn]
  · simp only [Form.denote] at h
    unfold value
    rw [h.sort]
    by_cases hv : v = .zero
    · subst v
      simp
      exact .propNe (he.retype hE hΓ h.typed).right hs
    simp [hv]
    exact .ne hs

private theorem lam_body {B e : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (hd : E[Γ] ⊢ A typ) (hb : E[Γ.snoc A] ⊢ e : B)
    (he : E[Γ] ⊢ .lam A e ≡ b : .forallE A B) :
    E[Γ.snoc A] ⊢ e ≡ .app b.wk (.var (Fin.last n)) : B := by
  have hv := CtxWF.varLast (hΓ.snoc hd)
  have hw := he.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_lam (Nat.le_refl n)] at hw
  have h := ((hb.wkFrom Γ #t[A] A).beta_inst hv).symm.trans (hw.app hv)
  simpa! [Expr.wk, Expr.inst_wkFrom_last] using h

private abbrev Quoted (Γ : Ctx ζ ℓ 0 n) (x : Form E ℓ n .normal) :=
  ∀ {b A}, E[Γ] ⊢ x.denote Γ ≡ b : A → Image E Γ b x

private abbrev Reflected (Γ : Ctx ζ ℓ 0 n) (z : Form E ℓ n .neutral) :=
  ∀ {A}, E[Γ] ⊢ z.denote Γ : A →
    ∃ s, SpineImage E Γ s z ∧ Reflects E Γ (valuation E Γ) (z.denote Γ) s A

private theorem IndArgsImage.ofQuoted {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Form E ℓ n .normal}
    {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ip : ∀ p, E[Γ] ⊢ ok → Quoted Γ (ps p))
    (ia : ∀ i, let Δ := Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i
      E[Δ] ⊢ ok → Quoted Δ (as i))
    (hp : ∀ p, E[Γ] ⊢ (ps p).denote Γ : (E.get η).block.paramType ls (fun p => (ps p).denote Γ) p)
    (ha : ∀ i, let Δ := Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i
      E[Δ] ⊢ (as i).denote Δ : .sort ((E.get η).block.inputLevels i){ls}) :
    IndArgsImage E Γ (indArgsName E Γ (denoteIndArgs Γ η ls ps as)) ps as := by
  have hw i := ((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ
  exact .intro (fun p => ip p hΓ (eq_name (hp p))) hw (fun i => ⟨_, ha i⟩)
    (fun i => ia i (hw i) (inputs_eq_indArgsName (a₁ := denoteIndArgs Γ η ls ps as) hE hΓ hp ha i))

private abbrev QuotedChoice {α : IndArity} {d : FieldSig α} (Γ : Ctx ζ ℓ 0 n)
    (fd : RecField ζ ℓ n d) (x : Form.Choice E ℓ n d) :=
  ∀ {fields} (F : Eliminator ζ ℓ n ⟨α, fields⟩),
    E[Γ] ⊢ ok →
    E[Γ] ⊢ fd.type F.args typ →
    ChoiceEq E Γ F F fd fd (x.denote Γ fd) (x.denote Γ fd) →
    ChoiceImage E Γ fd (choiceName E Γ F fd (x.denote Γ fd)) x

private theorem ChoiceImage.ofCtor {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {j : Fin (ι.ctors s c).nrecFields}
    {x : Form.Choice E ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F.args.params p : (E.get F.args.head).block.paramType F.args.levels F.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) :
    let Δ := Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
    let G := F.subst (Subst.wkN (ι.ctors s c).nfields)
    let fd := F.args.recField E s c j
    QuotedChoice Δ fd x →
    ChoiceEq E Δ G G fd fd (x.denote Δ fd) (x.denote Δ fd) →
    ChoiceImage E Δ fd (choiceName E Δ G fd (x.denote Δ fd)) x := by
  intro Δ G fd ih hq
  have hΔ := (((hE.entryWF F.args.head).block.ctors s c).ordinaryFieldTele hp).appendCtxWF hΓ
  have jB : Block E Γ (E.get F.args.head).block := by
    simpa [Env.Prefix.sigs] using (interpret_prefix (Δ := Γ) hE .refl).2 F.args.head
  have ht := jB.recField hE hΓ rfl rfl
    (fun p => sound hE (hp p)) (fun i => sound hE (ha i)) c j
  exact ih G hΔ ⟨_, ht.eq⟩ hq

private theorem Normal.image {k} {x : Form E ℓ n k} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ x nf) :
    Kind.rec (motive := fun k => Form E ℓ n k → Prop) (Quoted Γ) (Reflected Γ) k x := by
  induction h using Normal.rec
    (motive_2 := fun {_} Γ {_ _} fd x _ => QuotedChoice Γ fd x) with
  | @proof _ Γ p _ ht hw ih =>
    have hw : E[Γ] ⊢ witness E Γ (p.denote Γ) : p.denote Γ :=
      Classical.epsilon_spec (p := fun a => E[Γ] ⊢ a : p.denote Γ) hw
    intro b A he
    exact .proof (he.retype hE hΓ hw).right ht (ih hΓ (eq_name ht))
  | sort =>
    intro b A he
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, unpack_pack]
    exact .sort
  | forallE _ _ id ic =>
    intro b A he
    have ⟨_, _, h₁, h₂, _⟩ := he.left.forallE_ty_inv
    have e := eq_typeName ⟨_, h₁⟩
    have ec := eq_typeName ⟨_, Defeq.snocConvTy e h₂⟩
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_pi, pi, unpack_pack]
    simp only [Expr.subst_id, Subst.lift_id]
    exact .pi ⟨_, h₁⟩ (id hΓ (e.sortEq hE hΓ h₁))
      (ic (hΓ.snoc ⟨_, h₁⟩) ((e.symm.snocConvTy ec).sortEq hE (hΓ.snoc ⟨_, h₁⟩) h₂))
  | lam _ _ hu ht ha id ib =>
    intro b A he
    have ⟨_, hd, hb, e⟩ := ha.lam_inv
    have he := e.conv (he.retype hE hΓ ha)
    have ⟨_, h₁⟩ := hd
    exact .lam he.right (e.sortEq hE hΓ ht).right hu hd
      (id hΓ ((eq_typeName hd).sortEq hE hΓ h₁)) (ib (hΓ.snoc hd) (lam_body hΓ hd hb he))
  | @ind _ Γ ι η s ls ps as is _ _ _ ip ia ii =>
    intro b A he
    let d := denoteIndArgs Γ η ls ps as
    have ⟨hp, ha, hi⟩ := Defeq.ind_typed (a := d) hE hΓ he.left
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, inductiveCode, unpack_pack]
    simp only [IndArgs.subst_id, Subst.comp_id]
    exact .ind (.ofQuoted hE hΓ ip ia hp ha) (fun i => ii i hΓ (eq_name (hi i)))
  | @ctor _ Γ ι η s c ls ps as fs rs hz _ _ _ _ ip ia ifs ir =>
    intro b A he
    let d := denoteIndArgs Γ η ls ps as
    have ⟨hp, ha, hf, hr⟩ := Defeq.ctor_typed (a := d)
      hE hΓ he.left
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate]
    simp [constructorValue, hz]
    exact .ctor (.ofQuoted hE hΓ ip ia hp ha) (fun f => ifs f hΓ (eq_name (hf f)))
      (fun r => ir r hΓ (eq_name (hr r)))
  | quot _ _ iα ir =>
    intro b A he
    have ⟨hα, hr⟩ := he.left.quot_formation_inv
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, unpack_pack]
    simp only [Expr.subst_id]
    exact .quot (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr))
  | quotMk _ _ _ iα ir ia =>
    intro b A he
    have ⟨hα, hr, ha⟩ := he.left.quotMk_typed
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, unpack_pack]
    simp only [Expr.subst_id]
    refine .quotMk (he.left.quotMk_inv.conv he.right) ?_ (iα hΓ (eq_name hα))
      (ir hΓ (eq_name hr)) (ia hΓ (eq_name ha))
    rw [value, eval_eq, evaluate, unpack_pack]
    simp
  | ne _ _ hx hu ht ha ia it =>
    intro b A he
    have ⟨_, hs, hv⟩ := ia hΓ ha
    exact imageOfNeutral hE hΓ hv hs hx hu ht (it hΓ ht) he
  | var =>
    intro A ha
    exact ⟨_, .var, .var hE hΓ ha⟩
  | @const _ _ _ _ _ _ h =>
    intro A ha
    exact ⟨_, .const, (Reflects.const h ha).conv hE hΓ ha.const_inv.symm⟩
  | app _ _ iff ia =>
    intro A ha
    have ⟨_, _, hf, ht, he⟩ := ha.app_inv
    have ⟨_, hs, hv⟩ := iff hΓ hf
    exact ⟨_, .app hs (ia hΓ (eq_name ht)), (hv.app hE (admissible hΓ) ht).conv hE hΓ he.symm⟩
  | @proj _ Γ ι η s c h ls ps as f a _ _ _ hz ip ix ia =>
    intro A ha
    rw [Form.denote, h.projTerm_eq_recr] at ha
    have ⟨hp, hx, _, _, _, _, _, _, _, ht⟩ := ha.recr_typed hE hΓ
    have ⟨_, hs, hv⟩ := ia hΓ ht
    have hv := (hv.projections hE (admissible hΓ) h hz).1 f
    rw [← h.projTerm_eq_recr] at ha
    exact ⟨_, .proj (.ofQuoted hE hΓ ip ix hp hx) hs,
      hv.conv hE hΓ (Defeq.uniqTy hE hΓ hv.typed ha)⟩
  | @projRecursive _ Γ ι η s c h ls ps as j a _ _ _ hz ip ix ia =>
    intro A ha
    rw [Form.denote, Inductive.IsStructure.projRecursive] at ha
    have ⟨hp, hx, _, _, _, _, _, _, _, ht⟩ := ha.recr_typed hE hΓ
    have ⟨_, hs, hv⟩ := ia hΓ ht
    have hv := (hv.projections hE (admissible hΓ) h hz).2 j
    exact ⟨_, .projRecursive (.ofQuoted hE hΓ ip ix hp hx) hs,
      hv.conv hE hΓ (Defeq.uniqTy hE hΓ hv.typed ha)⟩
  | @recr n Γ ι η s ls ps as vs preds sections u ms cs qs is a
      _ _ _ _ _ _ _ _ _ _ _ hs ip ix iP ih im ic iq ii ia =>
    intro A ha
    let d := denoteIndArgs Γ η ls ps as
    let Δ i := (Γ ++ (E.get η).block.inputTele ls d.params i).snoc (d.inputs i)
    let F : Eliminator ζ ℓ n ι := {
      args := d
      predLevels := vs
      predicates i := (preds i).denote (Δ i)
      sections i := (sections i).denote (Δ i)
      level := u
      motive t := (ms t).denote Γ
      minor t c := (cs t c).denote Γ
      choices t c j := (qs t c j).denote
        (Γ ++ ((E.get η).block.ctors t c).ordinaryFieldTele ls d.params) (d.recField E t c j) }
    change E[Γ] ⊢ F.apply s (fun i => (is i).denote Γ) (a.denote Γ) : A at ha
    have ⟨hp, hx, hP, hh, _, hm, hc, hq, hi, ht⟩ := ha.recr_typed hE hΓ
    have hw i : E[Δ i] ⊢ ok :=
      .snoc (((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ) ⟨_, hx i⟩
    have hd (hz : (E.get η).block.level{ls} ≠ .zero) :
        ∃ z, value E Γ (a.denote Γ) = pack (.ne z) := by
      cases hs with
      | proof h => exact (hz h).elim
      | neutral =>
        apply (ia hΓ ht).ne_value
        intro he
        have eq := congrArg unpack (typeValue_eq hE hΓ (Defeq.uniqTy hE hΓ ht he))
        simp [Expr.prop, value, IndArgs.ind, eval_eq E Γ (.ind ..), eval_eq E Γ (.sort ..),
          evaluate, inductiveCode] at eq
    have hn (hz : (E.get η).block.level{ls} = .zero) :
        ¬∃ v, Matches E Γ s (indArgsName E Γ d) (indexNames E Γ d s fun i => (is i).denote Γ) v := by
      cases hs with
      | neutral h => exact (h hz).elim
      | proof _ hn => exact noMatch hE hΓ ht.regular.choose_spec hn
    exact ⟨_, .recr (.ofQuoted hE hΓ ip ix hp hx)
      (fun i => iP i (hw i) (eq_name (hP i))) (fun i => ih i (hw i) (eq_name (hh i)))
      (fun t => im t hΓ (eq_name (hm t))) (fun t c => ic t c hΓ (eq_name (hc t c)))
      (fun t c j => .ofCtor hE hΓ hp hx (iq t c j) (hq t c j))
      (fun i => ii i hΓ (eq_name (hi i))) (ia hΓ (eq_name ht)),
      (Reflects.recr ha hd hn).conv hE hΓ ha.recr_result.symm⟩
  | @quotLift _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iα ir iβ iff ih ia =>
    intro A ha
    have ⟨hα, hr, hβ, hf, hh, ht⟩ := ha.quotLift_typed (hE.eqBlock η)
    have ⟨_, hs, hv⟩ := ia hΓ ht
    refine ⟨_, ?_, (hv.quotLift ha).conv hE hΓ ha.quotLift_inv.symm⟩
    exact .quotLift (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr)) (iβ hΓ (eq_name hβ))
      (iff hΓ (eq_name hf)) (ih hΓ (eq_name hh)) hs

  | @skip _ _ _ _ fd =>
    intro fields F hΓ ht hq
    cases fd <;> exact .skip
  | @pi _ Γ _ _ t _ fd q _ ih =>
    intro fields F hΓ ht hq
    have ⟨_, ht⟩ := ht
    have ⟨_, _, hdom, hbody, _⟩ := ht.forallE_ty_inv
    cases hq with
    | pi hq =>
      exact .pi (ih (F.subst Subst.wk) (hΓ.snoc ⟨_, hdom⟩) ⟨_, hbody⟩ hq)
  | leaf =>
    intro fields F hΓ ht hq
    exact .leaf
  | input =>
    intro fields F hΓ ht hq
    exact .input
  | @nested n Γ α κ fields t η ds args ls ps is u ms cs qs es _ _ _ _ im ic iq ie =>
    intro fields' F hΓ ht hq
    let I := (E.get η).block
    let es' := fun i => (es i).denote (Γ ++ I.inputTele ls ps i) (args i)
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es' i))
      (Form.BlockElim.denote Γ I ls ps ⟨u, ms, cs, qs⟩)
    have ⟨l, ht⟩ := ht
    have ht' : E[Γ] ⊢ G.args.ind t is : .sort l := by
      simpa [G, Form.BlockElim.denote, Eliminator.ofLiftings, Eliminator.subst, IndArgs.ind,
        RecField.type] using ht
    have ⟨hp, ha, _⟩ := ht'.ind_typed hE hΓ
    have hw (i : Fin κ.nnestables) :=
      ((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ
    have ha' (i : Fin κ.nnestables) :
        E[Γ ++ I.inputTele ls ps i] ⊢ (args i).type (F.args.subst (Subst.wkN _)) typ := by
      have hi := ha i
      simp only [G, Form.BlockElim.denote, Eliminator.ofLiftings, RecField.interpret_type,
        Eliminator.subst] at hi
      exact ⟨_, hi⟩
    cases hq with
    | nested he _ hm hc hq =>
      exact .nested hΓ (fun s => im s hΓ (eq_name (hm s)))
        (fun s c => ic s c hΓ (eq_name (hc s c)))
        (fun s c j => ChoiceImage.ofCtor hE hΓ hp ha (iq s c j) (hq s c j))
        (fun i => ie i (F.subst (Subst.wkN _)) (hw i) (ha' i) (he i))

theorem Normal.denote_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x nf) (hy : E[Γ] ⊢ y nf) (he : E[Γ] ⊢ x.denote Γ ≡ y.denote Γ : A) :
    x = y :=
  Image.unique hE hΓ (hx.image hE hΓ he) (hy.image hE hΓ he.right)

end Metalean.Normalisation

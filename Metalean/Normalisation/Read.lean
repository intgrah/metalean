/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Denotation
public import Metalean.NormalForm.Normal
public import Metalean.Normalisation.World
public import Metalean.Syntax.Structure.Projection
public import Metalean.Typing.Structure

import Metalean.Meta.Judgement
import Metalean.Typing.InstLevel
import Metalean.Typing.Quot
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean.Normalisation

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {a b A B : Expr ζ ℓ n} {u v : Level ℓ}
  {k : Kind} {x : Form E ℓ n k} {d : Form E ℓ n .normal} {c : Form E ℓ (n + 1) .normal}

structure Read (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) (x : Form E ℓ n k) : Prop where
  atExt : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Extension E Γ Δ σ),
    E[Δ] ⊢ x.rename hσ.index nf ∧ Represents Δ (a.subst σ) (A.subst σ) (x.rename hσ.index)

namespace Read

theorem here (hΓ : E[Γ] ⊢ ok) (h : Read Γ a A x) :
    E[Γ] ⊢ x nf ∧ Represents Γ a A x := by
  simpa using h.atExt (.id hΓ)

theorem map (hσ : Extension E Γ Δ σ) (h : Read Γ a A x) :
    Read Δ (a.subst σ) (A.subst σ) (x.rename hσ.index) := by
  refine ⟨fun hτ => ?_⟩
  simpa using h.atExt (hσ.comp hτ)

theorem conv (ht : E[Γ] ⊢ A ≡ B typ) (ha : Read Γ a A x) : Read Γ a B x :=
  ⟨fun hσ => ⟨(ha.atExt hσ).1, (ha.atExt hσ).2.conv (ht.substitution hσ.typed)⟩⟩

theorem expand (h : E[Γ] ⊢ a ≡ b : A) (hb : Read Γ b A x) : Read Γ a A x :=
  ⟨fun hσ => ⟨(hb.atExt hσ).1, (hb.atExt hσ).2.expand (h.substitution hσ.typed)⟩⟩

theorem ne {y : Form E ℓ n .neutral}
    (hu : u ≠ .zero) (hd : Rigid d ∨ ∃ v, d = .sort v)
    (ht : Read Γ A (.sort u) d) (h : Read Γ a A y) : Read Γ a A (.ne y) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨hn, he⟩ := h.atExt hσ
  have ⟨nd, hd'⟩ := ht.atExt hσ
  have eq := hd'.sound (.id hσ.target)
  refine ⟨.ne hn nd ?_ hu eq.right (.defeqDF eq (he.sound (.id hσ.target)).right),
    ⟨fun hτ => he.sound hτ⟩⟩
  rcases hd with hd | ⟨_, rfl⟩
  · cases hd with
    | ne => exact .inl .ne
    | ind hs => exact .inl (.ind hs)
    | quot => exact .inl .quot
  exact .inr ⟨_, rfl⟩

theorem var (i : Var n) :
    Read Γ (.var i) (Γ.get i) (Form.var (E := E) i) := by
  refine ⟨fun hσ => ⟨.var, ⟨fun hτ => ?_⟩⟩⟩
  have h := (hσ.typed i).substitution hτ
  simp only [Expr.subst_id, hσ.var] at h
  rw [Expr.subst, hσ.var]
  exact h

theorem app {f : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)} {y : Form E ℓ n .neutral}
    (hf : Read Γ f (.forallE A C) y) (ha : Read Γ a A d) :
    Read Γ (.app f a) (C.inst a) (.app y d) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nfn, hf⟩ := hf.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  rw [Expr.subst] at hf
  rw [Expr.inst_subst]
  exact ⟨.app nfn na, ⟨fun hτ => (hf.sound hτ).app (ha.sound hτ)⟩⟩

theorem sort (u : Level ℓ) :
    Read Γ (.sort u) (.sort (.succ u)) (Form.sort (E := E) u) :=
  ⟨fun _ => ⟨.sort, ⟨fun _ => .sortDF⟩⟩⟩

theorem proof (hp : Read Γ A .prop d) (ha : E[Γ] ⊢ a : A) : Read Γ a A d.proof := by
  refine ⟨fun hσ => ?_⟩
  have ⟨np, hp⟩ := hp.atExt hσ
  have h := hp.sound (.id hσ.target)
  exact ⟨.proof np h.right ⟨_, .defeqDF h (ha.substitution hσ.typed)⟩,
    hp.proof (ha.substitution hσ.typed)⟩

private theorem binder {e C : Expr ζ ℓ (n + 1)} {d : Form E ℓ m .normal}
    (hσ : Extension E Γ Δ σ)
    (hd : Represents Δ (A.subst σ) (.sort u) d) (hc : Read (Γ.snoc A) e C c) :
    E[Δ.snoc (d.denote Δ)] ⊢ c.rename (Ren.lift hσ.index) nf ∧
    ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
      E[Θ.snoc (A.subst σ)] ⊢ e.subst σ.lift ≡
        (c.rename (Ren.lift hσ.index)).denote (Θ.snoc (d.denote Θ)) : C.subst σ.lift := by
  have h := hd.sound (.id hσ.target)
  refine ⟨(hc.atExt (hσ.snoc (.ofDefEq h))).1, ?_⟩
  have hb := (hc.atExt (hσ.snoc (.ofDefEq h.left))).2
  intro Θ hτ
  have hw : E[Θ.snoc (A.subst σ)] ⊢ Subst.id ⊣ Δ.snoc (A.subst σ) := by
    simpa [SubstWF] using SubstEq.lift ⟨u, h.left⟩ hτ
  have he := hd.sound hτ
  exact he.symm.snocConv (hb.sound (.snocConv (.ofDefEq he) hw))

theorem forallE {C : Expr ζ ℓ (n + 1)}
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) C (.sort v) c) :
    Read Γ (.forallE A C) (.sort (.imax u v)) (.forallE d c) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nd, hd⟩ := hd.atExt hσ
  have ⟨nc, hc⟩ := binder hσ hd hc
  refine ⟨.forallE nd nc, ⟨fun hτ => ?_⟩⟩
  have h := hd.sound hτ
  exact .forallEDF h (hc hτ) (h.snocConv (hc hτ))

theorem lam {C e : Expr ζ ℓ (n + 1)}
    (hv : v ≠ .zero) (ht : E[Γ] ⊢ .forallE A C : .sort v)
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) e C c) :
    Read Γ (.lam A e) (.forallE A C) (.lam d c) := by
  refine ⟨fun {m Δ σ} hσ => ?_⟩
  have ⟨nd, hd⟩ := hd.atExt hσ
  have ⟨nc, hc⟩ := binder hσ hd hc
  have hr := fun {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) =>
    TypeEq.lam_congr (.ofDefEq (hd.sound hτ)) (hc hτ)
  exact ⟨.lam nd nc hv (ht.substitution hσ.typed) (hr (.id hσ.target)).right, ⟨hr⟩⟩

theorem eta {C : Expr ζ ℓ (n + 1)}
    (hv : v ≠ .zero) (ht : E[Γ] ⊢ .forallE A C : .sort v)
    (ha : E[Γ] ⊢ a : .forallE A C) (hd : Read Γ A (.sort u) d)
    (hc : Read (Γ.snoc A) (.app a.wk (.var (Fin.last n))) C c) :
    Read Γ a (.forallE A C) (.lam d c) := by
  have ⟨⟨_, hA⟩, ⟨_, hC⟩⟩ := ht.forallE_inv
  have hw := ha.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  exact (lam hv ht hd hc).expand (Defeq.eta hA hC (hA.wk A) hw ha).symm

end Read

end

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ .quot} {u v : Level ℓ} {α r β f p a : Expr ζ ℓ n}
  {α' r' β' f' p' x : Form E ℓ n .normal} {y : Form E ℓ n .neutral}

theorem Read.quot (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r') :
    Read Γ (.quot η u α r) (.sort (.max .one u)) (.quot η u α' r') := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr
  exact ⟨.quot nα nr, ⟨fun hτ => .quotDF (hα.sound hτ) (hr.sound hτ)⟩⟩

theorem Read.quotMk (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r')
    (ha : Read Γ a α x) :
    Read Γ (.quotMk η u α r a) (.quot η u α r) (.quotMk η u α' r' x) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr
  exact ⟨.quotMk nα nr na, ⟨fun hτ => .quotMkDF (hα.sound hτ) (hr.sound hτ) (ha.sound hτ)⟩⟩

theorem Read.quotLift (hv : v ≠ .zero)
    (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r')
    (hβ : Read Γ β (.sort v) β') (hf : Read Γ f (.forallE α β.wk) f')
    (hp : Read Γ p (Quot.compatType (E.get η).eqHead v α r β f) p')
    (ha : Read Γ a (.quot η u α r) y) :
    Read Γ (.quotLift η u v α r β f p a) β (.quotLift η u v α' r' β' f' p' y) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  have ⟨nβ, hβ⟩ := hβ.atExt hσ
  have ⟨nfn, hf⟩ := hf.atExt hσ
  have ⟨np, hp⟩ := hp.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr hf ha
  refine ⟨.quotLift hv nα nr nβ nfn np na, ⟨fun hτ =>
    .quotLiftDF (hα.sound hτ) (hr.sound hτ) (hβ.sound hτ) (hf.sound hτ) ?_ (ha.sound hτ)⟩⟩
  have h := hp.sound hτ
  rw [Quot.compatType_subst] at h
  exact h

end

judgement ChoiceRead {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → RecField ζ ℓ n d → FieldElim ζ ℓ n d → Form.Choice E ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d}
  ChoiceRead E Γ F fd .skip .skip

  ChoiceRead E (Γ.snoc t) (F.subst Subst.wk) fd q q'
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t u} {fd : RecField ζ ℓ (n + 1) d} {q q'}
  ChoiceRead E Γ F (.pi t u fd) (.pi q) (.pi q')

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {t} {is : Subst ζ ℓ (ι.nindices t) n}
  ChoiceRead E Γ F (.leaf is) .leaf .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {i} {xs : Subst ζ ℓ (ι.arity i) n}
  ChoiceRead E Γ F (.input xs) .input .input

  (E.get η).block.RecAllowed E u
  ∀ s,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    Read Γ (ms s) (G.motiveType s E) (ms' s)
  ∀ s c,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    Read Γ (cs s c) (G.caseFnType E s c) (cs' s c)
  ∀ s c j,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    ChoiceRead E (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps)
      (G.subst (Subst.wkN _)) (G.args.recField E s c j) (qs s c j) (qs' s c j)
  ∀ i, ChoiceRead E (Γ ++ (E.get η).block.inputTele ls ps i) (F.subst (Subst.wkN _))
    (args i) (es i) (es' i)
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → RecField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es ms' cs' qs' es'}
  ChoiceRead E Γ F (.nested η ls ps args is) (.nested ⟨u, ms, cs, qs⟩ es)
    (.nested ⟨u, ms', cs', qs'⟩ es')

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {ps : Fin ι.nparams → Form E ℓ n .normal}
  {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
  {is : Subst ζ ℓ (ι.nindices s) n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
  {a : Expr ζ ℓ n} {x : Form E ℓ n .normal} {y : Form E ℓ n .neutral}

theorem Read.params (hσ : Extension E Γ Δ σ)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) (p : Fin ι.nparams) :
    E[Θ] ⊢ (b.subst σ).params p ≡ ((ps p).rename hσ.index).denote Θ :
      (E.get b.head).block.paramType b.levels (b.subst σ).params p := by
  simpa [IndArgs.subst] using ((hp p).atExt hσ).2.sound hτ

theorem Read.input (hE : EnvWF E)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hσ : Extension E Γ Δ σ) (i : Fin ι.nnestables) :
    let I := (E.get b.head).block
    let x := (as i).rename (Ren.liftN hσ.index _)
    let Ξ := I.inputTele b.levels (b.subst σ).params i
    let Ω := fun Θ => I.inputTele b.levels (fun p => ((ps p).rename hσ.index).denote Θ) i
    (E[Δ ++ Ω Δ] ⊢ x nf ∧
      ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
        E[Θ ++ Ξ] ⊢ (b.subst σ).inputs i ≡ x.denote (Θ ++ Ω Θ) : .sort (I.inputLevels i){b.levels}) ∧
    ∀ {e t : Expr ζ ℓ (n + ι.arity i + 1)} {y : Form E ℓ (n + ι.arity i + 1) .normal},
    Read ((Γ ++ I.inputTele b.levels b.params i).snoc (b.inputs i)) e t y →
    let z := y.rename (Ren.lift (Ren.liftN hσ.index _))
    E[(Δ ++ Ω Δ).snoc (x.denote (Δ ++ Ω Δ))] ⊢ z nf ∧
    ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
      E[(Θ ++ Ξ).snoc ((b.subst σ).inputs i)] ⊢ e.subst (σ.liftN _).lift ≡
        z.denote ((Θ ++ Ω Θ).snoc (x.denote (Θ ++ Ω Θ))) : t.subst (σ.liftN _).lift := by
  intro I x Ξ Ω
  have hB := (hE.entryWF b.head).block
  have hΞ' : TeleWF E (fun _ => True) Δ Ξ :=
    hB.inputTele i fun p => (Read.params hσ hp (.id hσ.target) p).left
  have hv {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :=
    hB.inputTele_congr i hτ.id_of_id (Inductive.paramSubstEq (Read.params hσ hp hτ))
  let hw := hσ.liftN ((E.get b.head).block.inputTele b.levels b.params i) (by
    rw [Inductive.inputTele_subst]
    exact hΞ'.appendCtxWF hσ.target)
  have hid : E[Δ ++ Ω Δ] ⊢ Subst.id ⊣ Δ ++
      ((E.get b.head).block.inputTele b.levels b.params i).substN σ (ι.arity i) := by
    rw [Inductive.inputTele_subst]
    exact (hv (.id hσ.target)).2
  have hΩ : TeleWF E (fun _ => True) Δ (Ω Δ) :=
    hB.inputTele i fun p => Inductive.paramType_conv hB p (Read.params hσ hp (.id hσ.target))
  let hw' := hw.conv (hΩ.appendCtxWF hσ.target) hid
  have ⟨hn, hd⟩ := (ha i).atExt hw'
  have hΩ' {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :
      E[Θ ++ Ω Θ] ⊢ Subst.id ⊣ Δ ++ Ω Δ := by
    simpa using ((hv (.id hσ.target)).1.comp (hτ.append_id hΞ')).comp (hv hτ).2
  refine ⟨⟨hn, fun hτ => ?_⟩, ?_⟩
  · simpa using! (hd.sound (hΩ' hτ)).substitution (hv hτ).1
  · intro e t y hy z
    have ⟨hn', hy'⟩ := Read.binder hw' hd hy
    refine ⟨hn', fun hτ => ?_⟩
    have he := hd.sound (hΩ' hτ)
    simpa using! (hy' (hΩ' hτ)).substitution ((hv hτ).1.snoc_id ⟨_, he.left⟩)

theorem Read.ind (hE : EnvWF E)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hi : ∀ i, Read Γ (is i) ((E.get b.head).block.indexType b.levels s b.params is i) (is' i)) :
    Read Γ (b.ind s is) (.sort (E.get b.head).block.level{b.levels}) (.ind b.head s b.levels ps as is') := by
  refine ⟨fun hσ => ⟨.ind (fun p => ((hp p).atExt hσ).1)
    (fun i => (Read.input hE hp ha hσ i).1.1) (fun i => ((hi i).atExt hσ).1),
    ⟨fun hτ => Defeq.indDF (a₁ := b.subst _) (a₂ := ⟨b.head, b.levels, _, _⟩)
      rfl rfl (Read.params hσ hp hτ)
      (fun i => (Read.input hE hp ha hσ i).1.2 hτ) (fun i => ?_)⟩⟩⟩
  simpa [IndArgs.subst] using ((hi i).atExt hσ).2.sound hτ

theorem Read.ctor (hE : EnvWF E)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    {fs' : Fin (ι.ctors s c).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s c).nrecFields → Form E ℓ n .normal}
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hf : ∀ f, Read Γ (fs f)
      (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f) (fs' f))
    (hr : ∀ j, Read Γ (rs j)
      (((E.get b.head).block.ctors s c).recursiveFieldExpr b fs j) (rs' j)) :
    Read Γ (b.ctor s c fs rs)
      (b.ind s (((E.get b.head).block.ctors s c).targetIndex b.levels b.params fs))
      (.ctor b.head s c b.levels ps as fs' rs') := by
  refine ⟨fun hσ => ⟨.ctor hz (fun p => ((hp p).atExt hσ).1)
    (fun i => (Read.input hE hp ha hσ i).1.1) (fun f => ((hf f).atExt hσ).1)
    (fun j => ((hr j).atExt hσ).1), ?_⟩⟩
  rw [IndArgs.ctor_subst, IndArgs.ind_subst, Ctor.targetIndex_tuple_subst]
  refine ⟨fun hτ => Defeq.ctor_congr (a₂ := ⟨b.head, b.levels, _, _⟩)
    hE hτ.id_of_id rfl rfl (Read.params hσ hp hτ)
    (fun i => (Read.input hE hp ha hσ i).1.2 hτ) (fun f => ?_) (fun j => ?_)⟩
  · have he := ((hf f).atExt hσ).2.sound hτ
    rw [Ctor.ordinaryFieldExpr_subst] at he
    exact he
  · have he := ((hr j).atExt hσ).2.sound hτ
    rw [Ctor.recursiveFieldExpr_subst] at he
    exact he

theorem Read.proj (h : (E.get b.head).block.IsStructure E s c) (hE : EnvWF E)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero) (f : Fin (ι.ctors s c).nfields)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hm : Read Γ a (b.ind s h.indices) y) :
    Read Γ (h.projTerm b f a) (h.projType b f a) (.proj b.head h b.levels ps as f y) := by
  refine ⟨fun {_ _ σ} hσ => ⟨.proj (fun p => ((hp p).atExt hσ).1)
    (fun i => (Read.input hE hp ha hσ i).1.1) (hm.atExt hσ).1 hz, ?_⟩⟩
  rw [h.projTerm_subst, h.projType_subst]
  refine ⟨fun hτ => h.projTerm_congr (a₁ := b.subst σ)
    hE hτ.id_of_id f rfl rfl (Read.params hσ hp hτ) (fun i => (Read.input hE hp ha hσ i).1.2 hτ) ?_⟩
  have he := (hm.atExt hσ).2.sound hτ
  rwa [IndArgs.ind_subst, h.indices_eq (Subst.comp h.indices σ)] at he

theorem Read.projRecursive (h : (E.get b.head).block.IsStructure E s c) (hE : EnvWF E)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (j : Fin (ι.ctors s c).nrecFields)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hm : Read Γ a (b.ind s h.indices) y) :
    Read Γ (h.projRecursive b j a) (h.projRecursiveType b j a) (.projRecursive b.head h b.levels ps as j y) := by
  refine ⟨fun {_ _ σ} hσ => ⟨.projRecursive (fun p => ((hp p).atExt hσ).1)
    (fun i => (Read.input hE hp ha hσ i).1.1) (hm.atExt hσ).1 hz, ?_⟩⟩
  rw [h.projRecursive_subst, h.projRecursiveType_subst]
  refine ⟨fun hτ => h.projRecursive_congr (a₁ := b.subst σ)
    hE hτ.id_of_id j rfl rfl (Read.params hσ hp hτ) (fun i => (Read.input hE hp ha hσ i).1.2 hτ) ?_⟩
  have he := (hm.atExt hσ).2.sound hτ
  rwa [IndArgs.ind_subst, h.indices_eq (Subst.comp h.indices σ)] at he

theorem Read.etaStruct (h : (E.get b.head).block.IsStructure E s c) (hE : EnvWF E)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (hp : ∀ p, Read Γ (b.params p) ((E.get b.head).block.paramType b.levels b.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}) (as i))
    (hm : E[Γ] ⊢ a : b.ind s is)
    {fs : Fin (ι.ctors s c).nfields → Form E ℓ n .normal}
    {rs : Fin (ι.ctors s c).nrecFields → Form E ℓ n .normal}
    (hf : ∀ f, Read Γ (h.projTerm b f a) (h.projType b f a) (fs f))
    (hr : ∀ j, Read Γ (h.projRecursive b j a) (h.projRecursiveType b j a) (rs j)) :
    Read Γ a (b.ind s is) (.ctor b.head s c b.levels ps as fs rs) := by
  have hc := Read.ctor
    hE hz hp ha hf hr
  have hb : Read Γ (h.rebuildTerm b a) (b.ind s is) (.ctor b.head s c b.levels ps as fs rs) := by
    rwa [(h.indices_eq is).trans (h.indices_eq _).symm]
  refine ⟨fun hσ => ?_⟩
  have ⟨hn, he⟩ := hb.atExt hσ
  rw [h.rebuildTerm_subst, IndArgs.ind_subst] at he
  have hτ := (Extension.id hσ.target).typed
  have ht := hm.substitution hσ.typed
  rw [IndArgs.ind_subst] at ht
  exact ⟨hn, he.expand (h.rebuildTerm_eta hE hτ
    (fun p => (Read.params hσ hp hτ p).left)
    (fun i => ((Read.input hE hp ha hσ i).1.2 hτ).left) ht)⟩

end Metalean.Normalisation

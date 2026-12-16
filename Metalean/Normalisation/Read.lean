/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Normal
public import Metalean.Normalisation.World
public import Metalean.Syntax.Structure.Projection
public import Metalean.Typing.Structure
import Metalean.Typing.Quot

@[expose] public section

namespace Metalean.Normalisation

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m p}
  {a b A B : Expr ζ ℓ n} {u v : Level ℓ}
  {k : Kind} {x : Form E ℓ n k} {d : Form E ℓ n .normal} {c : Form E ℓ (n + 1) .normal}

structure Read (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) (x : Form E ℓ n k) : Prop where
  atExt : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Extension E Γ Δ σ),
    E[Δ] ⊢ x.rename hσ.index nf ∧ Represents Δ (a.subst σ) (A.subst σ) (x.rename hσ.index)

namespace Read

theorem here (hΓ : E[Γ] ⊢ ok) (h : Read Γ a A x) :
    E[Γ] ⊢ x nf ∧ Represents Γ a A x := by
  simpa using h.atExt (.id hΓ)

theorem typed (hΓ : E[Γ] ⊢ ok) (ha : Read Γ a A x) : E[Γ] ⊢ a : A :=
  ((ha.here hΓ).2.sound (.id hΓ)).left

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

theorem last :
    Read (Γ.snoc A) (.var (Fin.last n)) (A.subst Subst.wk) (Form.var (E := E) (Fin.last n)) := by
  simpa [Expr.subst_wk] using var (Γ := Γ.snoc A) (E := E) (Fin.last n)

theorem app {f : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)} {y : Form E ℓ n .neutral}
    (hf : Read Γ f (.forallE A C) y) (ha : Read Γ a A d) :
    Read Γ (.app f a) (C.inst a) (.app y d) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nfn, hf⟩ := hf.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  rw [Expr.subst] at hf
  exact ⟨.app nfn na, by rw [Expr.inst_subst]; exact hf.app ha⟩

theorem sort (u : Level ℓ) :
    Read Γ (.sort u) (.sort (.succ u)) (Form.sort (E := E) u) :=
  ⟨fun _ => ⟨.sort, .sort u⟩⟩

theorem proof (hp : Read Γ A .prop d) (ha : E[Γ] ⊢ a : A) : Read Γ a A d.proof := by
  refine ⟨fun hσ => ?_⟩
  have ⟨np, hp⟩ := hp.atExt hσ
  have h := hp.sound (.id hσ.target)
  exact ⟨.proof np h.right ⟨_, .defeqDF h (ha.substitution hσ.typed)⟩,
    hp.proof (ha.substitution hσ.typed)⟩

private theorem binder {e C : Expr ζ ℓ (n + 1)}
    (ht : E[Γ] ⊢ A typ) (hσ : Extension E Γ Δ σ)
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) e C c) :
    E[Δ.snoc ((d.rename hσ.index).denote Δ)] ⊢ c.rename (Ren.lift hσ.index) nf ∧
    Represents (Δ.snoc (A.subst σ)) (e.subst σ.lift) (C.subst σ.lift)
      (c.rename (Ren.lift hσ.index)) := by
  have h := (hd.atExt hσ).2.sound (.id hσ.target)
  exact ⟨(hc.atExt (hσ.snoc ht (.ofDefEq h))).1,
    (hc.atExt (hσ.snoc ht (.ofDefEq h.left))).2⟩

theorem forallE {C : Expr ζ ℓ (n + 1)} (ht : E[Γ] ⊢ A typ)
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) C (.sort v) c) :
    Read Γ (.forallE A C) (.sort (.imax u v)) (.forallE d c) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nd, hd'⟩ := hd.atExt hσ
  have ⟨nc, hc'⟩ := binder ht hσ hd hc
  exact ⟨.forallE nd nc, .forallE hσ.target hd' hc'⟩

theorem lam {C e : Expr ζ ℓ (n + 1)}
    (hv : v ≠ .zero) (ht : E[Γ] ⊢ .forallE A C : .sort v)
    (hd : Read Γ A (.sort u) d) (hc : Read (Γ.snoc A) e C c) :
    Read Γ (.lam A e) (.forallE A C) (.lam d c) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nd, hd'⟩ := hd.atExt hσ
  have ⟨nc, hc'⟩ := binder ht.forallE_inv.1 hσ hd hc
  have hr := Represents.lam hσ.target hd' hc'
  exact ⟨.lam nd nc hv (ht.substitution hσ.typed) (hr.sound (.id hσ.target)).right, hr⟩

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

theorem Extension.last {σ : Subst ζ ℓ (n + 1) m} (hσ : Extension E (Γ.snoc A) Δ σ) :
    Read Δ (σ (Fin.last n)) (A.subst (Subst.wk.comp σ)) (Form.var (E := E) (hσ.index (Fin.last n))) := by
  have h := hσ.typed (Fin.last n)
  rw [Ctx.get_last, Expr.wk_subst, hσ.var] at h
  rw [hσ.var]
  exact (Read.var _).conv h.var_inv.symm

theorem Read.snocConv {A₁ A₂ : Expr ζ ℓ n} {e B : Expr ζ ℓ (n + 1)}
    {y : Form E ℓ (n + 1) .normal}
    (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ A₁ ≡ A₂ typ) (he : Read (Γ.snoc A₁) e B y) :
    Read (Γ.snoc A₂) e B y := by
  simpa using he.map (.snocConv hΓ h)

end

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ .quot} {u v : Level ℓ} {α r β f p a b : Expr ζ ℓ n}
  {α' r' β' f' p' x : Form E ℓ n .normal} {y : Form E ℓ n .neutral}

theorem Read.quot (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r') :
    Read Γ (.quot η u α r) (.sort (.max .one u)) (.quot η u α' r') := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr
  exact ⟨.quot nα nr, .quot hα hr⟩

theorem Read.quotMk (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r')
    (ha : Read Γ a α x) :
    Read Γ (.quotMk η u α r a) (.quot η u α r) (.quotMk η u α' r' x) := by
  refine ⟨fun hσ => ?_⟩
  have ⟨nα, hα⟩ := hα.atExt hσ
  have ⟨nr, hr⟩ := hr.atExt hσ
  have ⟨na, ha⟩ := ha.atExt hσ
  simp only [Expr.subst, Expr.wk_subst_lift] at hr
  exact ⟨.quotMk nα nr na, .quotMk hα hr ha⟩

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
  refine ⟨.quotLift hv nα nr nβ nfn np na, .quotLift hα hr hβ hf ?_ ha⟩
  simpa [Quot.compatType, Quot.eqApp, Expr.subst, Fin.fun_vecCons, Fin.fun_vecEmpty,
    Fin.const_fin_one] using hp

theorem Read.quotLift_mk (hΓ : E[Γ] ⊢ ok)
    (hα : Read Γ α (.sort u) α') (hr : Read Γ r (Quot.relType α) r')
    (hβ : Read Γ β (.sort v) β') (hf : Read Γ f (.forallE α β.wk) f')
    (hp : Read Γ p (Quot.compatType (E.get η).eqHead v α r β f) p')
    (ha : E[Γ] ⊢ a ≡ .quotMk η u α r b : .quot η u α r)
    (hb : E[Γ] ⊢ b : α) (he : E[Γ] ⊢ .app f b : β) :
    E[Γ] ⊢ .quotLift η u v α r β f p a ≡ .app f b : β := by
  have h := Defeq.quotLiftDF (hα.typed hΓ) (hr.typed hΓ) (hβ.typed hΓ)
    (hf.typed hΓ) (hp.typed hΓ) ha
  exact h.trans (.quotIota (hα.typed hΓ) (hr.typed hΓ) (hβ.typed hΓ)
    (hf.typed hΓ) (hp.typed hΓ) hb h.right he)

end

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {j : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
  {a : Expr ζ ℓ n} {x : Form E ℓ n .normal} {y : Form E ℓ n .neutral}

theorem Read.ind
    (hp : ∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (hi : ∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i)) :
    Read Γ (.ind η s ls ps is) (.sort (E.get η).block.level{ls}) (.ind η s ls ps' is') := by
  refine ⟨fun hσ => ⟨.ind (fun p => ((hp p).atExt hσ).1) (fun i => ((hi i).atExt hσ).1),
    .ind (fun p => ?_) (fun i => ?_)⟩⟩
  · simpa using ((hp p).atExt hσ).2
  · simpa using ((hi i).atExt hσ).2

theorem Read.ctor
    {fs : Fin (ι.ctors s j).nfields → Expr ζ ℓ n}
    {rs : Fin (ι.ctors s j).nrecFields → Expr ζ ℓ n}
    {fs' : Fin (ι.ctors s j).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s j).nrecFields → Form E ℓ n .normal}
    (hI : InductiveWF E (E.get η).block) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (hf : ∀ f, Read Γ (fs f)
      (((E.get η).block.ctors s j).ordinaryFieldExpr ls ps fs f) (fs' f))
    (hr : ∀ r, Read Γ (rs r)
      (((E.get η).block.ctors s j).recursiveFieldExpr η ls ps fs r) (rs' r)) :
    Read Γ (.ctor η s j ls ps fs rs)
      (.ind η s ls ps (((E.get η).block.ctors s j).targetIndex ls ps fs))
      (.ctor η s j ls ps' fs' rs') := by
  refine ⟨fun hσ => ⟨.ctor hz (fun p => ((hp p).atExt hσ).1)
    (fun f => ((hf f).atExt hσ).1) (fun r => ((hr r).atExt hσ).1), ?_⟩⟩
  simp only [Expr.subst, Ctor.targetIndex_subst]
  refine .ctor hI (fun p => ?_) (fun f => ?_) (fun r => ?_)
  · simpa using ((hp p).atExt hσ).2
  · simpa using ((hf f).atExt hσ).2
  · simpa using ((hr r).atExt hσ).2

theorem Read.proj (h : (E.get η).block.IsStructure s j) (hI : InductiveWF E (E.get η).block)
    (hz : (E.get η).block.level{ls} ≠ .zero) (f : Fin (ι.ctors s j).nfields)
    (hp : ∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (ha : Read Γ a (.ind η s ls ps h.indices) y) :
    Read Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a) (.proj η h ls ps' f y) := by
  refine ⟨fun {_ _ σ} hσ => ⟨.proj (fun p => ((hp p).atExt hσ).1) (ha.atExt hσ).1 hz, ?_⟩⟩
  simp only [Inductive.IsStructure.projTerm_subst, Inductive.IsStructure.projType_subst]
  refine .proj h hI f (fun p => ?_) ?_
  · simpa using ((hp p).atExt hσ).2
  · have e := (ha.atExt hσ).2
    rw [Expr.subst] at e
    rwa [h.indices_eq (fun i => Expr.subst σ (h.indices i))] at e

theorem Read.recr
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {ms' : Fin ι.nsorts → Form E ℓ n .normal}
    {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Form E ℓ n .normal}
    (hu : u ≠ .zero) (hl : (E.get η).block.LargeElim)
    (hp : ∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (hm : ∀ t, Read Γ (ms t) ((E.get η).block.motiveType η ls ps u t) (ms' t))
    (hc : ∀ t j, Read Γ (cs t j) ((E.get η).block.caseFnType η ls ps ms t j) (cs' t j))
    (hi : ∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i))
    (ha : Read Γ a (.ind η s ls ps is) x)
    (hs : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ} (hσ : Extension E Γ Δ σ),
      Scrutinee Δ η s ls (fun p => (ps' p).rename hσ.index)
        (fun i => (is' i).rename hσ.index) (x.rename hσ.index)) :
    Read Γ (.recr η s ls u ps ms cs is a) (Inductive.motiveResult (ms s) is a)
      (.recr η s ls u ps' ms' cs' is' x) := by
  refine ⟨fun hσ => ⟨.recr hu hl (fun p => ((hp p).atExt hσ).1) (fun t => ((hm t).atExt hσ).1)
    (fun t j => ((hc t j).atExt hσ).1) (fun i => ((hi i).atExt hσ).1) (ha.atExt hσ).1 (hs hσ),
    ?_⟩⟩
  rw [Inductive.motiveResult_subst]
  refine .recr (.inl hl) (fun p => ?_) (fun t => ?_) (fun t j => ?_) (fun i => ?_) (ha.atExt hσ).2
  · simpa using ((hp p).atExt hσ).2
  · simpa using ((hm t).atExt hσ).2
  · simpa using ((hc t j).atExt hσ).2
  · simpa using ((hi i).atExt hσ).2

theorem Read.etaStruct (h : (E.get η).block.IsStructure s j)
    (hI : InductiveWF E (E.get η).block)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (ha : E[Γ] ⊢ a : .ind η s ls ps is)
    {fs' : Fin (ι.ctors s j).nfields → Form E ℓ n .normal}
    (hf : ∀ f, Read Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a) (fs' f)) :
    Read Γ a (.ind η s ls ps is) (.ctor η s j ls ps' fs' h.recursive) := by
  obtain rfl := h.indices_eq is
  refine ⟨fun {_ _ σ} hσ => ⟨.ctor hz (fun p => ((hp p).atExt hσ).1)
    (fun f => ((hf f).atExt hσ).1) h.no_recursive.elim, ?_⟩⟩
  simp only [Expr.subst, Form.rename, h.indices_eq (fun i => Expr.subst σ (h.indices i)),
    h.recursive_eq (fun r => Form.rename hσ.index (h.recursive r))]
  refine .etaStruct h hσ.target hI (fun p => ?_) ?_ (fun f => ?_)
  · simpa using ((hp p).atExt hσ).2
  · simpa [Expr.subst, h.indices_eq (fun i => Expr.subst σ (h.indices i))]
      using ha.substitution hσ.typed
  · simpa using ((hf f).atExt hσ).2

end Metalean.Normalisation

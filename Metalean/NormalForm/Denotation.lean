/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inversion
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ Δ : Ctx ζ ℓ 0 n}
  {k : Kind} {a b A B : Expr ζ ℓ n} {u v : Level ℓ}
  {x : Form E ℓ n k} {d : Form E ℓ n .normal} {c : Form E ℓ (n + 1) .normal}

structure Represents (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) (x : Form E ℓ n k) : Prop where
  sound : ∀ {Δ : Ctx ζ ℓ 0 n}, E[Δ] ⊢ Subst.id ⊣ Γ → E[Δ] ⊢ a ≡ x.denote Δ : A

namespace Represents

theorem defeq (hΓ : E[Γ] ⊢ ok) (ha : Represents Γ a A x) (hb : Represents Γ b A x) :
    E[Γ] ⊢ a ≡ b : A :=
  (ha.sound (.id hΓ)).trans (hb.sound (.id hΓ)).symm

theorem conv (ht : E[Γ] ⊢ A ≡ B typ) (ha : Represents Γ a A x) :
    Represents Γ a B x := by
  refine ⟨fun hσ => ?_⟩
  have h := ht.substitution hσ
  simp only [Expr.subst_id] at h
  exact h.conv (ha.sound hσ)

theorem expand (h : E[Γ] ⊢ a ≡ b : A) (hb : Represents Γ b A x) :
    Represents Γ a A x := by
  refine ⟨fun hσ => ?_⟩
  have he := h.substitution hσ
  simp only [Expr.subst_id] at he
  exact he.trans (hb.sound hσ)

theorem proof (hp : Represents Γ A .prop d) (ha : E[Γ] ⊢ a : A) :
    Represents Γ a A d.proof := by
  refine ⟨fun {Δ} hσ => ?_⟩
  have he : E[Δ] ⊢ a : A := by simpa using ha.substitution hσ
  have h := hp.sound hσ
  have hw : E[Δ] ⊢ witness E Δ (d.denote Δ) : d.denote Δ :=
    Classical.epsilon_spec (p := fun t => E[Δ] ⊢ t : d.denote Δ) ⟨a, .defeqDF h he⟩
  exact .proofIrrel h.left he (.defeqDF h.symm hw)

theorem sort (u : Level ℓ) :
    Represents Γ (.sort u) (.sort (.succ u)) (Form.sort (E := E) u) :=
  ⟨fun _ => .sortDF⟩

theorem var (i : Var n) :
    Represents Γ (.var i) (Γ.get i) (Form.var (E := E) i) :=
  ⟨fun hσ => by
    have h := hσ i
    rw [Expr.subst_id] at h
    exact h⟩

theorem app {f : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)} {y : Form E ℓ n .neutral}
    (hf : Represents Γ f (.forallE A C) y) (ha : Represents Γ a A d) :
    Represents Γ (.app f a) (C.inst a) (.app y d) :=
  ⟨fun hσ => (hf.sound hσ).app (ha.sound hσ)⟩

theorem snoc (hA : E[Γ] ⊢ A typ) (hd : Represents Γ A (.sort u) d)
    (hσ : E[Δ] ⊢ Subst.id ⊣ Γ) :
    E[Δ.snoc (d.denote Δ)] ⊢ Subst.id ⊣ Γ.snoc A := by
  have h : E[Δ.snoc A] ⊢ Subst.id ⊣ Γ.snoc A := by
    simpa [SubstWF] using SubstEq.lift hA hσ
  exact fun i => (hd.sound hσ).snocConv (h i)

theorem forallE {C : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (hd : Represents Γ A (.sort u) d) (hc : Represents (Γ.snoc A) C (.sort v) c) :
    Represents Γ (.forallE A C) (.sort (.imax u v)) (.forallE d c) := by
  refine ⟨fun hσ => ?_⟩
  have h := hd.sound hσ
  have hb := hc.sound (hd.snoc ⟨u, (hd.sound (.id hΓ)).left⟩ hσ)
  exact .forallEDF h (h.symm.snocConv hb) hb

theorem lam {C e : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (hd : Represents Γ A (.sort u) d) (hc : Represents (Γ.snoc A) e C c) :
    Represents Γ (.lam A e) (.forallE A C) (.lam d c) := by
  refine ⟨fun hσ => ?_⟩
  have h := hd.sound hσ
  have hb := hc.sound (hd.snoc ⟨u, (hd.sound (.id hΓ)).left⟩ hσ)
  exact TypeEq.lam_congr (.ofDefEq h) (h.symm.snocConv hb)

theorem eta {C : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a : .forallE A C) (hd : Represents Γ A (.sort u) d)
    (hc : Represents (Γ.snoc A) (.app a.wk (.var (Fin.last n))) C c) :
    Represents Γ a (.forallE A C) (.lam d c) := by
  have ⟨_, ht⟩ := ha.regular
  have ⟨⟨_, hA⟩, ⟨_, hC⟩⟩ := ht.forallE_inv
  have hw := ha.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  exact (lam hΓ hd hc).expand (Defeq.eta hA hC (hA.wk A) hw ha).symm

section

variable {η : Head ζ .quot} {α r β f p : Expr ζ ℓ n}
  {α' r' β' f' p' : Form E ℓ n .normal}

theorem quot (hα : Represents Γ α (.sort u) α') (hr : Represents Γ r (Quot.relType α) r') :
    Represents Γ (.quot η u α r) (.sort (.max .one u)) (.quot η u α' r') :=
  ⟨fun hσ => .quotDF (hα.sound hσ) (hr.sound hσ)⟩

theorem quotMk (hα : Represents Γ α (.sort u) α') (hr : Represents Γ r (Quot.relType α) r')
    (ha : Represents Γ a α d) :
    Represents Γ (.quotMk η u α r a) (.quot η u α r) (.quotMk η u α' r' d) :=
  ⟨fun hσ => .quotMkDF (hα.sound hσ) (hr.sound hσ) (ha.sound hσ)⟩

theorem quotLift {y : Form E ℓ n .neutral}
    (hα : Represents Γ α (.sort u) α') (hr : Represents Γ r (Quot.relType α) r')
    (hβ : Represents Γ β (.sort v) β') (hf : Represents Γ f (.forallE α β.wk) f')
    (hp : Represents Γ p (Quot.compatType (E.get η).eqHead v α r β f) p')
    (ha : Represents Γ a (.quot η u α r) y) :
    Represents Γ (.quotLift η u v α r β f p a) β (.quotLift η u v α' r' β' f' p' y) :=
  ⟨fun hσ => .quotLiftDF (hα.sound hσ) (hr.sound hσ) (hβ.sound hσ) (hf.sound hσ)
    (hp.sound hσ) (ha.sound hσ)⟩

end

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}
  {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {is' : Fin (ι.nindices s) → Form E ℓ n .normal}

theorem ind
    (hp : ∀ p, Represents Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (hi : ∀ i, Represents Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i)) :
    Represents Γ (.ind η s ls ps is) (.sort (E.get η).block.level{ls}) (.ind η s ls ps' is') :=
  ⟨fun hσ => .indDF (fun p => (hp p).sound hσ) (fun i => (hi i).sound hσ)⟩

theorem ctor {j : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s j).nfields → Expr ζ ℓ n}
    {rs : Fin (ι.ctors s j).nrecFields → Expr ζ ℓ n}
    {fs' : Fin (ι.ctors s j).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s j).nrecFields → Form E ℓ n .normal}
    (hI : InductiveWF E (E.get η).block)
    (hp : ∀ p, Represents Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (hf : ∀ f, Represents Γ (fs f)
      (((E.get η).block.ctors s j).ordinaryFieldExpr ls ps fs f) (fs' f))
    (hr : ∀ r, Represents Γ (rs r)
      (((E.get η).block.ctors s j).recursiveFieldExpr η ls ps fs r) (rs' r)) :
    Represents Γ (.ctor η s j ls ps fs rs)
      (.ind η s ls ps (((E.get η).block.ctors s j).targetIndex ls ps fs))
      (.ctor η s j ls ps' fs' rs') :=
  ⟨fun hσ => .ctor_congr hI (fun p => (hp p).sound hσ) (fun f => (hf f).sound hσ)
    (fun r => (hr r).sound hσ)⟩

theorem etaStruct {j : Fin (ι.nctors s)} {fs' : Fin (ι.ctors s j).nfields → Form E ℓ n .normal}
    (h : (E.get η).block.IsStructure s j) (hΓ : E[Γ] ⊢ ok)
    (hI : InductiveWF E (E.get η).block)
    (hp : ∀ p, Represents Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (ha : E[Γ] ⊢ a : .ind η s ls ps h.indices)
    (hf : ∀ f, Represents Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a) (fs' f)) :
    Represents Γ a (.ind η s ls ps h.indices) (.ctor η s j ls ps' fs' h.recursive) := by
  have ht := fun p => ((hp p).sound (.id hΓ)).left
  have he := Defeq.etaStruct h ht ha (h.rebuildTerm_hasType hI h.indices hΓ ht ha)
  apply expand he.symm
  simp only [Inductive.IsStructure.projType_eq] at hf
  have hr := ctor (rs := h.recursive) (rs' := h.recursive) hI hp hf h.no_recursive.elim
  rw [h.indices_eq (((E.get η).block.ctors s j).targetIndex ls ps _)] at hr
  exact hr

theorem proj {j : Fin (ι.nctors s)} {y : Form E ℓ n .neutral}
    (h : (E.get η).block.IsStructure s j) (hI : InductiveWF E (E.get η).block)
    (f : Fin (ι.ctors s j).nfields)
    (hp : ∀ p, Represents Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (ha : Represents Γ a (.ind η s ls ps h.indices) y) :
    Represents Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a) (.proj η h ls ps' f y) :=
  ⟨fun hσ => h.projTerm_congr hI f (fun p => (hp p).sound hσ) (ha.sound hσ)⟩

theorem recr
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {ms' : Fin ι.nsorts → Form E ℓ n .normal}
    {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Form E ℓ n .normal}
    (hl : (E.get η).block.RecAllowed u)
    (hp : ∀ p, Represents Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p))
    (hm : ∀ t, Represents Γ (ms t) ((E.get η).block.motiveType η ls ps u t) (ms' t))
    (hc : ∀ t j, Represents Γ (cs t j) ((E.get η).block.caseFnType η ls ps ms t j) (cs' t j))
    (hi : ∀ i, Represents Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i))
    (ha : Represents Γ a (.ind η s ls ps is) d) :
    Represents Γ (.recr η s ls u ps ms cs is a) (Inductive.motiveResult (ms s) is a)
      (.recr η s ls u ps' ms' cs' is' d) :=
  ⟨fun hσ => .recr hl (fun p => (hp p).sound hσ) (fun t => (hm t).sound hσ)
    (fun t j => (hc t j).sound hσ) (fun i => (hi i).sound hσ) (ha.sound hσ)⟩

end Represents

end Metalean.Normalisation

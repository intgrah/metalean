/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Field

import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem Block.fieldType (j : Block E Δ (E.get η).block) (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ p, Judgment E Δ Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i))
    {qs : Fin ι.nparams → Expr ζ ℓ n} {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (ep : ∀ p, E[Δ] ⊢ (ps p).subst σ ≡ qs p :
      (E.get η).block.paramType ls (fun i => (ps i).subst σ) p)
    (ef : ∀ i, E[Δ] ⊢ (fs i).subst σ ≡ ts i :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls (fun p => (ps p).subst σ)
        (fun k => (fs k).subst σ) i)
    (i : Fin (ι.ctors s c).nfields) :
    let C := (E.get η).block.ctors s c
    eval E Δ (C.ordinaryFieldExpr ls ps fs i) σ ρ =
      eval E Δ (C.ordinary i).type{ls}
        (Fin.append qs fun k : Fin i.val => ts (k.castLE i.isLt.le))
        (Fin.append (fun p => eval E Δ (ps p) σ ρ)
          fun k : Fin i.val => eval E Δ (fs (k.castLE i.isLt.le)) σ ρ) := by
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have ⟨h, t⟩ := ho ls i
  let ψ := Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le)
  have v := w.comp (ψ := ψ) h.wf (Ctor.forall_ordinarySubst i.isLt.le hp
    fun k => hf (k.castLE i.isLt.le))
  unfold ψ at v
  rw [Subst.append_comp, Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] at v
  dsimp only [Ctor.ordinaryFieldExpr, Ctor.fieldType]
  rw [eval_subst, Subst.append_comp,
    Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]
  exact t.agrees (h.related v (Ctor.forall_ordinarySubst i.isLt.le ep
    fun k => ef (k.castLE i.isLt.le)))

theorem projectedFields {b₁ b₂ : IndArgs ζ ℓ n ι}
    (hE : EnvWF E) (h : (E.get b₁.head).block.Projection E s c)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {gs : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    {t : Expr ζ ℓ n} (hw : E[Δ] ⊢ ok) (hη : b₁.head = b₂.head) (hl : b₁.levels = b₂.levels)
    (hp : ∀ p, E[Δ] ⊢ b₁.params p ≡ b₂.params p :
      (E.get b₁.head).block.paramType b₁.levels b₁.params p)
    (ha : ∀ i, E[Δ ++ (E.get b₁.head).block.inputTele b₁.levels b₁.params i] ⊢
      b₁.inputs i ≡ b₂.inputs i : .sort ((E.get b₁.head).block.inputLevels i){b₁.levels})
    (ht : E[Δ] ⊢ b₁.ctor s c fs gs ≡ t : b₁.ind s h.indices) :
    let C := (E.get b₁.head).block.ctors s c
    (∀ i, E[Δ] ⊢ fs i ≡ .proj i.val t : C.ordinaryFieldExpr b₁.levels b₁.params fs i) ∧
    ∀ j, E[Δ] ⊢ gs j ≡ .proj ((ι.ctors s c).nfields + j.val) t : C.recursiveFieldExpr b₁ fs j := by
  have ⟨hp₁, ha₁, hf, hg⟩ := ht.left.ctor_typed hE hw
  have hB := (hE.entryWF b₁.head).block
  have hC := hB.ctors s c
  have e (i) := h.projTerm_ctor hE (.id hw) i hp₁ ha₁ hf hg
  constructor
  · intro i
    have q := (e i).symm.trans (h.projTerm_congr hE (.id hw) i hη hl hp ha ht)
    exact .defeqDF (hC.ordinaryFieldExpr_congr hB.params i hp₁ (fun k _ => e k)) q
  · intro j
    have r := h.projRecursive_ctor hE (.id hw) j hp₁ ha₁ hf hg
    have q := r.symm.trans (h.projRecursive_congr hE (.id hw) j hη hl hp ha ht)
    exact .defeqDF (hC.recursiveFieldExpr_congr hE (.id hw) j rfl rfl hp₁ ha₁ e) q

theorem project_record {b : IndArgs ζ ℓ n ι}
    (h : (E.get b.head).block.Projection E s c)
    (hl : (E.get b.head).block.level{b.levels}.rel)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (xs : Val ζ ℓ n ι.nparams)
    (gs : (d : Fin (ι.nctors s)) → Fin (ι.ctors s d).nrecFields → V ζ ℓ n)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    let a := indArgsName E Δ b
    let fs := fun (i : Fin (ι.ctors s c).nfields) => Expr.proj i.val t
    let ts := fun i => name E Δ (h.projType E a i t) (fs i)
    let us := fun j => name E Δ (h.projRecursiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t)
    let ys := fun (i : Fin (ι.ctors s c).nfields) =>
      (unpack (unpack x).components).field i fun z => pack (.ne (.proj i.val z))
    let zs := fun (j : Fin (ι.ctors s c).nrecFields) =>
      (unpack (unpack x).components).recField j fun z => pack (.ne (.proj ((ι.ctors s c).nfields + j.val) z))
    let vs := projectField (project E Δ) ts (fun i => .ofFun fun ws =>
      eval E Δ (((E.get b.head).block.ctors s c).ordinary i).type{b.levels}
        (Fin.append a.params fun j : Fin i.val => fs (j.castLE i.isLt.le)) (Fin.append xs ws)) ys
    project E Δ t (inductiveCode E Δ b s is (fun _ => eval E Δ) xs gs, x) =
      withFields E b.head s c (unpack x).major
        (pack (.ctor a s c ts us vs fun j => project E Δ (us j) (apps (gs c j) fs vs, zs j))) := by
  have hs : ∃ d, (E.get b.head).block.Projection E s d := ⟨c, h⟩
  obtain rfl := h.ctor_unique hs.choose
  have hs' : ∃ d, (E.get (indArgsName E Δ b).head).block.Projection E s d := hs
  have hl' : (E.get (indArgsName E Δ b).head).block.level{(indArgsName E Δ b).levels}.rel := hl
  dsimp only
  rw [project_unfold, next, inductiveCode, unpack_pack, reflect, ite_eq_left hl', dite_eq_left hs']
  rfl

variable {b : IndArgs ζ ℓ m ι}

theorem record_fixed (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : (E.get b.head).block.Projection E s c) (hl : (E.get b.head).block.level{b.levels}.rel)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ p, Judgment E Δ Γ (b.params p) (b.params p)
      ((E.get b.head).block.paramType b.levels b.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs i))
    (hg : ∀ i, Judgment E Δ Γ (gs i) (gs i)
      (((E.get b.head).block.ctors s c).recursiveFieldExpr b fs i))
    {is : Fin (ι.nindices s) → Expr ζ ℓ m}
    (ht : E[Γ] ⊢ b.ctor s c fs gs : b.ind s is) :
    let A := b.ind s is
    let a := b.ctor s c fs gs
    project E Δ (name E Δ (A.subst σ) (a.subst σ)) (eval E Δ A σ ρ, eval E Δ a σ ρ) =
      eval E Δ a σ ρ := by
  let B := b.subst σ
  let a := indArgsName E Δ B
  let C := (E.get B.head).block.ctors s c
  let fs' := Subst.comp fs σ
  let gs' := Subst.comp gs σ
  let is' := Subst.comp is σ
  let t := name E Δ (B.ind s h.indices) (B.ctor s c fs' gs')
  let ts := fun (i : Fin (ι.ctors s c).nfields) => Expr.proj i.val t
  let us := fun (r : Fin (ι.ctors s c).nrecFields) => Expr.proj ((ι.ctors s c).nfields + r.val) t
  let ps := fun p => eval E Δ (b.params p) σ ρ
  let xs := fun i => eval E Δ (fs i) σ ρ
  let ys := fun r => eval E Δ (gs r) σ ρ
  let ds := fun d r => eval E Δ (fieldFamily E b s d r) σ ρ
  have hty : (b.ind s is).subst σ = B.ind s h.indices :=
    congrArg (B.ind s) (h.indices_eq is')
  have ht' : E[Δ] ⊢ B.ctor s c fs' gs' ≡ t : B.ind s h.indices := by
    have ht₀ := w.refl.sub ht
    rw [hty, IndArgs.ctor_subst] at ht₀
    exact eq_name ht₀
  have ⟨hp', ha', _, _⟩ := ht'.left.ctor_typed hE w.target
  have ep p : E[Δ] ⊢ B.params p ≡ a.params p : (E.get B.head).block.paramType B.levels B.params p :=
    eq_name (hp' p)
  have ea := inputs_eq_indArgsName hE w.target hp' ha'
  have ⟨ef, eg⟩ := projectedFields (b₁ := B) (b₂ := a) hE h w.target rfl rfl ep ea ht'
  have hI := (hE.entryWF b.head).block
  have hC := hI.ctors s c
  have en i : name E Δ (C.ordinaryFieldExpr B.levels B.params fs' i) (fs' i) =
      name E Δ (h.projType E a i t) (ts i) :=
    name_eq (.ofDefEq (hC.ordinaryFieldExpr_congr hI.params i ep (fun k _ => ef k))) (ef i)
  have em r : name E Δ (C.recursiveFieldExpr B fs' r) (gs' r) =
      name E Δ (h.projRecursiveType E a r t) (us r) :=
    name_eq (.ofDefEq (hC.recursiveFieldExpr_congr (a₂ := a)
      hE (.id w.target) r rfl rfl ep ea ef)) (eg r)
  have hv : projectField (project E Δ) (fun i => name E Δ (h.projType E a i t) (ts i))
      (fun i => .ofFun fun ws => eval E Δ (C.ordinary i).type{B.levels}
        (Fin.append a.params fun k : Fin i.val => ts (k.castLE i.isLt.le)) (Fin.append ps ws)) xs = xs := by
    apply (projectField_eq_self_iff ..).mpr
    intro i
    have q := (hf i).fixed w
    rw [Ctor.ordinaryFieldExpr_subst, j.fieldType w hp hf ep ef i] at q
    rw [← en i]
    exact q
  have ⟨_, _, _, _, jo, _, _⟩ := j
  have ho := jo b.levels s c
  rw [Ctx.instL_append] at ho
  have hΘ : TeleJudgment E Δ Γ (C.ordinaryFieldTele b.levels b.params) :=
    ho.substN (((E.get b.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp)
  have hg' r : project E Δ (name E Δ (h.projRecursiveType E a r t) (us r)) (apps (ds c r) ts xs, ys r) =
      ys r := by
    have hfield := j.recField hE w.source rfl rfl hp ha c r
    have he := apps_fieldFamily w hΘ hf ef r hfield
    have q := (hg r).fixed w
    rw [Ctor.recursiveFieldExpr_subst, ← he] at q
    rw [← em r]
    exact q
  have hl' : (E.get B.head).block.level{B.levels}.rel := hl
  dsimp only
  rw [hty, IndArgs.ctor_subst, IndArgs.ind.eq_def b, IndArgs.ctor.eq_def b,
    eval_eq E Δ (.ind ..), eval_eq E Δ (.ctor ..), evaluate, evaluate]
  dsimp only
  rw [project_record (b := B) h hl', constructorValue, ite_eq_left hl']
  simp only [components_withFields_ctor, major_withFields_ctor, unpack_pack, Layer.field_ctor, Layer.recField_ctor]
  rw [hv]
  have en' := (funext en).symm
  have em' := (funext em).symm
  have hg'' := funext hg'
  congr 2
  exact congr(Layer.ctor a s c $en' $em' $rfl $hg'')

end Metalean

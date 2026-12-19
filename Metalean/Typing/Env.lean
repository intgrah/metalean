/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

namespace EntryWF

theorem value {entry : Entry ζ (.const .def ℓ)} :
    EntryWF E entry →
    E[.nil] ⊢ entry.defValue : entry.constType
  | «def» _ he => he

theorem type {kind : ConstKind} {entry : Entry ζ (.const kind ℓ)} :
    EntryWF E entry →
    E[.nil] ⊢ entry.constType typ
  | «axiom» ht | «opaque» _ ht | «def» ht _ => ht

theorem constType {kind : ConstKind} {ℓ' : Nat}
    {η : Head ζ (.const kind ℓ')} (h : EntryWF E (E.get η)) (ls : Fin ℓ' → Level ℓ) :
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed typ :=
  have ⟨l, ht⟩ := h.type
  ⟨l{ls}, by simpa! using (ht.instLevel ls).wkClosed⟩

theorem defValue {ℓ' : Nat} {η : Head ζ (.const .def ℓ')}
    (h : EntryWF E (E.get η)) (ls : Fin ℓ' → Level ℓ) :
    E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed :=
  (h.value.instLevel ls).wkClosed

theorem ctorType {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ n ι}
    (h : EntryWF E (E.get a₁.head)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fds₁ fds₂ : Subst ζ ℓ (ι.ctors s c).nfields n} :
    a₁.head = a₂.head →
    a₁.levels = a₂.levels →
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fds₁ f) →
    E[Γ] ⊢ a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁) ≡
      a₂.ind s (((E.get a₂.head).block.ctors s c).targetIndex a₂.levels a₂.params fds₂) :
      .sort (E.get a₁.head).block.level{a₁.levels} := by
  cases a₁ with
  | mk η₁ ls₁ ps₁ as₁ =>
    cases a₂ with
    | mk η₂ ls₂ ps₂ as₂ =>
      intro hη hl hp ha hf
      change η₁ = η₂ at hη
      change ls₁ = ls₂ at hl
      subst η₂ ls₂
      exact .indDF rfl rfl hp ha ((h.block.ctors s c).targetIndex_congr h.block.params · hp hf)

end EntryWF

theorem EnvWF.eqBlock (η : Head ζ .quot) :
    EnvWF E →
    (E.get (E.get η).eqHead).block = Eq.block := by
  intro hE
  have hη := hE.entryWF η
  generalize E.get η = entry at hη
  have .quot heq := hη
  exact heq

theorem EnvWF.block_spec {ι : IndSig} {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E₀)
    (pre : Env.Prefix E₀ E) (η : Head ζ₀ (.inductive ι)) :
    ∃ (ζ₂ : Sigs) (E₂ : Env ζ₂) (pre₂ : Env.Prefix E₂ E₀) (I : Inductive ζ₂ ι),
      ζ₂.length < ζ₀.length ∧ InductiveWF E₂ I ∧
        (E.get (η.map pre.sigs)).block = I.map (pre₂.trans pre).sigs := by
  induction hE with
  | nil => cases η
  | @snoc ζ₁ sig E₀ entry hE hentry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        have .«inductive» hi := hentry
        refine ⟨_, E₀, .step .refl, I, Nat.lt_succ_self _, hi, ?_⟩
        rw [Env.get_map, Env.Prefix.sigs_trans]
        exact Inductive.map_map (.step .refl) pre.sigs I
    | there η =>
      have ⟨ζ₂, E₂, pre₂, I, hlen, hi, hget⟩ := ih (Env.Prefix.trans (.step .refl) pre) η
      refine ⟨ζ₂, E₂, pre₂.step, I, Nat.lt_succ_of_lt hlen, hi, ?_⟩
      rw [Env.Prefix.sigs_trans, ← Head.map_map] at hget
      rw [← Env.Prefix.trans_assoc] at hget
      exact hget

theorem EnvWF.def_spec {ℓ' : Nat} {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E₀)
    (pre : Env.Prefix E₀ E) (η : Head ζ₀ (.const .def ℓ')) :
    ∃ (ζ₂ : Sigs) (E₂ : Env ζ₂) (pre₂ : Env.Prefix E₂ E₀) (t e : Expr ζ₂ ℓ' 0),
      ζ₂.length < ζ₀.length ∧ E₂[.nil] ⊢ e : t ∧
        E.get (η.map pre.sigs) = (Entry.def t e).map (pre₂.trans pre).sigs := by
  induction hE with
  | nil => cases η
  | @snoc ζ₁ sig E₀ entry hE hentry ih =>
    cases η with
    | here =>
      cases entry with
      | «def» t e =>
        have .«def» _ he := hentry
        refine ⟨_, E₀, .step .refl, t, e, Nat.lt_succ_self _, he, ?_⟩
        rw [Env.get_map, Env.Prefix.sigs_trans]
        exact Entry.map_map (.step .refl) pre.sigs (.def t e)
    | there η =>
      have ⟨ζ₂, E₂, pre₂, t, e, hlen, he, hget⟩ := ih (Env.Prefix.trans (.step .refl) pre) η
      refine ⟨ζ₂, E₂, pre₂.step, t, e, Nat.lt_succ_of_lt hlen, he, ?_⟩
      rw [Env.Prefix.sigs_trans, ← Head.map_map] at hget
      rw [← Env.Prefix.trans_assoc] at hget
      exact hget

namespace Defeq

variable {t : Expr ζ ℓ n}
variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem ind_typed {a : IndArgs ζ ℓ n ι} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ a.ind s is : t →
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) ∧
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) ∧
    ∀ i, E[Γ] ⊢ is i : (E.get a.head).block.indexType a.levels s a.params is i := by
  intro hE hΓ h
  cases a with
  | mk η ls ps as =>
    cases h.generation with
    | ind _ hη hl hp ha hi =>
      refine ⟨?_, Defeq.inputs_right hE hΓ hη hl hp ha, ?_⟩
      · intro p
        rw [← hη, ← hl]
        exact Inductive.paramType_conv (hE.entryWF _).block p hp
      · intro i
        rw [← hη, ← hl]
        exact Inductive.indexType_conv (hE.entryWF _).block i hp hi

theorem ctor_typed {a : IndArgs ζ ℓ n ι} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ a.ctor s c fds recFds : t →
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) ∧
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) ∧
    (∀ f, E[Γ] ⊢ fds f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fds f) ∧
    ∀ f, E[Γ] ⊢ recFds f : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fds f := by
  cases a with
  | mk η ls ps as =>
    intro hE hΓ h
    cases h.generation with
    | ctor _ hη hl hp ha hf hr htf htr _ =>
      refine ⟨?_, Defeq.inputs_right hE hΓ hη hl hp ha,
        fun f => .defeqDF (htf f) (hf f).right,
        fun f => .defeqDF (htr f) (hr f).right⟩
      intro p
      rw [← hη, ← hl]
      exact Inductive.paramType_conv (hE.entryWF _).block p hp

theorem proj_typed {idx : Nat} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .proj idx maj : t →
    ∃ (ι : IndSig) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (h : (E.get a.head).block.Projection E s c) (f : (ι.ctors s c).Field), f.index = idx ∧
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) ∧
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) ∧
    E[Γ] ⊢ maj : a.ind s h.indices ∧
    E[Γ] ⊢ t ≡ h.projectionType E a f maj typ := by
  intro hE hΓ h
  cases h.generation with
  | @proj _ _ ι a₁ a₂ s c f _ _ _ _ _ hc hidx ht hη hl hp ha hm hres _ =>
    refine ⟨ι, a₂, s, c, ⟨hc.toProjectible, hη ▸ hc.largeElim⟩, f, hidx, ?_,
      Defeq.inputs_right hE hΓ hη hl hp ha,
      .defeqDF (.indDF hη hl hp ha hc.no_indices.elim) hm.right, ht.trans (.ofDefEq hres)⟩
    cases a₁
    cases a₂
    intro p
    rw [← hη, ← hl]
    exact Inductive.paramType_conv (hE.entryWF _).block p hp

theorem recr_typed {F : Eliminator ζ ℓ n ι} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ F.apply s is maj : t →
    (∀ p, E[Γ] ⊢ F.args.params p : (E.get F.args.head).block.paramType F.args.levels F.args.params p) ∧
    (∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) ∧
    (∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
        (F.args.inputs i)] ⊢ F.predicates i : .sort (F.predLevels i)) ∧
    (∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
        (F.args.inputs i)] ⊢ F.sections i : F.predicates i) ∧
    (E.get F.args.head).block.RecAllowed E F.level ∧
    (∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) ∧
    (∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c) ∧
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _))
      (F.args.recField E s c j) (F.args.recField E s c j) (F.choices s c j) (F.choices s c j)) ∧
    (∀ i, E[Γ] ⊢ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) ∧
    E[Γ] ⊢ maj : F.args.ind s is := by
  intro hE hΓ h
  cases F with
  | mk a vs preds secs u ms mins qs =>
    cases a with
    | mk η ls ps as =>
      cases h.generation with
      | @recr _ _ _ F₁ F₂ _ _ _ _ _ _ _ hη hl hp ha hv hP hh hu hr hm hc hq hi hj _ =>
        have hB := (hE.entryWF F₁.args.head).block
        have hσ i := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
        have hτ i := ((hσ i).1.snoc_congr_id (hσ i).2 (ha i)).2
        refine ⟨?_, Defeq.inputs_right hE hΓ hη hl hp ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          .defeqDF (.indDF hη hl hp ha hi) hj.right⟩
        · intro p
          rw [← hη, ← hl]
          exact Inductive.paramType_conv hB p hp
        · intro i
          simpa [← hη, ← hl, ← hv] using (hP i).right.substitution (hτ i)
        · intro i
          simpa [← hη, ← hl] using (Defeq.defeqDF (hP i) (hh i).right).substitution (hτ i)
        · rw [← hη, ← hu]
          exact hr
        · exact fun s => (Inductive.motiveType_congr hB hu hη hl hp ha).conv (hm s).right
        · intro s c
          exact (Eliminator.caseFnType_congr hE hΓ s c hη hl hp
            (fun i => ⟨ha i, congrFun hv i, hP i⟩) hu hm (hq s c)).conv (hc s c).right
        · exact Eliminator.choices_right hE hΓ hη hl hp (fun i => ⟨ha i, congrFun hv i, hP i⟩) hu hm hq
        · intro i
          rw [← hη, ← hl]
          exact Inductive.indexType_conv hB i hp hi

end Defeq

end Metalean

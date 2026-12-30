/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Fast.Acceleration.Reduce
public import Metalean.Checker.Frontend.Table

import Metalean.Meta.Judgement
import Metalean.Syntax.Inductive.Recursor.Naturality
import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace Metalean.Checker

namespace Frontend.Table

open Lean

attribute [local instance] lexOrd

private theorem key_inj {a b : Name} (h : key a = key b) : a = b := by
  induction a generalizing b <;> cases b
  case str.str _ _ ih _ _ =>
    have ⟨h₁, h₂⟩ := List.cons.inj h
    exact congr(Name.str $(ih h₂) $((Prod.mk.inj h₁).2))
  case num.num _ _ ih _ _ =>
    have ⟨h₁, h₂⟩ := List.cons.inj h
    exact congr(Name.num $(ih h₂) $(Option.some.inj (Prod.mk.inj h₁).1))
  all_goals simp [key] at h ⊢

@[simp] theorem find?_empty (a : Name) : ({} : Table).find? a = none := by rfl

theorem find?_insert (t : Table) (a k : Name) (v : Binding) :
    find? (t.insert k v) a = if k = a then some v else t.find? a := by
  have h : compareLex (compareOn Name.hash) (compareOn key) k a = .eq ↔ k = a := by
    rw [compareLex_eq_eq, compareOn, compareOn, Std.compare_eq_iff_eq, Std.compare_eq_iff_eq]
    exact ⟨fun h => key_inj h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩
  simp only [← h]
  exact Std.TreeMap.getElem?_insert (t := t) (k := k) (a := a) (v := v)

end Frontend.Table

namespace Fast

section

open Acceleration

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

def FEnv.Analyzed (F : FEnv) : Prop :=
  ∀ p c, F.get? p = some c → ∀ d h, c.entry = .def d h → d.Valid F

structure FRule.Valid (s : Export.Source) (common : Nat) (r : FRule) : Prop where
  minor : r.minor < common
  spine : ∃ (b : Export.ExprRef) (args : Array Export.ExprRef),
    s.lambdas r.rhs = some (common + r.nfields, b) ∧
    s.spine b = some (.bvar (common + r.nfields - 1 - r.minor), args) ∧
    r.nfields ≤ args.size ∧ r.hypotheses = args.extract r.nfields args.size ∧
    ∀ j, j < r.nfields → ∃ x, args[j]? = some x ∧
      s.view x = some ⟨.bvar (r.nfields - 1 - j), trivial⟩

def FEnv.Fields (F : FEnv) (D : Interpretation ζ) : Prop :=
  ∀ p I, F.inductive? p = some I →
    ∃ (η : Head ζ (.inductive I.sig)) (s : Fin I.sig.nsorts)
      (π : Equiv.Perm (Fin (I.sig.nparams + I.sig.nnestables)))
      (Δ : Ctx ζ I.sig.nlevels 0 (I.sig.nparams + I.sig.nnestables))
      (Θ : Ctx ζ I.sig.nlevels (I.sig.nparams + I.sig.nnestables)
        (I.sig.nparams + I.sig.nnestables + I.sig.nindices s)),
      η.position = D.position p ∧ s.val = I.sort ∧
      D.code p I.sig.nlevels = some ((Δ ++ Θ).lam (FInductive.ind η s π)) ∧
      ∀ c : Fin (I.sig.nctors s), ∃ q decl, ∃ (τ : Frontend.FieldPerm (I.sig.ctors s c))
        (Ξ : Ctx ζ I.sig.nlevels (I.sig.nparams + I.sig.nnestables)
          (I.sig.nparams + I.sig.nnestables +
            ((I.sig.ctors s c).nfields + (I.sig.ctors s c).nposFields))),
        I.ctors[c.val]? = some q ∧ F.get? q = some decl ∧
        decl.entry = .ctor p ((I.sig.ctors s c).nfields + (I.sig.ctors s c).nposFields) ∧
        D.code q I.sig.nlevels = some ((Δ ++ Ξ).lam (FInductive.ctor η s c π τ)) ∧
        (I.hasProjections → ∀ j, D.field p j.val = some (τ j).val)

judgement Interpretation.Quotient (D : Interpretation ζ) (p : Nat) (η : Head ζ .init_quot) :
    Export.QuotKind → Prop where

  D.Declares p (.quot η (.param 0) (.var 0) (.var 1) : Expr ζ 1 2)
  ──────────────────── type
  Interpretation.Quotient D p η .type

  D.Declares p (.quotMk η (.param 0) (.var 0) (.var 1) (.var 2) : Expr ζ 1 3)
  ──────────────────── ctor
  Interpretation.Quotient D p η .ctor

  D.Declares p (.quotLift η (.param 0) (.param 1) (.var 0) (.var 1)
    (.var 2) (.var 3) (.var 4) (.var 5) : Expr ζ 2 6)
  ──────────────────── lift
  Interpretation.Quotient D p η .lift

  D.Declares p (.quotInd η (.param 0) (.var 0) (.var 1)
    (.var 2) (.var 3) (.var 4) : Expr ζ 1 5)
  ──────────────────── ind
  Interpretation.Quotient D p η .ind

def FEnv.Quotients (F : FEnv) (D : Interpretation ζ) : Prop :=
  ∀ p c, F.get? p = some c → ∀ k, c.entry = .quot k →
    ∃ η : Head ζ .init_quot, η.position = D.position p ∧ D.Quotient p η k

def FRecursor.term (R : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) :
    Expr ζ ℓ (n + ι.nindices s + 1) :=
  (R.subst ((Metalean.Subst.wkN (ι.nindices s)).comp Metalean.Subst.wk)).apply s
    (Expr.boundVars n (ι.nindices s) 1) (.var (Fin.last _))

def FRule.Denotes (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (r : FRecursor)
    (R : Eliminator ζ r.levelParams.length r.common ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (τ : Frontend.FieldPerm (ι.ctors s c)) (rule : FRule) : Prop :=
  ∃ (hm : rule.minor < r.common)
    (hs : Fin rule.hypotheses.size → Expr ζ r.levelParams.length
      (r.common + ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))),
    (∀ j, F.Reads D r.levelParams rule.hypotheses[j] (hs j)) ∧
    ∀ ⦃ζ' : Sigs⦄ ⦃E' : Env ζ'⦄ (pre : E.Prefix E'), E' ⊢ ok →
    ∀ {ℓ n : Nat} (ls : Param r.levelParams.length → Level ℓ)
      (args : Metalean.Subst ζ' ℓ r.common n) (is : Metalean.Subst ζ' ℓ (ι.nindices s) n)
      (a : IndArgs ζ' ℓ n ι)
      (fields : Metalean.Subst ζ' ℓ ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) n),
      let (fs, xs) := Frontend.splitPermuted τ fields
      let ih := fun j => ((hs j).map pre.sigs){ls}.subst (Fin.append args fields)
      Step E' ((((R.map pre.sigs){ls}).subst args).apply s is (a.ctor s c fs xs))
        ((args ⟨rule.minor, hm⟩).appList (List.ofFn fields ++ List.ofFn ih))

def FRecursor.Denotes (r : FRecursor) (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (p : Nat) : Prop :=
  ∃ (ι : IndSig) (s : Fin ι.nsorts) (R : Eliminator ζ r.levelParams.length r.common ι),
    r.numIndices = ι.nindices s ∧ (r.k → ι.isK) ∧ D.Declares p (FRecursor.term R s) ∧
    ∀ rule ∈ r.rules, rule.Valid F.source r.common ∧ ∃ q I decl, ∃ (k : Fin (ι.nctors s))
      (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))) (τ : Frontend.FieldPerm (ι.ctors s k)),
      F.inductive? q = some I ∧ I.ctors[k.val]? = some rule.ctor ∧
      F.get? rule.ctor = some decl ∧ decl.entry = .ctor q rule.nfields ∧
      rule.nfields = (ι.ctors s k).nfields + (ι.ctors s k).nposFields ∧
      D.Declares rule.ctor (FInductive.ctor R.args.head s k π τ) ∧
      rule.Denotes F D E r R s k τ

def FEnv.Recursors (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  ∀ p c, F.get? p = some c → ∀ i, c.entry = .recr i → ∀ r, F.recursors[i]? = some r →
    r.Denotes F D E p

end

section

structure FEnv.Valid {ζ : Sigs} (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop where
  wf : D.WF F E
  inductives : F.Inductives D
  naturals : F.Naturals
  accelerates : F.Accelerates D E
  offsets : F.Offsets D E
  analyzed : F.Analyzed
  fields : F.Fields D
  quotients : F.Quotients D
  recursors : F.Recursors D E

variable {ζ₁ ζ₂ : Sigs} {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
  {F G : FEnv} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {pre : ζ₁ ≤ ζ₂}

theorem FEnv.Analyzed.mono (h : F.Analyzed) (hf : G.Extends F)
    (old : ∀ p c, G.get? p = some c → ∀ d hints, c.entry = .def d hints → F.get? p = some c) :
    G.Analyzed :=
  fun p c hc d hints hd => (h p c (old p c hc d hints hd) d hints hd).mono hf

theorem FRule.Valid.mono {s₁ s₂ : Export.Source} {common : Nat} {r : FRule}
    (h : r.Valid s₁ common) (hs : s₂.Extends s₁) : r.Valid s₂ common := by
  have ⟨b, args, hb, ha, hn, hh, hf⟩ := h.spine
  refine ⟨h.minor, b, args, hs.lambdas hb, hs.spine ha, hn, hh, ?_⟩
  intro j hj
  have ⟨x, hx, hv⟩ := hf j hj
  exact ⟨x, hx, hs.view hv⟩

@[simp] theorem FRecursor.term_map {ι : IndSig} {ℓ n : Nat} (pre : ζ₁ ≤ ζ₂)
    (R : Eliminator ζ₁ ℓ n ι) (s : Fin ι.nsorts) :
    (term R s).map pre = term (R.map pre) s := by
  simp [term]
  rfl

theorem FEnv.Fields.map (h : F.Fields D₁) (hd : D₂.Extends pre D₁) (hf : G.Extends F)
    (old : ∀ p I, G.inductive? p = some I → F.inductive? p = some I) :
    G.Fields D₂ := by
  intro p I hi
  have ⟨η, s, π, Δ, Θ, hp, hs, hc, hh⟩ := h p I (old p I hi)
  refine ⟨η.map pre, s, π, Δ.map pre, Θ.map pre,
    hp.trans (hd.position _ _ _ hc).symm, hs, ?_, ?_⟩
  · simpa using hd.code _ _ _ hc
  intro c
  have ⟨q, decl, τ, Ξ, hq, hg, he, hc, hτ⟩ := hh c
  refine ⟨q, decl, τ, Ξ.map pre, hq, hf.get _ _ hg, he, ?_,
    fun hp j => hd.field _ _ _ (hτ hp j)⟩
  simpa using hd.code _ _ _ hc

theorem Interpretation.Quotient.position_map {p : Nat} {η : Head ζ₁ .init_quot}
    {k : Export.QuotKind} (h : D₁.Quotient p η k) (hd : D₂.Extends pre D₁) :
    (η.map pre).position = D₂.position p ↔ η.position = D₁.position p := by
  cases h with
  | type h | ctor h | lift h | ind h =>
    have ⟨_, he⟩ := h
    rw [hd.position _ _ _ he]
    rfl

theorem FEnv.Quotients.map (h : F.Quotients D₁) (hd : D₂.Extends pre D₁)
    (old : ∀ p c, G.get? p = some c → ∀ k, c.entry = .quot k → F.get? p = some c) :
    G.Quotients D₂ := by
  intro p c hc k hk
  have ⟨η, hp, hh⟩ := h p c (old p c hc k hk) k hk
  refine ⟨η.map pre, (hh.position_map hd).mpr hp, ?_⟩
  cases hh with
  | type h => exact .type (h.map hd)
  | ctor h => exact .ctor (h.map hd)
  | lift h => exact .lift (h.map hd)
  | ind h => exact .ind (h.map hd)

theorem FRule.Denotes.map {ι : IndSig} {r : FRecursor}
    {R : Eliminator ζ₁ r.levelParams.length r.common ι} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {τ : Frontend.FieldPerm (ι.ctors s c)} {rule : FRule}
    (h : rule.Denotes F D₁ E₁ r R s c τ) (hp : E₁.Prefix E₂)
    (hd : D₂.Extends hp.sigs D₁) (hf : G.Extends F) :
    rule.Denotes G D₂ E₂ r (R.map hp.sigs) s c τ := by
  have ⟨hm, hs, hh, he⟩ := h
  refine ⟨hm, fun j => (hs j).map hp.sigs, fun j =>
    (hh j).map_mono hd hf.source hf.lookup, ?_⟩
  intro ζ' E' pre hE ℓ n ls args is a fields
  simpa +unfoldPartialApp [Eliminator.map, IndArgs.map, Metalean.Subst.map] using
    he (hp.trans pre) hE ls args is a fields

theorem FEnv.Recursors.map_entry {p i : Nat} {c : FConst} {r : FRecursor}
    (h : F.Recursors D₁ E₁) (hv : D₁.Valid F E₁)
    (hp : E₁.Prefix E₂) (hd : D₂.Extends hp.sigs D₁) (hf : G.Extends F)
    (hc : F.get? p = some c) (hi : c.entry = .recr i) (hr : G.recursors[i]? = some r) :
    r.Denotes G D₂ E₂ p := by
  have ⟨_, _, _, _, _, _, _, he⟩ := hv.entries p c hc
  rw [hi] at he
  cases he with
  | recr hr' _ _ _ =>
    obtain rfl := Option.some.inj ((hf.recursors _ _ hr').symm.trans hr)
    have ⟨ι, s, R, hn, hk, hc, hh⟩ := h p c hc i hi _ hr'
    refine ⟨ι, s, R.map hp.sigs, hn, hk, by simpa using hc.map hd, ?_⟩
    intro rule hmem
    have ⟨hv, q, I, decl, k, π, τ, hi, hq, hg, he, hn, hc, hr⟩ := hh rule hmem
    exact ⟨hv.mono hf.source, q, I, decl, k, π, τ, hf.inductive? hi, hq, hf.get _ _ hg,
      he, hn, by simpa using hc.map hd, hr.map hp hd hf⟩

theorem FEnv.Recursors.map (h : F.Recursors D₁ E₁) (hv : D₁.Valid F E₁)
    (hp : E₁.Prefix E₂) (hd : D₂.Extends hp.sigs D₁) (hf : G.Extends F)
    (old : ∀ p c, G.get? p = some c → ∀ i, c.entry = .recr i → F.get? p = some c) :
    G.Recursors D₂ E₂ :=
  fun p c hg i hi _ hr => h.map_entry hv hp hd hf (old p c hg i hi) hi hr

end

section

variable {ζ ζ' : Sigs} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {F G : FEnv} {E : Env ζ} {E' : Env ζ'} {c : FConst} {p : Nat}

theorem FEnv.Valid.empty (source : Export.Source) (names : Std.HashMap Lean.Name Nat) :
    Valid { source, names } ⟨fun _ _ => none, id, fun _ _ => none, fun _ => none⟩ .nil := by
  have he (p c) (hp : FEnv.get? { source, names } p = some c) : False := by
    simpa using PArray.lt_size_of_getElem? hp
  refine ⟨⟨.nil, ⟨fun _ _ h => (he _ _ h).elim, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,
    ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩⟩,
    fun _ _ _ h => (he _ _ h).elim, ⟨(fun _ h => nomatch h), rfl⟩,
    ?_, (fun _ h => nomatch h), fun _ _ h => (he _ _ h).elim, ?_,
    fun _ _ h => (he _ _ h).elim, fun _ _ h => (he _ _ h).elim⟩
  · intro p op h
    simp at h
  intro p I h
  have ⟨_, hp, _⟩ := Option.bind_eq_some_iff.mp h
  exact (he _ _ hp).elim

theorem FEnv.Valid.mono (h : F.Valid D E) (hf : G.Extends F)
    (he : G.decls = F.decls) (hi : G.families = F.families)
    (ht : ∀ p c I, F.get? p = some c → F.inductive? p = some I →
      G.table.find? c.name = F.table.find? c.name)
    (hn : G.Naturals) (ha : G.Accelerates D E) (ho : G.Offsets D E) : G.Valid D E := by
  cases G
  cases he
  cases hi
  have hd := Interpretation.Extends.refl D
  exact ⟨⟨h.wf.env, h.wf.valid.mono hf (fun _ _ => id), h.wf.supported.mono hf⟩,
    h.inductives.map hd (fun p c I hc hi => ⟨hc, hi, ht p c I hc hi⟩), hn, ha, ho,
    h.analyzed.mono hf (fun _ _ hc _ _ _ => hc), h.fields, h.quotients,
    h.recursors.map h.wf.valid .refl hd hf (fun _ _ hc _ _ => hc)⟩

theorem FEnv.Valid.update {source : Export.Source} {names : Std.HashMap Lean.Name Nat}
    {table : Frontend.Table} (h : F.Valid D E) (hs : source.Extends F.source)
    (hn : ∀ (name : Lean.Name) p, F.names[name]? = some p → names[name]? = some p)
    (ht : ∀ p c I, F.get? p = some c → F.inductive? p = some I →
      table.find? c.name = F.table.find? c.name) :
    Valid { F with source, names, table } D E := by
  have hf : FEnv.Extends { F with source, names, table } F :=
    ⟨hs, hn, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
  have hd := Interpretation.Extends.refl D
  exact h.mono hf rfl rfl ht (h.naturals.mono hf rfl rfl)
    (h.accelerates.map hf .refl hd h.wf.valid rfl) (h.offsets.map hf .refl hd h.wf.valid rfl)

theorem Interpretation.Valid.inductive?_of_get? {I : FInductive} (h : D.Valid F E)
    (hf : G.Extends F) (hc : F.get? p = some c) (hi : G.inductive? p = some I) :
    F.inductive? p = some I := by
  simp only [FEnv.inductive?, hf.get _ _ hc, hc, Option.bind_eq_bind, Option.bind_some] at hi ⊢
  split at hi
  · next i he =>
    have ⟨_, _, _, _, _, _, _, hd⟩ := h.entries p c hc
    rw [he] at hd
    cases hd with
    | «inductive» hy _ _ _ _ _ _ _ _ _ _ =>
      obtain rfl := Option.some.inj ((hf.families _ _ hy).symm.trans hi)
      exact hy
  cases hi

theorem FEnv.Valid.extend (h : F.Valid D E) (pre : E.Prefix E') (hd : D'.Extends pre.sigs D)
    (hf : G.Extends F) (hw : D'.WF G E') (ht : G.table = F.table)
    (hn : G.nat = F.nat) (hs : G.succ = F.succ) (hac : G.accel = F.accel) (had : G.add = F.add)
    (hnew : ∀ p c, G.get? p = some c → F.get? p = some c ∨
      (∀ i, c.entry ≠ .inductive i) ∧
      (∀ d hints, c.entry = .def d hints → d.Valid G) ∧
      (∀ k, c.entry = .quot k → ∃ η, η.position = D'.position p ∧ D'.Quotient p η k) ∧
      ∀ i, c.entry = .recr i → ∀ r, G.recursors[i]? = some r → r.Denotes G D' E' p) :
    G.Valid D' E' := by
  have old (p c I) (hc : G.get? p = some c) (hi : G.inductive? p = some I) :
      F.get? p = some c ∧ F.inductive? p = some I := by
    rcases hnew p c hc with ho | ⟨hn, _⟩
    · exact ⟨ho, h.wf.valid.inductive?_of_get? hf ho hi⟩
    simp [inductive?, hc] at hi
  refine ⟨hw, h.inductives.map hd (fun p c I hc hi =>
    have ⟨ho, hi⟩ := old p c I hc hi
    ⟨ho, hi, by rw [ht]⟩), h.naturals.mono hf hn hs,
    h.accelerates.map hf pre hd h.wf.valid hac, h.offsets.map hf pre hd h.wf.valid had,
    ?_, h.fields.map hd hf ?_, ?_, ?_⟩
  · intro p c hc d hints he
    rcases hnew p c hc with ho | ⟨_, ha, _⟩
    · exact (h.analyzed _ _ ho _ _ he).mono hf
    exact ha d hints he
  · intro p I hi
    have ⟨_, hc, _⟩ := Option.bind_eq_some_iff.mp hi
    exact (old _ _ _ hc hi).2
  · intro p c hc k he
    rcases hnew p c hc with ho | ⟨_, _, hq, _⟩
    · exact h.quotients.map hd (G := F) (fun _ _ hx _ _ => hx) p c ho k he
    exact hq k he
  intro p c hc i he r hr
  rcases hnew p c hc with ho | ⟨_, _, _, hs⟩
  · exact h.recursors.map_entry h.wf.valid pre hd hf ho he hr
  exact hs i he r hr

theorem FEnv.Valid.push (h : F.Valid D E) (hp : F.push c = some G) (pre : E.Prefix E')
    (hd : D'.Extends pre.sigs D) (hw : D'.WF G E')
    (hi : ∀ i, c.entry ≠ .inductive i)
    (hr : ∀ i, c.entry ≠ .recr i)
    (ha : ∀ d hints, c.entry = .def d hints → d.Valid F)
    (hq : ∀ k, c.entry = .quot k → ∃ η, η.position = D'.position F.decls.size ∧
      D'.Quotient F.decls.size η k) :
    G.Valid D' E' := by
  have hf := FEnv.Extends.push hp
  rcases push_eq_some_iff.mp hp with ⟨_, rfl⟩
  refine h.extend pre hd hf hw rfl rfl rfl rfl rfl ?_
  intro p a hg
  rcases (get?_push hp).mp hg with hx | ⟨rfl, rfl⟩
  · exact .inl hx
  exact .inr ⟨hi, fun d hints he => (ha d hints he).mono hf, hq, fun i he => (hr i he).elim⟩

theorem FEnv.Valid.insertQuot {k : Export.QuotKind} (h : F.Valid D E)
    (hc : F.get? p = some c) (he : c.entry = .quot k) (pos : Nat) :
    Valid { F with table := F.table.insert c.name (.quot pos k) } D E := by
  apply h.update (.refl _) (fun _ _ => id)
  intro q a I ha hi
  have hne : c.name ≠ a.name := by
    intro hn
    have hl := (h.wf.valid.entries p c hc).1
    rw [hn, (h.wf.valid.entries q a ha).1] at hl
    cases hl
    cases ha.symm.trans hc
    simp [inductive?, hc, he] at hi
  exact (Frontend.Table.find?_insert _ _ _ _).trans (ite_eq_right hne)

end

section

variable {ζ ζ' : Sigs} {D : Interpretation ζ} {F G : FEnv} {κ : Type}

theorem Interpretation.Supported.bindMany (h : D.Supported F) (he : G.Extends F)
    (pre : ζ ≤ ζ') (key : κ → Nat) (η : κ → (sig : Sig) × Head ζ' sig) (ℓ : κ → Nat)
    (code : ∀ i, Expr ζ' (ℓ i) 0) (hi : Function.Injective key)
    (hf : ∀ i, F.decls.size ≤ key i)
    (hc : ∀ i, ∃ c, G.get? (key i) = some c ∧ c.nlevels = ℓ i) :
    ∃ D' : Interpretation ζ', D'.Extends pre D ∧ D'.Supported G ∧ D'.field = D.field ∧
      ∀ i, D'.code (key i) (ℓ i) = some (code i) ∧ D'.position (key i) = (η i).2.position ∧
        ∀ name, G.lookup name = some (key i) → D'.head name = some (η i) := by
  let index := Function.partialInv key
  have hinv : Function.IsPartialInv key index := hi.isPartialInv
  let D' : Interpretation ζ' := {
    code p n :=
      match index p with
      | some i => if hn : ℓ i = n then some (hn ▸ code i) else none
      | none => (D.code p n).map (·.map pre)
    position p := (index p).elim (D.position p) fun i => (η i).2.position
    field := D.field
    head name :=
      match G.lookup name >>= index with
      | some i => some (η i)
      | none => (D.head name).map fun ⟨s, μ⟩ => ⟨s, μ.map pre⟩ }
  have hne {p : Nat} {c : FConst} (hx : F.get? p = some c) : index p = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro i hi
    obtain rfl := (hinv i p).mp hi
    exact Nat.not_lt_of_le (hf i) (PArray.lt_size_of_getElem? hx)
  refine ⟨D', ?_, ?_, rfl, ?_⟩
  · constructor
    · intro p n x hx
      have ⟨_, hg, _⟩ := h.code _ _ _ hx
      simp [D', hne hg, hx]
    · intro p n x hx
      have ⟨_, hg, _⟩ := h.code _ _ _ hx
      simp [D', hne hg]
    · exact fun _ _ _ => id
    intro name k μ hn
    have ⟨p, hp⟩ := h.head _ _ hn
    have ⟨_, _, hg, _⟩ := FEnv.lookup_eq_some_iff.mp hp
    simp [D', he.lookup _ _ hp, hne hg, hn]
  · have hs := h.mono he
    refine ⟨?_, ?_, hs.field⟩
    · intro p n x hx
      dsimp only [D'] at hx
      split at hx
      · next i hk =>
        obtain rfl := (hinv _ _).mp hk
        split at hx
        · subst n
          exact hc i
        cases hx
      have ⟨_, hg, _⟩ := Option.map_eq_some_iff.mp hx
      exact hs.code _ _ _ hg
    intro name x hx
    dsimp only [D'] at hx
    split at hx
    · next hk =>
      have ⟨_, hp, _⟩ := Option.bind_eq_some_iff.mp hk
      exact ⟨_, hp⟩
    have ⟨_, hg, _⟩ := Option.map_eq_some_iff.mp hx
    exact hs.head _ _ hg
  intro i
  have hk := hinv.eq i
  exact ⟨by simp [D', hk], by simp [D', hk], fun _ h => by simp [D', h, hk]⟩

end

variable {ζ : Sigs} {sig : Sig} {D : Interpretation ζ} {E : Env ζ}
  {F G : FEnv} {c : FConst} {e t : Expr ζ c.nlevels 0}

theorem Interpretation.WF.bind (hw : D.WF F E) (η : Head ζ sig) (hp : F.push c = some G)
    (ht : F.Reads D c.levelParams c.type t) (he : E[.nil] ⊢ e : t) :
    ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧ D'.position F.decls.size = η.position ∧
      D'.code F.decls.size c.nlevels = some e ∧
      (FEntry.Denotes G D' E F.decls.size c.levelParams e t c.entry → D'.WF G E) := by
  have hf := FEnv.Extends.push hp
  have ⟨D', hd, hs, _, hb⟩ := hw.supported.bindMany hf le_rfl
    (fun _ : Unit => F.decls.size) (fun _ => ⟨_, η⟩) (fun _ => c.nlevels) (fun _ => e)
    (fun _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => ⟨c, (FEnv.get?_push hp).mpr (.inr ⟨rfl, rfl⟩), rfl⟩)
  have ⟨hc, hpos, hh⟩ := hb ()
  refine ⟨D', hd, hpos, hc, fun ha =>
    ⟨hw.env, ⟨?_, hw.valid.map_covers hf hd⟩, hs⟩⟩
  intro p a hg
  rcases (FEnv.get?_push hp).mp hg with hx | ⟨rfl, rfl⟩
  · exact hw.valid.map_entry .refl hf hd hx
  have hl := FEnv.lookup_push hp
  refine ⟨hl, ?_, e, t, hc, ?_, he, ha⟩
  · rw [hpos, Sigs.lookup_position]
    exact hh _ hl
  rw [← Expr.map_refl t]
  exact ht.map_mono hd hf.source hf.lookup

end Fast

end Metalean.Checker

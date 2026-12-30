/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Uniform
public import Metalean.Checker.Export.Parser
public import Metalean.Checker.Fast.Declaration.Environment

import Metalean.Typing.Context
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

section

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ .init_quot}

namespace Quotient

def params : Ctx ζ 1 0 2 :=
  #t[.sort (.param 0), Quot.relType (.var 0)]

def ctor : Ctx ζ 1 0 3 :=
  params.snoc (.var 0)

def lift (E : Env ζ) (η : Head ζ .init_quot) : Ctx ζ 2 0 6 :=
  #t[.sort (.param 0), Quot.relType (.var 0), .sort (.param 1),
    .forallE (.var 0) (.var 2),
    Quot.compatType (E.get η).eqHead (.param 1) (.var 0) (.var 1) (.var 2) (.var 3),
    .quot η (.param 0) (.var 0) (.var 1)]

def ind (η : Head ζ .init_quot) : Ctx ζ 1 0 5 :=
  #t[.sort (.param 0), Quot.relType (.var 0),
    Quot.motiveType η (.param 0) (.var 0) (.var 1),
    Quot.minorType η (.param 0) (.var 0) (.var 1) (.var 2),
    .quot η (.param 0) (.var 0) (.var 1)]

theorem type_typed (h : E[params] ⊢ ok) :
    E[params] ⊢ .quot η (.param 0) (.var 0) (.var 1) : .sort (.max .one (.param 0)) :=
  .quotDF (h.var 0) (h.var 1)

theorem ctor_typed (h : E[ctor] ⊢ ok) :
    E[ctor] ⊢ .quotMk η (.param 0) (.var 0) (.var 1) (.var 2) :
      .quot η (.param 0) (.var 0) (.var 1) :=
  .quotMkDF (h.var 0) (h.var 1) (h.var 2)

theorem lift_typed (h : E[lift E η] ⊢ ok) :
    E[lift E η] ⊢ .quotLift η (.param 0) (.param 1) (.var 0) (.var 1)
      (.var 2) (.var 3) (.var 4) (.var 5) : .var 2 := by
  refine .quotLiftDF (h.var 0) (h.var 1) (h.var 2) (h.var 3) ?_ (h.var 5)
  have ht : E[lift E η] ⊢ .var 4 :
      (Quot.compatType (E.get η).eqHead (.param 1)
        (.var 0) (.var 1) (.var 2) (.var 3)).wkN 2 := h.var 4
  rw [Expr.wkN_eq_subst, Quot.compatType_subst] at ht
  exact ht

theorem ind_typed (h : E[ind η] ⊢ ok) :
    E[ind η] ⊢ .quotInd η (.param 0) (.var 0) (.var 1)
      (.var 2) (.var 3) (.var 4) : .app (.var 2) (.var 4) :=
  .quotIndDF (h.var 0) (h.var 1) (h.var 2) (h.var 3) (h.var 4)
    (.app (h.var 2) (h.var 4))

open Export.Tables

variable {D : Interpretation ζ} {F : FEnv} {lps : List Lean.Name} {u : Lean.Name}
  {k : Param lps.length} {p : Nat}

theorem binders {e : EExpr} {t : Expr ζ lps.length 2}
    (hu : readLevelExpr lps (.param u) = some (.param k))
    (hb : F.GeneratesUniform D E lps e t) :
    F.GeneratesUniform D E lps (quotBinders u e)
      (.forallE (.sort (.param k)) (.forallE (Quot.relType (.var 0)) t)) :=
  .forallE (.sort ⟨_, hu, rfl⟩) (.forallE
    (.forallE (.bvar 0 rfl) (.forallE (.bvar 0 rfl) (.sort ⟨.zero, rfl, rfl⟩))) hb)

theorem app (hE : E ⊢ ok) (hp : F.lookup ``Quot = some p)
    (hc : D.Declares p (.quot η (.param 0) (.var 0) (.var 1) : Expr ζ 1 2))
    (hu : readLevelExpr lps (.param u) = some (.param k)) (n : Nat) :
    F.GeneratesUniform D E lps (quotApp u n)
      (.quot η (.param k) (.var 0) (.var 1) : Expr ζ lps.length (n + 2)) := by
  refine FEnv.GeneratesUniform.const (ls := [.param u])
    (us := fun _ => .param k) (xs := ![.bvar (n + 1), .bvar n])
    (ys := ![.var 0, .var 1]) hE hp hc rfl ?_ ?_
  · exact Fin.forall_fin_one.mpr ⟨_, rfl, _, hu, rfl⟩
  refine Fin.forall_fin_two.mpr ⟨.bvar 0 ?_, .bvar 1 ?_⟩
  · simp
  simp [Nat.one_add]

private theorem firstLevel :
    readLevelExpr (u :: lps) (.param u) = some (.param 0) := by
  simp [readLevelExpr, List.finIdxOf?_cons]

theorem type_generated {e : EExpr} (he : quotType .type [u] = some e) :
    F.GeneratesUniform D E [u] e (params.pi (.sort (.max .one (.param 0)))) := by
  cases he
  refine binders firstLevel (.sort ⟨.max (.succ .zero) (.param 0), ?_, rfl⟩)
  simp [readLevelExpr, List.finIdxOf?_cons]

variable (hE : E ⊢ ok) (hp : F.lookup ``Quot = some p)
  (hc : D.Declares p (.quot η (.param 0) (.var 0) (.var 1) : Expr ζ 1 2))

include hE hp hc

theorem ctor_generated {e : EExpr} (he : quotType .ctor [u] = some e) :
    F.GeneratesUniform D E [u] e (ctor.pi (.quot η (.param 0) (.var 0) (.var 1))) := by
  cases he
  exact binders firstLevel (.forallE (.bvar 0 rfl) (app hE hp hc firstLevel 1))

theorem ind_generated {e : EExpr} (he : quotType .ind [u] = some e)
    {q : Nat} (hq : F.lookup ``Quot.mk = some q)
    (hm : D.Declares q (.quotMk η (.param 0) (.var 0) (.var 1) (.var 2) : Expr ζ 1 3)) :
    F.GeneratesUniform D E [u] e ((ind η).pi (.app (.var 2) (.var 4))) := by
  cases he
  refine binders firstLevel (.forallE
    (.forallE (app hE hp hc firstLevel 0) (.sort ⟨.zero, rfl, rfl⟩))
    (.forallE (.forallE (.bvar 0 rfl) (.app (.bvar 2 rfl) ?_))
      (.forallE (app hE hp hc firstLevel 2) (.app (.bvar 2 rfl) (.bvar 4 rfl)))))
  refine FEnv.GeneratesUniform.const (lps := [u]) (ls := [.param u]) (us := fun _ => .param 0)
    (xs := ![.bvar 3, .bvar 2, .bvar 0]) (ys := ![.var 0, .var 1, .var 3]) hE hq hm rfl ?_ ?_
  · exact Fin.forall_fin_one.mpr ⟨_, rfl, _, firstLevel, rfl⟩
  exact Fin.forall_fin_succ.mpr ⟨.bvar 0 rfl,
    Fin.forall_fin_two.mpr ⟨.bvar 1 rfl, .bvar 3 rfl⟩⟩

theorem lift_generated {v : Lean.Name} {e : EExpr} (he : quotType .lift [u, v] = some e)
    {q : Nat} (hq : F.lookup ``Eq = some q)
    (hm : D.Declares q (Quot.eqApp (E.get η).eqHead (.param 0)
      (.var 0) (.var 1) (.var 2) : Expr ζ 1 3)) :
    F.GeneratesUniform D E [u, v] e ((lift E η).pi (.var 2)) := by
  rw [quotType] at he
  have ⟨_, hn, he⟩ := Option.bind_eq_some_iff.mp he
  cases he
  have hn : u ≠ v := by simpa using hn
  have hv : readLevelExpr [u, v] (.param v) = some (.param 1) := by
    simp [readLevelExpr, List.finIdxOf?_cons, hn]
  refine binders firstLevel (.forallE (.sort ⟨_, hv, rfl⟩)
    (.forallE (.forallE (.bvar 0 rfl) (.bvar 2 rfl))
      (.forallE (.forallE (.bvar 0 rfl) (.forallE (.bvar 0 rfl)
        (.forallE (.app (.app (.bvar 1 rfl) (.bvar 4 rfl)) (.bvar 5 rfl)) ?_)))
        (.forallE (app hE hp hc firstLevel 3) (.bvar 2 rfl)))))
  have h := FEnv.GeneratesUniform.const (lps := [u, v]) (ls := [.param v]) (m := 7)
    (us := fun _ => .param 1)
    (xs := ![.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)])
    (ys := ![.var 2, .app (.var 3) (.var 4), .app (.var 3) (.var 5)]) hE hq hm rfl
    (Fin.forall_fin_one.mpr ⟨_, rfl, _, hv, rfl⟩)
    (Fin.forall_fin_succ.mpr ⟨.bvar 2 rfl, Fin.forall_fin_two.mpr
      ⟨.app (.bvar 3 rfl) (.bvar 4 rfl), .app (.bvar 3 rfl) (.bvar 5 rfl)⟩⟩)
  convert h using 1
  · rfl
  simp! [Quot.eqApp, Fin.fun_vecCons, Fin.const_fin_one, funext_iff]

end Quotient

end

section

def checkEqShape (B : Frontend.Block) : Bool := Id.run do
  let [u] := B.levelParams | return false
  let [.sort (.param v), .bvar 0] := B.params | return false
  let some sort := B.sorts[0]? | return false
  let [.bvar 1] := sort.indices | return false
  let .zero := sort.level | return false
  let some ctor := sort.ctors[0]? | return false
  let [.bvar 0] := ctor.indices | return false
  return u == v

variable {ζ ζ' : Sigs} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {E : Env ζ} {E' : Env ζ'} {F G : FEnv}

def FEnv.DeclaresEq (F : FEnv) (D : Interpretation ζ) (η : Head ζ (.inductive Eq.sig)) : Prop :=
  ∃ p, F.lookup ``Eq = some p ∧
    D.Declares p (Quot.eqApp η (.param 0) (.var 0) (.var 1) (.var 2) : Expr ζ 1 3)

structure Quotient.Declared (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (p : Nat) (η : Head ζ .init_quot) : Prop where
  eq : F.DeclaresEq D (E.get η).eqHead
  type : F.lookup ``Quot = some p
  code : D.Declares p (.quot η (.param 0) (.var 0) (.var 1) : Expr ζ 1 2)

judgement FEnv.Registered (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (name : Lean.Name) : Frontend.Binding → Prop where

  ∃ n, ∃ (S : Frontend.Declaration n) (η : Head ζ (.inductive S.sig)) (i : Fin n),
    B = S.block ∧ s = i.val ∧ name = (S.sorts i).name ∧ F.DeclaresBlock D E pos S η
  name = ``Eq → s = 0 → B.sig = Eq.sig → checkEqShape B →
    ∃ η, F.DeclaresEq D η ∧ (E.get η).block = Eq.block
  ──────────────────── ind {pos s} {B : Frontend.Block}
  FEnv.Registered F D E name (.ind pos s B)

  Quotient.Declared F D E p η
  ──────────────────── type {p η}
  FEnv.Registered F D E name (.quot p .type)

  Quotient.Declared F D E p η
  F.lookup ``Quot.mk = some q
  D.Declares q (.quotMk η (.param 0) (.var 0) (.var 1) (.var 2) : Expr ζ 1 3)
  ──────────────────── ctor {p q η}
  FEnv.Registered F D E name (.quot p .ctor)

  ──────────────────── lift {p}
  FEnv.Registered F D E name (.quot p .lift)

  ──────────────────── elim {p}
  FEnv.Registered F D E name (.quot p .ind)

def FEnv.Registrations (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  ∀ name b, F.table.find? name = some b → F.Registered D E name b

theorem FEnv.Registrations.declaration {p : Nat} {I : FInductive}
    (hr : F.Registrations D E) (h : F.Valid D E) (hi : F.inductive? p = some I) :
    ∃ η, F.DeclaresBlock D E I.block I.shape η ∧ F.Resolves D p η := by
  have ⟨c, hc, _⟩ := Option.bind_eq_some_iff.mp hi
  have ⟨B, _, _, ht, _⟩ := h.inductives _ _ _ hc hi
  have .ind hb _ := hr _ _ ht
  have ⟨_, S, η, i, _, _, hn, hd⟩ := hb
  have ⟨cs, hname, hf, hp, hfamily, _⟩ := hd.sorts i
  rw [← hn, (h.wf.valid.entries _ _ hc).1] at hname
  have he := Option.some.inj hname
  rw [← he, hi] at hf
  have ⟨_, _, _, _, _, ⟨_, ht⟩, _⟩ := hfamily
  have hi' : I = FInductive.ofSort I.block S i cs := Option.some.inj hf
  generalize I.block = start at hi'
  subst I
  rw [← he] at hp ht
  exact ⟨η, hd, _, _, hi, rfl, hp, ht⟩

theorem FEnv.DeclaresEq.map {η : Head ζ (.inductive Eq.sig)} (h : F.DeclaresEq D η)
    {pre : ζ ≤ ζ'} (hd : D'.Extends pre D) (hf : G.Extends F) :
    G.DeclaresEq D' (η.map pre) := by
  have ⟨p, hp, he⟩ := h
  refine ⟨p, hf.lookup _ _ hp, ?_⟩
  convert he.map hd using 1
  simp! [Quot.eqApp, Fin.fun_vecCons, Fin.const_fin_one, funext_iff]

theorem Quotient.Declared.map {p : Nat} {η : Head ζ .init_quot} (h : Declared F D E p η)
    (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) (hf : G.Extends F) :
    Declared G D' E' p (η.map pre.sigs) := by
  refine ⟨?_, hf.lookup _ _ h.type, h.code.map hd⟩
  rw [Env.get_map pre, Entry.eqHead_map]
  exact h.eq.map hd hf

theorem FEnv.Registered.map {name : Lean.Name} {b : Frontend.Binding}
    (h : F.Registered D E name b) (pre : E.Prefix E')
    (hd : D'.Extends pre.sigs D) (hf : G.Extends F) :
    G.Registered D' E' name b := by
  cases h with
  | ind hb h =>
    have ⟨n, S, η, i, hb, hs, hn, hdcl⟩ := hb
    refine .ind ⟨n, S, _, i, hb, hs, hn, hdcl.map pre hd hf⟩ fun hn hs hι hc => ?_
    have ⟨η, he, hb⟩ := h hn hs hι hc
    exact ⟨_, he.map hd hf, by simp [Env.get_map pre, hb]⟩
  | type h => exact .type (h.map pre hd hf)
  | ctor h hl hc => exact .ctor (h.map pre hd hf) (hf.lookup _ _ hl) (hc.map hd)
  | lift => exact .lift
  | elim => exact .elim

theorem FEnv.Registrations.map (h : F.Registrations D E) (pre : E.Prefix E')
    (hd : D'.Extends pre.sigs D) (hf : G.Extends F) (ht : G.table = F.table) :
    G.Registrations D' E' := by
  intro name b hb
  rw [ht] at hb
  exact (h name b hb).map pre hd hf

theorem FEnv.Extends.refl (F : FEnv) : F.Extends F :=
  ⟨.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩

theorem FEnv.Extends.table {table : Frontend.Table} (hf : G.Extends F) :
    Extends { G with table } F :=
  ⟨hf.source, hf.names, hf.get, hf.families, hf.recursors⟩

theorem FEnv.Registrations.insert {name : Lean.Name} {b : Frontend.Binding}
    (h : F.Registrations D E) (hb : F.Registered D E name b) :
    Registrations { F with table := F.table.insert name b } D E := by
  intro n a ha
  refine FEnv.Registered.map ?_ .refl (.refl D) (FEnv.Extends.refl F).table
  rw [Frontend.Table.find?_insert] at ha
  split at ha
  · subst n
    cases ha
    exact hb
  exact h n a ha

end

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {F G : FEnv} {c : FConst} {k : Export.QuotKind} {p : Nat}

theorem FEnv.Valid.addQuot (h : F.Valid D E) (hr : F.Registrations D E)
    (hp : F.push c = some G) (he : c.entry = .quot k) (pos : Nat)
    (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) (hw : D'.WF G E')
    {η : Head ζ' .init_quot} (hη : η.position = D'.position F.decls.size)
    (hq : D'.Quotient F.decls.size η k) (hr' : G.Registered D' E' c.name (.quot pos k)) :
    let H := { G with table := F.table.insert c.name (.quot pos k) }
    H.Valid D' E' ∧ H.Registrations D' E' := by
  have hG := h.push hp pre hd hw (by simp [he]) (by simp [he])
    (fun _ _ h => by simp [he] at h) (by
      intro k' hk
      cases he.symm.trans hk
      exact ⟨η, hη, hq⟩)
  rcases FEnv.push_eq_some_iff.mp hp with ⟨_, rfl⟩
  exact ⟨hG.insertQuot ((FEnv.get?_push hp).mpr (.inr ⟨rfl, rfl⟩)) he pos,
    (hr.map pre hd (.push hp) rfl).insert hr'⟩

theorem FEnv.Valid.initQuot (h : F.Valid D E) (hr : F.Registrations D E)
    {u name : Lean.Name} {i : Export.ExprRef} {η : Head ζ (.inductive Eq.sig)}
    (hp : F.push ⟨name, [u], i, .quot .type⟩ = some G) (hn : name = ``Quot)
    (hη : F.DeclaresEq D η) (he : (E.get η).block = Eq.block)
    {b : EExpr} (hb : Export.Tables.quotType .type [u] = some b)
    {t : Expr ζ [u].length 0} (ht : F.Reads D [u] i t) (hu : E[.nil] ⊢ t typ)
    (hg : ∀ v, F.Generates D [u] b v → t = v) :
    let H := { G with table := F.table.insert name (.quot F.decls.size .type) }
    ∃ D' : Interpretation (ζ.snoc .init_quot), D'.Extends (.step .refl) D ∧
      H.Valid D' (E.snoc (.init_quot η)) ∧ H.Registrations D' (E.snoc (.init_quot η)) := by
  subst name
  let c : FConst := ⟨``Quot, [u], i, .quot .type⟩
  let μ : Head (ζ.snoc .init_quot) .init_quot := .here
  let e := Quotient.params.lam (.quot μ (.param 0) (.var 0) (.var 1))
  let D' := D.push (sig := .init_quot) F.decls.size c e
  have hd : D'.Extends (.step .refl) D := .push h.wf.supported hp
  have pre : E.Prefix (E.snoc (.init_quot η)) := .step .refl
  have ht' : (E.snoc (.init_quot η))[.nil] ⊢ e : t.map pre.sigs := by
    have ⟨v, hv, _⟩ := (Quotient.type_generated (F := F) (D := D) (E := E) hb).step
    have ⟨_, hu⟩ := hu
    rw [hg _ hv] at hu ⊢
    exact (Quotient.type_generated (F := G) (D := D') (E := E.snoc (.init_quot η)) hb).step.typed
      (fun _ h => (hv.map hd (.push hp)).unique h) ⟨_, hu.map pre⟩ (Quotient.type_typed (η := μ))
  have hw : D'.WF G (E.snoc (.init_quot η)) :=
    ⟨h.wf.env.snoc (.quot he), h.wf.valid.push h.wf.supported hp ht ht'
      (.quot (η := μ) (by simp [Interpretation.push, μ, Head.here])), h.wf.supported.push hp⟩
  have hc : D'.Declares F.decls.size (.quot μ (.param 0) (.var 0) (.var 1) :
      Expr (ζ.snoc .init_quot) 1 2) :=
    ⟨Quotient.params, by simp [D', Interpretation.push, c, e, FConst.nlevels]⟩
  refine ⟨D', hd, h.addQuot hr hp rfl _ pre hd hw (η := μ) ?_ (.type hc)
    (.type ⟨?_, FEnv.lookup_push hp, hc⟩)⟩
  · simp [D', Interpretation.push, μ, Head.here]
  rw [show μ = Head.here from rfl, Env.get_here]
  exact hη.map hd (.push hp)

theorem FEnv.Valid.bindQuot {η : Head ζ .init_quot} {n : Nat}
    {Γ : Ctx ζ c.nlevels 0 n} {v : Expr ζ c.nlevels n} {t : Expr ζ c.nlevels 0}
    (h : F.Valid D E) (hr : F.Registrations D E)
    (hp : F.push c = some G) (he : c.entry = .quot k)
    (ht : F.Reads D c.levelParams c.type t) (hv : E[.nil] ⊢ Γ.lam v : t)
    (hq : ∀ D' : Interpretation ζ, D'.Declares F.decls.size v → D'.Quotient F.decls.size η k)
    (ha : ∀ D' : Interpretation ζ, D'.Extends le_rfl D → D'.Declares F.decls.size v →
      G.Registered D' E c.name (.quot p k)) :
    let H := { G with table := F.table.insert c.name (.quot p k) }
    ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧ H.Valid D' E ∧ H.Registrations D' E := by
  have ⟨D', hd, hm, he', hw⟩ := h.wf.bind η hp ht hv
  have hc : D'.Declares F.decls.size v := ⟨Γ, he'⟩
  have hw := hw (by rw [he]; exact .quot hm)
  exact ⟨D', hd, h.addQuot hr hp he p .refl hd hw hm.symm (hq _ hc) (ha _ hd hc)⟩

theorem FEnv.Registrations.quot (h : F.Registrations D E)
    (hp : F.table.quotPrerequisite .ctor = some p) :
    ∃ η, Quotient.Declared F D E p η := by
  rw [Frontend.Table.quotPrerequisite] at hp
  split at hp
  · next q hb =>
      cases hp
      have .type he := h _ _ hb
      exact ⟨_, he⟩
  cases hp

theorem FEnv.Registrations.quotMk (h : F.Registrations D E)
    (hp : F.table.quotPrerequisite .lift = some p) :
    ∃ η q, Quotient.Declared F D E p η ∧ F.lookup ``Quot.mk = some q ∧
      D.Declares q (.quotMk η (.param 0) (.var 0) (.var 1) (.var 2) : Expr ζ 1 3) := by
  rw [Frontend.Table.quotPrerequisite] at hp
  split at hp
  · next q hb =>
      cases hp
      have .ctor h₁ h₂ h₃ := h _ _ hb
      exact ⟨_, _, h₁, h₂, h₃⟩
  cases hp

theorem quotType_levels {lps : List Lean.Name} {b : EExpr}
    (h : Export.Tables.quotType k lps = some b) :
    if k = .lift then ∃ u v, lps = [u, v] else ∃ u, lps = [u] := by
  unfold Export.Tables.quotType at h
  split at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, rfl⟩
  cases h

theorem FEnv.Valid.quot {lps : List Lean.Name} {i : Export.ExprRef} {name : Lean.Name}
    (h : F.Valid D E) (hr : F.Registrations D E) (hn : name = k.name)
    (hpos : (if k == .type then some F.decls.size else F.table.quotPrerequisite k) = some p)
    {b : EExpr} (hb : Export.Tables.quotType k lps = some b)
    (hp : F.push ⟨name, lps, i, .quot k⟩ = some G)
    (hinit : k = .type → ∃ η, F.DeclaresEq D η ∧ (E.get η).block = Eq.block)
    {t : Expr ζ lps.length 0} (ht : F.Reads D lps i t) (hu : E[.nil] ⊢ t typ)
    (hg : ∀ v, F.Generates D lps b v → t = v) :
    let H := { G with table := F.table.insert name (.quot p k) }
    ∃ (ζ' : Sigs) (E' : Env ζ') (D' : Interpretation ζ') (pre : E.Prefix E'),
      D'.Extends pre.sigs D ∧ H.Valid D' E' ∧ H.Registrations D' E' := by
  have hl := quotType_levels hb
  subst name
  cases k with
  | type =>
    obtain ⟨u, rfl⟩ : ∃ u, lps = [u] := hl
    have ⟨η, hη, he⟩ := hinit rfl
    change some F.decls.size = some p at hpos
    cases hpos
    have ⟨D', hd, hv⟩ := h.initQuot hr hp rfl hη he hb ht hu hg
    exact ⟨_, _, D', .step .refl, hd, hv⟩
  | ctor =>
    obtain ⟨u, rfl⟩ : ∃ u, lps = [u] := hl
    have ⟨η, hq⟩ := hr.quot hpos
    have hv := (Quotient.ctor_generated h.wf.env hq.type hq.code hb).step.typed hg hu
      Quotient.ctor_typed
    have ⟨D', hd, hv⟩ := h.bindQuot (η := η) (p := p) hr hp rfl ht hv
      (fun _ hv => .ctor hv)
      (fun _ hd hv => .ctor (hq.map .refl hd (.push hp)) (FEnv.lookup_push hp) hv)
    exact ⟨_, E, D', .refl, hd, hv⟩
  | lift =>
    obtain ⟨u, v, rfl⟩ : ∃ u v, lps = [u, v] := hl
    have ⟨η, _, hq, _, _⟩ := hr.quotMk hpos
    have ⟨_, hl, he⟩ := hq.eq
    have hv := (Quotient.lift_generated h.wf.env hq.type hq.code hb hl he).step.typed hg hu
      Quotient.lift_typed
    have ⟨D', hd, hv⟩ := h.bindQuot (η := η) (p := p) hr hp rfl ht hv
      (fun _ hv => .lift hv) (fun _ _ _ => .lift)
    exact ⟨_, E, D', .refl, hd, hv⟩
  | ind =>
    obtain ⟨u, rfl⟩ : ∃ u, lps = [u] := hl
    have ⟨η, _, hq, hl, he⟩ := hr.quotMk hpos
    have hv := (Quotient.ind_generated h.wf.env hq.type hq.code hb hl he).step.typed hg hu
      Quotient.ind_typed
    have ⟨D', hd, hv⟩ := h.bindQuot (η := η) (p := p) hr hp rfl ht hv
      (fun _ hv => .ind hv) (fun _ _ _ => .elim)
    exact ⟨_, E, D', .refl, hd, hv⟩

end Metalean.Checker.Fast

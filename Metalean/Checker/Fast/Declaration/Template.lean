/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Interpretation
public import Metalean.Checker.Fast.Translation.Generated
public import Metalean.Checker.Fast.Translation.Import

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Declaration FieldShape Scope paramScope fieldScope)

theorem FEnv.Generates.unique {ζ : Sigs} {F : FEnv} {D : Interpretation ζ}
    {lps : List Lean.Name} {n : Nat} {e : EExpr} {t u : Expr ζ lps.length n}
    (h : F.Generates D lps e t) (hu : F.Generates D lps e u) : t = u := by
  induction h with
  | @const _ _ _ _ _ us hn hc hl =>
    cases hu with
    | @const _ _ _ _ _ vs hn' hc' hl' =>
      cases hn.symm.trans hn'
      cases hc.symm.trans hc'
      cases show us = vs from funext fun i => Option.some.inj ((hl i).symm.trans (hl' i))
      rfl
  | _ =>
    cases hu
    grind only

variable {ζ ζ' : Sigs} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {F G : FEnv} {lps : List Lean.Name} {n m : Nat}

def reorder (ρ : Scope n) (e : EExpr) : EExpr :=
  e.rename fun j => ((ρ j).map (fun i => n - 1 - i.val)).getD n

namespace Template

def parameter (S : Declaration m) (i : Fin S.sig.nparams) : Option EExpr := do
  let π ← S.order.perm (S.sig.nparams + S.sig.nnestables)
  let p := π.symm (i.castAdd _)
  return reorder (paramScope S.order p.val i.val) (← S.params[p.val]?)

def binder (ρ : Scope n) (rev : List EExpr) (j : Fin rev.length) : EExpr :=
  reorder (ρ.pushN j.val) (rev.reverse[j.val]'(by simp))

def input (S : Declaration m) (i : Fin S.sig.nnestables) (j : Fin (S.sig.arity i)) : EExpr :=
  binder (paramScope S.order S.inputs[i].leanPos S.sig.nparams) S.inputs[i].bindersRev j

def index (S : Declaration m) (s : Fin m) (i : Fin (S.sig.nindices s)) : EExpr :=
  binder (paramScope S.order S.params.length S.sig.nparams) (S.sorts s).indicesRev i

def shape (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s)) : Frontend.CtorShape :=
  (S.sorts s).shapes[c.val]'c.isLt

def scope (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s)) (leanPos k : Nat) :
    Scope (S.sig.nparams + k) :=
  fieldScope S.order (shape S s c).decl.order S.sig.nparams leanPos _

def ordinary (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s))
    (f : Fin (S.sig.ctors s c).nfields) : EExpr :=
  let b := (shape S s c).ords[f.val]'f.isLt
  reorder (scope S s c b.leanPos f.val) b.type

def positive (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s))
    (f : Fin (S.sig.ctors s c).nposFields) :
    Scope (S.sig.nparams + (S.sig.ctors s c).nfields) :=
  let b := (shape S s c).posFields[f.val]'f.isLt
  scope S s c b.leanPos _

def target (S : Declaration m) (s : Fin m) (c : Fin (S.sig.nctors s)) : List EExpr :=
  let χ := S.sig.ctors s c
  let ρ := scope S s c (χ.nfields + χ.nposFields) χ.nfields
  (shape S s c).decl.indices.map (reorder ρ)

end Template

def ReadsLevel (lps : List Lean.Name) (e : ELevel) (u : Level lps.length) : Prop :=
  ∃ v, readLevelExpr lps e = some v ∧ ⟦v⟧ = u

def FEnv.GeneratesArgs (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (xs : List EExpr) (es : Fin m → Expr ζ lps.length n) : Prop :=
  xs.length = m ∧ ∀ j, ∃ x, xs[j.val]? = some x ∧ F.Generates D lps x (es j)

theorem FEnv.GeneratesArgs.repr {k : Nat} {xs : List EExpr} {es : Fin k → Expr ζ lps.length n}
    (h : F.GeneratesArgs D lps xs es) :
    ∃ ys : Fin k → EExpr, xs = List.ofFn ys ∧ ∀ i, F.Generates D lps (ys i) (es i) := by
  rcases h with ⟨rfl, h⟩
  refine ⟨_, List.ofFn_getElem.symm, ?_⟩
  intro i
  simpa using h i

def FEnv.Resolves (F : FEnv) (D : Interpretation ζ) (p : Nat) {κ : IndSig}
    (η : Head ζ (.inductive κ)) : Prop :=
  ∃ I t, F.inductive? p = some I ∧ I.sig = κ ∧ D.position p = η.position ∧
    D.code p κ.nlevels = some t

theorem FEnv.Resolves.unique {ι κ : IndSig} {η : Head ζ (.inductive ι)} {μ : Head ζ (.inductive κ)}
    {p : Nat} (h : F.Resolves D p η) (h' : F.Resolves D p μ) :
    ι = κ ∧ HEq η μ := by
  have ⟨_, _, _, _, he, _⟩ := h
  have ⟨_, _, _, _, he', _⟩ := h'
  have heq := Sigs.lookup_position η
  rw [← he, he', Sigs.lookup_position] at heq
  cases heq
  exact ⟨rfl, HEq.rfl⟩

judgement FEnv.Describes (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    {α : IndArity} : {n : Nat} → Scope n → (d : FieldShape α) →
    PosField ζ lps.length n d.sig → Prop where

  F.Generates D lps (reorder ρ t) e
  ──────────────────── const {n : Nat} {ρ : Scope n} {t e u}
  FEnv.Describes F D lps ρ (.const t) (.const e u)

  F.Generates D lps (reorder ρ t) e
  FEnv.Describes F D lps ρ.push d b
  ──────────────────── pi {n : Nat} {ρ : Scope n} {t e u d b}
  FEnv.Describes F D lps ρ (.pi t d) (.pi e u b)

  F.GeneratesArgs D lps (xs.map (reorder ρ)) is
  ──────────────────── leaf {n : Nat} {ρ : Scope n} {s xs is}
  FEnv.Describes F D lps ρ (.leaf s xs) (.leaf is)

  F.GeneratesArgs D lps (xs.map (reorder ρ)) ys
  ──────────────────── input {n : Nat} {ρ : Scope n} {i xs ys}
  FEnv.Describes F D lps ρ (.input i xs) (.input ys)

  F.Resolves D p η
  us.length = κ.nlevels
  ∀ j : Fin κ.nlevels, ∃ l, us[j.val]? = some l ∧ ReadsLevel lps l (ls j)
  F.GeneratesArgs D lps (params.map (reorder ρ)) qs
  ∀ i, FEnv.Describes F D lps (ρ.pushN (κ.arity i)) (args i) (as i)
  F.GeneratesArgs D lps (indices.map (reorder ρ)) is
  ──────────────────── nested {n : Nat} {ρ : Scope n} {p} {κ : IndSig}
    {s us params args indices} {η : Head ζ (.inductive κ)} {ls qs as is}
  FEnv.Describes F D lps ρ (.nested p κ s us params args indices) (.nested η ls qs as is)

structure FEnv.GeneratesHeader (F : FEnv) (D : Interpretation ζ) (S : Declaration m)
    (I : Inductive ζ S.sig) : Prop where
  params : ∀ i, ∃ e, Template.parameter S i = some e ∧
    F.Generates D S.levelParams e (I.params.entry (Nat.zero_le i.val) i.isLt)
  inputs : ∀ i j, F.Generates D S.levelParams (Template.input S i j) ((I.inputs i).proj j)
  inputLevels : ∀ i, ReadsLevel S.levelParams S.inputs[i].level (I.inputLevels i)
  indices : ∀ s i, F.Generates D S.levelParams (Template.index S s i) ((I.indices s).proj i)
  level : ∀ s, ReadsLevel S.levelParams (S.sorts s).level I.level

structure FEnv.GeneratesBlock (F : FEnv) (D : Interpretation ζ) (S : Declaration m)
    (I : Inductive ζ S.sig) : Prop extends F.GeneratesHeader D S I where
  ordinary : ∀ s c f, F.Generates D S.levelParams (Template.ordinary S s c f)
    ((I.ctors s c).ordinary f).type
  positive : ∀ s c f, F.Describes D S.levelParams (Template.positive S s c f)
    (S.fields s c f) ((I.ctors s c).positive f)
  targets : ∀ s c, F.GeneratesArgs D S.levelParams (Template.target S s c)
    (I.ctors s c).targetIndices

variable {pre : ζ ≤ ζ'}

theorem FEnv.Generates.map {u : Expr ζ lps.length n} {e : EExpr}
    (h : F.Generates D lps e u) (hd : D'.Extends pre D) (hf : G.Extends F) :
    G.Generates D' lps e (u.map pre) := by
  induction h with
  | bvar x h => exact .bvar x h
  | sort hu => exact .sort hu
  | const hn hc hu =>
    rw [Expr.map_wkClosed, Expr.map_instL]
    exact .const (hf.lookup _ _ hn) (hd.code _ _ _ hc) hu
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | proj hn h _ ih => exact .proj (hf.lookup _ _ hn) (hd.field _ _ _ h) ih
  | natLit h =>
    rw [Expr.natLit_map]
    exact .natLit (hd.head _ h)
  | strLit hn hl hc h g =>
    simp only [Expr.map, Expr.charList_map]
    exact .strLit (hd.head _ hn) (hd.head _ hl) (hd.head _ hc) (hd.head _ h) (hd.head _ g)
  | byteArrayLit hn hl hc h ha hb =>
    rw [Expr.byteArrayLit, Expr.byteArrayMk_map, Expr.byteList_map]
    exact .byteArrayLit (hd.head _ hn) (hd.head _ hl) (hd.head _ hc) (hd.head _ h)
      (hd.head _ ha) (hd.head _ hb)

theorem FEnv.GeneratesArgs.map {xs : List EExpr} {es : Fin m → Expr ζ lps.length n}
    (h : F.GeneratesArgs D lps xs es) (hd : D'.Extends pre D) (hf : G.Extends F) :
    G.GeneratesArgs D' lps xs (fun j => (es j).map pre) := by
  refine ⟨h.1, ?_⟩
  intro j
  have ⟨x, hx, he⟩ := h.2 j
  exact ⟨x, hx, he.map hd hf⟩

theorem FEnv.Resolves.map {p : Nat} {κ : IndSig} {η : Head ζ (.inductive κ)}
    (h : F.Resolves D p η) (hd : D'.Extends pre D) (hf : G.Extends F) :
    G.Resolves D' p (η.map pre) := by
  have ⟨I, _, hi, hκ, hp, ht⟩ := h
  exact ⟨I, _, hf.inductive? hi, hκ, (hd.position _ _ _ ht).trans hp, hd.code _ _ _ ht⟩

theorem FEnv.Describes.map {α : IndArity} {ρ : Scope n} {d : FieldShape α}
    {fd : PosField ζ lps.length n d.sig} (h : F.Describes D lps ρ d fd)
    (hd : D'.Extends pre D) (hf : G.Extends F) :
    G.Describes D' lps ρ d (fd.map pre) := by
  induction h with
  | const h => exact .const (h.map hd hf)
  | pi h _ ih => exact .pi (h.map hd hf) ih
  | leaf h => exact .leaf (h.map hd hf)
  | input h => exact .input (h.map hd hf)
  | nested hη hlen hls hps _ his ih =>
    exact .nested (hη.map hd hf) hlen hls (hps.map hd hf) ih (his.map hd hf)

theorem FEnv.GeneratesBlock.map {S : Declaration m} {I : Inductive ζ S.sig}
    (h : F.GeneratesBlock D S I) (hd : D'.Extends pre D) (hf : G.Extends F) :
    G.GeneratesBlock D' S (I.map pre) := by
  refine ⟨⟨?_, fun i j => ?_, h.inputLevels, fun s j => ?_, h.level⟩,
    fun s c f => (h.ordinary s c f).map hd hf,
    fun s c f => (h.positive s c f).map hd hf, fun s c => (h.targets s c).map hd hf⟩
  · intro i
    have ⟨e, he, hg⟩ := h.params i
    exact ⟨e, he, by simpa [Inductive.map, ← Ctx.entry_map] using! hg.map hd hf⟩
  · simpa [Inductive.map, ← Ctx.map_proj] using! (h.inputs i j).map hd hf
  simpa [Inductive.map, ← Ctx.map_proj] using! (h.indices s j).map hd hf

def FInductive.ofSort (start : Nat) (S : Declaration m) (s : Fin m) (cs : Array Nat) :
    FInductive :=
  ⟨start, S.sig, S, s.val, S.sig.nparams + S.sig.nnestables, S.sig.nindices s,
    cs, (S.sorts s).hasProjections, (S.sorts s).hasEta, S.isK⟩

structure FEnv.DeclaresBlock (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (start : Nat)
    (S : Declaration m) (η : Head ζ (.inductive S.sig)) : Prop where
  templates : F.GeneratesBlock D S (E.get η).block
  sorts : ∀ s, ∃ cs, F.lookup (S.sorts s).name = some (start + s.val) ∧
    F.inductive? (start + s.val) = some (.ofSort start S s cs) ∧
    D.position (start + s.val) = η.position ∧ D.Family (start + s.val) cs S.block η s ∧
    ∀ c : Fin (S.sig.nctors s), ∃ q, F.lookup (Template.shape S s c).decl.name = some q ∧
      cs[c.val]? = some q ∧ ∃ decl, F.get? q = some decl ∧
        decl.entry = .ctor (start + s.val)
          ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields)

theorem FEnv.DeclaresBlock.map {E : Env ζ} {E' : Env ζ'} {start : Nat}
    {S : Declaration m} {η : Head ζ (.inductive S.sig)}
    (h : F.DeclaresBlock D E start S η) (pre : E.Prefix E')
    (hd : D'.Extends pre.sigs D) (hf : G.Extends F) :
    G.DeclaresBlock D' E' start S (η.map pre.sigs) := by
  constructor
  · rw [Env.get_map pre, Entry.block_map]
    exact h.templates.map hd hf
  intro s
  have ⟨cs, hn, hi, hp, hdcl, hcs⟩ := h.sorts s
  have ⟨_, _, _, _, _, ⟨_, ht⟩, _⟩ := hdcl
  refine ⟨cs, hf.lookup _ _ hn, hf.inductive? hi, (hd.position _ _ _ ht).trans hp,
    hdcl.map hd, ?_⟩
  intro c
  have ⟨q, hq, hcs, decl, hdecl, he⟩ := hcs c
  exact ⟨q, hf.lookup _ _ hq, hcs, decl, hf.get _ _ hdecl, he⟩

end Metalean.Checker.Fast

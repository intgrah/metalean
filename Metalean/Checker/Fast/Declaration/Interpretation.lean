/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Translation.Reads

import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Meta.Judgement
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {D : Interpretation ζ} {ℓ n : Nat}

section

variable {ι : IndSig}

def FInductive.args (η : Head ζ (.inductive ι))
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables)))
    (xs : Metalean.Subst ζ ι.nlevels (ι.nparams + ι.nnestables) n) :
    IndArgs ζ ι.nlevels n ι :=
  let (ps, as) := Frontend.splitPermuted π xs
  ⟨η, Level.param, ps, fun i => (as i).applyBound (ι.arity i)⟩

def FInductive.ind (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))) :
    Expr ζ ι.nlevels (ι.nparams + ι.nnestables + ι.nindices s) :=
  let (ps, is) := (Fin.appendEquiv (ι.nparams + ι.nnestables) (ι.nindices s)).symm
    (Expr.var (ζ := ζ) (ℓ := ι.nlevels))
  (args η π ps).ind s is

def FInductive.ctor (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))) (τ : Frontend.FieldPerm (ι.ctors s c)) :
    Expr ζ ι.nlevels (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) :=
  let (ps, fs, xs) := Frontend.ctorArgs (ι.nparams + ι.nnestables) (ι.ctors s c) τ
    (Expr.var (ζ := ζ) (ℓ := ι.nlevels))
  (args η π ps).ctor s c fs xs

def Interpretation.Declares (D : Interpretation ζ) (p : Nat) (e : Expr ζ ℓ n) : Prop :=
  ∃ Γ : Ctx ζ ℓ 0 n, D.code p ℓ = some (Γ.lam e)

end

judgement FEntry.Denotes (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (p : Nat)
    (lps : List Lean.Name) (e t : Expr ζ lps.length 0) : FEntry → Prop where

  D.position p = η.position
  e = .const η Level.param
  E.get η = .axiom t
  ──────────────────── «axiom» {η : Head ζ (.const .axiom lps.length)}
  FEntry.Denotes F D E p lps e t .axiom

  D.position p = η.position
  e = .const η Level.param
  E.get η = .opaque t
  ──────────────────── «opaque» {η : Head ζ (.const .opaque lps.length)}
  FEntry.Denotes F D E p lps e t .opaque

  D.position p = η.position
  e = .const η Level.param
  F.Reads D lps v.value b
  E.get η = .def t b
  ──────────────────── «def» {η : Head ζ (.const .def lps.length)} {v : FDefinition} {b hints}
  FEntry.Denotes F D E p lps e t (.def v hints)

  F.families[i]? = some I
  I.sig = ι
  D.position p = η.position
  I.sort = s.val
  I.numParams = ι.nparams + ι.nnestables
  I.numIndices = ι.nindices s
  I.ctors.size = ι.nctors s
  I.hasEta = ι.hasEta[s]
  I.hasProjections = ι.hasProjections[s]
  I.isK = ι.isK
  lps.length = ι.nlevels
  ──────────────────── «inductive» {i} {I : FInductive} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  FEntry.Denotes F D E p lps e t (.inductive i)

  F.inductive? q = some I
  I.ctors[c.val]? = some p
  D.position p = η.position
  D.position q = η.position
  I.sort = s.val
  nf = (ι.ctors s c).nfields + (ι.ctors s c).nposFields
  lps.length = ι.nlevels
  ──────────────────── ctor {q nf} {I : FInductive} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  FEntry.Denotes F D E p lps e t (.ctor q nf)

  F.recursors[i]? = some r
  r.levelParams = lps
  D.position p = η.position
  ∀ rule ∈ r.rules, ∃ v : Expr ζ lps.length 0, F.Reads D lps rule.rhs v
  ──────────────────── recr {i} {r : FRecursor} {ι : IndSig} {η : Head ζ (.inductive ι)}
  FEntry.Denotes F D E p lps e t (.recr i)

  D.position p = η.position
  ──────────────────── quot {kind} {η : Head ζ .init_quot}
  FEntry.Denotes F D E p lps e t (.quot kind)

  D.position p = η.position
  D.Declares p (FInductive.ind η s π)
  lps.length = ι.nlevels
  ──────────────────── pending {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))}
  FEntry.Denotes F D E p lps e t .pending

structure Interpretation.Valid (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop where
  entries : ∀ p c, F.get? p = some c →
    F.lookup c.name = some p ∧ D.head c.name = ζ.lookup (D.position p) ∧
    ∃ e t : Expr ζ c.nlevels 0, D.code p c.nlevels = some e ∧ F.Reads D c.levelParams c.type t ∧
      E[.nil] ⊢ e : t ∧ FEntry.Denotes F D E p c.levelParams e t c.entry
  covers : ∀ i, i < ζ.length → ∃ p c, F.get? p = some c ∧ D.position p = i

section

variable {ι : IndSig}

def Interpretation.Family (D : Interpretation ζ) (p : Nat) (ctors : Array Nat)
    (B : Frontend.Block) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) : Prop :=
  ∃ π sort, B.order.perm (ι.nparams + ι.nnestables) = some π ∧
    (ι.nparams = 0 ∨ ι.nnestables = 0 → π = Equiv.refl _) ∧
    B.sorts[s.val]? = some sort ∧
    D.Declares p (FInductive.ind η s π) ∧
    ∀ c : Fin (ι.nctors s), ∃ q ctor τ, ctors[c.val]? = some q ∧ sort.ctors[c.val]? = some ctor ∧
      ctor.order.perm ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) = some τ ∧
      ((ι.ctors s c).nfields = 0 ∨ (ι.ctors s c).nposFields = 0 → τ = Equiv.refl _) ∧
      D.Declares q (FInductive.ctor η s c π τ)

def FEnv.Inductives (F : FEnv) (D : Interpretation ζ) : Prop :=
  ∀ p c I, F.get? p = some c → F.inductive? p = some I →
    ∃ (B : Frontend.Block) (η : Head ζ (.inductive I.sig)) (s : Fin I.sig.nsorts),
      F.table.find? c.name = some (.ind I.block I.sort B) ∧ B.sig = I.sig ∧
      η.position = D.position p ∧ s.val = I.sort ∧ D.Family p I.ctors B η s

variable {ζ₁ ζ₂ : Sigs} {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
  {F G : FEnv} {pre : ζ₁ ≤ ζ₂}

variable {p : Nat} {cs : Array Nat} {B : Frontend.Block} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts}

theorem Interpretation.Declares.closed {e : Expr ζ ℓ 0} (h : D.Declares p e) :
    D.code p ℓ = some e := by
  have ⟨Γ, he⟩ := h
  cases Γ
  exact he

theorem Interpretation.Family.ind (h : D.Family p cs B η s)
    (hp : ι.nparams = 0 ∨ ι.nnestables = 0) :
    D.Declares p (FInductive.ind η s (Equiv.refl _)) := by
  have ⟨π, _, _, hπ, _, hi, _⟩ := h
  rw [hπ hp] at hi
  exact hi

theorem Interpretation.Family.ctor (h : D.Family p cs B η s) (i : Fin (ι.nctors s))
    (hp : ι.nparams = 0 ∨ ι.nnestables = 0)
    (hf : (ι.ctors s i).nfields = 0 ∨ (ι.ctors s i).nposFields = 0) :
    ∃ q, cs[i.val]? = some q ∧
      D.Declares q (FInductive.ctor η s i (Equiv.refl _) (Equiv.refl _)) := by
  have ⟨π, _, _, hπ, _, _, hc⟩ := h
  have ⟨q, _, τ, hq, _, _, hτ, hd⟩ := hc i
  rw [hπ hp, hτ hf] at hd
  exact ⟨q, hq, hd⟩

theorem FEnv.Inductives.family {I : FInductive} {c : FConst}
    (h : F.Inductives D) (hc : F.get? p = some c)
    (hi : F.inductive? p = some I) (hι : I.sig = ι) (hp : η.position = D.position p)
    (hs : s.val = I.sort) :
    ∃ B, F.table.find? c.name = some (.ind I.block I.sort B) ∧ D.Family p I.ctors B η s := by
  subst ι
  have ⟨B, μ, t, hb, _, hμ, ht, hf⟩ := h p c I hc hi
  have hη : η = μ := congr(Head.mk $(hp.trans hμ.symm) _)
  have hst : s = t := Fin.ext (hs.trans ht.symm)
  exact ⟨_, hb, hη ▸ hst ▸ hf⟩

theorem FEnv.Inductives.inductiveOf {name : Lean.Name} {ctors : Array Lean.Name}
    {E : Env ζ} (h : F.Inductives D) (hv : D.Valid F E)
    (hp : F.inductiveOf name ι ctors = some p) (hh : D.head name = some ⟨_, η⟩)
    (s : Fin ι.nsorts) (hs : s.val = 0) :
    F.lookup name = some p ∧ ∃ (B : Frontend.Block) (cs : Array Nat),
      (∀ i q : Nat, cs[i]? = some q → ctors[i]?.bind F.lookup = some q) ∧
      D.Family p cs B η s := by
  have ⟨hl, I, hi, h₀, hι, hc⟩ := FEnv.inductiveOf_eq_some_iff.mp hp
  have ⟨_, c, hget, hn⟩ := FEnv.lookup_eq_some_iff.mp hl
  have ⟨_, hhead, _⟩ := hv.entries p c hget
  have he : η.position = D.position p := by
    rw [hn, hh] at hhead
    exact Sigs.position_of_lookup hhead.symm
  have ⟨B, _, hf⟩ := h.family hget hi hι he (hs.trans h₀.symm)
  refine ⟨hl, B, _, ?_, hf⟩
  intro i q hq
  rw [← Array.getElem?_toList] at hq ⊢
  have hs := List.mapM_eq_some_iff_forall₂.mp hc
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hq
  have hi := hj.trans_eq hs.length_eq.symm
  rw [List.getElem?_eq_getElem hi]
  exact hs.get hi hj

@[simp] theorem FInductive.ind_map {ι : IndSig} (pre : ζ₁ ≤ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts)
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))) :
    (ind η s π).map pre = ind (η.map pre) s π := by
  simp [ind, args, IndArgs.ind, Frontend.splitPermuted, Expr.map, Function.comp_def]

@[simp] theorem FInductive.ctor_map {ι : IndSig} (pre : ζ₁ ≤ ζ₂)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))) (τ : Frontend.FieldPerm (ι.ctors s c)) :
    (ctor η s c π τ).map pre = ctor (η.map pre) s c π τ := by
  simp [ctor, args, IndArgs.ctor, Frontend.ctorArgs, Frontend.splitPermuted, Expr.map,
    Function.comp_def]

theorem Interpretation.Declares.map {p : Nat} {e : Expr ζ₁ ℓ n}
    (h : D₁.Declares p e) (hd : D₂.Extends pre D₁) :
    D₂.Declares p (e.map pre) := by
  have ⟨Γ, hc⟩ := h
  exact ⟨Γ.map pre, by simpa using hd.code _ _ _ hc⟩

theorem Interpretation.Family.map {p : Nat} {ctors : Array Nat} {B : Frontend.Block}
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts}
    (h : D₁.Family p ctors B η s) (hd : D₂.Extends pre D₁) :
    D₂.Family p ctors B (η.map pre) s := by
  have ⟨π, sort, hπ, hπ', hs, hi, hc⟩ := h
  refine ⟨π, sort, hπ, hπ', hs, ?_, ?_⟩
  · simpa using hi.map hd
  intro c
  have ⟨q, ctor, τ, hq, hctor, hτ, hτ', hcode⟩ := hc c
  refine ⟨q, ctor, τ, hq, hctor, hτ, hτ', ?_⟩
  simpa using hcode.map hd

theorem FEnv.Inductives.map (h : F.Inductives D₁) (hd : D₂.Extends pre D₁)
    (hf : ∀ p c I, G.get? p = some c → G.inductive? p = some I →
      F.get? p = some c ∧ F.inductive? p = some I ∧ G.table.find? c.name = F.table.find? c.name) :
    G.Inductives D₂ := by
  intro p c I hc hi
  have ⟨hc, hi, ht⟩ := hf p c I hc hi
  have ⟨B, η, s, hb, hι, hp, hs, hI⟩ := h p c I hc hi
  have ⟨_, _, _, _, _, ⟨_, he⟩, _⟩ := hI
  exact ⟨B, η.map pre, s, ht.trans hb, hι, hp.trans (hd.position _ _ _ he).symm, hs, hI.map hd⟩

theorem FEnv.Inductives.push {c : FConst} (h : F.Inductives D₁)
    (hd : D₂.Extends pre D₁) (hp : F.push c = some G) (hn : ∀ i, c.entry ≠ .inductive i) :
    G.Inductives D₂ := by
  apply h.map hd
  intro p a I ha hi
  have hi' := FEnv.inductive?_push hp hn hi
  have ⟨_, hc, _⟩ := Option.bind_eq_some_iff.mp hi'
  cases Option.some.inj (ha.symm.trans ((FEnv.Extends.push hp).get _ _ hc))
  rcases FEnv.push_eq_some_iff.mp hp with ⟨_, rfl⟩
  exact ⟨hc, hi', rfl⟩

end

section

variable {ζ₁ ζ₂ : Sigs} {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
  {E₁ : Env ζ₁} {E₂ : Env ζ₂} {F G : FEnv}

theorem Interpretation.Valid.position (h : D₁.Valid F E₁) {pre : ζ₁ ≤ ζ₂}
    (hd : D₂.Extends pre D₁) {p : Nat} {c : FConst} (hc : F.get? p = some c) :
    D₂.position p = D₁.position p := by
  have ⟨_, _, _, _, he, _⟩ := h.entries _ _ hc
  exact hd.position _ _ _ he

theorem Interpretation.Valid.map_covers (h : D₁.Valid F E₁) (hf : G.Extends F) {pre : ζ₁ ≤ ζ₂}
    (hd : D₂.Extends pre D₁) (i : Nat) (hi : i < ζ₁.length) :
    ∃ p c, G.get? p = some c ∧ D₂.position p = i := by
  have ⟨p, c, hc, hp⟩ := h.covers i hi
  exact ⟨p, c, hf.get _ _ hc, (h.position hd hc).trans hp⟩

theorem FEntry.Denotes.map {p : Nat} {lps : List Lean.Name}
    {e t : Expr ζ₁ lps.length 0} {entry : FEntry} {pre : Env.Prefix E₁ E₂}
    (h : FEntry.Denotes F D₁ E₁ p lps e t entry) (hf : G.Extends F) (hv : D₁.Valid F E₁)
    (hd : D₂.Extends pre.sigs D₁) (hc : D₁.code p lps.length = some e) :
    FEntry.Denotes G D₂ E₂ p lps (e.map pre.sigs) (t.map pre.sigs) entry := by
  have hp := hd.position _ _ _ hc
  cases h with
  | @«axiom» η ha he ht =>
    refine .axiom (η := η.map pre.sigs) (hp.trans ha) (by rw [he]; rfl) ?_
    rw [Env.get_map pre, ht]
    rfl
  | @«opaque» η ha he ht =>
    refine .opaque (η := η.map pre.sigs) (hp.trans ha) (by rw [he]; rfl) ?_
    rw [Env.get_map pre, ht]
    rfl
  | @«def» η _ _ _ ha he hb ht =>
    refine .def (η := η.map pre.sigs) (hp.trans ha) (by rw [he]; rfl)
      (hb.map_mono hd hf.source hf.lookup) ?_
    rw [Env.get_map pre, ht]
    rfl
  | @«inductive» _ _ _ η s hi hι he hs hn hx ht hη hπ hk hl =>
    exact .inductive (η := η.map pre.sigs) (s := s) (hf.families _ _ hi)
      hι (hp.trans he) hs hn hx ht hη hπ hk hl
  | @ctor _ _ _ _ η s c hi ht ha hq hs hn hl =>
    have ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp hi
    exact .ctor (η := η.map pre.sigs) (s := s) (c := c) (hf.inductive? hi) ht (hp.trans ha)
      ((hv.position hd hg).trans hq) hs hn hl
  | @recr _ _ _ η hr hl he hb =>
    refine .recr (η := η.map pre.sigs) (hf.recursors _ _ hr) hl (hp.trans he) ?_
    intro rule hm
    have ⟨v, hv⟩ := hb rule hm
    exact ⟨_, hv.map_mono hd hf.source hf.lookup⟩
  | @quot _ η he => exact .quot (η := η.map pre.sigs) (hp.trans he)
  | @pending _ η s π he hi hl =>
    refine .pending (η := η.map pre.sigs) (s := s) (π := π) (hp.trans he) ?_ hl
    simpa using hi.map hd

theorem FEntry.Denotes.position {p : Nat} {lps : List Lean.Name} {e t : Expr ζ₁ lps.length 0}
    {entry : FEntry} (h : FEntry.Denotes F D₁ E₁ p lps e t entry) :
    ∃ sig, ∃ η : Head ζ₁ sig, D₁.position p = η.position := by
  cases h <;> exact ⟨_, _, by assumption⟩

theorem Interpretation.Valid.map_entry (h : D₁.Valid F E₁) (pre : Env.Prefix E₁ E₂)
    (hf : G.Extends F) (hd : D₂.Extends pre.sigs D₁) {p : Nat} {c : FConst}
    (hc : F.get? p = some c) :
    G.lookup c.name = some p ∧ D₂.head c.name = ζ₂.lookup (D₂.position p) ∧
      ∃ e t : Expr ζ₂ c.nlevels 0, D₂.code p c.nlevels = some e ∧
        G.Reads D₂ c.levelParams c.type t ∧ E₂[.nil] ⊢ e : t ∧
        FEntry.Denotes G D₂ E₂ p c.levelParams e t c.entry := by
  have ⟨hl, hn, e, t, he, ht, hty, hv⟩ := h.entries _ _ hc
  refine ⟨hf.lookup _ _ hl, ?_, _, _, hd.code _ _ _ he, ht.map_mono hd hf.source hf.lookup,
    hty.map pre, hv.map (pre := pre) hf h hd he⟩
  have ⟨sig, η, ha⟩ := hv.position
  rw [ha, Sigs.lookup_position] at hn
  rw [h.position hd hc, ha, ← Head.position_map pre.sigs η, Sigs.lookup_position]
  exact hd.head _ hn

end

structure Interpretation.Supported {ζ : Sigs} (F : FEnv) (D : Interpretation ζ) : Prop where
  code : ∀ p ℓ e, D.code p ℓ = some e → ∃ c, F.get? p = some c ∧ c.nlevels = ℓ
  head : ∀ name x, D.head name = some x → ∃ p, F.lookup name = some p
  field : ∀ p i j, D.field p i = some j → ∃ I, F.inductive? p = some I

section

variable {ζ : Sigs} {D : Interpretation ζ} {F G : FEnv} {c : FConst}

theorem Interpretation.Supported.code_levels {p ℓ : Nat} {u : Expr ζ ℓ 0}
    (hs : D.Supported F) (hc : F.get? p = some c) (h : D.code p ℓ = some u) :
    c.nlevels = ℓ := by
  have ⟨_, hc', hl⟩ := hs.code _ _ _ h
  cases Option.some.inj (hc'.symm.trans hc)
  exact hl

def Interpretation.push (D : Interpretation ζ) (p : Nat) (c : FConst)
    {sig : Sig} (e : Expr (ζ.snoc sig) c.nlevels 0) :
    Interpretation (ζ.snoc sig) where
  code q ℓ :=
    if q = p then
      if h : c.nlevels = ℓ then some (h ▸ e) else none
    else (D.code q ℓ).map (·.map (.step .refl))
  position q := if q = p then ζ.length else D.position q
  field := D.field
  head name :=
    if name = c.name then some ⟨sig, .here⟩
    else (D.head name).map fun ⟨s, η⟩ => ⟨s, η.there⟩

variable {sig : Sig} {e : Expr (ζ.snoc sig) c.nlevels 0}

theorem Interpretation.Extends.push (hd : D.Supported F) (h : F.push c = some G) :
    (D.push F.decls.size c e).Extends (.step .refl) D := by
  refine ⟨?_, ?_, fun _ _ _ => id, ?_⟩
  · intro p ℓ t ht
    have ⟨_, hc, _⟩ := hd.code _ _ _ ht
    simp [Interpretation.push, Nat.ne_of_lt (PArray.lt_size_of_getElem? hc), ht]
  · intro p ℓ t ht
    have ⟨_, hc, _⟩ := hd.code _ _ _ ht
    simp [Interpretation.push, Nat.ne_of_lt (PArray.lt_size_of_getElem? hc)]
  intro name k η hn
  have ⟨p, hp⟩ := hd.head _ _ hn
  have ⟨hm, _, hc, _⟩ := FEnv.lookup_eq_some_iff.mp hp
  have hne : name ≠ c.name := by
    intro he
    rw [he, (FEnv.push_eq_some_iff.mp h).1] at hm
    exact Nat.ne_of_lt (PArray.lt_size_of_getElem? hc) (Option.some.inj hm.symm)
  simp [Interpretation.push, hne, hn]
  rfl

theorem Interpretation.Supported.mono (hd : D.Supported F) (hf : G.Extends F) :
    D.Supported G := by
  constructor
  · intro p ℓ e he
    have ⟨c, hc, hl⟩ := hd.code _ _ _ he
    exact ⟨c, hf.get _ _ hc, hl⟩
  · intro name x hx
    have ⟨p, hp⟩ := hd.head _ _ hx
    exact ⟨p, hf.lookup _ _ hp⟩
  intro p i j hj
  have ⟨I, hi⟩ := hd.field _ _ _ hj
  exact ⟨I, hf.inductive? hi⟩

theorem Interpretation.Supported.push (hd : D.Supported F) (h : F.push c = some G) :
    (D.push F.decls.size c e).Supported G := by
  have hg := hd.mono (.push h)
  refine ⟨?_, ?_, hg.field⟩
  · intro p ℓ t ht
    unfold Interpretation.push at ht
    dsimp only at ht
    split at ht
    · subst p
      split at ht
      · exact ⟨c, (FEnv.get?_push h).mpr (.inr ⟨rfl, rfl⟩), by assumption⟩
      cases ht
    have ⟨_, he, _⟩ := Option.map_eq_some_iff.mp ht
    exact hg.code _ _ _ he
  · intro name x hx
    unfold Interpretation.push at hx
    dsimp only at hx
    split at hx
    · subst name
      exact ⟨_, FEnv.lookup_push h⟩
    have ⟨_, hx', _⟩ := Option.map_eq_some_iff.mp hx
    exact hg.head _ _ hx'

theorem Interpretation.Valid.push {E : Env ζ} {entry : Entry ζ sig}
    (hv : D.Valid F E) (hd : D.Supported F) (h : F.push c = some G)
    {t : Expr ζ c.nlevels 0} (ht : F.Reads D c.levelParams c.type t)
    (he : (E.snoc entry)[.nil] ⊢ e : t.map (.step .refl))
    (ha : FEntry.Denotes G (D.push F.decls.size c e) (E.snoc entry) F.decls.size
      c.levelParams e (t.map (.step .refl)) c.entry) :
    (D.push F.decls.size c e).Valid G (E.snoc entry) := by
  have hf := FEnv.Extends.push h
  have hpre := Interpretation.Extends.push (e := e) hd h
  constructor
  · intro p x hx
    rcases (FEnv.get?_push h).mp hx with hx | ⟨rfl, rfl⟩
    · exact hv.map_entry (.step .refl) hf hpre hx
    refine ⟨FEnv.lookup_push h, ?_, e, _, ?_, ht.map_mono hpre hf.source hf.lookup, he, ha⟩
    · simp [Interpretation.push, Sigs.lookup]
    simp [Interpretation.push]
  intro i hi
  change i < ζ.length + 1 at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · exact hv.map_covers hf hpre i hi
  exact ⟨F.decls.size, c, (FEnv.get?_push h).mpr (.inr ⟨rfl, rfl⟩), by simp [Interpretation.push]⟩

theorem Interpretation.Valid.push_const {E : Env ζ} {kind : ConstKind}
    {entry : Entry ζ (.const kind c.nlevels)} (hv : D.Valid F E)
    (hd : D.Supported F) (h : F.push c = some G)
    (ht : F.Reads D c.levelParams c.type entry.constType) (hu : E[.nil] ⊢ entry.constType typ)
    (ha : FEntry.Denotes G (D.push (sig := .const kind c.nlevels) F.decls.size c
      (.const .here Level.param)) (E.snoc entry) F.decls.size c.levelParams
      (.const .here Level.param) (entry.constType.map (.step .refl)) c.entry) :
    (D.push (sig := .const kind c.nlevels) F.decls.size c (.const .here Level.param)).Valid G
      (E.snoc entry) := by
  have ⟨l, hl⟩ := hu
  have pre : Env.Prefix E (E.snoc entry) := .step .refl
  refine hv.push hd h ht ?_ ha
  have he : Expr.wkClosed ((E.snoc entry).get .here).constType{
      (Level.param : Param c.nlevels → Level c.nlevels)} =
      (entry.constType.map pre.sigs : Expr _ c.nlevels 0) := by
    rw [Env.get_here, Entry.constType_map, Expr.instL_param]
    rfl
  rw [← he]
  refine .constDF (l := l) ?_
  rw [he]
  exact hl.map pre

theorem Interpretation.Valid.mono {E : Env ζ} (h : D.Valid F E) (hf : G.Extends F)
    (hg : ∀ p c, G.get? p = some c → F.get? p = some c) : D.Valid G E :=
  ⟨fun _ _ hc => h.map_entry .refl hf (.refl D) (hg _ _ hc), h.map_covers hf (.refl D)⟩

end

structure Interpretation.WF {ζ : Sigs} (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop where
  env : E ⊢ ok
  valid : D.Valid F E
  supported : D.Supported F

section

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F G : FEnv}

def Interpretation.Adds (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FEnv) (kind : ConstKind) (ℓ : Nat) : Prop :=
  G.Extends F ∧ ∃ (entry : Entry ζ (.const kind ℓ)) (D' : Interpretation (ζ.snoc (.const kind ℓ))),
    D'.Extends (.step .refl) D ∧ D'.WF G (E.snoc entry)

theorem Interpretation.WF.push_const {c : FConst} (hw : D.WF F E) (h : F.push c = some G)
    {kind : ConstKind} (entry : Entry ζ (.const kind c.levelParams.length))
    (ht : F.Reads D c.levelParams c.type entry.constType) (hu : E[.nil] ⊢ entry.constType typ)
    (he : E ⊢ entry entry)
    (ha : FEntry.Denotes G (D.push (sig := .const kind c.nlevels) F.decls.size c
      (.const .here Level.param)) (E.snoc entry) F.decls.size c.levelParams
      (.const .here Level.param) (entry.constType.map (.step .refl)) c.entry) :
    D.Adds F E G kind c.nlevels :=
  ⟨.push h, entry, _, .push hw.supported h, hw.env.snoc he,
    hw.valid.push_const hw.supported h ht hu ha, hw.supported.push h⟩

end

def FEnv.Denotes (F : FEnv) (E : Env ζ) : Prop :=
  ∃ D, Interpretation.Valid F D E

def FEnv.Sound (F : FEnv) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ), E ⊢ ok ∧ FEnv.Denotes F E

theorem FEnv.Sound.publish {F : FEnv} {source : Export.Source}
    {names : Std.HashMap Lean.Name Nat} (h : F.Sound) (hs : source.Extends F.source)
    (hn : ∀ (name : Lean.Name) (p : Nat), F.names[name]? = some p → names[name]? = some p) :
    Sound { F with source, names } := by
  have ⟨ζ, E, hok, D, hd⟩ := h
  exact ⟨ζ, E, hok, D, hd.mono ⟨hs, hn, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
    fun _ _ => id⟩

end Metalean.Checker.Fast

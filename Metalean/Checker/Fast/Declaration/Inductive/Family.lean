/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Registration
public import Metalean.Checker.Fast.Declaration.Inductive.Sort

import Batteries.Data.List.Lemmas
import Metalean.Data.Array

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Frontend (Declaration)

section

variable {n : Nat}

def stageInductive.sort (F : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length)
    (B : Frontend.Block) (state : FEnv × FEnv) (s : Fin I.types.length) :
    Option (FEnv × FEnv) := do
  let (types, H) := state
  let ty := I.types[s.val]
  let d := S.sorts s
  guard (ty.name == d.name && ty.levelParams == S.levelParams && ty.numParams == S.params.length)
  let cs ← d.shapes.mapM fun c => F.names[c.decl.name]?
  let types ← types.push ⟨d.name, S.levelParams, ty.type, .pending⟩
  let H ← H.push ⟨d.name, S.levelParams, ty.type, .inductive H.families.size⟩
  return (types, { H with
    families := H.families.push (.ofSort F.decls.size S s cs) false
    table := H.table.insert d.name (.ind F.decls.size s.val B) })

def stageInductive.ctor (start : Nat) (S : Declaration n) (byName : Std.HashMap Lean.Name ExprRef)
    (s : Fin n) (H : FEnv) (c : Fin (S.sig.nctors s)) : Option FEnv := do
  let d := (Template.shape S s c).decl
  let χ := S.sig.ctors s c
  guard (d.fields.length == χ.nfields + χ.nposFields)
  H.push ⟨d.name, S.levelParams, ← byName[d.name]?, .ctor (start + s.val) d.fields.length⟩

def stageInductive.registerNat (I : EInductive ExprRef) (H : FEnv) : FEnv :=
  if I.types.any (·.name == ``Nat) then
    let nat := H.inductiveOf ``Nat Nat.sig #[``Nat.zero, ``Nat.succ]
    { H with nat, succ := nat.bind fun _ => H.lookup ``Nat.succ }
  else H

def stageInductive (F : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length) :
    Option (FEnv × FEnv) := do
  guard (0 < I.types.length)
  guard (S.params.length == S.sig.nparams + S.sig.nnestables)
  let (types, H) ← Fin.foldlM I.types.length (stageInductive.sort F I S S.block) (F, F)
  let byName := Std.HashMap.ofList (I.ctors.map fun c => (c.name, c.type))
  let H ← Fin.foldlM I.types.length (fun H s =>
    Fin.foldlM (S.sig.nctors s) (stageInductive.ctor F.decls.size S byName s) H) H
  return (types, stageInductive.registerNat I H)

end

theorem FEnv.Extends.before {F G : FEnv} {p : Nat} (h : G.Extends F) (hp : p < F.decls.size) :
    G.get? p = F.get? p := by
  have hc : F.get? p = some F.decls[p] := getElem?_pos F.decls p hp
  exact (h.get _ _ hc).trans hc.symm

namespace stageInductive

section

variable {n : Nat} {F G H A T : FEnv} {I : EInductive ExprRef}
  {S : Declaration I.types.length}

private theorem fold {α : Type} {a b : α} {f : α → Fin n → Option α}
    (P : Nat → α → Prop) (h₀ : P 0 a) (h : Fin.foldlM n f a = some b)
    (hs : ∀ i x y, P i.val x → f x i = some y → P (i.val + 1) y) : P n b := by
  induction n generalizing b with
  | zero =>
    rw [Fin.foldlM_zero] at h
    cases Option.some.inj h
    exact h₀
  | succ n ih =>
    rw [Fin.foldlM_succ_last] at h
    have ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
    exact hs (Fin.last n) x b (ih hx fun i => hs i.castSucc) hy

private theorem positions {ds : Array Frontend.CtorShape} {cs : Array Nat}
    (h : ds.mapM (fun c => F.names[c.decl.name]?) = some cs) :
    cs.size = ds.size ∧ ∀ i : Fin ds.size, cs[i.val]? = F.names[ds[i.val].decl.name]? := by
  rw [Array.mapM_eq_mapM_toList] at h
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  have ⟨hlen, he⟩ := (Array.forall₂_toList (ys := ys.toArray)).mp
    (List.mapM_eq_some_iff_forall₂.mp hy)
  exact ⟨hlen, fun i =>
    (getElem?_pos ys.toArray i.val (i.isLt.trans_eq hlen.symm)).trans (he i).symm⟩

def pending (I : EInductive ExprRef) (S : Declaration I.types.length) (s : Fin I.types.length) :
    FConst :=
  ⟨(S.sorts s).name, S.levelParams, I.types[s.val].type, .pending⟩

def active (I : EInductive ExprRef) (S : Declaration I.types.length)
    (s : Fin I.types.length) (i : Nat) : FConst :=
  ⟨(S.sorts s).name, S.levelParams, I.types[s.val].type, .inductive i⟩

structure SortEntry (F : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length)
    (T H : FEnv) (s : Fin I.types.length) : Prop where
  name : F.names[(S.sorts s).name]? = some (F.decls.size + s.val)
  pending : T.get? (F.decls.size + s.val) = some (pending I S s)
  family : ∃ i cs, H.get? (F.decls.size + s.val) = some (active I S s i) ∧
    H.families[i]? = some (.ofSort F.decls.size S s cs) ∧ cs.size = S.sig.nctors s ∧
    ∀ c : Fin (S.sig.nctors s), cs[c.val]? = F.names[(Template.shape S s c).decl.name]?
  table : H.table.find? (S.sorts s).name = some (.ind F.decls.size s.val S.block)

structure Sorts (F : FEnv) (I : EInductive ExprRef) (S : Declaration I.types.length)
    (n : Nat) (state : FEnv × FEnv) : Prop where
  pending : state.1.Extends F
  active : state.2.Extends F
  types : state.1 = { F with decls := state.1.decls }
  env : state.2 = { F with
    decls := state.2.decls
    families := state.2.families
    table := state.2.table }
  pendingSize : state.1.decls.size = F.decls.size + n
  activeSize : state.2.decls.size = F.decls.size + n
  sorts : ∀ s : Fin I.types.length, s.val < n → SortEntry F I S state.1 state.2 s
  table : ∀ name, (∀ s : Fin I.types.length, s.val < n → (S.sorts s).name ≠ name) →
    state.2.table.find? name = F.table.find? name

theorem Sorts.step {state next : FEnv × FEnv} {s : Fin I.types.length}
    (h : Sorts F I S s.val state) (hs : sort F I S S.block state s = some next) :
    Sorts F I S (s.val + 1) next := by
  have ⟨T, H⟩ := state
  simp only [sort, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  have ⟨_, _, cs, hcs, T', ht, H', hh, he⟩ := hs
  cases Option.some.inj he
  have hT := FEnv.Extends.push ht
  have hH := FEnv.Extends.push hh
  have hn := (FEnv.push_eq_some_iff.mp ht).1
  have hsize : T.decls.size = F.decls.size + s.val := h.pendingSize
  have hlen : H.decls.size = F.decls.size + s.val := h.activeSize
  rw [hsize, show T = _ from h.types] at hn
  have hget := (FEnv.get?_push ht).mpr (.inr ⟨rfl, rfl⟩)
  have hdecl := (FEnv.get?_push hh).mpr (.inr ⟨rfl, rfl⟩)
  rw [hsize] at hget
  rw [hlen] at hdecl
  let B := { H' with
    families := H'.families.push (.ofSort F.decls.size S s cs) false
    table := H'.table.insert (S.sorts s).name (.ind F.decls.size s.val S.block) }
  have hb : B.Extends H' := by
    refine ⟨.refl _, fun _ _ => id, fun _ _ => id, ?_, fun _ _ => id⟩
    intro i d hi
    simp [B, PArray.getElem?_push, Nat.ne_of_lt (PArray.lt_size_of_getElem? hi), hi]
  let ds := T'.decls
  rcases FEnv.push_eq_some_iff.mp ht with ⟨_, rfl⟩
  rcases FEnv.push_eq_some_iff.mp hh with ⟨_, rfl⟩
  refine ⟨hT.trans h.pending, hb.trans hH |>.trans h.active, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun a : FEnv => { a with decls := ds }) h.types
  · exact congrArg (fun a : FEnv => { a with
      decls := B.decls
      families := B.families
      table := B.table }) h.env
  · simp [hsize, Nat.add_assoc]
  · simp [hlen, Nat.add_assoc]
  · intro t hlt
    rcases Fin.lt_or_eq_of_le (show t ≤ s from Nat.le_of_lt_succ hlt) with hlt | rfl
    · have hsort := h.sorts t hlt
      have ⟨i, js, hd, hi, hs, hj⟩ := hsort.family
      refine ⟨hsort.name, hT.get _ _ hsort.pending, ⟨i, js, hH.get _ _ hd,
        hb.families _ _ (hH.families _ _ hi), hs, hj⟩, ?_⟩
      change F.names[(S.sorts s).name]? = some _ at hn
      have hne : (S.sorts s).name ≠ (S.sorts t).name := by
        intro he
        rw [he, hsort.name] at hn
        exact (Nat.ne_of_lt hlt) (Nat.add_left_cancel (Option.some.inj hn))
      rw [Frontend.Table.find?_insert, ite_eq_right hne]
      exact hsort.table
    have ⟨hsize, hcs⟩ := positions hcs
    refine ⟨hn, hget, ⟨_, cs, hdecl, ?_, hsize, hcs⟩, ?_⟩
    · simp
    rw [Frontend.Table.find?_insert, ite_eq_left rfl]
  intro name hname
  rw [Frontend.Table.find?_insert, ite_eq_right (hname s (Nat.lt_succ_self _))]
  exact h.table name (fun t h => hname t (Nat.lt_succ_of_lt h))

variable {start : Nat}

def Constructor (start : Nat) (S : Declaration n) (H : FEnv) (s : Fin n)
    (c : Fin (S.sig.nctors s)) (q : Nat) : Prop :=
  H.lookup (Template.shape S s c).decl.name = some q ∧
    ∃ t, H.get? q = some ⟨(Template.shape S s c).decl.name, S.levelParams, t,
      .ctor (start + s.val) ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields)⟩

theorem Constructor.mono {S : Declaration n} {s : Fin n} {c : Fin (S.sig.nctors s)} {q : Nat}
    (h : Constructor start S G s c q) (hg : H.Extends G) : Constructor start S H s c q := by
  have ⟨hn, t, ht⟩ := h
  exact ⟨hg.lookup _ _ hn, t, hg.get _ _ ht⟩

structure Ctors (start : Nat) (S : Declaration n) (A : FEnv) (j : Nat) (H : FEnv) : Prop where
  active : H.Extends A
  env : H = { A with decls := H.decls }
  size : A.decls.size ≤ H.decls.size
  ctors : ∀ s : Fin n, s.val < j → ∃ base, A.decls.size ≤ base ∧
    ∀ c : Fin (S.sig.nctors s), Constructor start S H s c (base + c.val)
  entries : ∀ q, A.decls.size ≤ q → q < H.decls.size → ∃ s c, Constructor start S H s c q

theorem Ctors.step {S : Declaration n} {s : Fin n} {byName : Std.HashMap Lean.Name ExprRef}
    (h : Ctors start S A s.val H)
    (hc : Fin.foldlM (S.sig.nctors s) (ctor start S byName s) H = some G) :
    Ctors start S A (s.val + 1) G := by
  let P (j : Nat) (L : FEnv) := L.Extends H ∧ L = { H with decls := L.decls } ∧
    L.decls.size = H.decls.size + j ∧
    ∀ c : Fin (S.sig.nctors s), c.val < j → Constructor start S L s c (H.decls.size + c.val)
  have h₀ : P 0 H := ⟨.refl _, rfl, (Nat.add_zero _).symm, fun _ hi =>
    (Nat.not_lt_zero _ hi).elim⟩
  have hg : P (S.sig.nctors s) G := by
    apply fold P h₀ hc
    intro c L L' ⟨he, hl, hsize, hcs⟩ hc
    simp only [ctor, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    have ⟨_, hw, t, _, hp⟩ := hc
    have hw : (Template.shape S s c).decl.fields.length =
        (S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields := by simpa [guard] using hw
    have hp' := FEnv.Extends.push hp
    have hn := FEnv.lookup_push hp
    have ht := (FEnv.get?_push hp).mpr (.inr ⟨rfl, rfl⟩)
    rw [hsize] at hn ht
    let ds := L'.decls
    rcases FEnv.push_eq_some_iff.mp hp with ⟨_, rfl⟩
    refine ⟨hp'.trans he, congrArg (fun a : FEnv => { a with decls := ds }) hl, ?_, ?_⟩
    · simp [hsize, Nat.add_assoc]
    intro d hd
    rcases Fin.lt_or_eq_of_le (show d ≤ c from Nat.le_of_lt_succ hd) with hd | rfl
    · exact (hcs d hd).mono hp'
    refine ⟨hn, t, ?_⟩
    simpa [hw] using ht
  have ⟨he, hl, hsize, hcs⟩ := hg
  refine ⟨he.trans h.active, ?_, h.size.trans (by omega), ?_, ?_⟩
  · have hh := congrArg (fun a : FEnv => { a with decls := G.decls }) h.env
    exact hl.trans hh
  · intro t ht
    rcases Fin.lt_or_eq_of_le (show t ≤ s from Nat.le_of_lt_succ ht) with ht | rfl
    · have ⟨base, hb, hs⟩ := h.ctors t ht
      exact ⟨base, hb, fun c => (hs c).mono he⟩
    exact ⟨H.decls.size, h.size, fun c => hcs c c.isLt⟩
  intro q hq hq'
  rcases Nat.lt_or_ge q H.decls.size with hlt | hge
  · have ⟨s, c, hc⟩ := h.entries q hq hlt
    exact ⟨s, c, hc.mono he⟩
  let c : Fin (S.sig.nctors s) := ⟨q - H.decls.size, by omega⟩
  exact ⟨s, c, (Nat.add_sub_of_le hge) ▸ hcs c c.isLt⟩

theorem layout (h : stageInductive F I S = some (T, H)) :
    0 < I.types.length ∧ S.params.length = S.sig.nparams + S.sig.nnestables ∧
      ∃ A G, Sorts F I S I.types.length (T, A) ∧
        Ctors F.decls.size S A I.types.length G ∧ H = registerNat I G := by
  simp only [stageInductive, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  have ⟨_, hp, _, hn, ⟨T', A⟩, hs, G, hc, he⟩ := h
  cases Option.some.inj he
  refine ⟨List.length_pos_iff.mpr (by simpa [guard] using hp), by simpa [guard] using hn,
    A, G, ?_, ?_, rfl⟩
  · refine fold (Sorts F I S) ?_ hs (fun _ _ _ h => h.step)
    exact ⟨.refl _, .refl _, rfl, rfl, (Nat.add_zero _).symm, (Nat.add_zero _).symm,
      fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  refine fold (Ctors F.decls.size S A) ?_ hc (fun _ _ _ h => h.step)
  exact ⟨.refl _, rfl, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
    fun _ hlt hgt => (Nat.not_lt_of_le hlt hgt).elim⟩

variable {p : Nat} {a : FConst}

private theorem entry (he : G.Extends F) (hs : G.decls.size = F.decls.size + n)
    (hc : G.get? p = some a) : F.get? p = some a ∨ ∃ s : Fin n, p = F.decls.size + s.val := by
  rcases Nat.lt_or_ge p F.decls.size with hl | hl
  · exact .inl ((he.before hl).symm.trans hc)
  have hp := (PArray.lt_size_of_getElem? hc).trans_eq hs
  exact .inr ⟨⟨p - F.decls.size, by omega⟩, (Nat.add_sub_of_le hl).symm⟩

theorem Sorts.pending_entry (h : Sorts F I S I.types.length (T, A)) (hc : T.get? p = some a) :
    F.get? p = some a ∨ ∃ s : Fin I.types.length,
      p = F.decls.size + s.val ∧ a = stageInductive.pending I S s := by
  rcases entry h.pending h.pendingSize hc with ho | ⟨s, rfl⟩
  · exact .inl ho
  exact .inr ⟨s, rfl, Option.some.inj (hc.symm.trans (h.sorts s s.isLt).pending)⟩

theorem Sorts.active_entry (h : Sorts F I S I.types.length (T, A)) (hc : A.get? p = some a) :
    F.get? p = some a ∨ ∃ s : Fin I.types.length, ∃ i,
      p = F.decls.size + s.val ∧ a = stageInductive.active I S s i := by
  rcases entry h.active h.activeSize hc with ho | ⟨s, rfl⟩
  · exact .inl ho
  have ⟨i, _, hg, _⟩ := (h.sorts s s.isLt).family
  exact .inr ⟨s, i, rfl, Option.some.inj (hc.symm.trans hg)⟩

theorem Sorts.pending_lookup (h : Sorts F I S I.types.length (T, A)) (s : Fin I.types.length) :
    T.lookup (S.sorts s).name = some (F.decls.size + s.val) := by
  have hs := h.sorts s s.isLt
  exact FEnv.lookup_eq_some_iff.mpr ⟨h.pending.names _ _ hs.name, _, hs.pending, rfl⟩

theorem Sorts.active_lookup (h : Sorts F I S I.types.length (T, A)) (s : Fin I.types.length) :
    A.lookup (S.sorts s).name = some (F.decls.size + s.val) := by
  have hs := h.sorts s s.isLt
  have ⟨_, _, hg, _⟩ := hs.family
  exact FEnv.lookup_eq_some_iff.mpr ⟨h.active.names _ _ hs.name, _, hg, rfl⟩

theorem Sorts.lookup (h : Sorts F I S I.types.length (T, A)) (n : Lean.Name) (p : Nat)
    (hn : T.lookup n = some p) : A.lookup n = some p := by
  have ⟨hp, c, hc, he⟩ := FEnv.lookup_eq_some_iff.mp hn
  rcases h.pending_entry hc with hf | ⟨s, rfl, rfl⟩
  · rw [show T = _ from h.types] at hp
    exact h.active.lookup _ _ (FEnv.lookup_eq_some_iff.mpr ⟨hp, _, hf, he⟩)
  exact he ▸ h.active_lookup s

theorem Constructor.owner {S : Declaration n} {s₁ s₂ : Fin n}
    {c₁ : Fin (S.sig.nctors s₁)} {c₂ : Fin (S.sig.nctors s₂)}
    (h₁ : Constructor start S H s₁ c₁ p) (h₂ : Constructor start S H s₂ c₂ p) : s₁ = s₂ := by
  have ⟨_, _, h₁⟩ := h₁
  have ⟨_, _, h₂⟩ := h₂
  have he := congrArg FConst.entry (Option.some.inj (h₁.symm.trans h₂))
  exact Fin.ext (Nat.add_left_cancel (FEntry.ctor.inj he).1)

end

section

variable {ζ ζ' : Sigs} {D : Interpretation ζ} {F : FEnv}

variable {E : Env ζ} {E' : Env ζ'} {D' : Interpretation ζ'} {T A : FEnv}
  {I : EInductive ExprRef} {S : Declaration I.types.length}

theorem Sorts.pending_inductive {p : Nat} {d : FInductive}
    (h : Sorts F I S I.types.length (T, A)) (hi : T.inductive? p = some d) :
    F.inductive? p = some d := by
  have ⟨_, hc, hd⟩ := Option.bind_eq_some_iff.mp hi
  rcases h.pending_entry hc with he | ⟨_, rfl, rfl⟩
  · rw [show T = _ from h.types] at hd
    exact Option.bind_eq_some_iff.mpr ⟨_, he, hd⟩
  cases hd

theorem Sorts.pending_valid (h : Sorts F I S I.types.length (T, A))
    (hv : F.Valid D E) (pre : E.Prefix E') (hd : D'.Extends pre.sigs D) (hw : D'.WF T E') :
    T.Valid D' E' := by
  have ht := h.types
  dsimp only at ht
  refine hv.extend pre hd h.pending hw (by rw [ht]) (by rw [ht]) (by rw [ht])
    (by rw [ht]) (by rw [ht]) ?_
  intro p c hc
  rcases h.pending_entry hc with ho | ⟨_, _, rfl⟩
  · exact .inl ho
  simp [stageInductive.pending]

theorem Sorts.active_supported (h : Sorts F I S I.types.length (T, A)) (hs : D'.Supported T) :
    D'.Supported A := by
  constructor
  · intro p n e he
    have ⟨_, hc, hl⟩ := hs.code _ _ _ he
    rcases h.pending_entry hc with ho | ⟨s, rfl, rfl⟩
    · exact ⟨_, h.active.get _ _ ho, hl⟩
    have ⟨_, _, hg, _⟩ := (h.sorts s s.isLt).family
    exact ⟨_, hg, hl⟩
  · intro name x hx
    have ⟨_, hl⟩ := hs.head _ _ hx
    exact ⟨_, h.lookup _ _ hl⟩
  intro p i j hj
  have ⟨_, hi⟩ := hs.field _ _ _ hj
  exact ⟨_, h.active.inductive? (h.pending_inductive hi)⟩

variable {m : Nat}

def SortCodes (D : Interpretation ζ) (start : Nat) (S : Declaration m)
    (η : Head ζ (.inductive S.sig))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (Δ : Fin m → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)) : Prop :=
  ∀ s, D.position (start + s.val) = η.position ∧
    ∃ Θ : Ctx ζ S.sig.nlevels (S.sig.nparams + S.sig.nnestables)
      (S.sig.nparams + S.sig.nnestables + S.sig.nindices s),
    D.code (start + s.val) S.sig.nlevels = some ((Δ s ++ Θ).lam (FInductive.ind η s π))

theorem Sorts.prepare (h : Sorts F I S I.types.length (T, A))
    (hv : F.Valid D E) (hne : 0 < I.types.length) (J : Inductive ζ S.sig)
    (hw : InductiveWF E J) (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (Δ : Fin I.types.length → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables))
    (hs : ∀ s, Template.TypedSort F D E I S J (Δ s) π s) :
    ∃ D' : Interpretation (ζ.snoc (.inductive S.sig)), D'.Extends (.step .refl) D ∧
      T.Valid D' (E.snoc (.inductive J)) ∧ D'.WF A (E.snoc (.inductive J)) ∧
      SortCodes D' F.decls.size S .here π (fun s => (Δ s).map (.step .refl)) := by
  let E' := E.snoc (.inductive J)
  let η : Head (ζ.snoc (.inductive S.sig)) (.inductive S.sig) := .here
  have pre : E.Prefix E' := .step .refl
  have hE : E' ⊢ ok := .snoc hv.wf.env (.inductive hw)
  unfold Template.TypedSort at hs
  choose Θ t ht he using hs
  let key (s : Fin I.types.length) := F.decls.size + s.val
  let code (s : Fin I.types.length) :=
    ((Δ s ++ Θ s).map pre.sigs).lam (FInductive.ind η s π)
  have hi : Function.Injective key := fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  have ⟨D', hd, hsup, _, hc⟩ := hv.wf.supported.bindMany h.pending pre.sigs key
    (fun _ => ⟨_, η⟩) (fun _ => S.sig.nlevels) code hi
    (fun s => Nat.le_add_right _ _) (fun s => ⟨_, (h.sorts s s.isLt).pending, rfl⟩)
  have head (s : Fin I.types.length) :
      D'.head (S.sorts s).name = (ζ.snoc (.inductive S.sig)).lookup (D'.position (key s)) := by
    have ⟨_, hpos, hn⟩ := hc s
    rw [hpos, Sigs.lookup_position]
    exact hn _ (h.pending_lookup s)
  have cover (G : FEnv) (hf : G.Extends F) (hg : ∃ c, G.get? (key ⟨0, hne⟩) = some c) :
      ∀ i, i < ζ.length + 1 → ∃ p c, G.get? p = some c ∧ D'.position p = i := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hv.wf.valid.map_covers hf hd i hi
    have ⟨_, hg⟩ := hg
    exact ⟨_, _, hg, (hc ⟨0, hne⟩).2.1⟩
  refine ⟨D', hd, h.pending_valid hv pre hd ⟨hE, ⟨?_, ?_⟩, hsup⟩,
    ⟨hE, ⟨?_, ?_⟩, h.active_supported hsup⟩, ?_⟩
  · intro p c hg
    rcases h.pending_entry hg with ho | ⟨s, rfl, rfl⟩
    · exact hv.wf.valid.map_entry pre h.pending hd ho
    have ⟨hdc, hpos, _⟩ := hc s
    exact ⟨h.pending_lookup s, head s, _, _, hdc,
      (ht s).map_mono hd h.pending.source h.pending.lookup, he s,
      .pending (η := η) (s := s) (π := π) hpos ⟨_, hdc⟩ rfl⟩
  · exact cover T h.pending ⟨_, (h.sorts ⟨0, hne⟩ hne).pending⟩
  · intro p c hg
    rcases entry h.active h.activeSize hg with ho | ⟨s, rfl⟩
    · exact hv.wf.valid.map_entry pre h.active hd ho
    have ⟨hdc, hpos, _⟩ := hc s
    have ⟨_, _, hj, hf, hl, _⟩ := (h.sorts s s.isLt).family
    cases Option.some.inj (hg.symm.trans hj)
    refine ⟨h.active_lookup s, head s, _, _, hdc,
      (ht s).map_mono hd h.active.source h.active.lookup, he s,
      .inductive (η := η) (s := s) hf rfl hpos rfl rfl rfl hl ?_ ?_ rfl rfl⟩
    · exact (Vector.getElem_ofFn (f := fun s => (S.sorts s).hasEta) s.isLt).symm
    exact (Vector.getElem_ofFn (f := fun s => (S.sorts s).hasProjections) s.isLt).symm
  · have ⟨_, _, hg, _⟩ := (h.sorts ⟨0, hne⟩ hne).family
    exact cover A h.active ⟨_, hg⟩
  intro s
  have ⟨hdc, hp, _⟩ := hc s
  refine ⟨hp, (Θ s).map pre.sigs, ?_⟩
  simpa [code] using hdc

end

section

variable {ζ : Sigs} {D D' : Interpretation ζ} {E : Env ζ} {F T A G H : FEnv}
  {I : EInductive ExprRef} {S : Declaration I.types.length}
  {η : Head ζ (.inductive S.sig)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}
  {Δ : Fin I.types.length → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)}

theorem Sorts.family (hs : Sorts F I S I.types.length (T, A)) (s : Fin I.types.length) :
    ∃ cs, A.inductive? (F.decls.size + s.val) = some (.ofSort F.decls.size S s cs) ∧
      ∀ c : Fin (S.sig.nctors s), cs[c.val]? = F.names[(Template.shape S s c).decl.name]? := by
  have ⟨_, cs, hc, hf, _, hn⟩ := (hs.sorts s s.isLt).family
  exact ⟨cs, Option.bind_eq_some_iff.mpr ⟨_, hc, hf⟩, hn⟩

theorem Sorts.constructors (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G) (s : Fin I.types.length) :
    ∃ cs, G.lookup (S.sorts s).name = some (F.decls.size + s.val) ∧
      G.inductive? (F.decls.size + s.val) = some (.ofSort F.decls.size S s cs) ∧
      ∀ (c : Fin (S.sig.nctors s)) q,
        G.lookup (Template.shape S s c).decl.name = some q → cs[c.val]? = some q := by
  have ⟨cs, hi, hn⟩ := hs.family s
  refine ⟨cs, hk.active.lookup _ _ (hs.active_lookup s), hk.active.inductive? hi, ?_⟩
  intro c q hq
  have he : G.names = F.names := by rw [hk.env, show A = _ from hs.env]
  rw [hn, ← he]
  exact (FEnv.lookup_eq_some_iff.mp hq).1

theorem Sorts.source (hs : Sorts F I S I.types.length (T, A)) :
    A.source.Extends T.source := by
  rw [show T = _ from hs.types]
  exact hs.active.source

theorem Sorts.project (hs : Sorts F I S I.types.length (T, A))
    (hw : D.WF A E) (ht : D.Supported T)
    (τ : ∀ s c, Frontend.FieldPerm (S.sig.ctors s c))
    (hp : ∀ s, (S.sorts s).hasProjections → S.sig.nctors s = 1) :
    ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧ D'.WF A E ∧
      ∀ s c, (S.sorts s).hasProjections →
        ∀ j, D'.field (F.decls.size + s.val) j.val = some (τ s c j).val := by
  classical
  let R (p i k : Nat) := ∃ s c j, F.decls.size + s.val = p ∧ (S.sorts s).hasProjections ∧
    j.val = i ∧ (τ s c j).val = k
  let D' : Interpretation ζ := { D with
    field p i := if h : ∃ k, R p i k then some h.choose else D.field p i }
  have hd : D'.Extends le_rfl D := by
    refine ⟨(Interpretation.Extends.refl D).code, fun _ _ _ _ => rfl, ?_,
      (Interpretation.Extends.refl D).head⟩
    intro p i k he
    have ⟨d, hi⟩ := ht.field _ _ _ he
    have ⟨_, hc, _⟩ := Option.bind_eq_some_iff.mp (hs.pending_inductive hi)
    have hn : ¬∃ k, R p i k := by
      rintro ⟨_, s, _, _, rfl, _⟩
      exact Nat.not_lt_of_le (Nat.le_add_right _ _) (PArray.lt_size_of_getElem? hc)
    simpa [D', hn] using he
  refine ⟨D', hd, ⟨hw.env, ⟨fun _ _ hc => hw.valid.map_entry .refl (.refl A) hd hc,
    hw.valid.covers⟩, hw.supported.code, hw.supported.head, ?_⟩, ?_⟩
  · intro p i k he
    dsimp only [D'] at he
    split at he
    · next h =>
      obtain ⟨_, s, _, _, rfl, _⟩ := h
      have ⟨_, hi, _⟩ := hs.family s
      exact ⟨_, hi⟩
    exact hw.supported.field _ _ _ he
  intro s c ha j
  have h : ∃ k, R (F.decls.size + s.val) j.val k := ⟨_, s, c, j, rfl, ha, rfl, rfl⟩
  have ⟨t, d, x, he, _, hx, hk⟩ := h.choose_spec
  have hts : t = s := Fin.ext (Nat.add_left_cancel he)
  subst t
  have hn := hp s ha
  have hdc : d = c := Fin.ext (by omega)
  subst d
  have hxj : x = j := Fin.ext hx
  subst x
  simp [D', h, hk]

variable {m start : Nat}

theorem SortCodes.mono {S : Declaration m} {μ : Head ζ (.inductive S.sig)}
    {ρ : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}
    {Γ : Fin m → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)}
    (h : SortCodes D start S μ ρ Γ) (hd : D'.Extends le_rfl D) :
    SortCodes D' start S μ ρ Γ := by
  intro s
  have ⟨hp, Θ, hc⟩ := h s
  refine ⟨(hd.position _ _ _ hc).trans hp, Θ, ?_⟩
  simpa using hd.code _ _ _ hc

def CtorCodes (D : Interpretation ζ) (G : FEnv) (start : Nat) (S : Declaration m)
    (η : Head ζ (.inductive S.sig))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (Δ : Fin m → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)) : Prop :=
  ∀ s c, ∃ q, ∃ (τ : Frontend.FieldPerm (S.sig.ctors s c))
    (Ξ : Ctx ζ S.sig.nlevels (S.sig.nparams + S.sig.nnestables)
      (S.sig.nparams + S.sig.nnestables +
        ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields))),
    Constructor start S G s c q ∧
    (Template.shape S s c).decl.order.perm
      ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields) = some τ ∧
    ((S.sig.ctors s c).nfields = 0 ∨ (S.sig.ctors s c).nposFields = 0 → τ = Equiv.refl _) ∧
    D.code q S.sig.nlevels = some ((Δ s ++ Ξ).lam (FInductive.ctor η s c π τ)) ∧
    ((S.sorts s).hasProjections → ∀ j, D.field (start + s.val) j.val = some (τ j).val)

def TypedCtor (T H : FEnv) (D : Interpretation ζ) (E : Env ζ) (S : Declaration m)
    (η : Head ζ (.inductive S.sig))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (Γ : Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables))
    (s : Fin m) (c : Fin (S.sig.nctors s)) : Prop :=
  ∀ q decl, H.lookup (Template.shape S s c).decl.name = some q → H.get? q = some decl →
    ∃ (τ : Frontend.FieldPerm (S.sig.ctors s c))
      (Ξ : Ctx ζ S.sig.nlevels (S.sig.nparams + S.sig.nnestables)
        (S.sig.nparams + S.sig.nnestables +
          ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields)))
      (t : Expr ζ S.levelParams.length 0),
    (Template.shape S s c).decl.order.perm
      ((S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields) = some τ ∧
    ((S.sig.ctors s c).nfields = 0 ∨ (S.sig.ctors s c).nposFields = 0 → τ = Equiv.refl _) ∧
    T.Reads D S.levelParams decl.type t ∧
    E[.nil] ⊢ (Γ ++ Ξ).lam (FInductive.ctor η s c π τ) : t

def TypedCtors (T H : FEnv) (D : Interpretation ζ) (E : Env ζ) (S : Declaration m)
    (η : Head ζ (.inductive S.sig))
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (Δ : Fin m → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)) : Prop :=
  ∀ s c, TypedCtor T H D E S η π (Δ s) s c

theorem Ctors.complete (hk : Ctors F.decls.size S A I.types.length G)
    (hs : Sorts F I S I.types.length (T, A)) (he : H.Extends G)
    (ha : D.WF A E) (ht : D.Supported T) (hσ : SortCodes D F.decls.size S η π Δ)
    (hp : ∀ s, (S.sorts s).hasProjections → S.sig.nctors s = 1)
    (h : TypedCtors T H D E S η π Δ) :
    ∃ D' : Interpretation ζ, D'.Extends le_rfl D ∧ D'.WF G E ∧
      CtorCodes D' G F.decls.size S η π Δ := by
  choose base hb hc using fun s => hk.ctors s s.isLt
  choose refs href using fun s c => (hc s c).2
  choose τ Ξ t hperm hid hr hy using fun s c =>
    h s c _ _ (he.lookup _ _ (hc s c).1) (he.get _ _ (href s c))
  have ⟨D₁, hd₁, ha₁, hp₁⟩ := hs.project ha ht τ hp
  let key (x : Σ s, Fin (S.sig.nctors s)) := base x.1 + x.2.val
  let code (x : Σ s, Fin (S.sig.nctors s)) :=
    (Δ x.1 ++ Ξ x.1 x.2).lam (FInductive.ctor η x.1 x.2 π (τ x.1 x.2))
  have hi : Function.Injective key := by
    intro ⟨s, c⟩ ⟨u, d⟩ (heq : base s + c.val = base u + d.val)
    have hc' := hc s c
    rw [heq] at hc'
    obtain rfl : s = u := hc'.owner (hc u d)
    obtain rfl : c = d := Fin.ext (Nat.add_left_cancel heq)
    rfl
  have ⟨D₂, hd₂, hsup, hf, hcode⟩ := ha₁.supported.bindMany hk.active le_rfl key
    (fun _ => ⟨_, η⟩) (fun _ => S.sig.nlevels) code hi
    (fun x => Nat.le_trans (hb x.1) (Nat.le_add_right _ _))
    (fun x => ⟨_, href x.1 x.2, rfl⟩)
  have hd : D₂.Extends le_rfl D := hd₂.trans hd₁
  refine ⟨D₂, hd, ⟨ha.env, ⟨?_, ha.valid.map_covers hk.active hd⟩, hsup⟩, ?_⟩
  · intro p decl hg
    rcases Nat.lt_or_ge p A.decls.size with hl | hl
    · exact ha.valid.map_entry .refl hk.active hd ((hk.active.before hl).symm.trans hg)
    have ⟨s, c, hx⟩ := hk.entries p hl (PArray.lt_size_of_getElem? hg)
    have hq := Option.some.inj (hx.1.symm.trans (hc s c).1)
    subst p
    cases Option.some.inj (hg.symm.trans (href s c))
    have ⟨_, _, hi, hn⟩ := hs.constructors hk s
    have ⟨hco, hpos, hh⟩ := hcode ⟨s, c⟩
    have hl := (hc s c).1
    refine ⟨hl, ?_, _, t s c, hco, ?_, hy s c,
      .ctor (η := η) (s := s) (c := c) hi (hn c _ hl) hpos
        ((hσ.mono hd) s).1 rfl rfl rfl⟩
    · rw [hpos, Sigs.lookup_position]
      exact hh _ hl
    simpa using (hr s c).map_mono (G := G) hd (hk.active.source.trans hs.source)
      (fun n p h => hk.active.lookup n p (hs.lookup n p h))
  intro s c
  refine ⟨_, τ s c, Ξ s c, hc s c, hperm s c, hid s c, (hcode ⟨s, c⟩).1, ?_⟩
  rw [hf]
  exact hp₁ s c

end

section

variable {ζ : Sigs} {D D' : Interpretation ζ} {E : Env ζ} {F T A G H : FEnv}
  {I : EInductive ExprRef} {S : Declaration I.types.length}
  {η : Head ζ (.inductive S.sig)}
  {π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables))}
  {Δ : Fin I.types.length → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables)}

theorem Sorts.declare (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G)
    (hg : G.GeneratesBlock D S (E.get η).block)
    (hπ : S.order.perm _ = some π)
    (hp : S.sig.nparams = 0 ∨ S.sig.nnestables = 0 → π = Equiv.refl _)
    (hσ : SortCodes D F.decls.size S η π Δ) (hc : CtorCodes D G F.decls.size S η π Δ) :
    G.DeclaresBlock D E F.decls.size S η := by
  refine ⟨hg, ?_⟩
  intro s
  have ⟨cs, hl, hi, hn⟩ := hs.constructors hk s
  have ⟨hpos, Θ, hco⟩ := hσ s
  let sort : Frontend.SortDecl := ⟨(S.sorts s).name, (S.sorts s).indicesRev.reverse,
    (S.sorts s).level, (S.sorts s).shapes.map (·.decl)⟩
  refine ⟨cs, hl, hi, hpos, ⟨π, sort, hπ, hp, ?_, ⟨_, hco⟩, ?_⟩, ?_⟩
  · simp [Frontend.Declaration.block, sort, s.isLt]
  · intro c
    have ⟨q, τ, Ξ, hx, hτ, hid, hcode, _⟩ := hc s c
    refine ⟨q, (Template.shape S s c).decl, τ, hn c _ hx.1, ?_, hτ, hid, ⟨_, hcode⟩⟩
    have hlt : c.val < (S.sorts s).shapes.size := c.isLt
    simp [sort, Template.shape, hlt]
    rfl
  intro c
  have ⟨q, _, _, ⟨hx, _, he⟩, _⟩ := hc s c
  exact ⟨q, hx, hn c _ hx, _, he, rfl⟩

variable {p : Nat} {a : FConst} {d : FInductive}
  {ζ₀ : Sigs} {D₀ : Interpretation ζ₀} {E₀ : Env ζ₀}

theorem Ctors.entry (hk : Ctors F.decls.size S A I.types.length G)
    (hg : G.get? p = some a) (hn : ∀ q n, a.entry ≠ .ctor q n) : A.get? p = some a := by
  rcases Nat.lt_or_ge p A.decls.size with hl | hl
  · exact (hk.active.before hl).symm.trans hg
  have ⟨_, _, _, _, he⟩ := hk.entries p hl (PArray.lt_size_of_getElem? hg)
  exact (hn _ _ (congrArg FConst.entry (Option.some.inj (hg.symm.trans he)))).elim

theorem Sorts.old (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G)
    (hg : G.get? p = some a) (hn : ∀ q n, a.entry ≠ .ctor q n)
    (hi : ∀ i, a.entry ≠ .inductive i) : F.get? p = some a := by
  rcases hs.active_entry (hk.entry hg hn) with ho | ⟨_, i, _, rfl⟩
  · exact ho
  exact (hi i rfl).elim

theorem Sorts.classify (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G)
    (hv : D₀.Valid F E₀) (hi : G.inductive? p = some d) :
    F.inductive? p = some d ∨ ∃ s : Fin I.types.length, p = F.decls.size + s.val := by
  have ⟨c, hg, hd⟩ := Option.bind_eq_some_iff.mp hi
  split at hd
  · next i he =>
    have hc := hk.entry hg (fun _ _ => by rw [he]; nofun)
    exact (entry hs.active hs.activeSize hc).imp_left fun ho =>
      hv.inductive?_of_get? (hk.active.trans hs.active) ho hi
  cases hd

theorem Ctors.table (hk : Ctors F.decls.size S A I.types.length G) :
    G.table = A.table := by
  rw [hk.env]

theorem Sorts.inductives (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G) (hv : D₀.Valid F E₀)
    (hi : F.Inductives D) (hb : G.DeclaresBlock D E F.decls.size S η) :
    G.Inductives D := by
  intro p a d hg hd
  rcases hs.classify hk hv hd with ho | ⟨s, rfl⟩
  · have ⟨c, hc, _⟩ := Option.bind_eq_some_iff.mp ho
    cases Option.some.inj (((hk.active.trans hs.active).get _ _ hc).symm.trans hg)
    have ⟨B, μ, s, ht, hι, hp, he, hfamily⟩ := hi p a d hc ho
    refine ⟨B, μ, s, ?_, hι, hp, he, hfamily⟩
    rw [hk.table, hs.table]
    · exact ht
    intro t _ heq
    have hn := (hs.sorts t t.isLt).name
    rw [heq, (FEnv.lookup_eq_some_iff.mp (hv.entries _ _ hc).1).1] at hn
    cases Option.some.inj hn
    exact Nat.not_lt_of_le (Nat.le_add_right _ _) (PArray.lt_size_of_getElem? hc)
  have ⟨_, hl, hi, hp, hf, _⟩ := hb.sorts s
  cases Option.some.inj (hd.symm.trans hi)
  have ⟨_, _, hc, he⟩ := FEnv.lookup_eq_some_iff.mp hl
  cases Option.some.inj (hc.symm.trans hg)
  refine ⟨S.block, η, s, ?_, rfl, hp.symm, rfl, hf⟩
  rw [he, hk.table]
  exact (hs.sorts s s.isLt).table

theorem Sorts.fields (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G) (hv : D₀.Valid F E₀)
    (hf : F.Fields D) (hσ : SortCodes D F.decls.size S η π Δ)
    (hc : CtorCodes D G F.decls.size S η π Δ) : G.Fields D := by
  intro p d hd
  rcases hs.classify hk hv hd with ho | ⟨s, rfl⟩
  · have ⟨μ, s, ρ, Γ, Θ, hp, he, hco, hh⟩ := hf p d ho
    refine ⟨μ, s, ρ, Γ, Θ, hp, he, hco, ?_⟩
    intro c
    have ⟨q, decl, τ, Ξ, hq, hg, h⟩ := hh c
    exact ⟨q, decl, τ, Ξ, hq, (hk.active.trans hs.active).get _ _ hg, h⟩
  have ⟨_, _, hi, hn⟩ := hs.constructors hk s
  cases Option.some.inj (hd.symm.trans hi)
  have ⟨hp, Θ, hco⟩ := hσ s
  refine ⟨η, s, π, Δ s, Θ, hp.symm, rfl, hco, ?_⟩
  intro c
  have ⟨q, τ, Ξ, ⟨hl, _, hg⟩, _, _, he, hfield⟩ := hc s c
  exact ⟨q, _, τ, Ξ, hn c q hl, hg, rfl, he, hfield⟩

theorem Sorts.valid (hs : Sorts F I S I.types.length (T, A))
    (hk : Ctors F.decls.size S A I.types.length G) (hv : F.Valid D₀ E₀)
    (pre : E₀.Prefix E) (hd : D.Extends pre.sigs D₀) (hw : D.WF G E)
    (hσ : SortCodes D F.decls.size S η π Δ) (hc : CtorCodes D G F.decls.size S η π Δ)
    (hb : G.DeclaresBlock D E F.decls.size S η) : G.Valid D E := by
  have hf := hk.active.trans hs.active
  have ha := hs.env
  dsimp only at ha
  have hg := hk.env
  have hi := hv.inductives.map hd (G := F) (fun _ _ _ hc hi => ⟨hc, hi, rfl⟩)
  have hfields := hv.fields.map hd (.refl F) (fun _ _ => id)
  refine ⟨hw, hs.inductives hk hv.wf.valid hi hb, hv.naturals.mono hf ?_ ?_,
    hv.accelerates.map hf pre hd hv.wf.valid ?_, hv.offsets.map hf pre hd hv.wf.valid ?_,
    hv.analyzed.mono hf ?_, hs.fields hk hv.wf.valid hfields hσ hc,
    hv.quotients.map hd ?_, hv.recursors.map hv.wf.valid pre hd hf ?_⟩
  · rw [hg, ha]
  · rw [hg, ha]
  · rw [hg, ha]
  · rw [hg, ha]
  · intro _ _ hx _ _ he
    exact hs.old hk hx (fun _ _ => by rw [he]; nofun) (fun _ => by rw [he]; nofun)
  · intro _ _ hx _ he
    exact hs.old hk hx (fun _ _ => by rw [he]; nofun) (fun _ => by rw [he]; nofun)
  intro _ _ hx _ he
  exact hs.old hk hx (fun _ _ => by rw [he]; nofun) (fun _ => by rw [he]; nofun)

theorem registerNat_extends (I : EInductive ExprRef) (G : FEnv) :
    (registerNat I G).Extends G := by
  unfold registerNat
  split
  · exact ⟨.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
  exact .refl _

theorem registerNat_valid (I : EInductive ExprRef) (h : G.Valid D E) :
    (registerNat I G).Valid D E := by
  unfold registerNat
  split
  · next hn =>
    have hf := registerNat_extends I G
    rw [registerNat, ite_eq_left hn] at hf
    exact h.mono hf rfl rfl (fun _ _ _ _ _ => rfl) ⟨fun _ he => he, rfl⟩
      (h.accelerates.map hf .refl (.refl D) h.wf.valid rfl)
      (h.offsets.map hf .refl (.refl D) h.wf.valid rfl)
  exact h

end

section

variable {ζ : Sigs} {D : Interpretation ζ} {F : FEnv} {E : Env ζ} {ι : IndSig}
  {m n : Nat} {S : Declaration m} {η : Head ζ (.inductive S.sig)}

private theorem eqShape {B : Frontend.Block} (h : checkEqShape B) :
    ∃ u sort ctor, B.levelParams = [u] ∧ B.params = [.sort (.param u), .bvar 0] ∧
      B.sorts[0]? = some sort ∧ sort.indices = [.bvar 1] ∧ sort.level = .zero ∧
      sort.ctors[0]? = some ctor ∧ ctor.indices = [.bvar 0] := by
  simp only [checkEqShape, Id.run] at h
  iterate 7
    split at h
    case h_2 => contradiction
  have huv := eq_of_beq h
  cases huv
  exact ⟨_, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption⟩

private theorem identify {p : Nat} {μ : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hι : ι = Eq.sig) (hn : F.lookup ``Eq = some p)
    (hd : D.Declares p (FInductive.ind μ s (Equiv.refl _)))
    (hl : (E.get μ).block.level = .zero)
    (hp : ∀ i : Fin ι.nparams, i.val = 0 → ∃ j : Param ι.nlevels, j.val = 0 ∧
      (E.get μ).block.params.entry (Nat.zero_le i.val) i.isLt = .sort (.param j))
    (hv : ∀ i : Fin ι.nparams, i.val = 1 → ∃ j : Fin i.val, j.val = 0 ∧
      (E.get μ).block.params.entry (Nat.zero_le i.val) i.isLt = .var j)
    (hi : ∀ i, ∃ j, j.val = 0 ∧ ((E.get μ).block.indices s).proj i = .var j)
    (hc : ∀ c i, ∃ j, j.val = 1 ∧ ((E.get μ).block.ctors s c).targetIndices i = .var j) :
    ∃ η, F.DeclaresEq D η ∧ (E.get η).block = Eq.block := by
  subst ι
  have hs : s = 0 := Subsingleton.elim _ _
  subst s
  refine ⟨μ, ⟨p, hn, ?_⟩, ?_⟩
  · convert hd using 1
    simp [FInductive.ind, FInductive.args, Frontend.splitPermuted, IndArgs.ind, Quot.eqApp,
      funext_iff, Fin.appendEquiv]
  let J := (E.get μ).block
  have hparams : J.params = Eq.block.params := by
    have ⟨u, hu, hu'⟩ := hp 0 rfl
    have ⟨v, hv, hv'⟩ := hv 1 rfl
    rw [show u = 0 from Fin.ext hu] at hu'
    rw [show v = (0 : Fin 1) from Fin.ext hv] at hv'
    refine Ctx.ext (k := 2) _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [Ctx.proj_eq_entry]
      exact hu'
    rw [Ctx.proj_eq_entry]
    exact hv'
  have hindices : J.indices = Eq.block.indices := by
    refine funext (Fin.forall_fin_one.mpr (Ctx.ext _ _ (Fin.forall_fin_one.mpr ?_)))
    have ⟨j, hj, he⟩ := hi 0
    rw [show j = 0 from Fin.ext hj] at he
    exact he
  have hctors : J.ctors = Eq.block.ctors := by
    refine funext (Fin.forall_fin_one.mpr (funext (Fin.forall_fin_one.mpr ?_)))
    have ho : (J.ctors 0 0).ordinary = Eq.ctorDecl.ordinary := funext nofun
    have hp : (J.ctors 0 0).positive = Eq.ctorDecl.positive := funext nofun
    have ht : (J.ctors 0 0).targetIndices = Eq.ctorDecl.targetIndices := by
      funext i
      have ⟨j, hj, he⟩ := hc 0 i
      rw [show j = 1 from Fin.ext hj] at he
      exact he
    exact congr(Ctor.mk $ho $hp $ht)
  have hinputs : J.inputs = Eq.block.inputs := funext nofun
  have hlevels : J.inputLevels = (@Eq.block ζ).inputLevels := funext nofun
  exact congr(Inductive.mk $hparams $hinputs $hlevels $hindices $hl $hctors)

private theorem perm {o : Frontend.FieldOrder} (h : o.perm n = some (Equiv.refl _)) :
    o.size = n ∧ ∀ i : Fin o.size, o.toMeta[i] = i := by
  unfold Frontend.FieldOrder.perm at h
  have ⟨⟨hs⟩, _, hp⟩ := Option.bind_eq_some_iff.mp h
  subst n
  have he : (⟨fun i => o.toMeta[i], fun i => o.toLean[i], o.left, o.right⟩ :
    Equiv.Perm (Fin o.size)) = Equiv.refl _ := Option.some.inj hp
  exact ⟨rfl, fun i => DFunLike.congr_fun he i⟩

private theorem parameter {o : Frontend.FieldOrder} (h : o.perm n = some (Equiv.refl _))
    (k p q : Nat) (hk : k < p) (hp : p ≤ n) (hq : p ≤ q) :
    Frontend.paramScope o p q k = some ⟨p - 1 - k, by omega⟩ := by
  have ⟨hs, hi⟩ := perm h
  have hlt : p - 1 - k < o.size := by omega
  have hv : o.toMeta[p - 1 - k]? = some ⟨p - 1 - k, hlt⟩ :=
    (getElem?_pos o.toMeta _ hlt).trans (congrArg some (hi ⟨_, hlt⟩))
  simp [Frontend.paramScope, hk, hv, show p - 1 - k < q by omega]

private theorem counts (hι : ι = Eq.sig) (s : Fin ι.nsorts) :
    ι.nindices s = 1 ∧ ∀ c : Fin (ι.nctors s),
      c.val = 0 ∧ (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nposFields = 0 := by
  subst ι
  exact ⟨rfl, fun c => ⟨congrArg Fin.val (Subsingleton.elim c 0), rfl, rfl⟩⟩

private theorem eqData {s : Fin m} (hs : s.val = 0) (hι : S.sig = Eq.sig)
    (h : checkEqShape S.block) :
    ∃ u, S.levelParams = [u] ∧ S.params = [.sort (.param u), .bvar 0] ∧
      (S.sorts s).indicesRev.reverse = [.bvar 1] ∧ (S.sorts s).level = .zero ∧
      ∀ c : Fin (S.sig.nctors s), (Template.shape S s c).decl.indices = [.bvar 0] := by
  have ⟨u, sort, ctor, hl, hp, hs', hi, hv, hc, ht⟩ := eqShape h
  rw [← hs] at hs'
  simp only [Frontend.Declaration.block, Array.getElem?_ofFn, dite_eq_left s.isLt] at hs'
  cases hs'
  refine ⟨u, hl, hp, hi, hv, ?_⟩
  intro c
  rw [← ((counts hι s).2 c).1] at hc
  have hlt : c.val < (S.sorts s).shapes.size := c.isLt
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hlt, Option.map_some] at hc
  cases hc
  exact ht

private theorem eqIndex {s : Fin m} (i : Fin (S.sig.nindices s))
    (hn : S.sig.nparams = 2) (hl : S.params.length = 2) (hi : i.val = 0)
    (hπ : S.order.perm 2 = some (Equiv.refl _))
    (hr : (S.sorts s).indicesRev.reverse = [.bvar 1]) :
    Template.index S s i = .bvar 1 := by
  have he := parameter hπ 1 2 S.sig.nparams (by decide) le_rfl (by omega)
  have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
  rw [hi']
  simp [Template.index, Template.binder, reorder, hl, hn, hr,
    Frontend.Scope.pushN, EExpr.rename, he]

private theorem eqTarget {s : Fin m} {c : Fin (S.sig.nctors s)}
    (hn : S.sig.nparams = 2) (hf : (S.sig.ctors s c).nfields = 0)
    (hp : (S.sig.ctors s c).nposFields = 0)
    (hπ : S.order.perm 2 = some (Equiv.refl _))
    (ht : (Template.shape S s c).decl.indices = [.bvar 0]) :
    Template.target S s c = [.bvar 0] := by
  have he := parameter hπ 0 2 2 (by decide) le_rfl le_rfl
  have hs := (perm hπ).1
  simp [Template.target, Template.scope, ht, hf, hp, hn, reorder, EExpr.rename,
    Frontend.fieldScope, hs, he]

private theorem eqLevel {lps : List Lean.Name} {u : Lean.Name}
    (hl : lps = [u]) {e : Expr ζ lps.length n}
    (hg : F.Generates D lps (.sort (.param u)) e) :
    ∃ j : Param lps.length, j.val = 0 ∧ e = .sort (.param j) := by
  subst lps
  cases hg with
  | sort hx =>
    rw [readLevelExpr, List.finIdxOf?_cons, ite_eq_left (beq_self_eq_true u)] at hx
    cases hx
    exact ⟨_, rfl, rfl⟩

private theorem eqVar {lps : List Lean.Name} {k x : Nat} {e : Expr ζ lps.length n}
    (hg : F.Generates D lps (.bvar k) e) (hx : x + k + 1 = n) :
    ∃ j : Fin n, j.val = x ∧ e = .var j := by
  cases hg with
  | bvar j hj => exact ⟨j, by omega, rfl⟩

theorem declaresEq {start : Nat} {s : Fin m} (hb : F.DeclaresBlock D E start S η)
    (hn : (S.sorts s).name = ``Eq) (hs : s.val = 0) (hι : S.sig = Eq.sig)
    (h : checkEqShape S.block) :
    ∃ η, F.DeclaresEq D η ∧ (E.get η).block = Eq.block := by
  have ⟨u, hl, hp, hi, hv, hc⟩ := eqData hs hι h
  have ⟨_, hq, _, _, ⟨π, _, hπ, hπ', _, hd, _⟩, _⟩ := hb.sorts s
  have h₂ : S.sig.nparams = 2 := congrArg (·.nparams) hι
  have h₀ : S.sig.nnestables = 0 := congrArg (·.nnestables) hι
  have ⟨h₁, hz⟩ := counts hι s
  obtain rfl := hπ' (.inr h₀)
  change S.order.perm _ = some (Equiv.refl _) at hπ
  have hπ' : S.order.perm 2 = some (Equiv.refl _) := by
    rw [h₂, h₀] at hπ
    exact hπ
  rw [hn] at hq
  refine identify hι hq hd ?_ ?_ ?_ ?_ ?_
  · symm
    simpa [ReadsLevel, hv, readLevelExpr] using! hb.templates.level s
  · intro i he
    have ⟨e, ht, hg⟩ := hb.templates.params i
    obtain rfl : e = .sort (.param u) := by
      simpa [Template.parameter, hπ, hp, he, reorder, EExpr.rename] using ht.symm
    exact eqLevel hl hg
  · intro i he
    have ⟨e, ht, hg⟩ := hb.templates.params i
    have hr := parameter hπ' 0 1 i.val (by decide) (by decide) (by omega)
    obtain rfl : e = .bvar 0 := by
      simpa [Template.parameter, hπ, hp, he, reorder, EExpr.rename, hr] using ht.symm
    exact eqVar hg (by omega)
  · intro i
    have hg := hb.templates.indices s i
    have hlt : i.val < S.sig.nindices s := i.isLt
    rw [eqIndex i h₂ (by rw [hp]; rfl) (by omega) hπ' hi] at hg
    exact eqVar hg (by omega)
  intro c i
  have ⟨_, hfo, hfp⟩ := hz c
  have ⟨x, hx, hg⟩ := (hb.templates.targets s c).2 i
  have hlt : i.val < S.sig.nindices s := i.isLt
  have he : i.val = 0 := by omega
  rw [eqTarget h₂ hfo hfp hπ' (hc c), he] at hx
  cases Option.some.inj hx
  exact eqVar hg (by omega)

end

end stageInductive

open stageInductive

variable {ζ ζ' : Sigs} {D : Interpretation ζ} {D' : Interpretation ζ'}
  {E : Env ζ} {E' : Env ζ'} {F T A G H : FEnv}
  {I : EInductive ExprRef} {S : Declaration I.types.length}

theorem stageInductive.Sorts.registrations {η : Head ζ' (.inductive S.sig)}
    (hs : Sorts F I S I.types.length (T, A)) (hk : Ctors F.decls.size S A I.types.length G)
    (hr : F.Registrations D E) (pre : E.Prefix E') (hd : D'.Extends pre.sigs D)
    (hb : G.DeclaresBlock D' E' F.decls.size S η) : G.Registrations D' E' := by
  intro name b h
  rw [hk.table] at h
  by_cases hn : ∃ s, (S.sorts s).name = name
  · obtain ⟨s, rfl⟩ := hn
    cases Option.some.inj (h.symm.trans (hs.sorts s s.isLt).table)
    exact .ind ⟨_, S, η, s, rfl, rfl, rfl, hb⟩ (declaresEq hb)
  rw [hs.table _ (fun s _ he => hn ⟨s, he⟩)] at h
  exact (hr _ _ h).map pre hd (hk.active.trans hs.active)

theorem stageInductive_valid (h : F.Valid D E) (hr : F.Registrations D E)
    (hst : stageInductive F I S = some (T, H)) (J : Inductive ζ S.sig)
    (hw : InductiveWF E J) (hg : F.GeneratesBlock D S J)
    (π : Equiv.Perm (Fin (S.sig.nparams + S.sig.nnestables)))
    (hπ : S.order.perm _ = some π)
    (hp : S.sig.nparams = 0 ∨ S.sig.nnestables = 0 → π = Equiv.refl _)
    (Δ : Fin I.types.length → Ctx ζ S.sig.nlevels 0 (S.sig.nparams + S.sig.nnestables))
    (hs : ∀ s, Template.TypedSort F D E I S J (Δ s) π s) :
    ∃ D' : Interpretation (ζ.snoc (.inductive S.sig)), D'.Extends (.step .refl) D ∧
      T.Extends F ∧ T.Valid D' (E.snoc (.inductive J)) ∧
      (∀ s, ∃ p, T.lookup (S.sorts s).name = some p ∧ D'.Declares p (FInductive.ind .here s π)) ∧
      (TypedCtors T H D' (E.snoc (.inductive J)) S .here π (fun s => (Δ s).map (.step .refl)) →
        ∃ D'' : Interpretation (ζ.snoc (.inductive S.sig)), D''.Extends le_rfl D' ∧
          H.Extends F ∧ H.Valid D'' (E.snoc (.inductive J)) ∧
          H.Registrations D'' (E.snoc (.inductive J)) ∧
          H.DeclaresBlock D'' (E.snoc (.inductive J)) F.decls.size S .here ∧
          H.source.Extends T.source ∧ (∀ n p, T.lookup n = some p → H.lookup n = some p)) := by
  obtain ⟨hne, _, A, G, hsort, hk, rfl⟩ := layout hst
  have ⟨D₁, hd₁, ht, ha, hσ⟩ := hsort.prepare h hne J hw π Δ hs
  refine ⟨D₁, hd₁, hsort.pending, ht, ?_, ?_⟩
  · intro s
    have ⟨_, _, he⟩ := hσ s
    exact ⟨_, hsort.pending_lookup s, _, he⟩
  intro hc
  have hproj (s : Fin I.types.length) (ha : (S.sorts s).hasProjections) :
      S.sig.nctors s = 1 := by
    have he : S.sig.hasProjections[s] = (S.sorts s).hasProjections :=
      Vector.getElem_ofFn (f := fun s => (S.sorts s).hasProjections) s.isLt
    exact (hw.flags.projections s (he.trans ha)).2.1
  have he := registerNat_extends I G
  have ⟨D₂, hd₂, hw₂, hc₂⟩ := hk.complete hsort he ha ht.wf.supported hσ hproj hc
  let E' := E.snoc (.inductive J)
  have pre : E.Prefix E' := .step .refl
  have hd : D₂.Extends pre.sigs D := hd₂.trans hd₁
  have hf := hk.active.trans hsort.active
  have hσ₂ := hσ.mono hd₂
  have hb : G.DeclaresBlock D₂ E' F.decls.size S .here := by
    apply hsort.declare hk _ hπ hp hσ₂ hc₂
    rw [Env.get_here, Entry.block_map]
    exact hg.map hd hf
  have hv := hsort.valid hk h pre hd hw₂ hσ₂ hc₂ hb
  have hr' := hsort.registrations hk hr pre hd hb
  have htab : (registerNat I G).table = G.table := by unfold registerNat; split <;> rfl
  refine ⟨D₂, hd₂, he.trans hf, registerNat_valid I hv, hr'.map .refl (.refl D₂) he htab,
    ?_, he.source.trans (hk.active.source.trans hsort.source), ?_⟩
  · simpa using hb.map .refl (.refl D₂) he
  exact fun n p hn => he.lookup _ _ (hk.active.lookup _ _ (hsort.lookup n p hn))

end Metalean.Checker.Fast

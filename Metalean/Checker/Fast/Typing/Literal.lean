/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Reduction
public import Metalean.Checker.Fast.Typing.Application

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Typing.Context
import Metalean.Typing.Substitution
import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration
open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a : LocalArena}
  {ρ : Nat → Option Nat} {i f r t u : ExprId} {p q k : Nat} {l : LevelId} {c : FConst}
  {η : Head ζ (.inductive Nat.sig)} {μ : Head ζ (.inductive List.sig)}
  {T U : Expr ζ 0 0}
  {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {inferSortedLevel : ExprId → Bool → CheckM LevelId}

theorem FEnv.Inductives.natAt (hi : F.Inductives D) (hw : D.Valid F E)
    (hn : F.Naturals) (hp : F.nat = some p) :
    ∃ η : Head ζ (.inductive Nat.sig), D.head ``Nat = some ⟨_, η⟩ ∧
      D.code p 0 = some (.nat η) := by
  have h := Option.isSome_iff_exists.mpr ⟨_, hp⟩
  have ⟨_, hη⟩ := hw.nat hn h
  have ⟨_, _, _, hl, _, _, hc, _⟩ := hi.natCode hw hn h hη
  cases Option.some.inj (hl.symm.trans (FEnv.inductiveOf_signature (hn.nat p hp)).1)
  exact ⟨_, hη, hc⟩

theorem ExprId.Linked.defHead {name : Lean.Name} (h : Linked a D i)
    (hw : D.WF F E) (hp : F.lookup name = some p) (hc : F.get? p = some c)
    (hd : ∃ v hints, c.entry = .def v hints) (hi : a.node? i = some (.const p #[])) :
    ∃ g : Head ζ (.const .def 0), D.head name = some ⟨_, g⟩ ∧ D.code p 0 = some (.const g ![]) := by
  have ⟨_, ht⟩ := h.of_const hi
  have hs := hw.supported.code_levels hc ht
  have hl : F.DefAt p := by
    cases c with
    | mk name ls t entry =>
      obtain ⟨v, hints, rfl⟩ := hd
      have hl : ls.length = 0 := hs
      cases List.length_eq_zero_iff.mp hl
      exact ⟨_, _, _, _, hc⟩
  have ⟨_, _, hc', he⟩ := FEnv.lookup_eq_some_iff.mp hp
  cases Option.some.inj (hc'.symm.trans hc)
  have hh := (hw.valid.entries _ _ hc).2.1
  exact ⟨_, he ▸ hh.trans (hl.resolve.atPosition hw.valid).lookup, hl.code hw.valid rfl⟩

theorem ExprId.Denotes.monomorphic {m : Nat} (hn : a.node? i = some (.const p #[]))
    (hc : D.code p 0 = some T) : Denotes a D ρ k i (T.wkClosed : Expr ζ 0 m) := by
  have h := const_nil (ρ := ρ) (n := m) (ℓ := 0) (k := k) hn hc
  have he : (![] : Param 0 → Level 0) = Level.param := Subsingleton.elim _ _
  rw [he, Expr.instL_param] at h
  exact h

def Payload (a : LocalArena) (D : Interpretation ζ) (E : Env ζ)
    (name ofNat : Lean.Name) (ι : IndSig) (ty : Head ζ (.inductive ι) → Expr ζ 0 0)
    (u xs : ExprId) : Prop :=
  ∃ (η : Head ζ (.inductive Nat.sig)) (μ : Head ζ (.inductive List.sig))
    (χ : Head ζ (.inductive ι)) (g : Head ζ (.const .def 0)) (v : Expr ζ 0 0)
    (j : Nat) (ts : ExprId),
    D.head ``Nat = some ⟨_, η⟩ ∧ D.head ``List = some ⟨_, μ⟩ ∧
    D.head name = some ⟨_, χ⟩ ∧ D.head ofNat = some ⟨_, g⟩ ∧
    (∀ {n ρ}, ExprId.Denotes a D ρ 0 u ((ty χ).wkClosed : Expr ζ 0 n)) ∧
    a.node? xs = some (.fvar j ts) ∧ ExprId.Denotes a D (fun _ => none) 0 ts v ∧
    E[#t[]] ⊢ v typ ∧ E[#t[]] ⊢ Expr.listNil μ .zero (ty χ) : v ∧
    ∀ k ys, E[#t[]] ⊢ ys : v →
      E[#t[]] ⊢ Expr.listCons μ .zero (ty χ) (.op₁ g (.natLit η k)) ys : v

private theorem ExprId.Denotes.ofNatType {j : ExprId} (h : a.node? j = some (.forallE t u))
    (ht : a.node? t = some (.const p #[])) (hn : D.code p 0 = some (.nat η))
    (hu : a.node? u = some (.const q #[])) (hc : D.code q 0 = some T) (hT : E[#t[]] ⊢ T typ) :
    Denotes a D ρ 0 j (Expr.forallE (.nat η) T.wk) ∧ E[#t[]] ⊢ Expr.forallE (.nat η) T.wk typ := by
  have ⟨_, hh⟩ := (Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) η 0).regular
  have ⟨_, ht'⟩ := hT
  exact ⟨.forallE h (.monomorphic ht hn) (.monomorphic hu hc),
    _, .forallEDF hh (ht'.wk _) (ht'.wk _)⟩

private theorem ExprId.Denotes.levelZero {m : Nat} {g : Expr ζ 1 0}
    (hn : a.node? f = some (.const p #[l])) (hc : D.code p 1 = some g)
    (hl : LevelId.Denotes a.level? l (RawLevel.zero : RawLevel 0)) :
    Denotes a D ρ k f (g{(fun _ => .zero : Param 1 → Level 0)}.wkClosed : Expr ζ 0 m) :=
  const_of_size (us := fun _ => RawLevel.zero) hn hc rfl (Fin.forall_fin_one.mpr hl)

private theorem ExprId.Denotes.payloadType {ts : ExprId} {j : LevelId} (hw : D.WF F E)
    (hp : F.inductiveOf ``List List.sig #[``List.nil, ``List.cons] = some p)
    (hl : LevelId.Denotes a.level? l (RawLevel.zero : RawLevel 0))
    (hf : a.node? f = some (.const p #[l])) (ht : a.node? ts = some (.app f #[u]))
    (hu : ∀ {n ρ}, Denotes a D ρ 0 u (U.wkClosed : Expr ζ 0 n))
    (ha : a.WF) (hi : Linked a D ts) (hs : Caches.Stable a D E (ts.Sorted j true)) :
    ∃ (μ : Head ζ (.inductive List.sig)) (v : Expr ζ 0 0),
      D.head ``List = some ⟨_, μ⟩ ∧
      (∀ {n ρ}, Denotes a D ρ 0 ts (v.wkClosed : Expr ζ 0 n)) ∧ E[#t[]] ⊢ v typ := by
  have ⟨μ, hμ⟩ := hw.valid.inductiveOf hp
  have ⟨g, hc⟩ := (hi.of_app ht).1.of_const hf
  let v := Expr.app (g{(fun _ => .zero : Param 1 → Level 0)}) U
  have ht {n ρ} : Denotes a D ρ 0 ts (v.wkClosed : Expr ζ 0 n) := by
    unfold v
    rw [Expr.wkClosed_app]
    exact app (xs := #[u]) (args := ![U.wkClosed]) ht
      (.levelZero hf hc hl) (Fin.forall_fin_one.mpr hu)
  have ⟨_, _, hv⟩ := hs.apply ha hw.env .nil .nil (ht (n := 0)) nofun
  exact ⟨_, v, hμ, ht, _, hv⟩

theorem ExprId.Denotes.application {m n : Nat} {ls : Array LevelId} {args : Array ExprId}
    {e : Expr ζ m n} {j : Nat} (hE : E ⊢ ok) (hc : D.Declares p e)
    (hf : a.node? f = some (.const p ls)) (hl : ls.size = m)
    (hz : ∀ i : Fin m, LevelId.Denotes a.level? ls[i.val] (.zero : RawLevel 0))
    (hr : a.node? r = some (.app f args))
    (ys : Fin n → Expr ζ 0 j) (hs : args.size = n)
    (hx : ∀ i, Denotes a D ρ 0 args[i.val] (ys i)) :
    ∃ v, Denotes a D ρ 0 r v ∧ Step E v (e{fun _ : Param m => (.zero : Level 0)}.subst ys) := by
  have ⟨g, hg, he⟩ := hc.application hE (fun _ => .zero) ys
  exact ⟨_, app_of_size (args := ys) hr
    (const_of_size (us := fun _ => (RawLevel.zero : RawLevel 0)) hf hg hl hz) hs hx, he⟩

private theorem Payload.cons {x ys : Expr ζ 0 0} (hx : E[#t[]] ⊢ x : U) (hy : E[#t[]] ⊢ ys : T)
    (h : E[#t[T, U.wk]] ⊢ Expr.listCons μ .zero U.wk.wk (.var 1) (.var 0) : T.wk.wk) :
    E[#t[]] ⊢ Expr.listCons μ .zero U x ys : T := by
  have hσ : E[#t[]] ⊢ ((Metalean.Subst.id.extend ys).extend x) ⊣ #t[T, U.wk] :=
    SubstEq.extend (by simpa [Expr.wk_subst_extend] using hx)
      (SubstEq.extend (by simpa using hy) .nil)
  have ht := h.substitution hσ
  rw [Expr.wk_subst_extend, Expr.wk_subst_extend, Expr.subst_id] at ht
  convert ht using 1
  all_goals
    dsimp [Expr.listCons, Expr.subst]
    congr 1 <;> try exact Subsingleton.elim ..
    · exact funext (Fin.forall_fin_one.mpr (by simp [Metalean.Subst.liftN, Expr.wk_subst_extend]))
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

theorem checkPayload_spec (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hc : CheckSpec F D E checkAgainst) (hs : SortSpec F D E inferSortedLevel)
    (name : Lean.Name) (ι : IndSig) (ctor ofNat : Lean.Name)
    (ty : Head ζ (.inductive ι) → Expr ζ 0 0)
    (ht : ∀ p, F.inductiveOf name ι #[ctor] = some p →
      ∃ χ, D.head name = some ⟨_, χ⟩ ∧ D.code p 0 = some (ty χ) ∧ E[#t[]] ⊢ ty χ typ) :
    CheckM.Spec F D E (fun _ => True) (fun (u, xs) a => Payload a D E name ofNat ι ty u xs)
      (checkPayload F inferSortedLevel checkAgainst name ι ctor ofNat) := by
  intro post
  constructor
  intro s ⟨hv, _, hp⟩
  vcgen -errorOnMissingSpec [checkPayload]
  rename_i hiu _ _ hu hq _ hget _ _ hdef _ hn' _ _ ht' _ _ _ hg _ s₁ _ hπ
  arena_mono s₁ at hv ht' hu hg
  have ⟨η, hη, hn⟩ := hi.natAt hw.valid hn hn'
  have ⟨χ, hχ, hcu, hu'⟩ := ht _ hiu
  have ⟨hd, ht⟩ := ExprId.Denotes.ofNatType (ρ := fun _ => none) hπ ht' hn hu hcu hu'
  refine hc.against hw.env hv .nil .nil (.const hg) hd ht ?_
  intro s₂ hv₂ _ hg' checked
  arena_mono s₂ at hg
  have ⟨g, hgon, hcode⟩ := hg'.defHead hw hq hget ⟨_, _, hdef⟩ hg
  have hgt := checked (.monomorphic hg hcode)
  have hnum (k : Nat) : E[#t[]] ⊢ Expr.op₁ g (.natLit η k) : ty χ := by
    simpa using hgt.app (Expr.natLit_typed η k)
  dsimp only [binderNameHint]
  vcgen -errorOnMissingSpec [literalApps_spec]
  rename_i hs' j _ _ _ hl hz _ _ _ hf s₃ _ ht
  arena_mono s₃ at hv₂ hf hu
  have ht := ht _ _ hf
  apply (hs _ _ _).le_wp s₃
  refine ⟨hv₂, ?_, ?_⟩
  · refine ⟨0, 0, _, _, .nil, .nil, .app ht (.const hf) ?_, fun _ _ => .nil, nofun⟩
    intro i hi
    obtain rfl : i = u := by simpa using hi
    exact .const hu
  intro _ s₄ hv₄ _ ⟨hlink, _, sorted⟩
  arena_mono s₄ at hl hu hf ht
  have hl := LevelId.Denotes.zero (ℓ := 0) hl hz
  have hdu {n ρ} : ExprId.Denotes s₄.arena D ρ 0 u ((ty χ).wkClosed : Expr ζ 0 n) :=
    .monomorphic hu hcu
  have ⟨μ, v, hμ, hts, hv⟩ := ExprId.Denotes.payloadType hw hs' hl hf ht hdu s₄.arenaWF hlink sorted
  dsimp only [binderNameHint]
  vcgen -errorOnMissingSpec [mkConst_spec, literalApps_spec]
  rename_i hp₀ _ hf₀ _ s₅ _ hr
  arena_mono s₅ at hv₄ hf₀ hl hdu hts
  have hc₀ := hi.ctorCode (s := 0) (c := 0) hw.valid hs' hμ rfl rfl hp₀ rfl (.inl rfl)
  have ⟨e, hd, step⟩ := ExprId.Denotes.application (ρ := fun _ => none) hw.env hc₀ hf₀ rfl
    (Fin.forall_fin_one.mpr hl) (hr _ _ hf₀) ![ty χ] rfl (Fin.forall_fin_one.mpr (hdu (n := 0)))
  rw [FInductive.listNil] at step
  refine hc.against hw.env hv₄ .nil .nil hd.allFVars (hts (n := 0)) hv ?_
  intro s₆ hv₆ he₆ _ checked
  have hnil := (step.eq .nil (checked (hd.mono he₆))).right
  dsimp only [binderNameHint]
  vcgen -errorOnMissingSpec [mkConst_spec, literalApps_spec]
  rename_i hxs _ _ _ s₇ hp₁ _ hf₁ x s₈ he₃ hx hlt _ s₉ _ hr
  arena_mono s₇ at hxs hts hdu
  have ⟨_, hinfo⟩ := LocalArena.info_of_node hxs
  have hne := (Nat.lt_of_lt_of_le (LocalArena.lt_of_info hinfo) hlt).ne
  have hρ := Locals.nil.snoc s₇.arenaWF hxs (hts (n := 0)) (by simp)
  have hρ := hρ.fresh he₃.arena s₈.arenaWF (hdu (n := 1)) hx hlt
  let ρ := Function.update (Function.update (fun _ => none) xs.idx (some 0)) x.idx (some 1)
  arena_mono s₉ at hv₆ hf₁ hxs hx hl hdu hρ hts
  have hc₁ := hi.ctorCode (s := 0) (c := 1) hw.valid hs' hμ rfl rfl hp₁ rfl (.inl rfl)
  have ⟨e, hd, step⟩ := ExprId.Denotes.application (ρ := ρ) hw.env hc₁ hf₁ rfl
    (Fin.forall_fin_one.mpr hl) (hr _ _ hf₁) ![(ty χ).wk.wk, .var 1, .var 0] rfl
    (Fin.forall_fin_succ.mpr ⟨hdu (n := 2), Fin.forall_fin_two.mpr
      ⟨.fvar 1 hx (by simp [ρ]) (by decide),
        .fvar 0 hxs (by simp [ρ, hne]) (by decide)⟩⟩)
  rw [FInductive.listCons] at step
  have hΓ : E[#t[v, (ty χ).wk]] ⊢ ok := .snoc (.snoc .nil hv) (hu'.wk _)
  have hv' := (hv.wk v).wk (ty χ).wk
  refine hc.against hw.env hv₆ hρ hΓ hd.allFVars (hts (n := 2) (ρ := ρ)) hv' ?_
  intro s₁₀ hv₁₀ _ _ checked
  arena_mono s₁₀ at hd hdu hxs hts
  have hcons := (step.eq hΓ (checked hd)).right
  dsimp only [binderNameHint]
  vcgen
  exact hp _ _ hv₁₀ (by arena_mono) ⟨η, μ, χ, g, v, _, _, hη, hμ, hχ, hgon,
    hdu, hxs, hts (n := 0), hv, hnil,
    fun k _ hy => Payload.cons (hnum k) hy hcons⟩

end

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {a : LocalArena}
  {ρ : Nat → Option Nat} {i r u xs : ExprId} {p : Nat} {l : LevelId}
  {G : FCtx} {check : Bool} {e t : Expr ζ 0 0}
  {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {inferSortedLevel : ExprId → Bool → CheckM LevelId}

theorem visit.literal (ha : a.WF) (hr : a.node? r = some (.const p #[]))
    (hc : D.code p 0 = some t) (hd : ∀ ρ, ExprId.Denotes a D ρ 0 i e)
    (ht : E[#t[]] ⊢ e : t) :
    ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
      Caches.Stable a D E (i.Infers G r check) := by
  have h := hd (fun _ => none)
  have hs := h.scoped ha
  refine ⟨h.linked, hs.of_le (Nat.zero_le _), ?_⟩
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ v ho _
  have hv := (hd ρ).mono he |>.map hD |>.castLE (Nat.zero_le ℓ)
  rw [show (Level.param ∘ Fin.castLE (Nat.zero_le ℓ) : Param 0 → Level ℓ) = ![]
    from Subsingleton.elim _ _] at hv
  have heq := (ho.closed hb (hs.mono he)).unique (hv.wkClosed n)
  subst v
  exact ⟨_, .const_nil (he.node hr) (hD.code _ _ _ hc),
    ((ht.map pre).instLevel (![] : Param 0 → Level ℓ)).wkClosed⟩

theorem visit.natLit_spec (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (G : FCtx) (i : ExprId) (check : Bool) (k : Nat) :
    Branch F D E G i check (.natLit k) (do intern (.const (← F.nat) #[])) := by
  intro post
  constructor
  intro s ⟨hv, ⟨_, ht⟩, hp⟩
  vcgen
  rename_i _ hn' _ s' he hr
  have ⟨η, hη, hc⟩ := hi.natAt hw.valid hn hn'
  arena_mono s' at hv ht
  exact hp _ _ hv he.arena
    (literal s'.arenaWF hr hc (fun _ => .natLit ht hη) (Expr.natLit_typed η k))

private theorem FEnv.Inductives.char (hi : F.Inductives D) (hw : D.Valid F E)
    (p : Nat) (hp : F.inductiveOf ``Char Char.sig #[``Char.mk] = some p) :
    ∃ χ, D.head ``Char = some ⟨_, χ⟩ ∧ D.code p 0 = some (Expr.char χ) ∧
      E[(#t[] : Ctx ζ 0 0 0)] ⊢ Expr.char χ typ := by
  have ⟨χ, hχ⟩ := hw.inductiveOf hp
  exact ⟨χ, hχ, hi.charCode hw hp hχ, _, by typing⟩

private theorem FEnv.Inductives.singleField {name ctor : Lean.Name}
    (hi : F.Inductives D) (hw : D.Valid F E)
    (p : Nat) (hp : F.inductiveOf name .singleField #[ctor] = some p) :
    ∃ χ : Head ζ (.inductive .singleField), D.head name = some ⟨_, χ⟩ ∧
      D.code p 0 = some (.ind χ 0 ![] ![] nofun ![]) ∧
      E[(#t[] : Ctx ζ 0 0 0)] ⊢ Expr.ind χ 0 ![] ![] nofun ![] typ := by
  have ⟨χ, hχ⟩ := hw.inductiveOf hp
  exact ⟨χ, hχ, hi.singleFieldCode hw hp hχ, _, by typing⟩

theorem visit.strLit_spec (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hc : CheckSpec F D E checkAgainst) (hs : SortSpec F D E inferSortedLevel)
    (G : FCtx) (i : ExprId) (check : Bool) (str : String) :
    Branch F D E G i check (.strLit str) (visit.strLit F inferSortedLevel checkAgainst) := by
  unfold visit.strLit
  intro post
  constructor
  intro s ⟨hv, ⟨_, ht⟩, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (checkPayload_spec hw hi hn hc hs ``Char Char.sig ``Char.mk ``Char.ofNat
    Expr.char (hi.char hw.valid) _).le_wp s
  refine ⟨hv, trivial, ?_⟩
  intro ⟨_, xs⟩ s₁ hv₁ _ ⟨η, μ, χ, g, v, _, _, hη, hμ, hχ, hg, _, hxs, hdv, hv, hnil, hcons⟩
  have hcs : E[#t[]] ⊢ Expr.charList η μ χ g str.toList : v := by
    induction str.toList with
    | nil => exact hnil
    | cons _ _ ih => exact hcons _ _ ih
  vcgen -errorOnMissingSpec [mkConst_spec]
  rename_i hq _ hget _ _ hdef _ s₂ _ he₂ hT
  apply (hs _ _ _).le_wp s₂
  refine ⟨hv₁.mono he₂,
    ⟨0, 0, _, _, .nil, .nil, .const hT, fun _ _ => .nil, nofun⟩, ?_⟩
  intro _ s₃ hv₃ he₃ ⟨hlink, _, sorted⟩
  have hT := he₃.node hT
  have ⟨T, hcode⟩ := hlink.of_const hT
  have hdt := ExprId.Denotes.monomorphic (m := 0) (k := 0) (ρ := fun _ => none) hT hcode
  have ⟨_, _, ht'⟩ := sorted.apply s₃.arenaWF hw.env .nil .nil hdt nofun
  have ht' : E[#t[]] ⊢ T typ := ⟨_, ht'⟩
  dsimp only [binderNameHint]
  vcgen -errorOnMissingSpec [literalApps_spec]
  rename_i f _ _ hf r s₄ _ hr
  arena_mono s₄ at hv₃ hf hxs hdv hT
  have hr := hr _ _ hf
  have hρ := Locals.nil.snoc s₄.arenaWF hxs hdv (by simp)
  have hΓ : E[#t[v]] ⊢ ok := .snoc .nil hv
  have hdt := ExprId.Denotes.monomorphic (m := 1) (k := 0)
    (ρ := Function.update (fun _ => none) xs.idx (some 0)) hT hcode
  refine hc.against hw.env hv₃ hρ hΓ (.app hr (.const hf) ?_) hdt (ht'.wk _) ?_
  · intro j hj
    obtain rfl : j = xs := by simpa using hj
    exact .fvar hxs (by simp)
  intro s₅ hv₅ _ hl checked
  arena_mono s₅ at hr hf hxs hT ht
  have ⟨f, hfo, hcf⟩ := (hl.of_app hr).1.defHead hw hq hget ⟨_, _, hdef⟩ hf
  have hd : ExprId.Denotes s₅.arena D (Function.update (fun _ => none) xs.idx (some 0))
      0 r (Expr.op₁ f (.var 0) : Expr ζ 0 1) :=
    .app (xs := #[xs]) (args := ![.var 0]) hr (.monomorphic hf hcf)
      (Fin.forall_fin_one.mpr (.fvar 0 hxs (by simp) (by decide)))
  have h := checked hd
  have hσ : E[#t[]] ⊢ Metalean.Subst.id.extend (Expr.charList η μ χ g str.toList) ⊣ #t[v] :=
    SubstEq.extend (by simpa using hcs) .nil
  have ht' : E[#t[]] ⊢ Expr.strLit η μ χ g f str : T := by
    have h := h.substitution hσ
    rw [Expr.wkClosed_subst] at h
    exact h
  dsimp only [binderNameHint]
  vcgen
  exact hp _ _ hv₅ (by arena_mono) (literal s₅.arenaWF hT hcode
    (fun _ => .strLit ht hη hμ hχ hg hfo) ht')

private theorem ExprId.Denotes.byteArrayMk {α : Head ζ (.inductive Array.sig)}
    {β χ : Head ζ (.inductive .singleField)} {p₁ p₂ k₁ k₂ : Nat} {f₁ f₂ m : ExprId}
    {v : Expr ζ 0 1} (hw : D.WF F E) (hi : F.Inductives D)
    (h₁ : F.inductiveOf ``Array Array.sig #[``Array.mk] = some p₁)
    (h₂ : F.inductiveOf ``ByteArray .singleField #[``ByteArray.mk] = some p₂)
    (hα : D.head ``Array = some ⟨_, α⟩) (hβ : D.head ``ByteArray = some ⟨_, β⟩)
    (hk₁ : F.lookup ``Array.mk = some k₁) (hk₂ : F.lookup ``ByteArray.mk = some k₂)
    (hf₁ : a.node? f₁ = some (.const k₁ #[l])) (hf₂ : a.node? f₂ = some (.const k₂ #[]))
    (hl : LevelId.Denotes a.level? l (.zero : RawLevel 0))
    (hm : a.node? m = some (.app f₁ #[u, xs])) (hr : a.node? r = some (.app f₂ #[m]))
    (hu : Denotes a D ρ 0 u (Expr.uint8 χ : Expr ζ 0 1)) (hv : Denotes a D ρ 0 xs v) :
    ∃ e, Denotes a D ρ 0 r e ∧ Step E e (.byteArrayMk χ α β v) := by
  have hc₁ := hi.ctorCode (s := 0) (c := 0) hw.valid h₁ hα rfl rfl hk₁ rfl (.inl rfl)
  have hc₂ := hi.ctorCode (s := 0) (c := 0) hw.valid h₂ hβ rfl rfl hk₂ rfl (.inr rfl)
  let w : Expr ζ 0 1 := .ctor α 0 0 ![.zero] ![] ![Expr.uint8 χ] ![] ![v]
  have ⟨e, hd, hs⟩ := application hw.env hc₁ hf₁ rfl (Fin.forall_fin_one.mpr hl)
    hm ![Expr.uint8 χ, v] rfl (Fin.forall_fin_two.mpr ⟨hu, hv⟩)
  rw [FInductive.arrayMk] at hs
  have ⟨g, hg, hs'⟩ := hc₂.application hw.env (fun _ => .zero) ![w]
  refine ⟨_, app (xs := #[m]) (args := ![e]) hr
    (const_of_size (us := fun _ => (RawLevel.zero : RawLevel 0)) hf₂ hg rfl nofun)
    (Fin.forall_fin_one.mpr hd), (Step.app .refl hs).trans ?_⟩
  rw [← FInductive.byteArrayMk]
  exact hs'

theorem visit.byteArrayLit_spec (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals)
    (hc : CheckSpec F D E checkAgainst) (hs : SortSpec F D E inferSortedLevel)
    (G : FCtx) (i : ExprId) (check : Bool) (bs : ByteArray) :
    Branch F D E G i check (.byteArrayLit bs)
      (visit.byteArrayLit F inferSortedLevel checkAgainst) := by
  unfold visit.byteArrayLit
  intro post
  constructor
  intro s ⟨hv, ⟨_, ht⟩, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (checkPayload_spec hw hi hn hc hs ``UInt8 .singleField ``UInt8.ofBitVec ``UInt8.ofNat
    Expr.uint8 (hi.singleField hw.valid) _).le_wp s
  refine ⟨hv, trivial, ?_⟩
  intro ⟨u, xs⟩ s₁ hv₁ _ ⟨η, μ, χ, g, T, _, _, hη, hμ, hχ, hg, hu, hxs, hdt, hT, hnil, hcons⟩
  have hbs : E[#t[]] ⊢ Expr.byteList η μ χ g bs.data.toList : T := by
    induction bs.data.toList with
    | nil => exact hnil
    | cons _ _ ih => exact hcons _ _ ih
  vcgen -errorOnMissingSpec [mkConst_spec, literalApps_spec]
  rename_i h₁ _ h₂ _ _ _ _ hl hz _ _ _ hk₁ _ hf₁ _ he₄ hm
    _ _ hget _ hr _ _ _ hk₂ _ hf₂ _ s₇ _ happ
  have hget' := (FEnv.inductiveOf_signature h₂).1
  cases Option.some.inj (hget'.symm.trans hget)
  have ⟨α, hα⟩ := hw.valid.inductiveOf h₁
  have ⟨β, hβ, hcode, hβt⟩ := hi.singleField hw.valid _ h₂
  have hf₁ := he₄.arena.node hf₁
  have hm := hm _ _ hf₁
  arena_mono s₇ at hv₁ hr hxs hdt hu hf₁ hf₂ hl hm
  have hρ := Locals.nil.snoc s₇.arenaWF hxs hdt (by simp)
  have hΓ : E[#t[T]] ⊢ ok := .snoc .nil hT
  let ρ := Function.update (fun _ => none) xs.idx (some 0)
  have hu' : ExprId.Denotes s₇.arena D ρ 0 u (Expr.uint8 χ : Expr ζ 0 1) := by
    have hd := hu (n := 1) (ρ := ρ)
    rw [← Expr.subst_closed _ Fin.elim0] at hd
    convert hd using 1
    simp [Expr.uint8]
  have ⟨_, hd, step⟩ := ExprId.Denotes.byteArrayMk hw hi h₁ h₂ hα hβ hk₁ hk₂
    hf₁ hf₂ (.zero hl hz) hm (happ _ _ hf₂) hu'
    (.fvar 0 hxs (by simp [ρ]) (by decide))
  have hdt := ExprId.Denotes.monomorphic (m := 1) (k := 0) (ρ := ρ) hr hcode
  refine hc.against hw.env hv₁ hρ hΓ hd.allFVars hdt (hβt.wk _) ?_
  intro s₈ hv₈ _ _ checked
  arena_mono s₈ at hd hr ht
  have h := (step.eq hΓ (checked hd)).right
  have hσ : E[#t[]] ⊢ Metalean.Subst.id.extend (Expr.byteList η μ χ g bs.data.toList) ⊣ #t[T] :=
    SubstEq.extend (by simpa using hbs) .nil
  have ht' : E[#t[]] ⊢ Expr.byteArrayLit η μ χ g α β bs : (Expr.byteArray β : Expr ζ 0 0) := by
    have h := h.substitution hσ
    rw [Expr.byteArrayMk_subst, Expr.wkClosed_subst] at h
    exact h
  dsimp only [binderNameHint]
  vcgen
  exact hp _ _ hv₈ (by arena_mono) (literal s₈.arenaWF hr hcode
    (fun _ => .byteArrayLit ht hη hμ hχ hg hα hβ) ht')

end Metalean.Checker.Fast

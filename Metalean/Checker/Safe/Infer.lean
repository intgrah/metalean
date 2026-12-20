/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Safe.Conversion
public import Metalean.Checker.Safe.Normalise

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Safe

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
variable {e t A T : Expr ζ ℓ n} {u : Level ℓ} {x : Form E ℓ n .normal}
variable [Shortcuts E]

def isDefEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  if let some ⟨h⟩ := Shortcuts.refute (E := E) e₁ e₂ then .isFalse (h hΓ)
  else if let some ⟨h⟩ := compareHeads hE 64 e₁ e₂ then .isTrue (h.eq hΓ he₁ he₂)
  else
    let r₁ := normalise hE hΓ e₁ t he₁
    let r₂ := normalise hE hΓ e₂ t he₂
    decidable_of_iff (r₁.val = r₂.val)
      ⟨fun h => r₁.property.defeq hE hΓ (h.symm ▸ r₂.property),
        fun h => r₁.property.eq_of_defeq hE hΓ h r₂.property⟩

def typeHead (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    Nat → (t : Expr ζ ℓ n) → E[Γ] ⊢ t typ → {T // (E[Γ] ⊢ t ≡ T typ) ∧ E[Γ] ⊢ T whnf}
  | 0 => fun t ht =>
    let ⟨T, hr⟩ := whnfType hE hΓ t ht
    ⟨T, hr.elim fun _ h => ⟨.ofDefEq h.defeq, h.reduct.2⟩⟩
  | k + 1 => fun
    | .forallE .. => fun ht => ⟨_, ht.typeEq, .pi⟩
    | .sort .. => fun ht => ⟨_, ht.typeEq, .sort⟩
    | .ind .. => fun ht => ⟨_, ht.typeEq, .ind⟩
    | t => fun ht =>
      if let some ⟨t', r⟩ := tryStep hE t then
        have he : E[Γ] ⊢ t ≡ t' typ := ht.elim fun _ h => .ofDefEq (r.eq hΓ h)
        let ⟨T, hr, hw⟩ := typeHead hE hΓ k t' he.right
        ⟨T, he.trans hr, hw⟩
      else typeHead hE hΓ 0 t ht

def checkTypeEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n)
    (ht₁ : E[Γ] ⊢ t₁ typ) (ht₂ : E[Γ] ⊢ t₂ typ) :
    Decidable (E[Γ] ⊢ t₁ ≡ t₂ typ) :=
  if h : t₁ = t₂ then .isTrue (h ▸ ht₁.typeEq)
  else
    let w₁ := typeHead hE hΓ 32 t₁ ht₁
    let w₂ := typeHead hE hΓ 32 t₂ ht₂
    have h₁ := w₁.property.1
    have h₂ := w₂.property.1
    letI : Decidable (E[Γ] ⊢ w₁.val ≡ w₂.val typ) :=
      match refuteInd hE hΓ w₁.val w₂.val with
      | some ⟨h⟩ => .isFalse h
      | none => go hΓ (w₁.val, w₂.val) h₁.right h₂.right
    decidable_of_iff (E[Γ] ⊢ w₁.val ≡ w₂.val typ)
      ⟨fun h => h₁.trans (h.trans h₂.symm), fun h => h₁.symm.trans (h.trans h₂)⟩
where
  go {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
      (ts : Expr ζ ℓ n × Expr ζ ℓ n) → E[Γ] ⊢ ts.1 typ → E[Γ] ⊢ ts.2 typ →
      Decidable (E[Γ] ⊢ ts.1 ≡ ts.2 typ)
    | (.forallE A₁ B₁, .forallE A₂ B₂) => fun ht₁ ht₂ =>
      have ⟨ha₁, hb₁⟩ := ht₁.elim fun _ h => h.forallE_inv
      have ⟨ha₂, hb₂⟩ := ht₂.elim fun _ h => h.forallE_inv
      letI : Decidable ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) :=
        decideAnd (go hΓ (A₁, A₂) ha₁ ha₂) fun ha =>
          go (hΓ.snoc ha₁) (B₁, B₂) hb₁ (ha.symm.snocConvTy hb₂.typeEq).left
      decidable_of_iff ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ)
        ⟨fun ⟨ha, hb⟩ => .forallE_congr ha hb, fun h =>
          have ⟨ha, hb, _⟩ := TypeEq.forallE_inj hE hΓ h
          ⟨ha, hb⟩⟩
    | (t₁, t₂) => fun ht₁ ht₂ =>
      if let some ⟨h⟩ := compareHeads hE 128 t₁ t₂ then
        .isTrue (ht₁.elim fun _ h₁ => ht₂.elim fun _ h₂ => .ofDefEq (h.eq hΓ h₁ h₂))
      else
        let ⟨((x₁, _), _), h₁, _⟩ := normaliseType hE hΓ t₁ ht₁
        let ⟨((x₂, _), _), h₂, _⟩ := normaliseType hE hΓ t₂ ht₂
        decidable_of_iff (x₁ = x₂)
          ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
            fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩
  termination_by ts => sizeOf ts.1

@[inline] def withHead {α : Type} {P : α → Prop} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (r : DecidableExists fun t => E[Γ] ⊢ e : t) (inv : ∀ {a}, P a → ∃ t, E[Γ] ⊢ e : t)
    (k : ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ T whnf → DecidableExists P) : DecidableExists P :=
  r.bind inv fun t ht =>
    let ⟨T, hr, hw⟩ := typeHead hE hΓ 32 t ht.regular
    k T (hr.conv ht) hw

omit [Shortcuts E] in
theorem shape (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hw : E[Γ] ⊢ T whnf)
    (he : E[Γ] ⊢ T ≡ A typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) :
    E[Γ] ⊢ T ⇓ᵥ x : .sort u := by
  have h := he.symm.sortEq hE hΓ ha.typed
  have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ h.right
  rw [ha.eq_of_defeq hE hΓ h hn]
  exact hn.canonical_type hw

def expectSort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun u => E[Γ] ⊢ e : .sort u :=
  withHead hE hΓ r (fun h => ⟨_, h⟩) fun T ht hw => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) : T = .sort u := by
      have hc := shape hE hΓ hw (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      cases hc
      rfl
    cases T with
    | sort u => exact .isTrue u ht
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu

def expectForall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun AB : Expr ζ ℓ n × Expr ζ ℓ (n + 1) => E[Γ] ⊢ e : .forallE AB.1 AB.2 :=
  withHead hE hΓ r (fun h => ⟨_, h⟩) fun T ht hw => by
    have hs (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (he : E[Γ] ⊢ e : .forallE A B) :
        ∃ d c, T = .forallE d c := by
      have ⟨_, ha⟩ := he.regular
      have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ha
      have ⟨_, _, _, _, _, _, h⟩ := forallE_inv hn
      have hc := shape hE hΓ hw (Defeq.uniqTy hE hΓ ht he) hn
      rw [h] at hc
      cases hc
      exact ⟨_, _, rfl⟩
    cases T with
    | forallE A B => exact .isTrue (A, B) ht
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he

def inferProjection (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (idx : Nat)
    (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun t => E[Γ] ⊢ .proj idx e : t :=
  withHead hE hΓ r (fun ht => by
    have ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := Defeq.proj_typed hE hΓ ht
    exact ⟨_, hm⟩) fun T hw ht => by
    have hs (he : ∃ T, E[Γ] ⊢ .proj idx e : T) :
        ∃ ι, ∃ b : IndArgs ζ ℓ n ι, ∃ s c, ∃ h : Projectible ι s c, ∃ f : (ι.ctors s c).Field,
        f.index = idx ∧ T = b.ind s h.indices := by
      have ⟨_, hp⟩ := he
      have ⟨ι, ⟨η, ls, _, _⟩, s, c, h, f, hf, _, _, hm, _⟩ := Defeq.proj_typed hE hΓ hp
      have ⟨_, ha⟩ := hm.regular
      have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ha
      have ⟨_, _, _, _, hx⟩ := hn.ind_inv
      have hc := shape hE hΓ ht (Defeq.uniqTy hE hΓ hw hm) hn
      rw [hx] at hc
      cases hc with
      | @ind _ _ _ _ _ _ ps as is =>
        exact ⟨_, ⟨η, ls, ps, as⟩, _, _, h, f, hf, by rw [h.indices_eq is]; rfl⟩
    cases T with
    | @ind _ ι η s ls ps as is =>
      exact if hn : 0 < ι.nctors s then by
        let c : Fin (ι.nctors s) := ⟨0, hn⟩
        let field := (ι.ctors s c).field? idx
        exact if hc : Projectible ι s c ∧ field.isSome then by
          have ⟨h, hf⟩ := hc
          have ha := Defeq.ind_typed (a := ⟨η, ls, ps, as⟩) hE hΓ hw.regular.choose_spec
          rw [h.indices_eq is] at hw
          rw [← CtorSig.index_of_field? (Option.get_mem hf)]
          exact .isTrue _ (h.projection_hasType hE (.id hΓ) (field.get hf) ha.1 ha.2.1 hw)
        else .isFalse fun he => by
          have ⟨_, ⟨_, _, _, _⟩, _, d, h, f, hf, eq⟩ := hs he
          cases eq
          obtain rfl := h.ctor_unique c
          exact hc ⟨h, by simp [field, ← hf]⟩
      else .isFalse fun he => by
        have ⟨_, ⟨_, _, _, _⟩, _, c, _, _, _, eq⟩ := hs he
        cases eq
        exact hn (Nat.zero_le c.val |>.trans_lt c.isLt)
    | _ =>
      exact .isFalse fun he => by
        have ⟨_, _, _, _, _, _, _, eq⟩ := hs he
        cases eq

def expectType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n}
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    (DecidableExists fun A => E[Γ] ⊢ e : A) → Decidable (E[Γ] ⊢ e : t)
  | .isFalse hn => .isFalse fun he => hn ⟨_, he⟩
  | .isTrue A he =>
    letI := checkTypeEq hE hΓ A t he.regular ht
    decidable_of_iff (E[Γ] ⊢ A ≡ t typ) ⟨fun h => h.conv he, Defeq.uniqTy hE hΓ he⟩

variable {m : Nat}

structure Slot (ζ : Sigs) (ℓ : Nat) where
  scope : Nat
  value : Expr ζ ℓ scope
  type : Expr ζ ℓ scope

def Slot.read (h : m ≤ n) (e : Expr ζ ℓ m) : Expr ζ ℓ n :=
  if he : m = n then he ▸ e else e.rename (Fin.castLE h)

theorem Slot.read_eq (h : m ≤ n) (e : Expr ζ ℓ m) :
    read h e = e.rename (Fin.castLE h) := by
  unfold read
  split
  · subst n
    exact e.rename_id.symm
  · rfl

structure Slot.Holds (s : Slot ζ ℓ) (e A : Expr ζ ℓ n) : Prop where
  fits : s.scope ≤ n
  value : read fits s.value = e
  type : read fits s.type = A

theorem Slot.here (e A : Expr ζ ℓ n) : (Slot.mk n e A).Holds e A :=
  ⟨le_rfl, by simp [read], by simp [read]⟩

theorem Slot.Holds.wkN {s : Slot ζ ℓ} (h : s.Holds e A) (k : Nat) :
    s.Holds (e.wkN k) (A.wkN k) := by
  have ⟨hs, hv, ht⟩ := h
  refine ⟨hs.trans (Nat.le_add_right n k), ?_, ?_⟩
  · rw [← hv, Expr.wkN_eq_rename, read_eq, read_eq, Expr.rename_rename]
    rfl
  · rw [← ht, Expr.wkN_eq_rename, read_eq, read_eq, Expr.rename_rename]
    rfl

structure TypedSubst (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (m : Nat) where
  slots : Vector (Slot ζ ℓ) m
  subst : Subst ζ ℓ m n
  type : Subst ζ ℓ m n
  valid : ∀ i : Fin m, slots[i.val].Holds (subst i) (type i)
  «ok» : E[Γ] ⊢ ok
  typed : ∀ v, E[Γ] ⊢ subst v : type v

namespace TypedSubst

section

variable (slots : Vector (Slot ζ ℓ) m) (σ ρ : Subst ζ ℓ m n)
  (hs : ∀ i : Fin m, slots[i.val].Holds (σ i) (ρ i))
  (hΓ : E[Γ] ⊢ ok) (ht : ∀ v, E[Γ] ⊢ σ v : ρ v)

include hs hΓ ht in
def pack : TypedSubst E Γ m :=
  ⟨slots, σ, ρ, hs, hΓ, ht⟩

include hs hΓ ht in
@[inline] def packImpl : TypedSubst E Γ m where
  slots := slots
  subst i := Slot.read (hs i).fits slots[i.val].value
  type i := Slot.read (hs i).fits slots[i.val].type
  valid i := ⟨(hs i).fits, rfl, rfl⟩
  «ok» := hΓ
  typed i := by rw [(hs i).value, (hs i).type]; exact ht i

omit [Shortcuts E] in
@[csimp] theorem pack_eq_packImpl : @pack = @packImpl := by
  funext ζ E ℓ n Γ m slots σ ρ hs hΓ ht
  simp [pack, packImpl, fun i => (hs i).value, fun i => (hs i).type]

end

def id (hΓ : E[Γ] ⊢ ok) : TypedSubst E Γ n :=
  pack (Vector.ofFn fun i => ⟨n, .var i, Γ.get i⟩) Subst.id Γ.get
    (by intro i; simp [Subst.id, Slot.here]) hΓ hΓ.var

def extend (τ : TypedSubst E Γ m) (h : E[Γ] ⊢ e : A) : TypedSubst E Γ (m + 1) :=
  pack (τ.slots.push ⟨n, e, A⟩) (τ.subst.extend e) (τ.type.extend A) (by
    intro i
    cases i using Fin.lastCases with
    | last => simp [Slot.here]
    | cast i => simpa using τ.valid i) τ.ok <| by
    intro i
    cases i using Fin.lastCases with
    | last => simpa using h
    | cast i => simpa using τ.typed i

def liftN (τ : TypedSubst E Γ m) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) : TypedSubst E (Γ ++ Δ) (m + k) :=
  let slots := Vector.ofFn fun i : Fin k => Slot.mk (n + k) (.var (i.natAdd n))
    ((Γ ++ Δ).get (i.natAdd n))
  pack (τ.slots ++ slots) (τ.subst.liftN k)
    (Fin.append (fun i => (τ.type i).wkN k) (fun i => (Γ ++ Δ).get (i.natAdd n))) (by
      intro i
      cases i using Fin.addCases with
      | left i => simpa [Vector.getElem_append] using (τ.valid i).wkN k
      | right i => simp [slots, Slot.here]) (hΔ.appendCtxWF τ.ok) <| by
    intro i
    cases i using Fin.addCases with
    | left i => simpa using (τ.typed i).wkN (Δ := Δ)
    | right i => simpa using (hΔ.appendCtxWF τ.ok).var (i.natAdd n)

def lift (τ : TypedSubst E Γ m) (h : E[Γ] ⊢ A typ) :
    TypedSubst E (Γ.snoc A) (m + 1) :=
  τ.liftN (Δ := .snoc .nil A) (.snoc .nil (h.imp fun _ h => ⟨trivial, h⟩))

end TypedSubst

def instArg (B : Expr ζ ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m) : Expr ζ ℓ n :=
  B.inst (a.subst σ)

def instArgImpl (B : Expr ζ ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m) : Expr ζ ℓ n :=
  let v : Thunk (Expr ζ ℓ n) := ⟨fun _ => a.subst σ⟩
  B.subst fun i => if h : i.val < n then .var ⟨i.val, h⟩ else v.get

omit [Shortcuts E] in
@[csimp] theorem instArg_eq_instArgImpl : @instArg = @instArgImpl := by
  funext ζ ℓ n m B σ a
  unfold instArg Expr.inst instArgImpl
  apply congrArg (fun τ => B.subst τ)
  funext i
  cases i using Fin.lastCases with
  | last => simp [Thunk.get]
  | cast i => simp [Subst.id]

set_option linter.longDeclaration false in
mutual

def inferSubst (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n} (τ : TypedSubst E Γ m) :
    (e : Expr ζ ℓ m) → DecidableExists fun t => E[Γ] ⊢ e.subst τ.subst : t
  | .var v => .isTrue (τ.type v) (τ.typed v)
  | .sort l => .isTrue (.sort (.succ l)) .sortDF
  | .const η ls =>
    .isTrue (Expr.subst Fin.elim0 (constType E η){ls}) <| by
      rw [constType_eq, Expr.subst_closed]
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      exact .constDF htype
  | .ind η s ls ps as is =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    have hB := (hE.entryWF η).block
    .ofDecidable (Defeq.ind_typed (a := a) hE τ.ok)
      (fun ⟨hp, ha, hi⟩ => ⟨_, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i))) fun _ =>
    Fin.decideForallLt fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))
  | .ctor η s c ls ps as fds recFds =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    have hB := (hE.entryWF η).block
    .ofDecidable (Defeq.ctor_typed (a := a) hE τ.ok)
      (fun ⟨hp, ha, hf, hr⟩ => ⟨_, .ctor_congr (a₁ := a) (a₂ := a) hE (.id τ.ok) rfl rfl hp ha hf hr⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i))) fun ha =>
    decideAnd (Fin.decideForallLt fun f hlt =>
      expectType hE τ.ok _ ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp hlt).left⟩
        (inferSubst hE τ (fds f))) fun hf =>
    @Nat.decidableForallFin _ _ fun f =>
      expectType hE τ.ok _ ((hB.ctors s c).recursiveFieldExpr (a := a) hE τ.ok f hp ha hf)
        (inferSubst hE τ (recFds f))
  | .proj idx maj => inferProjection hE τ.ok idx (inferSubst hE τ maj)
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is maj =>
    let a := (IndArgs.mk η ls ps as).subst τ.subst
    let xs := fun i => Lifting.mk (a.inputs i) (vs i)
      ((preds i).subst (τ.subst.liftN _).lift) ((secs i).subst (τ.subst.liftN _).lift)
    let b := BlockElim.mk u ms cs qs
    let F := Eliminator.ofLiftings η ls a.params xs (b.subst τ.subst)
    have hB := (hE.entryWF η).block
    .ofDecidable (fun h =>
      have ⟨hp, ha, hP, hh, hr, hm, hc, hq, hi, hx⟩ := Defeq.recr_typed (F := F) hE τ.ok h
      ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩)
      (fun ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩ =>
        ⟨_, .recr (F₁ := F) (F₂ := F) rfl rfl hp ha rfl hP hh rfl hr hm hc hq hi hx⟩) <|
    decideAnd (Fin.decideForallLt fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    let ρ i := τ.liftN (hB.inputTele i hp)
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      expectType hE (ρ i).ok _ ⟨_, .sortDF⟩ (inferSubst hE (ρ i) (as i))) fun ha =>
    let υ i := (ρ i).lift ⟨_, ha i⟩
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      expectType hE (υ i).ok (.sort (vs i)) ⟨_, .sortDF⟩ (inferSubst hE (υ i) (preds i))) fun hP =>
    decideAnd (@Nat.decidableForallFin _ _ fun i =>
      expectType hE (υ i).ok _ ⟨_, hP i⟩ (inferSubst hE (υ i) (secs i))) fun _ =>
    decideAnd (checkBlock hE τ η ls a.params xs b ⟨hp, fun i => ⟨ha i, rfl, hP i⟩⟩) fun _ =>
    decideAnd (Fin.decideForallLt fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))) fun hi =>
    expectType hE τ.ok (a.ind s (Subst.comp is τ.subst)) ⟨_, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩
      (inferSubst hE τ maj)
  | .quot _ _ α r =>
    .ofDecidable (fun h => h.quot_formation_inv)
      (fun ⟨hα, hr⟩ => ⟨_, .quotDF hα hr⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)
  | .quotMk _ _ α r e =>
    .ofDecidable (fun h => h.quotMk_typed)
      (fun ⟨hα, hr, he⟩ => ⟨_, .quotMkDF hα hr he⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun _ =>
    expectType hE τ.ok _ ⟨_, hα⟩ (inferSubst hE τ e)
  | .quotLift η _ _ α r β f h a =>
    .ofDecidable (fun he => he.quotLift_typed (hE.eqBlock η))
      (fun ⟨hα, hr, hβ, hf, hh, ha⟩ => ⟨_, .quotLiftDF hα hr hβ hf hh ha⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ β)) fun hβ =>
    decideAnd (expectType hE τ.ok _ ⟨_, .forallEDF hα (hβ.wk _) (hβ.wk _)⟩
      (inferSubst hE τ f)) fun hf =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf⟩
      (inferSubst hE τ h)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ a)
  | .quotInd _ _ α r β f e =>
    .ofDecidable (fun h => h.quotInd_typed)
      (fun ⟨hα, hr, hβ, hf, he⟩ => ⟨_, .quotIndDF hα hr hβ hf he
        (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩) <|
    decideAnd (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAnd (expectType hE τ.ok _ (by typing) (inferSubst hE τ β)) fun hβ =>
    decideAnd (expectType hE τ.ok _ ⟨_, Quot.minorType_congr hα hr hβ⟩ (inferSubst hE τ f)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ e)
  | .app f a =>
    (expectForall hE τ.ok (inferSubst hE τ f)).bind
      (fun h => h.app_inv.elim fun A h => h.elim fun B h => ⟨(A, B), h.1⟩) fun ⟨A, B⟩ hf =>
    have hinv : E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ B typ :=
      have ⟨_, hpi⟩ := hf.regular
      hpi.forallE_inv
    .ofDecidable (p := E[Γ] ⊢ a.subst τ.subst : A) (fun h =>
      have ⟨_, _, hf', ha, _⟩ := Defeq.app_inv h
      ((Defeq.uniqTy hE τ.ok hf' hf).forallE_inj hE τ.ok).1.conv ha)
      (fun ha => ⟨instArg B τ.subst a,
        have ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hinv
        .appDF hA hB hf ha (hB.inst_congr ha)⟩)
      (expectType hE τ.ok A hinv.1 (inferSubst hE τ a))
  | .lam A b =>
    (expectSort hE τ.ok (inferSubst hE τ A)).bind
      (fun h => h.lam_inv.elim fun _ h => h.1) fun u hA =>
    (inferSubst hE (τ.lift ⟨u, hA⟩) b).bind
      (fun h => h.lam_inv.imp fun _ h => h.2.1) fun B hb =>
    .isTrue (.forallE (A.subst τ.subst) B) <|
      have ⟨_, hB⟩ := hb.regular
      .lamDF hA hB hB hb hb
  | .forallE A B =>
    (expectSort hE τ.ok (inferSubst hE τ A)).bind
      (fun h => h.forallE_ty_inv.imp fun _ h => h.elim fun _ h => h.1) fun u hA =>
    let τ' := τ.lift ⟨u, hA⟩
    (expectSort hE τ'.ok (inferSubst hE τ' B)).bind
      (fun h => h.forallE_ty_inv.elim fun _ h => h.imp fun _ h => h.2.1) fun v hB =>
    .isTrue (.sort (.imax u v)) (.forallEDF hA hB hB)
  | .letE A v b =>
    (expectSort hE τ.ok (inferSubst hE τ A)).bind
      (fun h => h.letE_inv.elim fun _ h => h.1) fun u hA =>
    match expectType hE τ.ok _ ⟨u, hA⟩ (inferSubst hE τ v) with
    | .isFalse hn => .isFalse fun ⟨_, h⟩ => have ⟨_, _, hv, _⟩ := h.letE_inv; hn hv
    | .isTrue hv =>
      let r := inferSubst hE (τ.extend hv) b
      have hb : DecidableExists fun t => E[Γ] ⊢ (b.subst τ.subst.lift).inst (v.subst τ.subst) : t := by
        rw [Expr.inst_subst_lift]
        exact r
      hb.bind
        (fun h => h.letE_inv.imp fun _ h => h.2.2.1) fun B hb =>
      .isTrue B <|
        have ⟨_, hB⟩ := hb.regular
        (Defeq.zeta hA hv hB hb).left

def checkChoice (hE : EnvWF E) {n p : Nat} {Γ : Ctx ζ ℓ 0 n} (τ : TypedSubst E Γ p)
    {α : IndArity} {fields} (F : Eliminator ζ ℓ n ⟨α, fields⟩) {m : Nat} (σ : Subst ζ ℓ m n)
    {Δ : Ctx ζ α.nlevels 0 m} {ps : Subst ζ α.nlevels α.nparams m} (hΔ : E[Δ] ⊢ ok)
    (hσ : E[Γ] ⊢ σ ⊣ Δ{F.args.levels})
    (he : Subst.comp ps{F.args.levels} σ = F.args.params)
    (hP : PredicatesWF E Γ F)
    (hm : ∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) {d : FieldSig α} :
    (fd : RecField ζ α.nlevels m d) → (q : FieldElim ζ ℓ p d) →
    RecFieldWF E (E.get F.args.head).block Δ ps fd →
    Decidable (ChoiceEq E Γ F F (fd{F.args.levels}.subst σ) (fd{F.args.levels}.subst σ)
      (q.subst τ.subst) (q.subst τ.subst))
  | _, .skip => fun _ => .isTrue .skip
  | .leaf .., .leaf => fun _ => .isTrue .leaf
  | .input .., .input => fun _ => .isTrue .input
  | .pi t _ b, .pi q => fun hd => by
    have ht : E[Δ] ⊢ t typ := match hd with | .pi ht _ => ⟨_, ht⟩
    have hti : E[Δ{F.args.levels}] ⊢ t{F.args.levels} typ := by
      have ⟨u, h⟩ := ht
      exact ⟨u{F.args.levels}, h.instLevel F.args.levels⟩
    have ht' : E[Γ] ⊢ t{F.args.levels}.subst σ typ := hti.substitution hσ
    let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{F.args.levels}.subst σ)
    let d := checkChoice hE (τ.lift ht') (F.subst Subst.wk)
      σ.lift (hΔ.snoc ht) (SubstEq.lift hti hσ) (Inductive.params_lift he)
      (hP.wkN (Θ := Θ)) (Defeq.motives_wkN (Θ := Θ) hm) b q (match hd with | .pi _ hb => hb)
    exact @decidable_of_decidable_of_iff _ _ d ⟨.pi, fun h => by cases h; assumption⟩
  | .nested (κ := κ) η ls qs args _, .nested ⟨u, ms, cs, rs⟩ es => fun hd =>
    let us := ls{F.args.levels}
    let params := Subst.comp qs{F.args.levels} σ
    let inputs := fun i => (args i){F.args.levels}.subst (σ.liftN (κ.arity i))
    let xs := fun i => (inputs i).interpret E (F.subst (Subst.wkN _)) ((es i).subst (τ.subst.liftN _))
    let b := BlockElim.mk u ms cs rs
    have hB := (hE.entryWF η).block
    have hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p :=
      match hd with | .nested hqs _ _ _ => hqs
    have hp' : ∀ p, E[Γ] ⊢ params p : (E.get η).block.paramType us params p := by
      intro p
      have h := ((hqs p).instLevel F.args.levels).substitution hσ
      rw [Inductive.paramType_instL, Inductive.paramType_subst] at h
      exact h
    have hΔ' (i : Fin κ.nnestables) : E[Δ ++ (E.get η).block.inputTele ls qs i] ⊢ ok :=
      (hB.inputTele i hqs).appendCtxWF hΔ
    have hσ' i := hB.liftInput i hqs hσ
    let d := decideAnd (@Nat.decidableForallFin κ.nnestables _ fun i =>
      checkChoice hE (τ.liftN (hB.inputTele i hp'))
        (F.subst (Subst.wkN (κ.arity i))) (σ.liftN (κ.arity i))
        (hΔ' i) (hσ' i) (Inductive.params_lift he)
        hP.wkN (Defeq.motives_wkN hm)
        (args i) (es i) (match hd with | .nested _ ha _ _ => ha i)) fun he' =>
      have hargs' (i : Fin κ.nnestables) :
          PredicateEq E (Γ ++ (E.get η).block.inputTele us params i)
            ((E.get η).block.inputLevels i){us}
            (xs i) (xs i) := by
        match hd with
        | .nested _ hargs hlevels _ =>
          have ⟨hi, _⟩ := (hargs i).interpret (he' i)
            hE rfl (hΔ' i) ((hB.inputTele i hp').appendCtxWF τ.ok)
            (Inductive.params_lift he) (Inductive.params_lift he) rfl rfl
            hP.wkN.params hP.wkN.inputs rfl (Defeq.motives_wkN hm)
            (hσ' i)
          rw [hlevels i, Level.inst_inst] at hi
          exact hi
      checkBlock hE τ η us params xs b ⟨hp', hargs'⟩
    @decidable_of_decidable_of_iff _ _ d
      ⟨fun ⟨he', hr, hm', hq, hc⟩ => .nested he' hr hm' hc hq, fun h => by
        cases h with
        | nested he' hr hm hc hq => exact ⟨he', hr, hm, hq, hc⟩⟩

@[instance_reducible] def checkBlock (hE : EnvWF E) {n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    (τ : TypedSubst E Γ m)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Subst ζ ℓ ι.nparams n) (xs : (i : Fin ι.nnestables) → Lifting ζ ℓ (n + ι.arity i)) :
    (b : BlockElim ζ ℓ m ι) →
    let F := Eliminator.ofLiftings η ls ps xs (b.subst τ.subst)
    PredicatesWF E Γ F →
    Decidable (
      (E.get F.args.head).block.RecAllowed E F.level ∧
      (∀ t, E[Γ] ⊢ F.motive t : F.motiveType t E) ∧
      (∀ t c j, ChoiceEq E
        (Γ ++ ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels F.args.params)
        (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _))
        (F.args.recField E t c j) (F.args.recField E t c j) (F.choices t c j) (F.choices t c j)) ∧
      ∀ t c, E[Γ] ⊢ F.minor t c : F.caseFnType E t c)
  | ⟨u, ms, cs, qs⟩ => fun hP =>
    let F := Eliminator.ofLiftings η ls ps xs ((BlockElim.mk u ms cs qs).subst τ.subst)
    have hB := (hE.entryWF η).block
    decideAnd inferInstance fun _ =>
    decideAnd (@Nat.decidableForallFin _ _ fun t =>
      expectType hE τ.ok _ (hB.motiveType τ.ok hP.params fun i => (hP.inputs i).type)
        (inferSubst hE τ (ms t))) fun hm =>
    decideAnd (@Nat.decidableForallFin _ _ fun t => @Nat.decidableForallFin _ _ fun c =>
      let C := (E.get η).block.ctors t c
      @Nat.decidableForallFin _ _ fun j =>
        checkChoice hE (τ.liftN ((hB.ctors t c).ordinaryFieldTele hP.params))
          (F.subst (Subst.wkN _)) (F.args.params.liftN _) ((hB.ctors t c).ordinaryCtx hB)
          ((hB.ctors t c).boundOrdinarySubstWF hP.params)
          (by simp [Eliminator.subst, IndArgs.subst])
          hP.wkN (Defeq.motives_wkN hm)
          (C.recursive j) (qs t c j) ((hB.ctors t c).recursive j)) fun hq =>
    @Nat.decidableForallFin _ _ fun t => @Nat.decidableForallFin _ _ fun c =>
      expectType hE τ.ok _ (Eliminator.caseFnType_congr hE τ.ok t c
        rfl rfl hP.params hP.inputs rfl hm (hq t c)).left (inferSubst hE τ (cs t c))

end

def infer (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    DecidableExists fun t => E[Γ] ⊢ e : t := by
  simpa [TypedSubst.id, TypedSubst.pack] using inferSubst hE (.id hΓ) e

def checkIsType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => E[Γ] ⊢ t : .sort u :=
  expectSort hE hΓ (infer hE hΓ t)

def checkAgainst (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Decidable (E[Γ] ⊢ e : t) :=
  expectType hE hΓ t ht (infer hE hΓ e)

def decideDefeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e₁ e₂ t : Expr ζ ℓ n) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  match checkIsType hE hΓ t with
  | .isFalse hn => .isFalse fun h => hn h.regular
  | .isTrue u ht =>
    match checkAgainst hE hΓ e₁ t ⟨u, ht⟩ with
    | .isFalse hn => .isFalse fun h => hn h.left
    | .isTrue h₁ =>
      match checkAgainst hE hΓ e₂ t ⟨u, ht⟩ with
      | .isFalse hn => .isFalse fun h => hn h.right
      | .isTrue h₂ => isDefEq hE hΓ t e₁ e₂ h₁ h₂

theorem checkIsType_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : .sort u) :
    checkIsType hE hΓ t = .isTrue u ht := by
  cases checkIsType hE hΓ t with
  | isFalse hn => exact absurd ⟨_, ht⟩ hn
  | isTrue v hv =>
    have h : v = u := (Defeq.uniqTy hE hΓ hv ht).sort_inj hE hΓ
    cases h
    rfl

end Metalean.Checker.Safe

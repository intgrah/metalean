/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Operations
public import Metalean.Syntax.Structure.Projection

meta import Lean.Elab.Command
import Mathlib.Tactic.MkIffOfInductiveProp
meta import Metalean.Checker.Fast.Operations

@[expose] public section

namespace Metalean.Checker.Fast

variable {ℓ ℓ' : Nat} {δ : Type*}

section

variable {ζ : Sigs} {m n : Nat} {u : Level ℓ} {ms cs : Array (Expr ζ ℓ m)} {q : FChoices}
  {ι : IndSig} {ms' : Fin ι.nsorts → Expr ζ ℓ m}
  {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ m}
  {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nrecFields) →
    FieldElim ζ ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)}

theorem FChoices.Denotes.instL (ls : Param ℓ → Level ℓ')
    (h : FChoices.Denotes u ms cs q ms' cs' qs) :
    FChoices.Denotes u{ls} (ms.map (·{ls})) (cs.map (·{ls})) q
      (fun s => (ms' s){ls}) (fun s c => (cs' s c){ls})
      (fun s c j => (qs s c j).instL ls) := by
  induction h using FChoices.Denotes.rec
    (motive_2 := fun {_} ms cs q {_ _} q' _ =>
      FChoice.Denotes u{ls} (ms.map (·{ls})) (cs.map (·{ls})) q (q'.instL ls)) with
  | intro hm hc hf _ ih =>
    exact .intro (fun s => by simp [hm s]) (fun s c => by simp [hc s c]) hf
      (fun s c j => by simpa [Function.comp_def] using ih s c j)
  | skip => exact .skip
  | pi _ ih => exact .pi (by simpa [Function.comp_def] using ih)
  | leaf => exact .leaf
  | input => exact .input
  | nested _ _ ihq ihe =>
    exact .nested ihq (fun i => by simpa [Function.comp_def] using ihe i)

theorem FChoices.Denotes.subst (σ : Subst ζ ℓ m n)
    (h : FChoices.Denotes u ms cs q ms' cs' qs) :
    FChoices.Denotes u (ms.map (·.subst σ)) (cs.map (·.subst σ)) q
      (fun s => (ms' s).subst σ) (fun s c => (cs' s c).subst σ)
      (fun s c j => (qs s c j).subst (σ.liftN (ι.ctors s c).nfields)) := by
  induction h using FChoices.Denotes.rec
    (motive_2 := fun {m} ms cs q {_ _} q' _ =>
      ∀ {n} (σ : Subst ζ ℓ m n),
      FChoice.Denotes u (ms.map (·.subst σ)) (cs.map (·.subst σ)) q (q'.subst σ)) generalizing n with
  | @intro _ _ _ _ ι _ _ _ _ hm hc hf _ ih =>
    exact .intro (fun s => by simp [hm s]) (fun s c => by simp [hc s c]) hf
      (fun s c j => by simpa [Function.comp_def] using ih s c j (σ.liftN (ι.ctors s c).nfields))
  | skip => exact .skip
  | @pi _ _ _ _ _ _ _ _ ih _ σ => exact .pi (by simpa [Function.comp_def] using ih σ.lift)
  | leaf => exact .leaf
  | input => exact .input
  | @nested _ _ _ _ κ _ _ _ _ _ _ _ _ _ _ _ _ _ ihq ihe _ σ =>
    exact .nested (ihq σ)
      (fun i => by simpa [Function.comp_def] using ihe i (σ.liftN (κ.arity i)))

theorem FChoices.Denotes.unique {ms₂ : Fin ι.nsorts → Expr ζ ℓ m}
    {cs₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ m}
    {qs₂ : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nrecFields) →
      FieldElim ζ ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)}
    (h₁ : FChoices.Denotes u ms cs q ms' cs' qs)
    (h₂ : FChoices.Denotes u ms cs q ms₂ cs₂ qs₂) :
    ms' = ms₂ ∧ cs' = cs₂ ∧ qs = qs₂ := by
  revert ms₂ cs₂ qs₂
  induction h₁ using FChoices.Denotes.rec
    (motive_2 := fun {_} ms cs q {_ _} q₁ _ =>
      ∀ {q₂}, FChoice.Denotes u ms cs q q₂ → q₁ = q₂) with
  | intro hm₁ hc₁ hf₁ _ ih =>
    exact fun h₂ => by
      cases h₂ with
      | intro hm₂ hc₂ hf₂ hq₂ =>
        exact ⟨funext fun s => Option.some.inj ((hm₁ s).symm.trans (hm₂ s)),
          funext₂ fun s c => Option.some.inj ((hc₁ s c).symm.trans (hc₂ s c)),
          funext₃ fun s c j => by
            have h := Array.ofFn_inj (Option.some.inj ((hf₁ s c).symm.trans (hf₂ s c)))
            exact ih s c j (by simpa [h] using hq₂ s c j)⟩
  | @skip _ _ _ _ _ _ h₂ => cases h₂; rfl
  | @pi _ _ _ _ _ _ _ _ ih _ h₂ =>
    cases h₂ with
    | pi h₂ => exact congrArg FieldElim.pi (ih h₂)
  | @leaf _ _ _ _ _ _ h₂ => cases h₂; rfl
  | @input _ _ _ _ _ _ h₂ => cases h₂; rfl
  | @nested _ _ _ _ _ _ _ _ a b rs es₁ _ _ _ _ _ _ ihq ihe _ h₂ =>
    generalize he : FChoice.nested a b rs (Array.ofFn es₁) = q₂ at h₂
    cases h₂ with
    | skip => exact nomatch he
    | nested hq₂ he₂ =>
      have ⟨ha, hb, hr, hfs⟩ := FChoice.nested.inj he
      obtain rfl := Array.ofFn_inj hfs
      obtain rfl := ha
      obtain rfl := hb
      obtain rfl := hr
      have ⟨hm, hc, hq⟩ := ihq hq₂
      have he := funext fun i => ihe i (he₂ i)
      rw [hm, hc, hq, he]

end

section Rewrite

variable {ζ : Sigs} {E : Env ζ}
  {under : δ → δ} {pre : δ → FExpr → Option FExpr} {level : FLevel → FLevel}
  {υ : Param ℓ → RawLevel ℓ'}
  {P : {m n : Nat} → Nat → Nat → δ → Subst ζ ℓ' m n → Prop}

private theorem FExpr.rewrite_cases {d : δ} {fe : FExpr} (R : FExpr → Prop)
    (hsome : ∀ {r}, pre d fe = some r → R r)
    (hnone : pre d fe = none → R (FExpr.rewriteCore under pre level d fe)) :
    R (FExpr.rewrite under pre level d fe) := by
  rw [FExpr.rewrite]
  split
  · exact hsome ‹_›
  · exact hnone ‹_›

theorem FExpr.Denotes.rewrite
    (hlift : ∀ {m n k k₂ : Nat} {d : δ} {σ : Subst ζ ℓ' m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (under d) σ.lift)
    (hlevel : ∀ {fl : FLevel} {l : RawLevel ℓ}, FLevel.Denotes fl l →
      FLevel.Denotes (level fl) l{υ})
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m n k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr ζ ℓ m}
      (σ : Subst ζ ℓ' m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      pre d fe = some r → FExpr.Denotes E k₂ r (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ))
    {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} (h : FExpr.Denotes E k fe e)
    {n k₂ : Nat} {d : δ} (σ : Subst ζ ℓ' m n) (hP : P k k₂ d σ) :
    FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe)
      (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) := by
  have hliftN {m n k k₂ : Nat} {d : δ} {σ : Subst ζ ℓ' m n} (r : Nat) :
      P k k₂ d σ → P (k + r) (k₂ + r) (under^[r] d) (σ.liftN r) := by
    intro hp
    induction r with
    | zero => exact hp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hlift ih
  have step {m n k k₂ : Nat} {d : δ} {fe : FExpr} {e : Expr ζ ℓ m} {σ : Subst ζ ℓ' m n}
      (hp : P k k₂ d σ) (he : FExpr.Denotes E k fe e) :
      (pre d fe = none → FExpr.Denotes E k₂ (FExpr.rewriteCore under pre level d fe)
        (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ)) →
      FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe)
        (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) :=
    FExpr.rewrite_cases _ (hpre σ hp he)
  have hd := h
  induction h generalizing n k₂ d with
  | bvar => exact step hP hd (fun hp => ((hvars d _).1 hp).elim)
  | fvar => exact step hP hd (fun hp => ((hvars d _).2 hp).elim)
  | sort hl =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst]
      exact .sort (hlevel hl))
  | const hls hη hl =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst, InstLevel.inst_tuple]
      exact .const (by simpa using hls) hη (fun i => by simpa using hlevel (hl i)))
  | ind hls hps has his hη hs hl hp ha hx hi ihps ihas ihis =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst, InstLevel.inst_tuple]
      exact .ind (by simpa using hls) (by simpa using hps) (by simpa using has) (by simpa using his)
        hη hs (fun i => by simpa using hlevel (hl i)) (fun p => by simpa using ihps p σ hP (hp p))
        (fun i => by simpa using ha i) (fun i => by simpa [ha i] using ihas i _ (hliftN _ hP) (hx i))
        (fun i => by simpa using ihis i σ hP (hi i)))
  | ctor hls hps has hfds hrs hη hs hc hl hp ha hx hf hr ihps ihas ihfds ihrs =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst, InstLevel.inst_tuple]
      exact .ctor (by simpa using hls) (by simpa using hps) (by simpa using has) (by simpa using hfds)
        (by simpa using hrs) hη hs hc (fun i => by simpa using hlevel (hl i))
        (fun p => by simpa using ihps p σ hP (hp p)) (fun i => by simpa using ha i)
        (fun i => by simpa [ha i] using ihas i _ (hliftN _ hP) (hx i))
        (fun f => by simpa using ihfds f σ hP (hf f)) (fun j => by simpa using ihrs j σ hP (hr j)))
  | @recr _ _ _ _ ι _ _ _ _ _ _ _ ms mins _ _ _ _ _ _ _ _ _ _ _ ms' mins' _ _ _ _ _ _
      hls hps has hvs hpreds hsecs his hη hs hl hu hp ha hx hv hP' hpd hh hsd hm hc hq hi hmaj
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst, InstLevel.inst_tuple]
      let ms₁ := fun i => ((ms' i){fun p => (⟦υ p⟧ : Level ℓ')}).subst σ
      let cs₁ := fun i => ((mins' i){fun p => (⟦υ p⟧ : Level ℓ')}).subst σ
      have hm' : (ms.map (FExpr.rewrite under pre level d)).size = ms.size := Array.size_map
      have hc' : (mins.map (FExpr.rewrite under pre level d)).size = mins.size := Array.size_map
      exact .recr
        (by simpa using hls) (by simpa using hps) (by simpa using has) (by simpa using hvs)
        (by simpa using hpreds) (by simpa using hsecs) (by simpa using his) hη hs
        (fun i => by simpa using hlevel (hl i)) (hlevel hu) (fun p => by simpa using ihps p σ hP (hp p))
        (fun i => by simpa using ha i) (fun i => by simpa [ha i] using ihas i _ (hliftN _ hP) (hx i))
        (fun i => by simpa using hlevel (hv i)) (fun i => by simpa using hP' i)
        (fun i => by
          simpa [hP' i, Nat.add_assoc, Subst.liftN] using ihpreds i _ (hliftN (ι.arity i + 1) hP) (hpd i))
        (fun i => by simpa using hh i)
        (fun i => by
          simpa [hh i, Nat.add_assoc, Subst.liftN] using ihsecs i _ (hliftN (ι.arity i + 1) hP) (hsd i))
        (fun i => by simpa [ms₁] using ihms (Fin.cast hm' i) σ hP (hm (Fin.cast hm' i)))
        (fun i => by simpa [cs₁] using ihmins (Fin.cast hc' i) σ hP (hc (Fin.cast hc' i)))
        (by
          rw [← Array.ofFn_congr hm'.symm ms₁, ← Array.ofFn_congr hc'.symm cs₁]
          simpa [ms₁, cs₁, Function.comp_def, ← Level.mk_inst] using! (hq.instL (fun p => ⟦υ p⟧)).subst σ)
        (fun i => by simpa using ihis i σ hP (hi i)) (ihmaj σ hP hmaj))
  | quot hη hl hα hr ihα ihr =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst]
      exact .quot hη (hlevel hl) (ihα σ hP hα) (ihr σ hP hr))
  | quotMk hη hl hα hr ha ihα ihr iha =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst]
      exact .quotMk hη (hlevel hl) (ihα σ hP hα) (ihr σ hP hr) (iha σ hP ha))
  | quotLift hη hl₁ hl₂ hα hr hβ hf hh ha ihα ihr ihβ ihf ihh iha =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst]
      exact .quotLift hη (hlevel hl₁) (hlevel hl₂) (ihα σ hP hα) (ihr σ hP hr) (ihβ σ hP hβ)
        (ihf σ hP hf) (ihh σ hP hh) (iha σ hP ha))
  | quotInd hη hl hα hr hβ hf ha ihα ihr ihβ ihf iha =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore, ← Level.mk_inst]
      exact .quotInd hη (hlevel hl) (ihα σ hP hα) (ihr σ hP hr) (ihβ σ hP hβ) (ihf σ hP hf) (iha σ hP ha))
  | @proj _ _ _ _ _ _ _ _ _ a _ _ hstruct hη hs hf he ih =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .proj (a := IndArgs.subst σ a{fun p => ⟦υ p⟧}) hstruct hη hs hf (ih σ hP he))
  | @projRecursive _ _ _ _ _ _ _ _ _ a _ _ hstruct hη hs hj he ih =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .projRecursive (a := IndArgs.subst σ a{fun p => ⟦υ p⟧}) hstruct hη hs hj (ih σ hP he))
  | app hf ha ihf iha =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .app (ihf σ hP hf) (iha σ hP ha))
  | lam ht hb iht ihb =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .lam (iht σ hP ht) (ihb σ.lift (hlift hP) hb))
  | forallE ht hb iht ihb =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .forallE (iht σ hP ht) (ihb σ.lift (hlift hP) hb))
  | letE ht hv hb iht ihv ihb =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .letE (iht σ hP ht) (ihv σ hP hv) (ihb σ.lift (hlift hP) hb))
  | natLit hη =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .natLit hη)
  | strLit hn hl hc hofNat hofList =>
    exact step hP hd (fun _ => by
      simp [FExpr.rewriteCore]
      exact .strLit hn hl hc hofNat hofList)

theorem FExpr.Denotes.rewrite_sameScope
    {Q : Nat → Nat → Nat → δ → Prop}
    (hlift : ∀ {m k k₂ : Nat} {d : δ}, Q m k k₂ d → Q (m + 1) (k + 1) (k₂ + 1) (under d))
    (hlevel : ∀ {fl : FLevel} {l : RawLevel ℓ}, FLevel.Denotes fl l →
      FLevel.Denotes (level fl) l{υ})
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr ζ ℓ m}, Q m k k₂ d →
      FExpr.Denotes E k fe e → pre d fe = some r →
      FExpr.Denotes E k₂ r e{fun p => (⟦υ p⟧ : Level ℓ')})
    {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} (h : FExpr.Denotes E k fe e)
    {k₂ : Nat} {d : δ} (hQ : Q m k k₂ d) :
    FExpr.Denotes E k₂ (FExpr.rewrite under pre level d fe) e{fun p => (⟦υ p⟧ : Level ℓ')} := by
  let P : {m n : Nat} → Nat → Nat → δ → Subst ζ ℓ' m n → Prop :=
    fun {m n} k k₂ d σ => ∃ h : n = m, h ▸ σ = Subst.id ∧ Q m k k₂ d
  have hlift' : ∀ {m n k k₂ : Nat} {d : δ} {σ : Subst ζ ℓ' m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (under d) σ.lift := by
    rintro m n k k₂ d σ ⟨rfl, rfl, hQ⟩
    exact ⟨rfl, Subst.lift_id, hlift hQ⟩
  have hpre' : ∀ {m n k k₂ : Nat} {d : δ} {fe r : FExpr} {e : Expr ζ ℓ m}
      (σ : Subst ζ ℓ' m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      pre d fe = some r →
      FExpr.Denotes E k₂ r (e{fun p => (⟦υ p⟧ : Level ℓ')}.subst σ) := by
    rintro m n k k₂ d fe r e σ ⟨rfl, rfl, hQ⟩ h hp
    simpa using hpre hQ h hp
  simpa using h.rewrite hlift' hlevel hvars hpre' Subst.id ⟨rfl, rfl, hQ⟩

end Rewrite

open Lean Meta Elab Tactic in
elab "align_denotations" : tactic => do
  let mut changed := true
  while changed do
    changed ← withMainContext do
      let mut seen := #[]
      for decl in ← getLCtx do
        let t ← instantiateMVars decl.type
        let h ← Term.exprToSyntax decl.toExpr
        for (u, g) in seen do
          let some proof ← (do
            if let some (_, l, r) := t.eq? then
              let some (_, a, b) := u.eq? | return none
              if l.isAppOf ``Sigs.lookup && l == a && r != b then
                return some (← `(Eq.trans (Eq.symm $g) $h))
              if l.isAppOf ``Fin.val && a.isAppOf ``Fin.val && l != a && r == b &&
                  (← isDefEq (← inferType l.appArg!) (← inferType a.appArg!)) then
                return some (← `(Fin.ext (Eq.trans $g (Eq.symm $h))))
            if t.isAppOf ``FLevel.Denotes && u.isAppOf ``FLevel.Denotes &&
                t.appFn! == u.appFn! && t.appArg! != u.appArg! then
              return some (← `(FLevel.Denotes.unique $g $h))
            if t.isForall && u.isForall && t.bindingBody!.isAppOf ``FLevel.Denotes &&
                u.bindingBody!.isAppOf ``FLevel.Denotes && t.bindingDomain! == u.bindingDomain! &&
                t.bindingBody!.appArg! != u.bindingBody!.appArg! then
              let same ← withLocalDeclD `i t.bindingDomain! fun i =>
                isDefEq (t.bindingBody!.appFn!.instantiate1 i) (u.bindingBody!.appFn!.instantiate1 i)
              if same then return some (← `(funext fun i => FLevel.Denotes.unique ($g i) ($h i)))
            return none : TacticM (Option Term)) | continue
          evalTactic (← `(tactic| cases ($proof)))
          return true
        seen := seen.push (t, h)
      return false

section RewriteInv

variable {ζ : Sigs} {E : Env ζ} {under : δ → δ} {pre : δ → FExpr → Option FExpr}
  {Q : Nat → Nat → Nat → δ → Prop}

theorem FExpr.Denotes.rewriteInv
    (hlift : ∀ {m k k₂ : Nat} {d : δ}, Q m k k₂ d → Q (m + 1) (k + 1) (k₂ + 1) (under d))
    (hvars : ∀ d i, pre d (.bvar i) ≠ none ∧ pre d (.fvar i) ≠ none)
    (hpre : ∀ {m k k₂ : Nat} {d : δ} {fe r : FExpr} {e₀ e' : Expr ζ ℓ m}, Q m k k₂ d →
      FExpr.Denotes E k fe e₀ → pre d fe = some r →
      FExpr.Denotes E k₂ r e' → FExpr.Denotes E k fe e')
    {m k : Nat} {fe : FExpr} {e₀ : Expr ζ ℓ m} (h₀ : FExpr.Denotes E k fe e₀)
    {k₂ : Nat} {d : δ} {e' : Expr ζ ℓ m} (hQ : Q m k k₂ d)
    (h' : FExpr.Denotes E k₂ (FExpr.rewrite under pre id d fe) e') :
    FExpr.Denotes E k fe e' := by
  have hlifts (j : Nat) {m k k₂ : Nat} {d : δ} (h : Q m k k₂ d) :
      Q (m + j) (k + j) (k₂ + j) (under^[j] d) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      simpa [Function.iterate_succ_apply', Nat.add_assoc] using hlift ih
  have step {m k k₂ : Nat} {d : δ} {fe : FExpr} {e₀ e' : Expr ζ ℓ m}
      (hQ : Q m k k₂ d) (h₀ : FExpr.Denotes E k fe e₀)
      (hnone : pre d fe = none → FExpr.Denotes E k₂ (FExpr.rewriteCore under pre id d fe) e' →
        FExpr.Denotes E k fe e') :
      FExpr.Denotes E k₂ (FExpr.rewrite under pre id d fe) e' → FExpr.Denotes E k fe e' :=
    FExpr.rewrite_cases (fun r => FExpr.Denotes E k₂ r e' → FExpr.Denotes E k fe e')
      (hpre hQ h₀) hnone
  have hd := h₀
  induction h₀ generalizing k₂ d with
  | bvar => exact step hQ hd (fun hp => ((hvars d _).1 hp).elim) h'
  | fvar => exact step hQ hd (fun hp => ((hvars d _).2 hp).elim) h'
  | ind hls hps has his _ _ _ hp ha' ha hi ihps ihas ihis =>
    refine step hQ hd ?_ h'
    intro _ h
    simp only [FExpr.rewriteCore, Array.map_id] at h
    cases h with
    | ind _ _ _ _ hη hs hl hp₂ _ ha₂ hi₂ =>
      align_denotations
      exact .ind hls hps has his hη hs hl (fun i => ihps i hQ (by simpa using hp₂ i) (hp i))
        ha' (fun i => ihas i (hlifts _ hQ) (by simpa [ha' i] using ha₂ i) (ha i))
        (fun i => ihis i hQ (by simpa using hi₂ i) (hi i))
  | ctor hls hps has hfds hrecFds _ _ _ _ hp ha' ha hf hx ihps ihas ihfds ihrecFds =>
    refine step hQ hd ?_ h'
    intro _ h
    simp only [FExpr.rewriteCore, Array.map_id] at h
    cases h with
    | ctor _ _ _ _ _ hη hs hc hl hp₂ _ ha₂ hf₂ hx₂ =>
      align_denotations
      exact .ctor hls hps has hfds hrecFds hη hs hc hl
        (fun i => ihps i hQ (by simpa using hp₂ i) (hp i))
        ha' (fun i => ihas i (hlifts _ hQ) (by simpa [ha' i] using ha₂ i) (ha i))
        (fun i => ihfds i hQ (by simpa using hf₂ i) (hf i))
        (fun i => ihrecFds i hQ (by simpa using hx₂ i) (hx i))
  | recr hls hps has hvs hpreds hsecs his _ _ _ _ hp ha' ha _ hP' hP hh' hh hm hc _ hi hmaj
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    refine step hQ hd ?_ h'
    intro _ h
    simp only [FExpr.rewriteCore, id_eq, Array.map_id] at h
    cases h with
    | @recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ms₂ mins₂ _ _ _ _ _ _
        _ _ _ _ _ _ _ hη hs hl hu hp₂ _ ha₂ hv _ hP₂ _ hh₂ hm₂ hc₂ hq₂ hi₂ hmaj₂ =>
      align_denotations
      rw [Array.ofFn_congr Array.size_map ms₂, Array.ofFn_congr Array.size_map mins₂] at hq₂
      exact .recr hls hps has hvs hpreds hsecs his hη hs hl hu
        (fun i => ihps i hQ (by simpa using hp₂ i) (hp i))
        ha' (fun i => ihas i (hlifts _ hQ) (by simpa [ha' i] using ha₂ i) (ha i)) hv
        hP' (fun i => ihpreds i (hlift (hlifts _ hQ))
          (by simpa [hP' i, Function.iterate_succ_apply'] using hP₂ i) (hP i))
        hh' (fun i => ihsecs i (hlift (hlifts _ hQ))
          (by simpa [hh' i, Function.iterate_succ_apply'] using hh₂ i) (hh i))
        (fun i => ihms i hQ (by simpa using hm₂ (i.cast Array.size_map.symm)) (hm i))
        (fun i => ihmins i hQ (by simpa using hc₂ (i.cast Array.size_map.symm)) (hc i))
        hq₂ (fun i => ihis i hQ (by simpa using hi₂ i) (hi i)) (ihmaj hQ hmaj₂ hmaj)
  | _ =>
    refine step hQ hd ?_ h'
    clear h' hpre step hlifts
    intro _ h
    simp only [FExpr.rewriteCore, id_eq, Array.map_id] at h
    cases h <;> (try align_denotations) <;> (try assumption) <;> constructor <;> apply_rules only [*]

end RewriteInv

structure Ren.Shifts {m n : Nat} (k : Nat) (ρ : Ren m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → (ρ v).val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → (ρ v).val + m = v.val + n

variable {ζ : Sigs} {E : Env ζ}

theorem FExpr.Denotes.fvarRange_le {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} :
    FExpr.Denotes E k fe e →
    fe.fvarRange ≤ m - k := by
  intro h
  induction h with
  | fvar hi =>
    simp only [FExpr.fvarRange]
    omega
  | ind _ hps has his _ _ _ _ _ _ _ ihps ihas ihis =>
    simp [FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Array.forall_mem_iff_forall_getElem, and_assoc]
    exact ⟨fun i hi => ihps ⟨i, by omega⟩,
      fun i hi => by simpa [Nat.add_sub_add_right] using ihas ⟨i, by omega⟩,
      fun i hi => ihis ⟨i, by omega⟩⟩
  | ctor _ hps has hfds hrecFds _ _ _ _ _ _ _ _ _ ihps ihas ihfds ihrecFds =>
    simp [FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Array.forall_mem_iff_forall_getElem, and_assoc]
    exact ⟨fun i hi => ihps ⟨i, by omega⟩,
      fun i hi => by simpa [Nat.add_sub_add_right] using ihas ⟨i, by omega⟩,
      fun i hi => ihfds ⟨i, by omega⟩, fun i hi => ihrecFds ⟨i, by omega⟩⟩
  | recr _ hps has _ hpreds hsecs his _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    simp [FExpr.fold_fvarRange, FExpr.fold_scoped_fvarRange, Array.forall_mem_iff_forall_getElem, and_assoc]
    exact ⟨fun i hi => ihps ⟨i, by omega⟩,
      fun i hi => by simpa [Nat.add_sub_add_right] using ihas ⟨i, by omega⟩,
      fun i hi => by simpa [Nat.add_sub_add_right, Nat.add_assoc] using ihpreds ⟨i, by omega⟩,
      fun i hi => by simpa [Nat.add_sub_add_right, Nat.add_assoc] using ihsecs ⟨i, by omega⟩,
      fun i hi => ihms ⟨i, hi⟩, fun i hi => ihmins ⟨i, hi⟩,
      fun i hi => ihis ⟨i, by omega⟩, ihmaj⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb => simpa [iht] using ihb
  | letE _ _ _ iht ihv ihb => simpa [iht, ihv] using ihb
  | _ => simp [*]

structure Subst.Shifts {ζ : Sigs} {m n : Nat} (k d : Nat) (σ : Subst ζ ℓ m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → m ≤ v.val + d →
    ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Shifts.lift {ζ : Sigs} {m n k d : Nat} {σ : Subst ζ ℓ m n}
    (h : Subst.Shifts k d σ) :
    Subst.Shifts (k + 1) (d + 1) σ.lift where
  free v hv := by
    have ⟨w, hw, hwv⟩ := h.free ⟨v.val, by omega⟩ (by simp; omega)
    refine ⟨w.castSucc, ?_, by simpa using hwv⟩
    simp [Subst.lift, show v.val < m by omega, hw, Expr.wk, Expr.wkFrom]
  bound v hk hd := by
    by_cases hvm : v.val < m
    · have ⟨w, hw, hwv⟩ := h.bound ⟨v.val, hvm⟩ (by simp; omega) (by simp; omega)
      refine ⟨w.castSucc, ?_, by simp at hwv ⊢; omega⟩
      simp [Subst.lift, hvm, hw, Expr.wk, Expr.wkFrom]
    · refine ⟨Fin.last n, by simp [Subst.lift, hvm], ?_⟩
      simp
      omega

theorem FExpr.Denotes.substShifts {m n k d : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    {σ : Subst ζ ℓ m n} (hσ : Subst.Shifts k d σ)
    (hs : fe.fvarRange ≤ n - d ∧ (d < k →
      fe.data.looseBVarRange.toNat ≤ d ∧ fe.data.looseBVarRange.toNat < Data.maxRange)) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E d fe (e.subst σ) := by
  have hlift {m n k d : Nat} {σ : Subst ζ ℓ m n} (r : Nat) (h : Subst.Shifts k d σ) :
      Subst.Shifts (k + r) (d + r) (σ.liftN r) := by
    induction r with
    | zero => exact h
    | succ r ih => exact ih.lift
  have hscope {r d : Nat} {u : Data}
      (hle : (Data.mkScope r u).looseBVarRange.toNat ≤ d)
      (hlt : (Data.mkScope r u).looseBVarRange.toNat < Data.maxRange) :
      u.looseBVarRange.toNat ≤ d + r ∧ u.looseBVarRange.toNat < Data.maxRange := by
    have hu : u.looseBVarRange.toNat ≤ Data.maxRange := by
      have h := u.toNat_lt_size
      simp [Data.looseBVarRange, Nat.shiftRight_eq_div_pow, Data.maxRange, UInt64.size] at h ⊢
      omega
    simp only [Data.mkScope, Data.toNat_looseBVarRange_mk] at hle hlt
    by_cases h : u.looseBVarRange.toNat = Data.maxRange
    · simp [h] at hlt
    · rw [ite_eq_right h, min_eq_left (by omega)] at hle
      exact ⟨by omega, by omega⟩
  have hsplit {p f₁ f₂ l₁ l₂ u₁ u₂ : Prop} :
      (f₁ ∧ f₂) ∧ (p → (l₁ ∧ l₂) ∧ u₁ ∧ u₂) ↔
        (f₁ ∧ (p → l₁ ∧ u₁)) ∧ f₂ ∧ (p → l₂ ∧ u₂) := by grind
  have hforall {α : Type} {es : Array α} {f l u : α → Prop} {p : Prop} :
      (∀ e ∈ es, f e) ∧ (p → (∀ e ∈ es, l e) ∧ ∀ e ∈ es, u e) ↔
        ∀ e ∈ es, f e ∧ (p → l e ∧ u e) := by grind
  have hscoped {n k d r : Nat} {es : Array (Nat × FExpr)}
      (hs : ∀ i (hi : i < es.size), es[i].2.fvarRange ≤ n - d ∧ (d < k →
        (Data.mkScope es[i].1 es[i].2.data).looseBVarRange.toNat ≤ d ∧
        (Data.mkScope es[i].1 es[i].2.data).looseBVarRange.toNat < Data.maxRange))
      {i : Nat} {hi : i < es.size} (hr : es[i].1 = r) :
      es[i].2.fvarRange ≤ n + r - (d + r) ∧
        (d + r < k + r → es[i].2.data.looseBVarRange.toNat ≤ d + r ∧
          es[i].2.data.looseBVarRange.toNat < Data.maxRange) := by
    have ⟨hf, hb⟩ := hs i hi
    exact ⟨by simpa [Nat.add_sub_add_right] using hf, fun hd => by
      have ⟨hle, hlt⟩ := hb (Nat.lt_of_add_lt_add_right hd)
      exact hr ▸ hscope hle hlt⟩
  intro h
  induction h generalizing n d with
    simp only [FExpr.fvarRange, FExpr.data, Data.toNat_looseBVarRange_mkApp,
      FExpr.fold_fvarRange, FExpr.fold_looseBVarRange, FExpr.fold_looseBVarRange_lt,
      FExpr.fold_scoped_fvarRange, FExpr.fold_scoped_looseBVarRange, FExpr.fold_scoped_looseBVarRange_lt,
      max_le_iff, max_lt_iff, hsplit, hforall] at hs
  | @bvar m k i j hi hj =>
    have hc := hs.2
    simp only [Data.toNat_looseBVarRange_mk] at hc
    have hjd : j < d := by
      by_cases hd : d < k
      · have := hc hd
        omega
      · omega
    have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega) (by simp; omega)
    rw [Expr.subst, hw]
    exact .bvar (by simp at hwv; omega) hjd
  | @fvar m k i hi =>
    have ⟨w, hw, hwv⟩ := hσ.free ⟨i, by omega⟩ hi
    simpa [hw, show w = ⟨i, by omega⟩ by ext; simpa using hwv] using .fvar (by omega)
  | ind hls hps has his hη hs' hl _ ha _ _ ihps ihas ihis =>
    simp only [and_assoc, Array.forall_mem_iff_forall_getElem] at hs
    have ⟨_, _, hp, ha', hi⟩ := hs
    simp only [Expr.subst]
    exact .ind hls hps has his hη hs' hl
      (fun p => ihps p hσ (hp _ (hps.symm ▸ p.isLt))) ha
      (fun i => ihas i (hlift _ hσ) (hscoped ha' (ha i)))
      (fun i => ihis i hσ (hi _ (his.symm ▸ i.isLt)))
  | ctor hls hps has hfds hrs hη hs' hc hl _ ha _ _ _ ihps ihas ihfds ihrs =>
    simp only [and_assoc, Array.forall_mem_iff_forall_getElem] at hs
    have ⟨_, _, hp, ha', hf, hr⟩ := hs
    simp only [Expr.subst]
    exact .ctor hls hps has hfds hrs hη hs' hc hl
      (fun p => ihps p hσ (hp _ (hps.symm ▸ p.isLt))) ha
      (fun i => ihas i (hlift _ hσ) (hscoped ha' (ha i)))
      (fun f => ihfds f hσ (hf _ (hfds.symm ▸ f.isLt)))
      (fun j => ihrs j hσ (hr _ (hrs.symm ▸ j.isLt)))
  | recr hls hps has hvs hpreds hsecs his hη hs' hl hu _ ha _ hv hP _ hh _ _ _ hq _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    simp only [and_assoc, Array.forall_mem_iff_forall_getElem] at hs
    have ⟨_, _, hp, ha', hpred, hsec, hm, hc, hi, hmaj⟩ := hs
    simp only [Expr.subst]
    exact .recr hls hps has hvs hpreds hsecs his hη hs' hl hu
      (fun p => ihps p hσ (hp _ (hps.symm ▸ p.isLt))) ha
      (fun i => ihas i (hlift _ hσ) (hscoped ha' (ha i))) hv hP
      (fun i => ihpreds i (hlift _ hσ).lift (hscoped hpred (hP i))) hh
      (fun i => ihsecs i (hlift _ hσ).lift (hscoped hsec (hh i)))
      (fun i => ihms i hσ (hm _ i.isLt))
      (fun i => ihmins i hσ (hc _ i.isLt))
      (by simpa [Function.comp_def] using hq.subst σ)
      (fun i => ihis i hσ (hi _ (his.symm ▸ i.isLt))) (ihmaj hσ hmaj)
  | @proj _ _ _ _ _ _ _ _ _ a _ _ hstruct hη hs' hf _ ih =>
    rw [hstruct.projTerm_subst]
    exact .proj (a := a.subst σ) hstruct hη hs' hf (ih hσ hs.2)
  | @projRecursive _ _ _ _ _ _ _ _ _ a _ _ hstruct hη hs' hj _ ih =>
    rw [hstruct.projRecursive_subst]
    exact .projRecursive (a := a.subst σ) hstruct hη hs' hj (ih hσ hs.2)
  | lam _ _ iht ihb =>
    have hc hd := Data.closed_of_mkBinder (hs.2 hd).1 (hs.2 hd).2
    exact .lam (iht hσ ⟨by omega, fun hd => (hc hd).1⟩)
      (ihb hσ.lift ⟨by omega, fun hd => (hc (Nat.lt_of_succ_lt_succ hd)).2⟩)
  | forallE _ _ iht ihb =>
    have hc hd := Data.closed_of_mkBinder (hs.2 hd).1 (hs.2 hd).2
    exact .forallE (iht hσ ⟨by omega, fun hd => (hc hd).1⟩)
      (ihb hσ.lift ⟨by omega, fun hd => (hc (Nat.lt_of_succ_lt_succ hd)).2⟩)
  | letE _ _ _ iht ihv ihb =>
    have hc hd := Data.closed_of_mkLet (hs.2 hd).1 (hs.2 hd).2
    exact .letE (iht hσ ⟨by omega, fun hd => (hc hd).1⟩) (ihv hσ ⟨by omega, fun hd => (hc hd).2.1⟩)
      (ihb hσ.lift ⟨by omega, fun hd => (hc (Nat.lt_of_succ_lt_succ hd)).2.2⟩)
  | natLit hη => simpa using! FExpr.Denotes.natLit hη
  | strLit hn hl hc ho hlist => simpa using! FExpr.Denotes.strLit hn hl hc ho hlist
  | _ =>
    simp [Expr.subst]
    constructor <;> intros <;> apply_rules only [*] <;> simp +contextual [hs]

theorem FExpr.Denotes.rename {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m} {n k' : Nat}
    (ρ : Ren m n) (hk : k ≤ k') (hr : fe.fvarRange ≤ n - k') (hρ : Ren.Shifts k ρ) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k' fe (e.rename ρ) := by
  intro h
  rw [← Expr.subst_vars]
  exact h.substShifts
    ⟨fun v hv => ⟨_, rfl, hρ.free v hv⟩, fun v hv _ => ⟨_, rfl, hρ.bound v hv⟩⟩
    ⟨hr, fun hd => absurd hd (Nat.not_lt.mpr hk)⟩

theorem FExpr.Denotes.wkOpen {n : Nat} {fe : FExpr} {e : Expr ζ ℓ n} :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 1 fe e.wk := fun h =>
  h.rename _ (Nat.zero_le 1) (by have := h.fvarRange_le; omega) ⟨fun v _ => by simp, fun v hv => by omega⟩

theorem FExpr.Denotes.wk {n : Nat} {fe : FExpr} {e : Expr ζ ℓ n} :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E 0 fe e.wk := fun h =>
  h.rename _ le_rfl (by have := h.fvarRange_le; omega) ⟨fun v hv => by simp, fun v hv => by omega⟩

theorem FExpr.Denotes.wkClosed {fe : FExpr} {e : Expr ζ ℓ 0}
    (h : FExpr.Denotes E 0 fe e) :
    (n : Nat) →
    FExpr.Denotes E 0 fe (e.wkClosed (n := n))
  | 0 => h
  | n + 1 => (h.wkClosed n).wk

section

variable {n : Nat} {ft : FExpr} {e : Expr ζ ℓ n}

theorem FExpr.Denotes.wkN (h : FExpr.Denotes E 0 ft e) :
    (k : Nat) →
    FExpr.Denotes E 0 ft (e.wkN k)
  | 0 => h
  | k + 1 => (h.wkN k).wk

theorem FExpr.Denotes.wkNOpen (k : Nat) :
    FExpr.Denotes E 0 ft e →
    FExpr.Denotes E k ft (e.wkN k) := by
  intro h
  rw [Expr.wkN_eq_rename]
  exact h.rename _ (Nat.zero_le k) (by have := h.fvarRange_le; omega)
    ⟨fun v _ => rfl, fun v hv => absurd v.isLt (by omega)⟩

end

theorem FExpr.Denotes.bindUnused {m d : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hr : fe.fvarRange ≤ m - (d + 1)) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + 1) fe e := by
  intro h
  simpa using h.rename Ren.id (Nat.le_succ d) hr ⟨fun _ _ => rfl, fun _ _ => by simp [Ren.id]⟩

structure Subst.Instantiates {m n q : Nat} (p d : Nat) (a' : Expr ζ ℓ q) (σ : Subst ζ ℓ m n) :
    Prop where
  size : p + d + 1 = m
  le : q + d ≤ n
  scope : m ≤ n + 1
  free : ∀ v : Var m, v.val < p → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  here : ∀ v : Var m, v.val = p → σ v = a'.rename (Fin.castLE (Nat.le_of_add_right_le le))
  bound : ∀ v : Var m, p < v.val → ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Instantiates.shifts {m n q p d : Nat} {a : Expr ζ ℓ q} {σ : Subst ζ ℓ m n}
    (h : Subst.Instantiates p d a σ) :
    Subst.Shifts (d + 1) d σ := by
  have := h.size
  exact ⟨fun v hv => h.free v (by omega), fun v _ hv => h.bound v (by omega)⟩

theorem Subst.Instantiates.lift {m n q p d : Nat} {a' : Expr ζ ℓ q} {σ : Subst ζ ℓ m n}
    (h : Subst.Instantiates p d a' σ) :
    Subst.Instantiates p (d + 1) a' σ.lift where
  size := by have := h.size; omega
  le := by have := h.le; omega
  scope := by have := h.scope; omega
  free v hv := by
    have := h.size
    exact h.shifts.lift.free v (by omega)
  here v hv := by
    have := h.size
    have := h.le
    simp [Subst.lift, show v.val < m by omega, h.here ⟨v.val, by omega⟩ hv,
      Expr.wk, Expr.wkFrom]
    congr 1
    funext w
    simp [Ren.comp, show w.val < n by omega]
  bound v hv := by
    have := h.size
    exact h.shifts.lift.bound v (by omega) (by omega)

theorem FExpr.Denotes.drop {m k : Nat} {fb : FExpr} {b : Expr ζ ℓ m}
    {n q p d : Nat} {a : Expr ζ ℓ q} {σ : Subst ζ ℓ m n} (hk : k = d + 1)
    (hσ : Subst.Instantiates p d a σ)
    (hc : fb.data.looseBVarRange.toNat ≤ d ∧ fb.data.looseBVarRange.toNat < Data.maxRange) :
    FExpr.Denotes E k fb b →
    FExpr.Denotes E d fb (b.subst σ) := by
  intro hb
  subst k
  have := hσ.scope
  exact hb.substShifts hσ.shifts ⟨by have := hb.fvarRange_le; omega, fun _ => hc⟩

theorem FExpr.Denotes.instAt {q m k : Nat} {fa fb : FExpr} {a : Expr ζ ℓ q}
    {b : Expr ζ ℓ m} :
    FExpr.Denotes E 0 fa a →
    FExpr.Denotes E k fb b →
    ∀ {n p d : Nat} (σ : Subst ζ ℓ m n),
    k = d + 1 →
    Subst.Instantiates p d a σ →
    FExpr.Denotes E d (FExpr.instAt fa d fb) (b.subst σ) := by
  intro ha hb n p d σ hk hσ
  let P : {m n : Nat} → Nat → Nat → Nat → Subst ζ ℓ m n → Prop :=
    fun k k₂ d σ => k = d + 1 ∧ k₂ = d ∧ ∃ p, Subst.Instantiates p d a σ
  have hlift : ∀ {m n k k₂ d} {σ : Subst ζ ℓ m n},
      P k k₂ d σ → P (k + 1) (k₂ + 1) (d + 1) σ.lift := by
    rintro m n k k₂ d σ ⟨rfl, rfl, p, hσ⟩
    exact ⟨rfl, rfl, p, hσ.lift⟩
  have hpre : ∀ {m n k k₂ d} {fe r : FExpr} {e : Expr ζ ℓ m}
      (σ : Subst ζ ℓ m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      FExpr.instAtStep fa d fe = some r → FExpr.Denotes E k₂ r (e.subst σ) := by
    rintro m n k k₂ d fe r e σ ⟨hk, hk₂, p, hσ⟩ h hp
    subst k k₂
    unfold FExpr.instAtStep at hp
    split at hp
    · cases hp
      exact h.drop rfl hσ (by assumption)
    · cases h with
      | @bvar m k i j hi hj =>
        cases hp
        have := hσ.size
        by_cases hjd : j < d
        · have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega)
          rw [ite_eq_left hjd, Expr.subst, hw]
          exact .bvar (by simp at hwv; omega) hjd
        · have hjd' : j = d := by omega
          simp [hjd', hσ.here ⟨i, by omega⟩ (by simp; omega)]
          have := hσ.le
          exact ha.rename (Fin.castLE (by omega)) (Nat.zero_le d) (by have := ha.fvarRange_le; omega)
            ⟨fun v _ => rfl, fun v hv => absurd v.isLt (by omega)⟩
      | @fvar m k i hi =>
        cases hp
        have := hσ.size
        have := hσ.scope
        have ⟨w, hw, hwv⟩ := hσ.free ⟨i, by omega⟩ (by simp; omega)
        simpa [hw, show w = ⟨i, by omega⟩ by ext; simpa using hwv] using .fvar (by omega)
      | _ => simp at hp
  simpa [FExpr.instAt, FExpr.replace, ← Level.param.eq_def] using
    hb.rewrite (under := Nat.succ) (pre := FExpr.instAtStep fa)
    (level := id) (P := P) (υ := RawLevel.param) hlift
    (fun h => by simpa using h)
    (by intro d i; constructor <;> unfold FExpr.instAtStep <;> split <;> simp)
    (fun σ hP h hp => by simpa [← Level.param.eq_def] using hpre σ hP h hp) σ ⟨hk, rfl, p, hσ⟩

theorem FExpr.Denotes.inst {n : Nat} {fb fa : FExpr} {b : Expr ζ ℓ (n + 1)} {a : Expr ζ ℓ n} :
    FExpr.Denotes E 1 fb b →
    FExpr.Denotes E 0 fa a →
    FExpr.Denotes E 0 (FExpr.instAt fa 0 fb) (b.inst a) := fun hb ha =>
  ha.instAt hb _ rfl
    { size := rfl
      le := le_rfl
      scope := by omega
      free v hv := ⟨⟨v.val, hv⟩, by simp [Subst.extend, Fin.snoc, hv]; rfl, rfl⟩
      here v hv := by
        obtain rfl : v = Fin.last n := Fin.ext hv
        simp
        exact (Expr.rename_id a).symm
      bound v hv := absurd v.isLt (by omega) }

theorem FExpr.Denotes.instFVarAt {m p d : Nat} {fb : FExpr} {b : Expr ζ ℓ m}
    (hm : p + d + 1 = m) :
    FExpr.Denotes E (d + 1) fb b →
    FExpr.Denotes E d (FExpr.instAt (.fvar p) d fb) b := by
  intro hb
  simpa using (FExpr.Denotes.fvar (Nat.lt_succ_self p)).instAt hb
    Subst.id rfl
    { size := hm
      le := by omega
      scope := by omega
      free v _ := ⟨v, rfl, rfl⟩
      here v hv := by
        exact congrArg Expr.var (Fin.ext hv)
      bound v _ := ⟨v, rfl, rfl⟩ }

theorem FExpr.Denotes.openBVars {m k base : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hm : base + k = m) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E 0 (FExpr.openBVars base fe k) e := by
  intro h
  induction k generalizing base fe with
  | zero => exact h
  | succ k ih => exact ih (by omega) (h.instFVarAt (by omega))

private theorem FExpr.Denotes.closeAt {m d k base : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hm : base + k + d = m) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + k) (FExpr.replace (FExpr.closeStep base k) d fe) e := by
  intro h
  have hpre : ∀ {m k₁ k₂ d : Nat} {fe r : FExpr} {e : Expr ζ ℓ m},
      base + k + d = m ∧ k₁ = d ∧ k₂ = d + k →
      FExpr.Denotes E k₁ fe e → FExpr.closeStep base k d fe = some r → FExpr.Denotes E k₂ r e := by
    rintro m k₁ k₂ d fe r e ⟨hsize, rfl, rfl⟩ hden hp
    by_cases hfree : fe.fvarRange ≤ base
    · simp [FExpr.closeStep, hfree] at hp
      subst r
      simpa using hden.rename Ren.id (Nat.le_add_right k₁ k) (by omega)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [FExpr.closeStep, ite_eq_right hfree] at hp
    cases hden with
    | @fvar _ _ i hi =>
      have hlo : base ≤ i := by simp at hfree; omega
      have hhi : i < base + k := by omega
      simp [hlo, hhi] at hp
      subst r
      exact .bvar (by omega) (by omega)
    | _ => simp at hp
  simpa [FExpr.replace, ← Level.param.eq_def] using h.rewrite_sameScope
    (under := Nat.succ) (pre := FExpr.closeStep base k) (level := id) (υ := RawLevel.param)
    (Q := fun m k₁ k₂ d => base + k + d = m ∧ k₁ = d ∧ k₂ = d + k)
    (by rintro m k₁ k₂ d ⟨hs, rfl, rfl⟩; exact ⟨by omega, rfl, by omega⟩)
    (fun h => by simpa using h)
    (by intro d i; simp [FExpr.closeStep]; split <;> simp)
    (fun hs h hp => by simpa [← Level.param.eq_def] using hpre hs h hp) ⟨hm, rfl, rfl⟩

theorem FExpr.Denotes.abstractAt {m d x : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hx : x + d + 1 = m) :
    FExpr.Denotes E d fe e →
    FExpr.Denotes E (d + 1) (FExpr.abstractAt x d fe) e := by
  intro h
  have he : FExpr.abstractAtStep x = FExpr.closeStep x 1 := by
    funext d fe
    have hi (i : Nat) : x ≤ i ∧ i < x + 1 ↔ i = x := by omega
    simp [FExpr.abstractAtStep, FExpr.closeStep, hi]
  rw [FExpr.abstractAt, he]
  exact h.closeAt (by omega)

theorem FExpr.Denotes.closeFVars {m k base : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hm : base + k = m) :
    FExpr.Denotes E 0 fe e →
    FExpr.Denotes E k (fe.closeFVars base k) e := by
  intro h
  by_cases hk : k = 0
  · simpa [FExpr.closeFVars, hk] using h
  · simpa [FExpr.closeFVars, hk] using h.closeAt hm

theorem FExpr.Denotes.instL {n k : Nat} {fe : FExpr} {e : Expr ζ ℓ n} {us : Array FLevel}
    {σ : Param ℓ → RawLevel ℓ'} (hus : us.size = ℓ) :
    FExpr.Denotes E k fe e →
    (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (σ i)) →
    FExpr.Denotes E k fe{us} e{fun p : Param ℓ => (⟦σ p⟧ : Level ℓ')} := by
  intro h hus'
  exact h.rewrite_sameScope (under := id) (d := ())
    (Q := fun _ k k₂ (_ : Unit) => k = k₂)
    (fun h => congrArg (· + 1) h)
    (fun h => h.inst hus hus')
    (by intro d i; simp [FExpr.instLStep])
    (by
      rintro m k k₂ d fe r e hk h hp
      subst k₂
      cases h with simp only [FExpr.instLStep] at hp
      | bvar hi hj => cases hp; exact .bvar hi hj
      | fvar hi => cases hp; exact .fvar hi
      | _ => contradiction)
    rfl

theorem FExpr.Denotes.instL_skip {n k : Nat} {fe : FExpr} {e : Expr ζ ℓ n}
    (hp : fe.data.hasLevelParam = false) (σ : Param ℓ → RawLevel ℓ') :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E k fe e{fun p : Param ℓ => (⟦σ p⟧ : Level ℓ')} := by
  intro h
  choose fl hfl using fun p => FLevel.denotes_exists (σ p)
  have hi := h.instL (us := Array.ofFn fl) (by simp) (fun p => by simpa using hfl p)
  change FExpr.Denotes E k (FExpr.instL (Array.ofFn fl) fe) _ at hi
  simpa [FExpr.instL_of_not_hasLevelParam _ hp] using hi

structure Subst.InstFVars {m n : Nat} (k : Nat) (args : Array FExpr)
    (σ : Subst ζ ℓ m n) : Prop where
  size : args.size + k = m
  free : ∀ v : Var m, (hv : v.val < args.size) →
    FExpr.Denotes E 0 args[v.val] (σ v) ∧ args[v.val].fvarRange ≤ n - k
  bound : ∀ v : Var m, args.size ≤ v.val →
    ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.InstFVars.lift {m n k : Nat} {args : Array FExpr} {σ : Subst ζ ℓ m n}
    (h : Subst.InstFVars (E := E) k args σ) :
    Subst.InstFVars (E := E) (k + 1) args σ.lift where
  size := by have := h.size; omega
  free v hv := by
    have := h.size
    have ⟨ha, hr⟩ := h.free ⟨v.val, by omega⟩ hv
    exact ⟨by simpa [Subst.lift, show v.val < m by omega] using ha.wk, by simpa using hr⟩
  bound v hv := by
    have := h.size
    by_cases hvm : v.val < m
    · have ⟨w, hw, hwv⟩ := h.bound ⟨v.val, hvm⟩ hv
      refine ⟨w.castSucc, ?_, by simp at hwv ⊢; omega⟩
      simp [Subst.lift, hvm, hw, Expr.wk]
    · refine ⟨Fin.last n, by simp [Subst.lift, hvm], ?_⟩
      simp
      omega

structure ArgsDenote {ζ : Sigs} (E : Env ζ) (args : Array FExpr) {m n : Nat} (σ : Subst ζ ℓ m n) :
    Prop where
  size : args.size = m
  denotes : ∀ v : Fin m, FExpr.Denotes E 0 (args[v.val]'(size.symm ▸ v.isLt)) (σ v)

namespace ArgsDenote

variable {n m : Nat} {args : Array FExpr} {σ : Subst ζ ℓ m n}

theorem ofFn {xs : Fin m → FExpr} :
    (∀ i, FExpr.Denotes E 0 (xs i) (σ i)) →
    ArgsDenote E (Array.ofFn xs) σ :=
  fun h => ⟨Array.size_ofFn, fun i => by simpa using h i⟩

theorem map {ζ' : Sigs} {E' : Env ζ'} (pre : Env.Prefix E E') :
    ArgsDenote E args σ →
    ArgsDenote E' args (σ.map pre.sigs) :=
  fun h => ⟨h.size, fun i => (h.denotes i).map pre⟩

theorem wk :
    ArgsDenote E args σ →
    ArgsDenote E args fun v => (σ v).wk :=
  fun h => ⟨h.size, fun v => (h.denotes v).wk⟩

theorem wkN (k : Nat) :
    ArgsDenote E args σ →
    ArgsDenote E args (σ.comp (Subst.wkN k)) :=
  fun h => ⟨h.size, fun v => by
    have hv := (h.denotes v).wkN k
    rw [Expr.wkN_eq_subst] at hv
    exact hv⟩

theorem append {m₂ : Nat} {args₂ : Array FExpr} {σ₂ : Subst ζ ℓ m₂ n}
    (h : ArgsDenote E args σ) (h₂ : ArgsDenote E args₂ σ₂) :
    ArgsDenote E (args ++ args₂) (Fin.append σ σ₂) where
  size := by simp [h.size, h₂.size]
  denotes v := by
    have hs := h.size
    cases v using Fin.addCases with
    | left v =>
      simp only [Fin.append_left, Fin.val_castAdd]
      rw [Array.getElem_append_left (by omega)]
      exact h.denotes v
    | right v =>
      simp only [Fin.append_right, Fin.val_natAdd]
      rw [Array.getElem_append_right (by omega)]
      rw! [show m + v.val - args.size = v.val by omega]
      exact h₂.denotes v

theorem fvars (n k : Nat) :
    ArgsDenote (ℓ := ℓ) E (FExpr.fvars n k) (Expr.boundVars n k 0) where
  size := by simp
  denotes v := by simpa using .fvar (by omega)

theorem params {nparams n : Nat} (h : nparams ≤ n) :
    ArgsDenote (ℓ := ℓ) E (FExpr.fvars 0 nparams)
      (fun p : Fin nparams => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) where
  size := by simp
  denotes v := by simpa using .fvar (by omega)

theorem liftN (k : Nat) :
    ArgsDenote E args σ →
    ArgsDenote E (args ++ FExpr.fvars n k) (σ.liftN k) := by
  intro h
  rw [Subst.liftN_eq_append]
  exact (h.wkN k).append (fvars n k)

theorem push {fx : FExpr} {x : Expr ζ ℓ n} :
    ArgsDenote E args σ →
    FExpr.Denotes E 0 fx x →
    ArgsDenote E (args.push fx) (σ.extend x) := by
  intro hσ hx
  have hs := hσ.size
  exact ⟨by simp [hs], fun i => by
    cases i using Fin.lastCases with
    | last => simpa [← hs] using hx
    | cast i =>
      rw [Subst.extend_castSucc, Array.getElem_push_lt (by simp [hs])]
      exact hσ.denotes i⟩

theorem lift :
    ArgsDenote E args σ →
    ArgsDenote E (args.push (.fvar n)) σ.lift :=
  fun h => h.wk.push (.fvar (by simp))

theorem extract (h : ArgsDenote E args σ) (j : Nat) (hj : j ≤ m) :
    ArgsDenote E (args.extract 0 j) fun v : Fin j => σ (v.castLE hj) where
  size := by simp [h.size]; omega
  denotes v := by simpa using h.denotes (v.castLE hj)

end ArgsDenote

namespace FExpr.Denotes

theorem instMany {n k : Nat} {ft : FExpr} {e : Expr ζ ℓ (n + k)}
    {args : Array FExpr} {σ : Subst ζ ℓ k n} (hargs : ArgsDenote E args σ) :
    FExpr.Denotes E k ft e →
    FExpr.Denotes E 0 (ft.instMany args.toList) (e.subst (Fin.append Subst.id σ)) := by
  have hinst (as : List FExpr) {ft : FExpr} {e : Expr ζ ℓ (n + as.length)}
      {σ : Subst ζ ℓ as.length n}
      (ha : ∀ i : Fin as.length, FExpr.Denotes E 0 as[i.val] (σ i))
      (hb : FExpr.Denotes E as.length ft e) :
      FExpr.Denotes E 0 (FExpr.instManyAt 0 ft as) (e.subst (Fin.append Subst.id σ)) := by
    induction as generalizing ft with
    | nil => simpa [FExpr.instManyAt] using hb
    | cons a as ih =>
      let τ : Subst ζ ℓ (n + (as.length + 1)) (n + as.length) :=
        Fin.append (Subst.wkN as.length)
          (Fin.cons ((σ 0).wkN as.length) fun i => .var (i.natAdd n))
      have hτ : Subst.Instantiates n as.length (σ 0) τ := {
        size := rfl
        le := le_rfl
        scope := by omega
        free v hv := by
          cases v using Fin.addCases with
          | left i => exact ⟨i.castAdd _, by simp [τ, Subst.wkN], rfl⟩
          | right i =>
            simp at hv
            omega
        here v hv := by
          cases v using Fin.addCases with
          | left i =>
            have := i.isLt
            simp at hv
            omega
          | right i =>
            have hi : i = 0 := Fin.ext (by simp at hv; omega)
            subst i
            simp [τ, Expr.wkN_eq_rename, Ren.wkN, Fin.castAdd]
        bound v hv := by
          cases v using Fin.addCases with
          | left i =>
            have := i.isLt
            simp at hv
            omega
          | right i =>
            cases i using Fin.cases with
            | zero => simp at hv
            | succ i => exact ⟨i.natAdd n, by simp [τ], by simp; omega⟩
      }
      have hc : τ.comp (Fin.append Subst.id (fun i => σ i.succ)) = Fin.append Subst.id σ := by
        funext v
        cases v using Fin.addCases with
        | left i => simp [τ, Subst.comp, Subst.wkN, Subst.id, Expr.subst]
        | right i =>
          cases i using Fin.cases with
          | zero =>
            have hpre : Subst.precomp (Fin.append Subst.id (fun i => σ i.succ)) (Fin.castAdd as.length) =
                (Subst.id : Subst ζ ℓ n n) := by
              funext j
              exact Fin.append_left _ _ j
            simp [τ, Subst.comp, Expr.wkN_eq_rename, Ren.wkN, hpre]
          | succ i => simp [τ, Subst.comp, Expr.subst]
      have hd : FExpr.Denotes E 0 a (σ 0) := by simpa using ha 0
      have hp := ih (fun i => by simpa using ha i.succ) (hd.instAt hb τ rfl hτ)
      rw [Expr.subst_subst, hc] at hp
      exact hp
  have hlen : args.toList.length = k := hargs.size
  intro h
  cases hlen
  exact hinst _ (fun i => hargs.denotes i) h

theorem instFVars {m n : Nat} {ft : FExpr} {e : Expr ζ ℓ m} {args : Array FExpr}
    {σ : Subst ζ ℓ m n} :
    FExpr.Denotes E 0 ft e →
    ArgsDenote E args σ →
    FExpr.Denotes E 0 (ft.instFVars args) (e.subst σ) := by
  intro h hargs
  let P : {m n : Nat} → Nat → Nat → Unit → Subst ζ ℓ m n → Prop :=
    fun k k₂ _ σ => k₂ = k ∧ Subst.InstFVars (E := E) k args σ
  have hpre : ∀ {m n k k₂ : Nat} {d : Unit} {fe r : FExpr} {e : Expr ζ ℓ m}
      (σ : Subst ζ ℓ m n), P k k₂ d σ → FExpr.Denotes E k fe e →
      FExpr.instFVarsStep args d fe = some r → FExpr.Denotes E k₂ r (e.subst σ) := by
    rintro m n k k₂ d fe r e σ ⟨hk, hσ⟩ h hp
    subst k₂
    cases h with
    | @bvar m k i j hi hj =>
      simp only [FExpr.instFVarsStep, Option.some.injEq] at hp
      cases hp
      have := hσ.size
      have ⟨w, hw, hwv⟩ := hσ.bound ⟨i, by omega⟩ (by simp; omega)
      rw [Expr.subst, hw]
      exact .bvar (by simp at hwv; omega) hj
    | @fvar m k i hi =>
      simp only [FExpr.instFVarsStep, Option.some.injEq] at hp
      cases hp
      have := hσ.size
      have ⟨ha, hr⟩ := hσ.free ⟨i, by omega⟩ (by simp; omega)
      simpa! [show i < args.size by omega] using
        ha.rename Ren.id (Nat.zero_le k) hr ⟨fun _ _ => rfl, fun _ _ => by simp [Ren.id]⟩
    | _ => simp [FExpr.instFVarsStep] at hp
  simpa [FExpr.instFVars, ← Level.param.eq_def] using h.rewrite (under := id) (pre := FExpr.instFVarsStep args)
    (level := id) (P := P) (υ := RawLevel.param) (d := ())
    (fun ⟨hk, hσ⟩ => ⟨congrArg (· + 1) hk, hσ.lift⟩) (fun h => by simpa using h)
    (by intro d i; simp [FExpr.instFVarsStep])
    (fun {m n k k₂ d fe r e} σ hP h hp => by
      simpa [← Level.param.eq_def] using hpre (d := d) σ hP h hp) σ
    ⟨rfl, by simpa using hargs.size, fun v _ => ⟨hargs.denotes v, (hargs.denotes v).fvarRange_le⟩,
      fun v hv => absurd v.isLt (by have := hargs.size; omega)⟩

theorem appsFin {n : Nat} {ff : FExpr} {f : Expr ζ ℓ n} (hf : FExpr.Denotes E 0 ff f)
    (k : Nat) (fg : Fin k → FExpr) (g : Fin k → Expr ζ ℓ n)
    (hg : ∀ i, FExpr.Denotes E 0 (fg i) (g i)) :
    FExpr.Denotes E 0 (Fin.foldl k (fun e i => .app e (fg i)) ff) (f.apps g) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Fin.foldl_succ_last, Expr.apps_last]
    exact .app (ih _ _ fun i => hg i.castSucc) (hg (Fin.last k))

theorem apps {n k : Nat} {ff : FExpr} {f : Expr ζ ℓ n} {args : Array FExpr}
    (hargs : args.size = k) {args' : Fin k → Expr ζ ℓ n} :
    FExpr.Denotes E 0 ff f →
    (∀ i : Fin k, FExpr.Denotes E 0 (args[i.val]'(hargs.symm ▸ i.isLt)) (args' i)) →
    FExpr.Denotes E 0 (ff.apps args) (f.apps args') := by
  intro hf hargs'
  subst hargs
  exact hf.appsFin _ _ _ hargs'

end FExpr.Denotes

open Lean Elab Command Parser in
set_option hygiene false in
run_cmd do
  let mut ctors := #[]
  for name in (← getConstInfoInduct ``FExpr).ctors do
    if name == ``FExpr.proj then continue
    let fields ← liftCoreM (FExpr.fields name)
    let args : Array Ident := fields.map fun (n, _, _) => mkIdent n
    let mut conclusion ← `(FExpr.NoProj ($(mkIdent name) $args*))
    let mut leaf := true
    for (n, ty, _) in fields.reverse do
      let x := mkIdent n
      if ty.isConstOf ``FExpr then
        leaf := false
        conclusion ← `(FExpr.NoProj $x → $conclusion)
      else if ty.isAppOf ``Array && ty.appArg!.isConstOf ``FExpr then
        leaf := false
        conclusion ← `((∀ e ∈ $x, FExpr.NoProj e) → $conclusion)
      else if ty.isAppOf ``Array && ty.appArg!.isAppOf ``Prod then
        leaf := false
        conclusion ← `((∀ e ∈ $x, FExpr.NoProj e.2) → $conclusion)
    let id := mkIdent (.mkSimple name.getString!)
    let tys ← fields.mapM fun (_, ty, _) => liftTermElabM (PrettyPrinter.delab ty)
    ctors := ctors.push (← if leaf then
      `(Command.ctor| | $id:ident $[($args:ident : $tys)]* : $conclusion)
    else
      `(Command.ctor| | $id:ident $[{$args:ident : $tys}]* : $conclusion))
  elabCommand (← `(inductive FExpr.NoProj : FExpr → Prop where $ctors*))

mk_iff_of_inductive_prop Metalean.Checker.Fast.FExpr.NoProj
  Metalean.Checker.Fast.FExpr.noProj_iff

@[instance] partial def FExpr.instDecidableNoProj (fe : FExpr) : Decidable fe.NoProj := by
  letI (e : FExpr) : Decidable e.NoProj := FExpr.instDecidableNoProj e
  cases fe <;> rw [FExpr.noProj_iff] <;> simp [-Prod.forall] <;> infer_instance

theorem FExpr.NoProj.rewrite {under : δ → δ} {pre : δ → FExpr → Option FExpr}
    {level : FLevel → FLevel} {d : δ} {fe : FExpr} (h : fe.NoProj)
    (hpre : ∀ {d fe r}, fe.NoProj → pre d fe = some r → r.NoProj) :
    (FExpr.rewrite under pre level d fe).NoProj := by
  induction h generalizing d <;>
    refine FExpr.rewrite_cases FExpr.NoProj (hpre (by constructor <;> assumption)) (fun _ => ?_) <;>
    clear hpre <;> simp only [FExpr.rewriteCore] <;> constructor <;>
    simp -failIfUnchanged only [Array.forall_mem_map] <;> intros <;> solve_by_elim only [*]

theorem FExpr.Denotes.unique {n k : Nat} {fe : FExpr} {e₁ e₂ : Expr ζ ℓ n} :
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    fe.NoProj →
    e₁ = e₂ := by
  intro h₁ h₂ hn
  induction h₁ with
  | bvar => cases h₂; exact congrArg Expr.var (Fin.ext (by simp; omega))
  | proj => cases hn
  | projRecursive => cases hn
  | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    cases hn with
    | recr hnps hnas hnpreds hnsecs hnms hnmins hnis hnmaj =>
      cases h₂ with
      | recr _ _ _ _ _ _ _ _ _ _ _ hps _ has _ _ hpreds _ hsecs hms hmins hq₂ his hmaj =>
        align_denotations
        have hm := funext fun i => ihms i (hms i) (hnms _ (Array.getElem_mem _))
        have hc := funext fun i => ihmins i (hmins i) (hnmins _ (Array.getElem_mem _))
        cases hm
        cases hc
        have ⟨hm, hc, hq⟩ := hq.unique hq₂
        cases hm
        cases hc
        cases hq
        congr 1 <;> funext <;>
          solve_by_elim only [*, Array.getElem_mem]
  | _ =>
    cases hn
    cases h₂
    align_denotations
    congr 1 <;> funext <;> solve_by_elim only [*, Array.getElem_mem]

theorem ArgsDenote.unique {m n : Nat} {args : Array FExpr} {σ₁ σ₂ : Subst ζ ℓ m n} :
    ArgsDenote E args σ₁ →
    ArgsDenote E args σ₂ →
    (∀ x ∈ args, FExpr.NoProj x) →
    σ₁ = σ₂ :=
  fun h₁ h₂ hn => funext fun i => (h₁.denotes i).unique (h₂.denotes i) (hn _ (Array.getElem_mem _))

theorem FExpr.Denotes.strengthen {n : Nat} {fe : FExpr} {e : Expr ζ ℓ (n + 1)}
    (hr : fe.fvarRange ≤ n) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E 0 fe e →
    ∃ e₀ : Expr ζ ℓ n, FExpr.Denotes E 0 fe e₀ := by
  intro h
  have h₁ := (h.bindUnused (by omega)).inst
    (.sort FLevel.Denotes.zero : FExpr.Denotes E 0 (.sort .zero) (.sort ⟦.zero⟧ : Expr ζ ℓ n))
  rw [FExpr.instAt_of_closed _ 0 ⟨by omega, by rw [hc]; decide⟩] at h₁
  exact ⟨_, h₁⟩

theorem FExpr.Denotes.unopen {m d p : Nat} {fb : FExpr} {b₀ b' : Expr ζ ℓ m}
    (hm : p + d + 1 = m) :
    FExpr.Denotes E (d + 1) fb b₀ →
    FExpr.Denotes E d (FExpr.instAt (.fvar p) d fb) b' →
    FExpr.Denotes E (d + 1) fb b' := by
  intro h₀ h'
  apply h₀.rewriteInv (under := Nat.succ) (Q := fun m k k₂ d => k = d + 1 ∧ k₂ = d ∧ p + d + 1 = m)
    (by rintro m k k₂ d ⟨hk, hk₂, hm⟩; exact ⟨by omega, by omega, by omega⟩)
    (by intro d i; constructor <;> unfold FExpr.instAtStep <;> split <;> simp)
    (hQ := ⟨rfl, rfl, hm⟩) (h' := h')
  rintro m k k₂ d fe r e₀ e' ⟨hk, hk₂, hm⟩ h hp h'
  subst k k₂
  unfold FExpr.instAtStep at hp
  split at hp
  · cases hp
    have := h.fvarRange_le
    exact h'.bindUnused (by omega)
  · cases h with
    | @bvar m k i j hi hj =>
      cases hp
      by_cases hjd : j < d
      · simp only [hjd, ite_true] at h'
        cases h' with
        | bvar hi₂ hj₂ => exact .bvar hi₂ (by omega)
      · obtain rfl : j = d := by omega
        simp only [Nat.lt_irrefl, ite_false, ite_true] at h'
        cases h' with
        | fvar _ => exact .bvar hm hj
    | fvar hi =>
      cases hp
      cases h' with
      | fvar hi₂ => exact .fvar hi
    | _ => simp at hp

theorem FExpr.Denotes.unopenBVars {m k base : Nat} {fe : FExpr} {e₀ e' : Expr ζ ℓ m}
    (hm : base + k = m) :
    FExpr.Denotes E k fe e₀ →
    FExpr.Denotes E 0 (FExpr.openBVars base fe k) e' →
    FExpr.Denotes E k fe e' := by
  intro h₀ h'
  induction k generalizing base fe with
  | zero => exact h'
  | succ k ih =>
    have h₁ := ih (base := base + 1) (by omega) (h₀.instFVarAt (p := base) (by omega)) h'
    exact h₀.unopen (by omega) h₁

theorem FExpr.Denotes.unbind {m k : Nat} {fe : FExpr} {e : Expr ζ ℓ m}
    (hk : k ≤ m) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E k fe e →
    FExpr.Denotes E 0 fe e := by
  intro h
  induction k with
  | zero => exact h
  | succ k ih =>
    have h₁ := h.instFVarAt (p := m - k - 1) (by omega)
    rw [FExpr.instAt_of_closed _ k ⟨by omega, by rw [hc]; decide⟩] at h₁
    exact ih (by omega) h₁

theorem FExpr.Denotes.strengthenN {n k : Nat} {fe : FExpr} {e : Expr ζ ℓ (n + k)}
    (hr : fe.fvarRange ≤ n) (hc : fe.data.looseBVarRange.toNat = 0) :
    FExpr.Denotes E 0 fe e →
    ∃ e₀ : Expr ζ ℓ n, FExpr.Denotes E 0 fe e₀ := by
  intro h
  induction k with
  | zero => exact ⟨_, h⟩
  | succ k ih =>
    have ⟨_, h₀⟩ := h.strengthen (n := n + k) (by omega) hc
    exact ih h₀

end Metalean.Checker.Fast

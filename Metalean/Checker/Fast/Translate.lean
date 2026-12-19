/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Infer
public import Metalean.Checker.Fast.WF
public import Metalean.Checker.Fast.Elimination

@[expose] public section

namespace Metalean.Checker.Fast

open Lean (Name)
open Frontend (Table Binding Scope applySaturated)

def translateLevel (lps : List Name) :
    Export.Level → Except Failure {l : FLevel // LevelWF lps.length l}
  | .zero => pure ⟨.zero, .zero, .zero⟩
  | .succ l => do
    let ⟨l, hl⟩ ← translateLevel lps l
    pure ⟨.succ l, have ⟨_, hl⟩ := hl; ⟨_, .succ hl⟩⟩
  | .max l₁ l₂ => do
    let ⟨l₁, hl₁⟩ ← translateLevel lps l₁
    let ⟨l₂, hl₂⟩ ← translateLevel lps l₂
    pure ⟨.max l₁ l₂, have ⟨_, hl₁⟩ := hl₁; have ⟨_, hl₂⟩ := hl₂; ⟨_, .max hl₁ hl₂⟩⟩
  | .imax l₁ l₂ => do
    let ⟨l₁, hl₁⟩ ← translateLevel lps l₁
    let ⟨l₂, hl₂⟩ ← translateLevel lps l₂
    pure ⟨.imax l₁ l₂, have ⟨_, hl₁⟩ := hl₁; have ⟨_, hl₂⟩ := hl₂; ⟨_, .imax hl₁ hl₂⟩⟩
  | .param name =>
    match lps.finIdxOf? name with
    | some p => pure ⟨.param p, ⟨.param p, .param p.isLt⟩⟩
    | none => throw (.reject .unknownLevelParam)

def translateLevels (lps : List Name) (us : List Export.Level) :
    Except Failure {ls : Array FLevel // ∀ i : Fin ls.size, LevelWF lps.length ls[i]} := do
  let rs ← us.mapM (translateLevel lps)
  pure ⟨(rs.map Subtype.val).toArray, by
    intro i
    have hmem : (rs.map Subtype.val).toArray[i] ∈ rs.map Subtype.val :=
      List.getElem_mem (by simpa using i.isLt)
    have ⟨r, hr, hval⟩ := List.mem_map.mp hmem
    exact hval ▸ r.property⟩

variable (F : FEnv) (table : Table) (defs : Export.Definitions) (lps : List Name)
  (hints : PArray Export.Hints)
  (accel : Accel F)

abbrev Witnessed (F : FEnv) (ℓ n k : Nat) :=
  {e : FExpr // WFSpec F ℓ n k e}

theorem mem_witnessed {ℓ n k : Nat} {args : List (Witnessed F ℓ n k)} {a : FExpr}
    (ha : a ∈ args.map Subtype.val) :
    WFSpec F ℓ n k a :=
  have ⟨r, _, hval⟩ := List.mem_map.mp ha
  hval ▸ r.property

def applyArgs {ℓ n k : Nat} (e : Witnessed F ℓ n k) (args : List (Witnessed F ℓ n k)) :
    Witnessed F ℓ n k :=
  ⟨e.val.appList (args.map Subtype.val), WFSpec.appList _ e.property fun _ => mem_witnessed F⟩

theorem teleWF_push {ℓ n : Nat} {Δ : Array FExpr} {t : FExpr}
    (hΔ : ∀ j (hj : j < Δ.size), WFSpec F ℓ (n + j) 0 Δ[j])
    (ht : WFSpec F ℓ (n + Δ.size) 0 t) :
    ∀ j (hj : j < (Δ.push t).size), WFSpec F ℓ (n + j) 0 (Δ.push t)[j] := by
  intro j hj
  by_cases hlt : j < Δ.size
  · rw [Array.getElem_push_lt hlt]
    exact hΔ j hlt
  · obtain rfl : j = Δ.size := by simp at hj; omega
    rw [Array.getElem_push_eq]
    exact ht

theorem arrWF_extract {ℓ n k : Nat} {a : Array FExpr}
    (h : ArrWF F ℓ n k a) (lo hi : Nat) :
    ArrWF F ℓ n k (a.extract lo hi) := by
  intro i
  rw [Fin.getElem_fin, Array.getElem_extract]
  exact h ⟨_, by have := i.isLt; simp at this; omega⟩

theorem arrWF_ofFn {ℓ n k m : Nat} {f : Fin m → Witnessed F ℓ n k} :
    ArrWF F ℓ n k (Array.ofFn fun i => (f i).val) := by
  intro i
  rw [Fin.getElem_fin, Array.getElem_ofFn]
  exact (f _).property

theorem arrWF_witnessed {ℓ n k : Nat} (a : Array (Witnessed F ℓ n k)) :
    ArrWF F ℓ n k (a.map Subtype.val) := by
  intro i
  rw [Fin.getElem_fin, Array.getElem_map]
  exact (a[i.val]'(by simpa using i.isLt)).property

def natPos (t : Table) : Except Failure Nat :=
  (t.ind ``Nat).mapError fun _ => .decline .literal

def strPos (t : Table) : Except Failure StrPos :=
  Except.mapError (fun _ => .decline .literal) do
    pure ⟨← t.ind ``Nat, ← t.ind ``List, ← t.ind ``Char, ← t.const ``Char.ofNat,
      ← t.const ``String.ofList⟩

def witness {ℓ n k : Nat} (e : FExpr) : Except Failure (Witnessed F ℓ n k) := do
  let ⟨h⟩ ← FExpr.wf F ℓ n k e
  pure ⟨e, h⟩

structure TranslateState (ℓ n : Nat) where
  projections : Nat := 0
  cache : Std.HashMap (USize × Nat) ((k : Nat) × Witnessed F ℓ (n + k) 0) := ∅
  closed : Std.HashMap USize (Witnessed F ℓ n 0) := ∅
  wf : WFCache F ℓ := ∅

abbrev TranslateM (n : Nat) :=
  StateRefT (TranslateState F lps.length n) (EIO Failure)

def liftWF {n : Nat} {α : Type} (x : WFM F lps.length α) : TranslateM F lps n α := do
  let wf ← modifyGet fun st => (st.wf, { st with wf := ∅ })
  let (r, wf) ← x.run wf
  modify fun st => { st with wf }
  pure r

structure LocalScope where
  types : Thunk FCtx
  values : Std.HashMap Nat FExpr := ∅

def LocalScope.ofCtx (G : FCtx) : LocalScope where
  types := Thunk.mk fun _ => G

def pushLocal (G : LocalScope) (k : Nat) (t : FExpr) (v : Option FExpr := none) :
    LocalScope where
  types := Thunk.mk fun _ => G.types.get.push t
  values := v.elim G.values (G.values.insert k)

def projectionRec {ι : IndSig} (I : FBlock ι) (a : FIndArgs) (s : Fin ι.nsorts)
    (u : FLevel) (n f : Nat) (motive maj : FExpr) : Option FExpr := do
  let result := FExpr.app motive maj
  let ms := Array.ofFn fun t : Fin ι.nsorts =>
    if t = s then motive else
    let Δ := FCtx.instTele I.indices[t.cast I.indicesSize.symm] a.levels a.params n
    let tele := Δ.push (a.ind t.val (FExpr.fvars n Δ.size))
    FExpr.lamTele n tele (.forallE result result)
  let qs := Array.ofFn fun i : Fin (Fin.sum ι.nctors) =>
    let ⟨t, d⟩ := Fin.decodeSigma ι.nctors i
    Array.replicate (ι.ctors t d).nrecFields FChoice.skip
  let mins ← Fin.mapM fun i : Fin (Fin.sum ι.nctors) => do
    let ⟨t, d⟩ := Fin.decodeSigma ι.nctors i
    let ctor := I.ctor t d
    let k := ctor.ordinary.size
    let mut tele := ctor.ordinaryTys a.levels a.params n
    for j in List.finRange ctor.recursive.size do
      let ty ← ctor.recursiveFieldExpr (FExpr.fvars n k) (n + k) F a j
      tele := (tele.push ty).push ty
    let v := if f < k then f else k + 2 * (f - k)
    let body := if t = s then FExpr.fvar (n + v) else .lam result (.bvar 0)
    return FExpr.lamTele n tele body
  return (a.eliminator I n u ms (Array.ofFn mins) ⟨0, 0, qs⟩).apply s.val #[] maj

def projectField {ι : IndSig} (I : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (a : FIndArgs) (n idx : Nat) (maj : FExpr) : Option FExpr := do
  let ctor := I.ctor s c
  let project (m f : Nat) (type : FExpr) (u : FLevel) (e : FExpr) :=
    let motive := FExpr.lamTele n #[a.ind s.val #[]] type
    projectionRec F I a s u m f motive e
  let mut fields := #[]
  for j in List.finRange ctor.ordinary.size do
    let type := ctor.ordinaryFieldExpr a.levels a.params fields j
    let u := ctor.ordinary[j].level{a.levels}
    if j.val = idx then return ← project n j.val type u maj
    fields := fields.push (← project (n + 1) j.val type u (.fvar n))
  let r := idx - ctor.ordinary.size
  let ⟨hr⟩ ← guardProof (r < ctor.recursive.size)
  let type ← ctor.recursiveFieldExpr fields (n + 1) F a ⟨r, hr⟩
  project n idx type (← ctor.recursive[r].level F I a.levels) maj

def project (n k : Nat) (G : LocalScope) (name : Name) (idx : Nat)
    (e : Witnessed F lps.length (n + k) 0) :
    TranslateM F lps n (Witnessed F lps.length (n + k) 0) := do
  let some (.ind pos s _) := table.get? name | throw (.reject (.unknownName name))
  match hfe : F[pos]? with
  | some (.inductive ι fI) => do
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
    let ⟨hc₁⟩ ← guardProofOr (ι.nctors ⟨s, hs⟩ = 1) (.reject .shape)
    have hc : 0 < ι.nctors ⟨s, hs⟩ := by omega
    let (_, f) ← table.projection (ι := ι) name ⟨s, hs⟩ ⟨0, hc⟩ idx
    if hstruct : fI.isStructure F s 0 then
      return ⟨.proj pos s f.val e.val, WFSpec.proj hfe hs hc hstruct f.isLt e.property⟩
    unless fI.largeElim F do throw (.reject .shape)
    let types := G.types.get
    let .ind pos₂ s₂ us ps as _ ← CheckM.eval (F := F) (ℓ := lps.length) (do
      let ⟨t, _⟩ ← inferOnly F lps.length hints accel types e.val
      let ⟨t, _⟩ ← whnf F lps.length hints accel types t
      pure t) | throw (.reject .shape)
    unless pos₂ = pos ∧ s₂ = s do throw (.reject .shape)
    let some proj := projectField F fI ⟨s, hs⟩ ⟨0, hc⟩ ⟨pos, us, ps, as⟩ (n + k) f.val e.val
      | throw (.reject .shape)
    let ⟨h⟩ ← liftWF F lps (FExpr.wfM F lps.length (n + k) 0 proj)
    modify fun st => { st with projections := st.projections + 1 }
    return ⟨proj, h⟩
  | _ => throw .internal

def translateConst {n k : Nat} (pos : Nat) (us : List Export.Level) :
    Except Failure (Witnessed F lps.length n k) := do
  let ⟨us, hus⟩ ← translateLevels lps us
  match hfe : F[pos]? with
  | some (.axiom nlevels _) | some (.opaque nlevels _) | some (.def nlevels _ _) => do
    let ⟨hls⟩ ← guardProofOr (us.size = nlevels) (Failure.reject .arity)
    pure ⟨.const pos us, WFSpec.const hfe rfl hls hus⟩
  | _ => throw .internal

def translateQuot {n k : Nat} (us : List Export.Level)
    (args : List (Witnessed F lps.length n k)) (pos : Nat) (kind : Export.QuotKind) :
    Except Failure (Witnessed F lps.length n k) :=
    match hfe : F[pos]? with
    | some (.quot eqPos) => do
      let us ← us.mapM (translateLevel lps)
      let eta := fun () => do
        witness F (← FExpr.quotTerm pos eqPos kind (us.map Subtype.val))
      match kind, us with
      | .type, [u] =>
        applySaturated (applyArgs F) 2 args
          (fun a => pure ⟨.quot pos u (a 0) (a 1),
            WFSpec.quot hfe u.property (a 0).property (a 1).property⟩) eta
      | .ctor, [u] =>
        applySaturated (applyArgs F) 3 args
          (fun a => pure ⟨.quotMk pos u (a 0) (a 1) (a 2),
            WFSpec.quotMk hfe u.property (a 0).property (a 1).property (a 2).property⟩) eta
      | .lift, [u, v] =>
        applySaturated (applyArgs F) 6 args
          (fun a => pure ⟨.quotLift pos u v (a 0) (a 1) (a 2) (a 3) (a 4) (a 5),
            WFSpec.quotLift hfe u.property v.property (a 0).property (a 1).property
              (a 2).property (a 3).property (a 4).property (a 5).property⟩) eta
      | .ind, [u] =>
        applySaturated (applyArgs F) 5 args
          (fun a => pure ⟨.quotInd pos u (a 0) (a 1) (a 2) (a 3) (a 4),
            WFSpec.quotInd hfe u.property (a 0).property (a 1).property (a 2).property
              (a 3).property (a 4).property⟩) eta
      | _, _ => throw (.reject .arity)
    | _ => throw .internal

def saturate {n k : Nat} (arity : Nat) (args : List (Witnessed F lps.length (n + k) 0))
    (node : (Fin arity → FExpr) → FExpr) (tele : Unit → EIO Failure FCtx) :
    TranslateM F lps n (Witnessed F lps.length (n + k) 0) := do
  let e ← if h : arity ≤ args.length then do
    let xs := (args.take arity).toArray
    pure (node fun i => (xs[i.val]'(by simp [xs]; omega)).val)
  else do
    let Γ ← tele ()
    unless Γ.size == arity do throw .internal
    pure (FExpr.lamTele 0 Γ (node fun i => .fvar i.val))
  let ⟨h⟩ ← liftWF F lps (FExpr.wfM F lps.length (n + k) 0 e)
  return applyArgs F ⟨e, h⟩ (if arity ≤ args.length then args.drop arity else args)

unsafe def exprAddrImpl (e : Export.Expr) : USize :=
  ptrAddrUnsafe e

@[implemented_by exprAddrImpl]
opaque exprAddr (e : Export.Expr) : USize

mutual

partial def translateBinding {n k : Nat} (us : List Export.Level)
    (args : List (Witnessed F lps.length (n + k) 0)) :
    Binding → TranslateM F lps n (Witnessed F lps.length (n + k) 0)
  | .const pos => do return applyArgs F (← translateConst F lps pos us) args
  | .quot pos kind => do return ← translateQuot F lps us args pos kind
  | .ind pos s B => do
    let ι := B.sig
    let some sort := B.sorts[s]? | throw .internal
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) .internal
    let ls ← translateLevels lps us
    let π ← B.order.perm (ι.nparams + ι.nnestables)
    saturate F lps (ι.nparams + ι.nnestables + ι.nindices ⟨s, hs⟩) args
      (fun a =>
        let (ps, is) := (Fin.appendEquiv _ (ι.nindices ⟨s, hs⟩)).symm a
        (indArgs ι pos ls.val π ps).ind s (Array.ofFn is))
      fun _ => bindingTele B us sort.indices
  | .ctor pos s c B => do
    let ι := B.sig
    let some ctor := B.sorts[s]?.bind (·.ctors[c]?) | throw .internal
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) .internal
    let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) .internal
    let χ := ι.ctors ⟨s, hs⟩ ⟨c, hc⟩
    let ls ← translateLevels lps us
    let π ← B.order.perm (ι.nparams + ι.nnestables)
    let τ ← ctor.order.perm (χ.nfields + χ.nrecFields)
    saturate F lps (ι.nparams + ι.nnestables + (χ.nfields + χ.nrecFields)) args
      (fun a =>
        let (ps, fs, xs) := Frontend.ctorArgs (ι.nparams + ι.nnestables) χ τ a
        let b := indArgs ι pos ls.val π ps
        .ctor pos s c ls.val b.params b.inputs (Array.ofFn fs) (Array.ofFn xs))
      fun _ => bindingTele B us ctor.fields
  | .recr blocks index s => do
    let some root := blocks[0]? | throw .internal
    let (u, rest) ← Frontend.recLevels root.block.sig.nlevels us
    let ls ← translateLevels lps rest
    let r ← Frontend.elimination defs blocks index s u rest
    let Γ ← buildClosed r.binders.reverse
    let mins ← r.minors.mapIdxM fun i minor => do
      let extra := r.minors.size - 1 - i + r.major.length
      let b ← (translateWith (k := 0) (LocalScope.ofCtx Γ) (Scope.id Γ.size) []
        (minor.adapter.rename (· + extra))).run' {}
      pure b.val
    let body ← eliminate F r blocks index s ls.val (← translateLevel lps u).val mins
    unless body.fvarRange ≤ Γ.size do throw .internal
    saturate F lps Γ.size args (fun σ => body.instFVars (Array.ofFn σ)) fun _ => pure Γ

partial def bindingTele (B : Frontend.Block) (us : List Export.Level) (ts : List Export.Expr) :
    EIO Failure FCtx :=
  let levels := B.levelParams.zip us
  buildClosed ((B.params ++ ts).reverse.map (·.instLevels fun p => (levels.lookup p).getD (.param p)))

partial def buildClosed : List Export.Expr → EIO Failure FCtx
  | [] => pure #[]
  | t :: rest => do
    let Γ ← buildClosed rest
    let x ← (translateWith (k := 0) (LocalScope.ofCtx Γ) (Scope.id Γ.size) [] t).run' {}
    pure (Γ.push x.val)

partial def translateWith {n k : Nat} (G : LocalScope) (ρ : Scope n)
    (args : List (Witnessed F lps.length (n + k) 0)) (e : Export.Expr) :
    TranslateM F lps n (Witnessed F lps.length (n + k) 0) := do
  unless args.isEmpty do return ← translateCore G ρ args e
  if let some w := (← get).closed.get? (exprAddr e) then
    return ⟨w.val, fun {_ _} hE => ⟨_, (w.property hE).choose_spec.wkN k⟩⟩
  let key := (exprAddr e, k)
  if let some ⟨k', w⟩ := (← get).cache.get? key then
    if h : k' = k then return h ▸ w
  let projections := (← get).projections
  let w ← translateCore G ρ [] e
  if (← get).projections ≠ projections then return w
  if e.looseMask == 0 then
    if hc : w.val.data.looseBVarRange.toNat = 0 then
      if hr : w.val.fvarRange = 0 then
        modify fun st =>
          { st with
            closed := st.closed.insert (exprAddr e) ⟨w.val, fun {_ _} hE =>
              (w.property hE).choose_spec.strengthenN (by omega) hc⟩ }
        return w
  modify fun st => { st with cache := st.cache.insert key ⟨k, w⟩ }
  return w

partial def translateCore {n k : Nat} (G : LocalScope) (ρ : Scope n)
    (args : List (Witnessed F lps.length (n + k) 0)) :
    Export.Expr → TranslateM F lps n (Witnessed F lps.length (n + k) 0)
  | .bvar i => do
    if hi : i < k then
      if let some v := G.values.get? (k - 1 - i) then
        let ⟨h⟩ ← liftWF F lps (FExpr.wfM F lps.length (n + k) 0 v)
        return applyArgs F ⟨v, h⟩ args
      return applyArgs F ⟨.fvar (n + k - 1 - i), WFSpec.fvar (by omega)⟩ args
    else match ρ (i - k) with
      | some v => pure (applyArgs F ⟨.fvar v.val, WFSpec.fvar (by have := v.isLt; omega)⟩ args)
      | none => throw (.reject .unboundVariable)
  | .sort l => do
    let ⟨l, hl⟩ ← translateLevel lps l
    pure (applyArgs F ⟨.sort l, WFSpec.sort hl⟩ args)
  | .const name us =>
    match table.get? name with
    | none => throw (.reject (.unknownName name))
    | some binding => translateBinding us args binding
  | .app fn arg => do
    let arg ← translateWith G ρ [] arg
    translateWith G ρ (arg :: args) fn
  | .lam type body => do
    let ⟨t, ht⟩ ← translateWith G ρ [] type
    let ⟨b, hb⟩ ← translateWith (k := k + 1) (pushLocal G k t) ρ [] body
    pure (applyArgs F ⟨.lam t (b.abstractAt (n + k) 0), WFSpec.lam ht hb.abstractAt⟩ args)
  | .forallE type body => do
    let ⟨t, ht⟩ ← translateWith G ρ [] type
    let ⟨b, hb⟩ ← translateWith (k := k + 1) (pushLocal G k t) ρ [] body
    pure (applyArgs F ⟨.forallE t (b.abstractAt (n + k) 0), WFSpec.forallE ht hb.abstractAt⟩ args)
  | .letE type value body => do
    let ⟨t, ht⟩ ← translateWith G ρ [] type
    let ⟨v, hv⟩ ← translateWith G ρ [] value
    let cache ← modifyGet fun st => (st.cache, { st with cache := ∅ })
    let ⟨b, hb⟩ ← translateWith (k := k + 1) (pushLocal G k t v) ρ [] body
    modify fun st => { st with cache }
    pure (applyArgs F ⟨.app (.lam t (b.abstractAt (n + k) 0)) v,
      WFSpec.app (WFSpec.lam ht hb.abstractAt) hv⟩ args)
  | .proj name idx e => do
    let e ← translateWith G ρ [] e
    return applyArgs F (← project F table lps hints accel n k G name idx e) args
  | .natLit num => return applyArgs F (← witness F (.natLit (← natPos table) num)) args
  | .stringLit str => return applyArgs F (← witness F (.strLit (← strPos table) str)) args

end

def translate {n : Nat} (G : FCtx) (ρ : Scope n) (e : Export.Expr) :
    EIO Failure (Witnessed F lps.length n 0) :=
  (translateWith F table defs lps hints accel (k := 0) (LocalScope.ofCtx G) ρ [] e).run' {}

def translateClosed (e : Export.Expr) : EIO Failure (Witnessed F lps.length 0 0) :=
  translate F table defs lps hints accel #[] Scope.empty e

def translateClosedPair (e₁ e₂ : Export.Expr) :
    EIO Failure (Witnessed F lps.length 0 0 × Witnessed F lps.length 0 0) :=
  (do
    let G := LocalScope.ofCtx #[]
    let w₁ ← translateWith F table defs lps hints accel (k := 0) G Scope.empty [] e₁
    let w₂ ← translateWith F table defs lps hints accel (k := 0) G Scope.empty [] e₂
    pure (w₁, w₂)).run' {}

def buildFrom {n : Nat} (G : FCtx) (ρ : Scope n) :
    (rev : List Export.Expr) →
    EIO Failure {ts : Array FExpr // ts.size = rev.length ∧
      ∀ j (hj : j < ts.size), WFSpec F lps.length (n + j) 0 ts[j]}
  | [] => pure ⟨#[], rfl, fun j hj => absurd hj (by simp)⟩
  | t :: rest => do
    let ⟨Δ, hsize, hΔ⟩ ← buildFrom G ρ rest
    let ⟨t', ht'⟩ ← translate F table defs lps hints accel (G ++ Δ)
      (ρ.pushN rest.length) t
    pure ⟨Δ.push t', by simp [hsize], teleWF_push F hΔ (hsize ▸ ht')⟩

def translateTuple {n : Nat} (G : FCtx) (ρ : Scope n) (k : Nat) (xs : List Export.Expr) :
    EIO Failure (Fin k → Witnessed F lps.length n 0) := do
  let ⟨h⟩ ← guardProofOr (xs.length = k) (.reject .arity)
  Fin.mapM fun i : Fin k => translate F table defs lps hints accel G ρ xs[i.cast h.symm]

def preRecField {α : IndArity} {n : Nat} (G : FCtx) (ρ : Scope n) :
    (f : Frontend.FieldShape α) →
    EIO Failure (CheckM F lps.length {fd : FRecField // RecFieldWF F lps.length n f.sig fd})
  | .const t => do
    let ⟨t, ht⟩ ← translate F table defs lps hints accel G ρ t
    pure do
      let u ← inferSortedLevel F lps.length hints accel G t
      let l ← checkLevel lps.length u.val
      pure ⟨.const t u.val, fun {_ _} hE => ⟨_, .const (ht hE).choose_spec l.property⟩⟩
  | .pi t b => do
    let ⟨t, ht⟩ ← translate F table defs lps hints accel G ρ t
    let body ← preRecField (G.push t) ρ.push b
    pure do
      let u ← inferSortedLevel F lps.length hints accel G t
      let l ← checkLevel lps.length u.val
      let ⟨b, hb⟩ ← body
      pure ⟨.pi t u.val b, fun {_ _} hE =>
        ⟨_, .pi (ht hE).choose_spec l.property (hb hE).choose_spec⟩⟩
  | .leaf s is => do
    let xs ← translateTuple F table defs lps hints accel G ρ (α.nindices s) is
    pure (pure ⟨.leaf s.val (Array.ofFn fun i => (xs i).val), fun {_ _} hE =>
      ⟨_, .leaf (.ofFn fun i => ((xs i).property hE).choose_spec)⟩⟩)
  | .input i args => do
    let xs ← translateTuple F table defs lps hints accel G ρ (α.arity i) args
    pure (pure ⟨.input i.val (Array.ofFn fun j => (xs j).val), fun {_ _} hE =>
      ⟨_, .input (.ofFn fun j => ((xs j).property hE).choose_spec)⟩⟩)
  | .nested pos κ s us params args indices => do
    let ⟨.inductive κ' J', hJ'⟩ ← requireSome .internal F[pos]? | throw .internal
    let ⟨hκ⟩ ← guardProofOr (κ' = κ) .internal
    let J : FBlock κ := hκ ▸ J'
    have hJ : F[pos]? = some (.inductive κ J) := by
      subst κ'
      exact hJ'
    let ⟨hls⟩ ← guardProofOr (us.length = κ.nlevels) (.reject .arity)
    let ls ← Fin.mapM fun i : Fin κ.nlevels => translateLevel lps us[i.cast hls.symm]
    let ps ← translateTuple F table defs lps hints accel G ρ κ.nparams params
    let is ← translateTuple F table defs lps hints accel G ρ (κ.nindices s) indices
    let levels := Array.ofFn fun i => (ls i).val
    let params := Array.ofFn fun i => (ps i).val
    let as ← Fin.mapM fun i : Fin κ.nnestables => do
      let Δ := FCtx.instTele J.inputs[i.cast J.inputsSize.symm] levels params n
      preRecField (G ++ Δ) (ρ.pushN (κ.arity i)) (args i)
    pure do
      let xs ← Fin.mapM as
      pure ⟨.nested pos s.val levels params (Array.ofFn fun i => (xs i).val)
        (Array.ofFn fun i => (is i).val), fun {_ _} hE =>
        have ⟨_, hη, _⟩ := hE.inductive hJ
        ⟨_, .nested hη (fun i => (ls i).property.choose_spec)
          (.ofFn fun i => ((ps i).property hE).choose_spec)
          (fun i => ((xs i).property hE).choose_spec)
          (.ofFn fun i => ((is i).property hE).choose_spec)⟩⟩

def buildBinders {n : Nat} (G : FCtx) (binders : Array Frontend.Binder)
    (scope : (j : Nat) → Nat → Scope (n + j)) :
    (count : Nat) → count ≤ binders.size →
    EIO Failure {ts : FCtx // ts.size = count ∧
      ∀ j (hj : j < ts.size), WFSpec F lps.length (n + j) 0 ts[j]}
  | 0 => fun _ => pure ⟨#[], rfl, fun j hj => absurd hj (by simp)⟩
  | count + 1 => fun h => do
    let ⟨Δ, hsize, hΔ⟩ ← buildBinders G binders scope count (by omega)
    let b := binders[count]'(by omega)
    let ⟨t, ht⟩ ← translate F table defs lps hints accel (G ++ Δ) (scope count b.leanPos) b.type
    pure ⟨Δ.push t, by simp [hsize], teleWF_push F hΔ (hsize ▸ ht)⟩

def preCtorOf {nsorts : Nat} (D : Frontend.Declaration nsorts) (params : FCtx)
    (s : Fin nsorts) (c : Fin (D.sig.nctors s)) :
    EIO Failure (CheckM F D.sig.nlevels
      {ctor : FCtor // ctor.Shape D.sig s c ∧ CtorWF F D.sig s c ctor}) := do
  let shape := (D.sorts s).shapes[c.val]'c.isLt
  let scope := Frontend.fieldScope D.order shape.decl.order D.sig.nparams
  let ⟨fields, hsize, hfields⟩ ← buildBinders F table defs D.levelParams hints accel
    params shape.ords (fun k j => scope j (D.sig.nparams + k))
    shape.ords.size le_rfl
  let G := params ++ fields
  let recs ← Fin.mapM fun j : Fin (D.sig.ctors s c).nrecFields =>
    let b := shape.recs[j.val]'j.isLt
    preRecField F table defs D.levelParams hints accel G
      (scope b.leanPos (D.sig.nparams + shape.ords.size)) (D.fields s c j)
  let tis ← translateTuple F table defs D.levelParams hints accel G
    (scope shape.decl.fields.length (D.sig.nparams + shape.ords.size))
    (D.sig.nindices s) shape.decl.indices
  pure do
    let ords ← Fin.mapM (α := fun f : Fin shape.ords.size => {fd : FField // FieldWF F D.sig f fd})
      fun f => do
        let j := f.cast hsize.symm
        let level ← inferSortedLevel F D.sig.nlevels hints accel (params ++ fields.extract 0 j) fields[j]
        let l ← checkLevel D.sig.nlevels level.val
        pure ⟨⟨fields[j], level.val⟩, fun {_ _} hE =>
          ⟨⟨_, ⟦l.val⟧⟩, (hfields j j.isLt hE).choose_spec, l.val, l.property, rfl⟩⟩
    let rs ← Fin.mapM recs
    let ctor : FCtor := ⟨Array.ofFn fun f => (ords f).val, Array.ofFn fun r => (rs r).val,
      Array.ofFn fun i => (tis i).val⟩
    pure ⟨ctor, ⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn⟩, fun {_ _} hE => by
      choose ordinary ho using fun f => (ords f).property hE
      choose recursive hr using fun r => (rs r).property hE
      choose is hi using fun i => (tis i).property hE
      exact ⟨⟨ordinary, recursive, is⟩, Array.size_ofFn, fun f => by simpa [ctor] using! ho f,
        Array.size_ofFn, fun j => by simpa [ctor] using! hr j, .ofFn hi⟩⟩

def analyzeBlock (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (defs : Export.Definitions := ∅) :
    EIO Failure (Frontend.BlockResult fun ι =>
      CheckM F ι.nlevels {I : FBlock ι // InductiveWF F ι I}) := do
  let D ← Frontend.shapeBlock table types ctors defs
  let ⟨hpos⟩ ← guardProofOr (0 < types.length) (.reject .shape)
  let levels ← Fin.mapM fun s : Fin types.length => translateLevel D.levelParams (D.sorts s).level
  let level := levels ⟨0, hpos⟩
  let rawLevels ← Fin.mapM fun s : Fin types.length => checkLevel D.sig.nlevels (levels s).val
  if ∃ s, ¬(rawLevels s).val ≈ (rawLevels ⟨0, hpos⟩).val then throw (.reject .shape)
  let ⟨params, hparamsSize, hparamsWF⟩ ← buildBinders F table defs D.levelParams hints accel
    #[] D.ordinary (fun k j => Frontend.paramScope D.order j (0 + k)) D.ordinary.size le_rfl
  let inputs ← Fin.mapM fun i : Fin D.inputs.size =>
    buildFrom F table defs D.levelParams hints accel params
      (Frontend.paramScope D.order D.inputs[i].leanPos D.sig.nparams) D.inputs[i].bindersRev
  let inputLevels ← Fin.mapM fun i : Fin D.inputs.size =>
    translateLevel D.levelParams D.inputs[i].level
  let indices ← Fin.mapM fun s : Fin types.length =>
    buildFrom F table defs D.levelParams hints accel params
      (Frontend.paramScope D.order D.params.length D.sig.nparams) (D.sorts s).indicesRev
  let pre ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM (preCtorOf F table defs hints accel D params s)
  let finish : CheckM F D.sig.nlevels {I : FBlock D.sig // InductiveWF F D.sig I} := do
    let cs ← Fin.mapM fun s => Fin.mapM (pre s)
    let block : FInductive := {
      params
      inputs := Array.ofFn fun i => (inputs i).val
      inputLevels := Array.ofFn fun i => (inputLevels i).val
      indices := Array.ofFn fun s => (indices s).val
      level := level.val
      ctors := Array.ofFn fun s => Array.ofFn fun c => (cs s c).val }
    have hrows : ∀ s : Fin D.sig.nsorts, block.ctors[s.cast Array.size_ofFn.symm].size =
        D.sig.nctors s := by
      intro s
      simp [block]
      rfl
    let I : FBlock D.sig := ⟨block, hparamsSize, Array.size_ofFn,
      fun i => by simpa [block] using! (inputs i).property.1,
      Array.size_ofFn, Array.size_ofFn, fun s => by simpa [block] using! (indices s).property.1,
      Array.size_ofFn, hrows, fun s c => by simpa [block] using! (cs s c).property.1⟩
    pure ⟨I, fun {_ _} hE => by
      have ⟨l, hl⟩ := level.property
      have ⟨params', hp⟩ := TeleWF.of (a := 0) (ts := params) (fun j => hparamsWF j j.isLt) hE
        (b := D.sig.nparams) (by simpa using! hparamsSize)
      choose as ha using fun i =>
        TeleWF.of
          (fun j => (inputs i).property.2 j j.isLt) hE (congrArg (D.sig.nparams + ·) (inputs i).property.1)
      choose vs hv using fun i => (inputLevels i).property
      choose is hi using fun s =>
        TeleWF.of
          (fun j => (indices s).property.2 j j.isLt) hE (congrArg (D.sig.nparams + ·) (indices s).property.1)
      choose ctors hc using fun s c => (cs s c).property.2 hE
      exact ⟨⟨params', as, fun i => ⟦vs i⟧, is, ⟦l⟧, ctors⟩, hp, Array.size_ofFn,
        fun i => by simpa [I, block] using! ha i, Array.size_ofFn,
        fun i => ⟨_, by simpa [I, block] using! hv i, rfl⟩, Array.size_ofFn,
        fun s => by simpa [I, block] using! hi s, ⟨l, hl, rfl⟩, Array.size_ofFn, hrows,
        fun s c => by simpa [I, block] using! hc s c⟩⟩
  pure {
    ι := D.sig
    pre := finish
    bindings := ← Frontend.blockBindings table defs F.size D.block }

end Metalean.Checker.Fast

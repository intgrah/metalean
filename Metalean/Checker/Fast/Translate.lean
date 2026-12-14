/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Infer
public import Metalean.Checker.Fast.WF
public import Metalean.Frontend.Inductive

@[expose] public section

namespace Metalean.Checker.Fast

open Lean (Name)
open Frontend (Failure Table Binding Scope)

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
    match lps.idxOf? name with
    | some p =>
      if hp : p < lps.length then pure ⟨.param p, ⟨.param ⟨p, hp⟩, .param hp⟩⟩
      else throw (.reject .unknownLevelParam)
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

def orderFns (metaOrder : List Nat) (k : Nat) :
    Except Failure ((Fin k → Fin k) × (Fin k → Fin k)) := do
  let some (π, πinv) := Frontend.orderMaps? metaOrder k | throw .internal
  let some toMeta := Fin.mapM π | throw .internal
  let some toLean := Fin.mapM πinv | throw .internal
  pure (toMeta, toLean)

def wrapCase {ι : IndSig} (I : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (pos : Nat) (us : Array FLevel) (ps : Array FExpr) (ms : Fin ι.nsorts → FExpr) (n : Nat)
    (metaOrder : List Nat) (minor : FExpr) :
    Except Failure FExpr := do
  let fctor := I.ctor s c
  let nf := fctor.ordinary.size
  let nr := fctor.recursive.size
  if Frontend.isIdentityOrder metaOrder (nf + nr) then pure minor else
  let (toMeta, _) ← orderFns metaOrder (nf + nr)
  let target := I.target s c
  let fieldArgs := Array.ofFn fun o : Fin (nf + nr) => FExpr.fvar (n + (toMeta o).val)
  let caseTys := fctor.caseTele pos us ps n (fun r => (target r).val) (ms ∘ target)
  pure (FExpr.lamTele n caseTys ((minor.apps fieldArgs).apps (FExpr.fvars (n + nf + nr) nr)))

def indTerm (fI : FInductive) (pos s : Nat) (hs : s < fI.indices.size) (us : Array FLevel) : FExpr :=
  let np := fI.params.size
  FExpr.lamTele 0 (fI.params{us} ++ fI.indices[s]{us})
    (.ind pos s us (FExpr.fvars 0 np) (FExpr.fvars np fI.indices[s].size))

def ctorTerm (fI : FInductive) (fctor : FCtor) (pos s c : Nat) (us : Array FLevel)
    (metaOrder : List Nat) (target : Fin fctor.recursive.size → Nat) : Except Failure FExpr := do
  let np := fI.params.size
  let nf := fctor.ordinary.size
  let nr := fctor.recursive.size
  let (toMeta, toLean) ← orderFns metaOrder (nf + nr)
  let fieldVars := Array.ofFn fun m : Fin (nf + nr) => FExpr.fvar (np + (toLean m).val)
  let ps := FExpr.fvars 0 np
  let tys := Array.ofFn fun o : Fin (nf + nr) =>
    let m := toMeta o
    if hm : m.val < nf then
      fctor.ordinary[m.val].type{us}.instFVars (ps ++ fieldVars.extract 0 m.val)
    else
      fctor.recursive[m.val - nf].instType pos (target ⟨m.val - nf, by omega⟩) us ps
        (ps ++ fieldVars.extract 0 nf) (np + o.val)
  pure (FExpr.lamTele 0 (fI.params{us} ++ tys)
    (.ctor pos s c us ps (fieldVars.extract 0 nf) (fieldVars.extract nf (nf + nr))))

def leanCaseType {ι : IndSig} (I : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (pos : Nat) (us : Array FLevel) (ps : Array FExpr) (ms : Fin ι.nsorts → FExpr) (n : Nat)
    (metaOrder : List Nat) : Except Failure FExpr := do
  let fctor := I.ctor s c
  let nf := fctor.ordinary.size
  let nr := fctor.recursive.size
  let (toMeta, toLean) ← orderFns metaOrder (nf + nr)
  let target := I.target s c
  let metaTys := fctor.caseTele pos us ps n (fun r => (target r).val) (ms ∘ target)
  have hsize : metaTys.size = nf + nr + nr := by
    simp [metaTys, nf, nr, FCtor.caseTele, FCtor.ordinaryTys, FCtor.recursiveTys, FCtor.ihTys, Nat.add_assoc]
  let ren := FExpr.fvars 0 n ++
    (Array.ofFn fun m : Fin (nf + nr) => FExpr.fvar (n + (toLean m).val)) ++
    FExpr.fvars (n + nf + nr) nr
  let permTys := Array.ofFn fun o : Fin metaTys.size =>
    (if ho : o.val < nf + nr then metaTys[(toMeta ⟨o.val, ho⟩).val]'(by omega) else metaTys[o])
      |>.instFVars ren
  pure (FExpr.piTele n permTys ((fctor.caseType pos s c us ps n (ms s)).instFVars ren))

def recrTerm (ι : IndSig) (fI : FBlock ι) (pos s : Nat) (hs : s < fI.indices.size)
    (us : Array FLevel) (l : FLevel)
    (metaOrders : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) : Except Failure FExpr := do
  let np := fI.params.size
  let ns := ι.nsorts
  let nc := Fin.sum ι.nctors
  let casesEnd := np + ns + nc
  let ni := fI.indices[s].size
  let ps := FExpr.fvars 0 np
  let ms := FExpr.fvars np ns
  let motive (t : Fin ns) := FExpr.fvar (np + t.val)
  let motiveTys (t : Fin ns) := fI.motiveType pos us ps np (t.cast fI.indicesSize.symm) l
  let caseTys ← Fin.mapM fun idx : Fin nc => do
    let ⟨t, c⟩ := Fin.decodeSigma ι.nctors idx
    leanCaseType fI t c pos us ps motive (np + ns + idx.val) (metaOrders t c)
  let mins ← Fin.mapM fun idx : Fin nc => do
    let ⟨t, c⟩ := Fin.decodeSigma ι.nctors idx
    wrapCase fI t c pos us ps motive (casesEnd + ni + 1) (metaOrders t c)
      (.fvar (np + ns + idx.val))
  let tele := fI.params{us} ++ Array.ofFn motiveTys ++ Array.ofFn caseTys ++
    fI.motiveTele pos us ps casesEnd ⟨s, hs⟩
  pure (FExpr.lamTele 0 tele
    (.recr pos s us l ps ms (Array.ofFn mins) (FExpr.fvars casesEnd ni) (.fvar (casesEnd + ni))))

variable (leanElim : Bool) (F : FEnv) (table : Table) (lps : List Name) (hints : PArray Export.Hints)
  (accel : Accel F)

def whnfOf (G : FCtx) (t : FExpr) : CheckM F lps.length FExpr := do
  let ⟨t, _⟩ ← whnf F lps.length hints accel G t
  pure t

def inferWhnf (G : FCtx) (e : FExpr) : CheckM F lps.length FExpr := do
  let G ← prefixFor F lps.length G e
  let ⟨t, _⟩ ← inferOnly F lps.length hints accel G e
  whnfOf F lps hints accel G t

section ProofProjection

variable (fI : FInductive) (fctor : FCtor) (pos s : Nat) (hs : s < fI.indices.size)
  (us : Array FLevel) (target : Fin fctor.recursive.size → Nat)

mutual

partial def proofProjection (n : Nat) (G : FCtx) (ps : Array FExpr) (f : Nat)
    (maj : FExpr) : CheckM F lps.length FExpr := do
  let Δ := fI.motiveTele pos us ps n ⟨s, hs⟩
  let ni := fI.indices[s].size
  let type ← proofProjectionType (n + ni + 1) (G ++ Δ) ps f (.fvar (n + ni))
  let motive := FExpr.lamTele n Δ type
  let case := FExpr.lamTele n (fctor.caseTele pos us ps n target fun _ => motive) (.fvar (n + f))
  pure (.recr pos s us .zero ps #[motive] #[case] #[] maj)

partial def proofProjectionType (n : Nat) (G : FCtx) (ps : Array FExpr) (f : Nat)
    (maj : FExpr) : CheckM F lps.length FExpr := do
  let mut type := FExpr.piTele n (fctor.ordinaryTys us ps n ++ fctor.recursiveTys pos us ps n target)
    (.sort .zero)
  for j in [:f] do
    let .forallE _ body ← whnfOf F lps hints accel G type | throw (.decline .unchecked)
    if body.data.looseBVarRange.toNat = 0 then type := body
    else
      unless j < fctor.ordinary.size do throw (.decline .unchecked)
      let projected ← proofProjection n G ps j maj
      type := FExpr.instAt projected 0 body
  let .forallE field _ ← whnfOf F lps hints accel G type | throw (.decline .unchecked)
  let .sort l ← inferWhnf F lps hints accel G field | throw (.decline .unchecked)
  unless ← liftExcept (l.isZero lps.length) do throw (.reject .propProjection)
  pure field

end

end ProofProjection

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
  cache : Std.HashMap (USize × Nat) ((k : Nat) × Witnessed F ℓ (n + k) k) := ∅
  «scoped» : Std.HashMap (USize × Nat × Nat) ((k : Nat) × Witnessed F ℓ (n + k) k × Nat) := ∅
  closed : Std.HashMap USize (Witnessed F ℓ n 0) := ∅
  nextId : Nat := 1
  replace : Std.HashMap Nat FExpr.OpenClose := ∅
  resolves : Std.HashMap Nat FExpr.ReplaceCache := ∅
  reach : Option Nat := none
  caches : Caches F ℓ := {}
  wf : WFCache F ℓ := ∅

abbrev TranslateM (n : Nat) :=
  StateRefT (TranslateState F lps.length n) (EIO Failure)

def liftCheck {n : Nat} {α : Type} (x : CheckM F lps.length α) : TranslateM F lps n α := do
  let st ← get
  let (a, caches) ← x.run st.caches
  set { st with caches }
  pure a

def liftWF {n : Nat} {α : Type} (x : WFM F lps.length α) : TranslateM F lps n α := do
  let st ← get
  let (r, wf) ← x.run st.wf
  set { st with wf }
  pure r

def openMemo (n k : Nat) (fe : FExpr) : TranslateM F lps n FExpr :=
  modifyGet fun st =>
    let replace := st.replace
    let st := { st with replace := ∅ }
    let c := replace.getD k {}
    let replace := replace.erase k
    let (r, c) := c.open n k fe
    (r, { st with replace := replace.insert k c })

def closeMemo (n k : Nat) (fe : FExpr) : TranslateM F lps n FExpr :=
  modifyGet fun st =>
    let replace := st.replace
    let st := { st with replace := ∅ }
    let c := replace.getD k {}
    let replace := replace.erase k
    let (r, c) := c.close n k fe
    (r, { st with replace := replace.insert k c })

structure LocalScope where
  ids : Array Nat
  types : FCtx
  values : Array FExpr
  letId : Option Nat

def LocalScope.ofCtx (G : FCtx) : LocalScope where
  ids := #[]
  types := G
  values := Array.ofFn fun i : Fin G.size => .fvar i.val
  letId := none

def resolve {n : Nat} (G : LocalScope) (fe : FExpr) : TranslateM F lps n FExpr :=
  match G.letId with
  | none => pure fe
  | some id =>
    modifyGet fun st =>
      let resolves := st.resolves
      let st := { st with resolves := ∅ }
      let c := resolves.getD id {}
      let resolves := resolves.erase id
      let (r, c) := c.instFVars G.values fe
      (r, { st with resolves := resolves.insert id c })

def structType (n k : Nat) (G : LocalScope) (e : FExpr) :
    TranslateM F lps n (FCtx × FExpr × FExpr) := do
  let opened ← openMemo F lps n k e
  let r ← liftCheck F lps (inferWhnf F lps hints accel G.types opened)
  if r matches .ind .. then return (G.types, opened, r)
  if G.letId.isNone then return (G.types, opened, r)
  let opened ← resolve F lps G opened
  let types ← G.types.foldlM (init := (#[] : FCtx)) fun acc t => do
    let ⟨acc, _⟩ ← liftCheck F lps (pushCtx F lps.length acc (← resolve F lps G t))
    pure acc
  let r ← liftCheck F lps (inferWhnf F lps hints accel types opened)
  return (types, opened, r)

def project (n k : Nat) (G : LocalScope) (name : Name) (idx : Nat)
    (e : Witnessed F lps.length (n + k) k) :
    TranslateM F lps n (Witnessed F lps.length (n + k) k) := do
  let some (.ind pos s) := table.get? name | throw (.reject (.unknownName name))
  match hfe : F[pos]? with
  | some (.inductive ι fI) => do
    let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
    let ⟨hc₁⟩ ← guardProofOr (ι.nctors ⟨s, hs⟩ = 1) (.reject .shape)
    have hc : 0 < ι.nctors ⟨s, hs⟩ := by omega
    let ⟨hf⟩ ← guardProofOr (idx < (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nfields) (.reject .arity)
    if hstruct : fI.isStructure s 0 then
      return ⟨.proj pos s idx e.val, WFSpec.proj hfe hs hc hstruct hf e.property⟩
    let range := e.val.data.looseBVarRange.toNat
    if range ≠ 0 then
      let depth := if range < Data.maxRange then k - range else 0
      modify fun st => { st with reach := some (st.reach.elim depth (min depth)) }
    let (types, opened, r) ← structType F lps hints accel n k G e.val
    let .ind pos₂ s₂ us psOpen _ := r
      | throw (.reject .shape)
    unless pos₂ = pos ∧ s₂ = s do throw (.reject .shape)
    have hs' := Nat.lt_of_lt_of_eq hs fI.indicesSize.symm
    let fctor := fI.ctor ⟨s, hs⟩ ⟨0, hc⟩
    let target r := (fI.target ⟨s, hs⟩ ⟨0, hc⟩ r).val
    unless ι.nsorts = 1 do throw (.reject .shape)
    unless ι.nindices ⟨s, hs⟩ = 0 do throw (.reject .shape)
    unless (ι.ctors ⟨s, hs⟩ ⟨0, hc⟩).nrecFields = 0 do throw (.reject .shape)
    let proj ← liftCheck F lps
      (proofProjection F lps hints accel fI fctor pos s hs' us target (n + k) types psOpen idx opened)
    let closed ← closeMemo F lps n k proj
    let ⟨h⟩ ← liftWF F lps (FExpr.wfM F lps.length (n + k) k closed)
    return ⟨closed, h⟩
  | _ => throw .internal

def wrapCaseW {n k : Nat} {ι : IndSig} (I : FBlock ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (pos : Nat) (us : Array FLevel) (ps ms : Array FExpr) (hms : ms.size = ι.nsorts)
    (metaOrder : List Nat) (minor : Witnessed F lps.length n k) :
    Except Failure (Witnessed F lps.length n k) := do
  let fctor := I.ctor s c
  if Frontend.isIdentityOrder metaOrder (fctor.ordinary.size + fctor.recursive.size) then pure minor
  else
    let opened (e : FExpr) := e.openBVars (n - k) k
    let wrapped ← wrapCase I s c pos us (ps.map opened) (fun t => opened ms[t.cast hms.symm])
      n metaOrder (opened minor.val)
    witness F (wrapped.closeFVars (n - k) k)

def saturate {ℓ n k : Nat} (arity : Nat) (args : List (Witnessed F ℓ n k))
    (node : (a : Array (Witnessed F ℓ n k)) → a.size = arity →
      Except Failure (Witnessed F ℓ n k))
    (eta : Unit → Except Failure (Witnessed F ℓ n k)) :
    Except Failure (Witnessed F ℓ n k) := do
  if h : arity ≤ args.length then
    return applyArgs F (← node (args.take arity).toArray (by simp; omega)) (args.drop arity)
  else
    return applyArgs F (← eta ()) args

def translateConst {n k : Nat} (pos : Nat) (us : List Export.Level) :
    Except Failure (Witnessed F lps.length n k) := do
  let ⟨us, hus⟩ ← translateLevels lps us
  match hfe : F[pos]? with
  | some (.axiom nlevels _) | some (.opaque nlevels _) | some (.def nlevels _ _) => do
    let ⟨hls⟩ ← guardProofOr (us.size = nlevels) (Failure.reject .arity)
    pure ⟨.const pos us, WFSpec.const hfe rfl hls hus⟩
  | _ => throw .internal

def translateSpecial {n k : Nat} (us : List Export.Level)
    (args : List (Witnessed F lps.length n k)) :
    Binding → Except Failure (Witnessed F lps.length n k)
  | .const _ => throw .internal
  | .quot pos kind =>
    match hfe : F[pos]? with
    | some (.quot eqPos) => do
      let us ← us.mapM (translateLevel lps)
      let eta := fun () => do
        witness F (← FExpr.quotTerm pos eqPos kind (us.map Subtype.val))
      match kind, us with
      | .type, [u] =>
        saturate F 2 args
          (fun a h => pure ⟨.quot pos u a[0] a[1],
            WFSpec.quot hfe u.property a[0].property a[1].property⟩) eta
      | .ctor, [u] =>
        saturate F 3 args
          (fun a h => pure ⟨.quotMk pos u a[0] a[1] a[2],
            WFSpec.quotMk hfe u.property a[0].property a[1].property a[2].property⟩) eta
      | .lift, [u, v] =>
        saturate F 6 args
          (fun a h => pure ⟨.quotLift pos u v a[0] a[1] a[2] a[3] a[4] a[5],
            WFSpec.quotLift hfe u.property v.property a[0].property a[1].property
              a[2].property a[3].property a[4].property a[5].property⟩) eta
      | .ind, [u] =>
        saturate F 5 args
          (fun a h => pure ⟨.quotInd pos u a[0] a[1] a[2] a[3] a[4],
            WFSpec.quotInd hfe u.property a[0].property a[1].property a[2].property
              a[3].property a[4].property⟩) eta
      | _, _ => throw (.reject .arity)
    | _ => throw .internal
  | .ind pos s =>
    match hfe : F[pos]? with
    | some (.inductive ι fI) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      have hs' := Nat.lt_of_lt_of_eq hs fI.indicesSize.symm
      let ⟨us, hus⟩ ← translateLevels lps us
      let ⟨hls⟩ ← guardProofOr (us.size = ι.nlevels) (Failure.reject .arity)
      saturate F (ι.nparams + ι.nindices ⟨s, hs⟩) args
        (fun a h =>
          pure ⟨.ind pos s us ((a.map Subtype.val).extract 0 ι.nparams)
              ((a.map Subtype.val).extract ι.nparams (a.map Subtype.val).size),
            WFSpec.ind hfe hs hls
              (by simp; omega)
              (by simp; omega)
              hus
              (arrWF_extract F (arrWF_witnessed F a) _ _)
              (arrWF_extract F (arrWF_witnessed F a) _ _)⟩)
        fun _ => witness F (indTerm fI pos s hs' us)
    | _ => throw .internal
  | .ctor pos s c metaOrder =>
    match hfe : F[pos]? with
    | some (.inductive ι fI) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .shape)
      let csig := ι.ctors ⟨s, hs⟩ ⟨c, hc⟩
      let fctor := fI.ctor ⟨s, hs⟩ ⟨c, hc⟩
      let target r := (fI.target ⟨s, hs⟩ ⟨c, hc⟩ r).val
      let ⟨us, hus⟩ ← translateLevels lps us
      let ⟨hls⟩ ← guardProofOr (us.size = ι.nlevels) (Failure.reject .arity)
      saturate F (ι.nparams + (csig.nfields + csig.nrecFields)) args
        (fun a h => do
          let some (_, πinv) := Frontend.orderMaps? metaOrder (csig.nfields + csig.nrecFields)
            | throw .internal
          let fieldArg (o : Fin (csig.nfields + csig.nrecFields)) :
              Option (Witnessed F lps.length n k) :=
            (πinv o).bind fun j => a[ι.nparams + j.val]?
          let some fds := Fin.mapM fun f => fieldArg (f.castAdd csig.nrecFields)
            | throw .internal
          let some recFds := Fin.mapM fun r => fieldArg (Fin.natAdd csig.nfields r)
            | throw .internal
          pure ⟨.ctor pos s c us ((a.map Subtype.val).extract 0 ι.nparams)
              (Array.ofFn fun f => (fds f).val) (Array.ofFn fun r => (recFds r).val),
            WFSpec.ctor hfe hs hc hls
              (by simp; omega)
              Array.size_ofFn Array.size_ofFn hus
              (arrWF_extract F (arrWF_witnessed F a) _ _)
              (arrWF_ofFn F)
              (arrWF_ofFn F)⟩)
        fun _ => do witness F (← ctorTerm fI fctor pos s c us metaOrder target)
    | _ => throw .internal
  | .recr pos s orders =>
    match hfe : F[pos]? with
    | some (.inductive ι fI) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      have hs' := Nat.lt_of_lt_of_eq hs fI.indicesSize.symm
      let large :=
        if leanElim then fI.level.isNotZero || (ι.nsorts == 1 && fI.subsingleton)
        else us.length == ι.nlevels + 1
      let (l, rest) ←
        if large then
          match us with
          | u :: rest => do pure (← translateLevel lps u, rest)
          | [] => throw (.reject .arity)
        else pure (⟨FLevel.zero, ⟨.zero, .zero⟩⟩, us)
      let ⟨us, hus⟩ ← translateLevels lps rest
      let ⟨hls⟩ ← guardProofOr (us.size = ι.nlevels) (Failure.reject .arity)
      let some metaOrders := Fin.mapM fun t : Fin ι.nsorts =>
          Fin.mapM fun c : Fin (ι.nctors t) => orders[t.val]?.bind (·[c.val]?)
        | throw .internal
      let np := ι.nparams
      let ns := ι.nsorts
      let nc := Fin.sum ι.nctors
      let ni := ι.nindices ⟨s, hs⟩
      saturate F (ι.recrEnd ⟨s, hs⟩) args
        (fun a h => do
          have h' : a.size = np + ns + nc + ni + 1 := h
          let raw := a.map Subtype.val
          have hps : (raw.extract 0 np).size = ι.nparams := by simp [raw]; omega
          have hms : (raw.extract np (np + ns)).size = ι.nsorts := by simp [raw]; omega
          let mins ← Fin.mapM fun idx : Fin nc => do
            let ⟨t, c⟩ := Fin.decodeSigma ι.nctors idx
            wrapCaseW F lps fI t c pos us (raw.extract 0 np) (raw.extract np (np + ns)) hms
              (metaOrders t c) a[np + ns + idx.val]
          have his : (raw.extract (np + ns + nc) (np + ns + nc + ni)).size =
              ι.nindices ⟨s, hs⟩ := by
            simp [raw]; omega
          pure ⟨.recr pos s us l.val (raw.extract 0 np) (raw.extract np (np + ns))
              (Array.ofFn fun idx => (mins idx).val) (raw.extract (np + ns + nc) (np + ns + nc + ni))
              a[np + ns + nc + ni],
            WFSpec.recr hfe hs hls hps hms Array.size_ofFn his hus l.property
              (arrWF_extract F (arrWF_witnessed F a) _ _)
              (arrWF_extract F (arrWF_witnessed F a) _ _)
              (arrWF_ofFn F)
              (arrWF_extract F (arrWF_witnessed F a) _ _)
              a[np + ns + nc + ni].property⟩)
        fun _ => do witness F (← recrTerm ι fI pos s hs' us l.val metaOrders)
    | _ => throw .internal

unsafe def exprAddrImpl (e : Export.Expr) : USize :=
  ptrAddrUnsafe e

@[implemented_by exprAddrImpl]
opaque exprAddr (e : Export.Expr) : USize

def lowestBit (m : UInt64) (i : Nat) : (fuel : Nat) → Nat
  | 0 => i
  | fuel + 1 => if (m >>> i.toUInt64) &&& 1 == 1 then i else lowestBit m (i + 1) fuel

def scopeId {n : Nat} (ids : Array Nat) (e : Export.Expr) : TranslateM F lps n Nat := do
  let m := e.looseMask
  if m == 0 then return 0
  let j := lowestBit m 0 64
  if j ≥ 63 then return ids.back?.getD 0
  return (ids[ids.size - 1 - j]?).getD 0

def mergeReach {n : Nat} (inner : Option Nat) : TranslateM F lps n Unit :=
  modify fun st => { st with reach := match st.reach, inner with
    | some a, some b => some (min a b)
    | a, b => a <|> b }

def freshId {n : Nat} : TranslateM F lps n Nat :=
  modifyGet fun st => (st.nextId, { st with nextId := st.nextId + 1 })

def pushLocal {n : Nat} (k : Nat) (G : LocalScope) (t : FExpr) (value : Option FExpr) :
    TranslateM F lps n LocalScope := do
  let t' ← openMemo F lps n k t
  let ⟨types, _⟩ ← liftCheck F lps (pushCtx F lps.length G.types t')
  let id ← freshId F lps
  match value with
  | none =>
    return { G with ids := G.ids.push id, types, values := G.values.push (.fvar G.types.size) }
  | some v =>
    let v' ← resolve F lps G (← openMemo F lps n k v)
    return { ids := G.ids.push id, types, values := G.values.push v', letId := some id }

def substLets {n k : Nat} (m : Nat) (subst : Array FExpr)
    (w : Witnessed F lps.length (n + k) k) :
    TranslateM F lps n (FExpr × Witnessed F lps.length (n + k) k) := do
  let wo ← openMemo F lps n k w.val
  if wo.fvarRange + m ≤ n + k then return (wo, w)
  let ws := wo.instFVars subst
  let z ← closeMemo F lps n k ws
  let ⟨hz⟩ ← liftWF F lps (FExpr.wfM F lps.length (n + k) k z)
  return (ws, ⟨z, hz⟩)

mutual

partial def translateWith {n k : Nat} (G : LocalScope) (ρ : Scope n)
    (args : List (Witnessed F lps.length (n + k) k)) (e : Export.Expr) :
    TranslateM F lps n (Witnessed F lps.length (n + k) k) := do
  unless args.isEmpty do return ← translateCore G ρ args e
  if let some w := (← get).closed.get? (exprAddr e) then return ⟨w.val, w.property.wkNOpen k⟩
  let key := (exprAddr e, k)
  if let some ⟨k', w⟩ := (← get).cache.get? key then
    if h : k' = k then return h ▸ w
  let scopedKey := (exprAddr e, k, ← scopeId F lps G.ids e)
  if let some ⟨k', w, depth⟩ := (← get).scoped.get? scopedKey then
    if h : k' = k then
      mergeReach F lps (some depth)
      return h ▸ w
  let outer := (← get).reach
  modify ({ · with reach := none })
  let w ← translateCore G ρ [] e
  let inner := (← get).reach
  match inner with
  | some depth =>
    if k ≤ depth then modify fun st => { st with cache := st.cache.insert key ⟨k, w⟩ }
    else modify fun st => { st with «scoped» := st.scoped.insert scopedKey ⟨k, w, depth⟩ }
  | none =>
    if hc : w.val.data.looseBVarRange.toNat = 0 then
      if hr : w.val.fvarRange = 0 then
        modify fun st =>
          { st with
            closed := st.closed.insert (exprAddr e) ⟨w.val, w.property.ofClosed (by omega) hc⟩ }
      else modify fun st => { st with cache := st.cache.insert key ⟨k, w⟩ }
    else modify fun st => { st with cache := st.cache.insert key ⟨k, w⟩ }
  modify ({ · with reach := outer })
  mergeReach F lps inner
  return w

partial def translateCore {n k : Nat} (G : LocalScope) (ρ : Scope n)
    (args : List (Witnessed F lps.length (n + k) k)) :
    Export.Expr → TranslateM F lps n (Witnessed F lps.length (n + k) k)
  | .bvar i =>
    if hi : i < k then pure (applyArgs F ⟨.bvar i, WFSpec.bvar hi (by omega)⟩ args)
    else match ρ (i - k) with
      | some v => pure (applyArgs F ⟨.fvar v.val, WFSpec.fvar (by have := v.isLt; omega)⟩ args)
      | none => throw (.reject .unboundVariable)
  | .sort l => do
    let ⟨l, hl⟩ ← translateLevel lps l
    pure (applyArgs F ⟨.sort l, WFSpec.sort hl⟩ args)
  | .const name us =>
    match table.get? name with
    | none => throw (.reject (.unknownName name))
    | some (.const pos) => return applyArgs F (← translateConst F lps pos us) args
    | some binding => translateSpecial leanElim F lps us args binding
  | .app fn arg => do
    let arg ← translateWith G ρ [] arg
    translateWith G ρ (arg :: args) fn
  | .lam type body => do
    let ⟨t, ht⟩ ← translateWith G ρ [] type
    let ⟨b, hb⟩ ←
      translateWith (k := k + 1) (← pushLocal F lps k G t none) ρ [] body
    pure (applyArgs F ⟨.lam t b, WFSpec.lam ht hb⟩ args)
  | .forallE type body => do
    let ⟨t, ht⟩ ← translateWith G ρ [] type
    let ⟨b, hb⟩ ←
      translateWith (k := k + 1) (← pushLocal F lps k G t none) ρ [] body
    pure (applyArgs F ⟨.forallE t b, WFSpec.forallE ht hb⟩ args)
  | .letE type value body => do
    let subst : Array FExpr := Array.ofFn fun i : Fin (n + k) => .fvar i.val
    return applyArgs F (← translateLets G ρ 0 subst (.letE type value body)) args
  | .proj name idx e => do
    let e ← translateWith G ρ [] e
    return applyArgs F (← project F table lps hints accel n k G name idx e) args
  | .natLit num => return applyArgs F (← witness F (.natLit (← natPos table) num)) args
  | .stringLit str => return applyArgs F (← witness F (.strLit (← strPos table) str)) args

partial def translateLets {n k : Nat} (G : LocalScope) (ρ : Scope n) (m : Nat)
    (subst : Array FExpr) (e : Export.Expr) :
    TranslateM F lps n (Witnessed F lps.length (n + k) k) := do
  match e with
  | .letE type value body =>
    let t ← translateWith G ρ [] type
    let v ← translateWith G ρ [] value
    let (_, ⟨t', ht'⟩) ← substLets F lps (k := k) m subst t
    let (vs, ⟨v', hv'⟩) ← substLets F lps (k := k) m subst v
    let ⟨z, hz⟩ ← translateLets (k := k + 1)
      (← pushLocal F lps k G t.val (some v.val)) ρ (m + 1) (subst.push vs) body
    pure ⟨.app (.lam t' z) v', WFSpec.app (WFSpec.lam ht' hz) hv'⟩
  | _ =>
    let b ← translateWith G ρ [] e
    let (_, z) ← substLets F lps (k := k) m subst b
    pure z

end

def translate {n : Nat} (G : FCtx) (ρ : Scope n) (e : Export.Expr) :
    EIO Failure (Witnessed F lps.length n 0) :=
  (translateWith leanElim F table lps hints accel (k := 0) (.ofCtx G) ρ [] e).run' {}

def translateClosed (e : Export.Expr) : EIO Failure (Witnessed F lps.length 0 0) :=
  translate leanElim F table lps hints accel #[] Scope.empty e

def translateClosedPair (e₁ e₂ : Export.Expr) :
    EIO Failure (Witnessed F lps.length 0 0 × Witnessed F lps.length 0 0) :=
  (do
    let w₁ ← translateWith leanElim F table lps hints accel (k := 0) (.ofCtx #[]) Scope.empty [] e₁
    let w₂ ← translateWith leanElim F table lps hints accel (k := 0) (.ofCtx #[]) Scope.empty [] e₂
    pure (w₁, w₂)).run' {}

def buildFrom {n : Nat} (G : FCtx) (ρ : Scope n) :
    (rev : List Export.Expr) →
    EIO Failure {ts : Array FExpr // ts.size = rev.length ∧
      ∀ j (hj : j < ts.size), WFSpec F lps.length (n + j) 0 ts[j]}
  | [] => pure ⟨#[], rfl, fun j hj => absurd hj (by simp)⟩
  | t :: rest => do
    let ⟨Δ, hsize, hΔ⟩ ← buildFrom G ρ rest
    let ⟨t', ht'⟩ ← translate leanElim F table lps hints accel (n := n + rest.length) (G ++ Δ)
      (ρ.pushN rest.length) t
    pure ⟨Δ.push t', by simp [hsize], teleWF_push F hΔ (hsize ▸ ht')⟩

def preRecField {nsorts : Nat} (nparams : Nat) (sd : Fin nsorts → Frontend.SortData nsorts)
    (ords : List Frontend.OrdField) (G : FCtx) (rf : Frontend.RecField nsorts) :
    EIO Failure {ffd : FRecField // ffd.indices.size = (sd rf.target).indicesRev.length ∧
      RecFieldWF F (Frontend.indSigOf lps.length nparams nsorts sd) ords.length
        rf.bindersRev.length rf.target ffd} := do
  let n := nparams + ords.length
  let ρ := Frontend.fieldScope ords nparams rf.leanPos n
  let ⟨tele, hsize, ht⟩ ← buildFrom leanElim F table lps hints accel G ρ rf.bindersRev
  let is ← rf.indices.mapM fun i =>
    translate leanElim F table lps hints accel (G ++ tele) (ρ.pushN rf.bindersRev.length) i
  let ⟨his⟩ ← guardProofOr (is.length = (sd rf.target).indicesRev.length) (Failure.reject .arity)
  have hidx : ArrWF F lps.length (n + rf.bindersRev.length) 0 (is.map Subtype.val).toArray :=
    fun i => mem_witnessed F (List.getElem_mem (by simpa using i.isLt))
  have hi : (is.map Subtype.val).toArray.size = (sd rf.target).indicesRev.length := by simpa using his
  pure ⟨⟨tele, (is.map Subtype.val).toArray⟩, hi, fun {_} hE =>
    have ⟨Δ, hΔ⟩ := TeleWF.of (a := n) (ts := tele) (fun j => ht j j.isLt) hE
      (congrArg (n + ·) hsize)
    have ⟨xs, hx⟩ := hidx.choose hi hE
    ⟨⟨Δ, xs⟩, hΔ, hi, hx⟩⟩

def ordinaryFields {nsorts : Nat} (nparams : Nat) (params : Array FExpr)
    (shape : Frontend.CtorShape nsorts) :
    (count : Nat) → count ≤ shape.ords.length →
    EIO Failure {ts : Array FExpr // ts.size = count ∧
      ∀ j (hj : j < ts.size), WFSpec F lps.length (nparams + j) 0 ts[j]}
  | 0 => fun _ => pure ⟨#[], rfl, fun j hj => absurd hj (by simp)⟩
  | count + 1 => fun h => do
    let ⟨Δ, hsize, hΔ⟩ ← ordinaryFields nparams params shape count (by omega)
    let field := shape.ords[count]
    let ⟨t, ht⟩ ← translate leanElim F table lps hints accel (n := nparams + count) (params ++ Δ)
      (Frontend.fieldScope shape.ords nparams field.leanPos (nparams + count)) field.type
    pure ⟨Δ.push t, by simp [hsize], teleWF_push F hΔ (hsize ▸ ht)⟩

def preCtorOf {nsorts : Nat} (nparams : Nat) (params : FCtx)
    (sd : Fin nsorts → Frontend.SortData nsorts) (s : Fin nsorts) (c : Fin (sd s).shapes.length) :
    let ι := Frontend.indSigOf lps.length nparams nsorts sd
    EIO Failure (CheckM F lps.length {ctor : FCtor // ctor.Shape ι s c ∧ CtorWF F ι s c ctor}) := do
  let ι := Frontend.indSigOf lps.length nparams nsorts sd
  let shape := (sd s).shapes[c]
  let ⟨fields, hsize, hfields⟩ ← ordinaryFields leanElim F table lps hints accel nparams params shape
    shape.ords.length le_rfl
  let G := params ++ fields
  let recs ← Fin.mapM fun r : Fin shape.recs.length =>
    preRecField leanElim F table lps hints accel nparams sd shape.ords G shape.recs[r]
  let ρ := Frontend.fieldScope shape.ords nparams (shape.ords.length + shape.recs.length)
    (nparams + shape.ords.length)
  let tis ← shape.resultIndices.mapM (translate leanElim F table lps hints accel G ρ)
  let ⟨his⟩ ← guardProofOr (tis.length = (sd s).indicesRev.length) (Failure.reject .arity)
  have hidx : ArrWF F lps.length (nparams + shape.ords.length) 0 (tis.map Subtype.val).toArray :=
    fun i => mem_witnessed F (List.getElem_mem (by simpa using i.isLt))
  have hi : (tis.map Subtype.val).toArray.size = (sd s).indicesRev.length := by simpa using his
  pure do
    let ords ← Fin.mapM (α := fun f : Fin shape.ords.length => {fd : FField // FieldWF F ι f fd})
      fun f => do
        let j := f.cast hsize.symm
        let level ← inferSortedLevel F lps.length hints accel (params ++ fields.extract 0 j) fields[j]
        let l ← checkLevel lps.length level.val
        pure ⟨⟨fields[j], level.val⟩, fun {_} hE =>
          ⟨⟨_, ⟦l.val⟧⟩, (hfields j j.isLt hE).choose_spec, l.val, l.property, rfl⟩⟩
    let ctor : FCtor := ⟨Array.ofFn fun f => (ords f).val, Array.ofFn fun r => (recs r).val,
      (tis.map Subtype.val).toArray⟩
    pure ⟨ctor, by
      refine ⟨⟨Array.size_ofFn, Array.size_ofFn, hi, ?_⟩, ?_⟩
      · intro r
        simp [ctor]
        exact (recs r).property.1
      · intro E hE
        choose ordinary ho using fun f => (ords f).property hE
        choose recursive hr using fun r => (recs r).property.2 hE
        have ⟨is, his⟩ := hidx.choose hi hE
        refine ⟨⟨ordinary, recursive, is⟩, Array.size_ofFn, ?_, Array.size_ofFn, ?_, hi, his⟩
        · intro f
          simp [ctor]
          exact ho f
        · intro r
          simp [ctor]
          exact hr r⟩

def analyzeBlock (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recNames : List Name) (defs : Export.Definitions := ∅) :
    EIO Failure (Frontend.BlockResult fun ι =>
      CheckM F ι.nlevels {I : FBlock ι // InductiveWF F ι I}) := do
  let ⟨hpos, paramBindersRev, sd⟩ ← Frontend.shapeBlock types ctors recNames defs
  let lps := types[0].levelParams
  let levels ← Fin.mapM fun s : Fin types.length => translateLevel lps (sd s).level
  let level := levels ⟨0, hpos⟩
  let rawLevels ← Fin.mapM fun s : Fin types.length => checkLevel lps.length (levels s).val
  if ∃ s, ¬(rawLevels s).val ≈ (rawLevels ⟨0, hpos⟩).val then throw (.reject .shape)
  let nparams := paramBindersRev.length
  let ι := Frontend.indSigOf lps.length nparams types.length sd
  let ⟨params, hparamsSize, hparamsWF⟩ ← buildFrom leanElim F table lps hints accel #[] Scope.empty
    paramBindersRev
  let indices ← Fin.mapM fun s : Fin types.length =>
    buildFrom leanElim F table lps hints accel params (Scope.id nparams) (sd s).indicesRev
  let pre ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM (preCtorOf leanElim F table lps hints accel nparams params sd s)
  let finish : CheckM F ι.nlevels {I : FBlock ι // InductiveWF F ι I} := do
    let cs ← Fin.mapM fun s => Fin.mapM (pre s)
    let block : FInductive := {
      params
      indices := Array.ofFn fun s => (indices s).val
      level := level.val
      ctors := Array.ofFn fun s => Array.ofFn fun c => (cs s c).val }
    have hrows : ∀ s : Fin ι.nsorts, block.ctors[s.cast Array.size_ofFn.symm].size = ι.nctors s := by
      intro s
      simp [block]
      rfl
    let I : FBlock ι := ⟨block, hparamsSize, Array.size_ofFn, by
      intro s
      simp [block]
      exact (indices s).property.1, Array.size_ofFn, hrows, by
      intro s c
      simp [block]
      exact (cs s c).property.1⟩
    pure ⟨I, by
      intro E hE
      have ⟨l, hl⟩ := level.property
      have ⟨params', hp⟩ := TeleWF.of (a := 0) (ts := params) (fun j => hparamsWF j j.isLt) hE
        (b := nparams) (by simpa using hparamsSize)
      choose is hi using fun s =>
        TeleWF.of (a := nparams) (ts := (indices s).val) (fun j => (indices s).property.2 j j.isLt)
          hE (congrArg (nparams + ·) (indices s).property.1)
      choose ctors hc using fun s c => (cs s c).property.2 hE
      refine ⟨⟨params', is, ⟦l⟧, ctors⟩, hp, Array.size_ofFn, ?_, ⟨l, hl, rfl⟩, Array.size_ofFn, hrows, ?_⟩
      · intro s
        simp [I, block]
        exact hi s
      · intro s c
        simp [I, block]
        exact hc s c⟩
  pure {
    ι
    pre := finish
    sortNames := types.map (·.name)
    ctorNames := types.map (·.ctors)
    metaOrders := List.ofFn fun s : Fin types.length =>
      (sd s).shapes.map fun shape => Frontend.metaOrderOf shape }

end Metalean.Checker.Fast

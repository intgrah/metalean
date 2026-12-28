/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.FExpr

meta import Lean.Elab.Term
import Mathlib.Order.SuccPred.Nat

@[expose] public section

namespace Metalean.Checker.UnsafeFast

namespace FExpr

structure WalkEntry (s : Nat → FExpr → FExpr) where
  node : FExpr
  depth : Nat
  val : FExpr
  eq : val = s depth node

abbrev WalkMemo (s : Nat → FExpr → FExpr) := Std.HashMap Nat (WalkEntry s)
abbrev WalkResult (s : Nat → FExpr → FExpr) {α : Type} (x : α) :=
  Squash ({y : α // y = x} × WalkMemo s)

namespace WalkResult

variable {s : Nat → FExpr → FExpr} {α β : Type} {x : α} {y : β}

@[inline] def done (m : WalkMemo s) (r : α) (h : r = x) : WalkResult s x :=
  Squash.mk (⟨r, h⟩, m)

@[inline] def bind (r : WalkResult s x)
    (k : (z : α) → z = x → WalkMemo s → WalkResult s y) : WalkResult s y :=
  r.lift fun (⟨z, h⟩, m) => k z h m

@[inline] def result (r : WalkResult s x) : {z // z = x} :=
  letI : Subsingleton {z // z = x} := ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
  r.lift Prod.fst

end WalkResult

@[inline] def reuse {α β : Type} [Subsingleton β] (a b : @& α)
    (check : Unit → Decidable (a = b)) (same : a = b → β) (diff : Unit → β) : β :=
  withAddr a fun pa => withAddr b fun pb =>
    if pa == pb then
      match check () with
      | isTrue h => same h
      | isFalse _ => diff ()
    else diff ()

variable {s : Nat → FExpr → FExpr}

@[inline] def walkCached (m : WalkMemo s) (d : Nat) (fe : @& FExpr) (cut : UInt32)
    (rec : Unit → WalkResult s (s d fe)) : WalkResult s (s d fe) :=
  if fe.data.approxDepth ≤ cut then rec () else
  withExcl fe fun excl => if excl then rec () else
  withAddr fe fun addr =>
    let key := (((addr >>> 3) <<< 16) ^^^ d.toUSize).toNat
    let miss := fun _ : Unit => (rec ()).bind fun r h m =>
      .done (m.insert key ⟨fe, d, r, h⟩) r h
    match m.get? key with
    | none => miss ()
    | some p =>
      if hd : p.depth = d then
        match decEq p.node fe with
        | isTrue he => .done m p.val (by rw [p.eq, hd, he])
        | isFalse _ => miss ()
      else miss ()

@[inline] def walkArray {α : Type} [DecidableEq α] (m : WalkMemo s) (xs : @& Array α)
    (f : α → α) (visit : ∀ x ∈ xs, WalkMemo s → WalkResult s (f x)) :
    WalkResult s (xs.map f) :=
  go m 0 xs rfl (by simp)
where
  @[specialize] go (m : WalkMemo s) (i : Nat) (ys : Array α) (hs : ys.size = xs.size)
      (h : ∀ j (hj : j < ys.size), j < i → ys[j] = f xs[j]) :
      WalkResult s (xs.map f) :=
    if hi : i < xs.size then
      (visit xs[i] (Array.getElem_mem hi) m).bind fun z hz m =>
        let next := fun (zs : Array α) (he : zs = ys.set i z) =>
          go m (i + 1) zs (by simp [he, hs]) (by
            subst zs
            intro j hj hji
            by_cases e : i = j
            · subst j; simp [hz]
            · have hj' : j < ys.size := by simpa using hj
              rw [Array.getElem_set_ne _ hj' e]
              exact h j hj' (by omega))
        reuse ys[i] z (fun _ => inferInstance)
          (fun he => next ys (by rw [← he, Array.set_getElem_self]))
          (fun _ => next (ys.set i z) rfl)
    else .done m ys (by
      refine Array.ext (by simp [hs]) fun j hj hj' => ?_
      rw [Array.getElem_map]
      exact h j hj (by omega))
  termination_by xs.size - i

open Lean Elab Term Parser.Term in
set_option hygiene false in
local elab "map_fexpr " fe:ident " using " mode:ident : term <= expected => do
  let inst := mode.getId == `instL
  let vars := mode.getId == `mapVars
  let shared := inst || mode.getId == `replace
  let mut alts := #[]
  for name in (← getConstInfoInduct ``FExpr).ctors do
    let ctor := mkIdent name
    let mut args : Array Term := #[]
    let mut mapped : Array Term := #[]
    let mut binds : Array (Ident × Ident × Ident × Term) := #[]
    for (n, ty, binder) in ← fields name do
      let x := mkIdent n
      args := args.push x
      let arr := ty.isAppOf ``Array
      let elem := if arr then ty.appArg! else ty
      let scope := arr && elem.isAppOf ``Prod
      if elem.isConstOf ``FExpr || scope then
        if vars then
          let k ← if binder then `(d + 1) else `(d)
          mapped := mapped.push (← if scope then
            `(Array.map (fun a => (a.1, mapVars bv fv (d + a.1) a.2)) $x)
            else if arr then `(Array.map (mapVars bv fv $k) $x) else `(mapVars bv fv $k $x))
        else if !shared then
          let k ← if binder then `(under d) else `(d)
          let f ← `(rewrite under pre level $k)
          mapped := mapped.push (← if scope then
            `(Array.map (fun a => (a.1, rewrite under pre level (under^[a.1] d) a.2)) $x)
            else if arr then `(Array.map $f $x) else `($f $x))
        else
          let y := mkIdent (n.appendAfter "'")
          let h := mkIdent (n.appendBefore "h")
          let k ← if inst then `(0) else if binder then `(off + 1) else `(off)
          let call ← if scope then do
              let j ← if inst then `(0) else `(off + a.1)
              `(walkArray m $x (fun a => (a.1, spec $j a.2)) fun a ha m =>
                (go $j a.2 ((sizeOf_scope_lt ha).trans_le (by simp +arith)) m).bind
                  fun z hz m => reuse a.2 z (fun _ => ptrDec a.2 z)
                    (fun he => .done m a (Prod.ext rfl (he.trans hz)))
                    (fun _ => .done m (a.1, z) (by rw [hz])))
            else if arr then
              `(walkArray m $x (spec $k) fun a ha m =>
                go $k a ((Array.sizeOf_lt_of_mem ha).trans_le (by simp +arith)) m)
            else
              `(go $k $x (by simp +arith) m)
          binds := binds.push (x, y, h, call)
          mapped := mapped.push y
      else if elem.isConstOf ``FLevel && !vars then
        mapped := mapped.push (← if inst then `($x{us}) else if shared then pure x
          else if arr then `(Array.map level $x) else `(level $x))
      else mapped := mapped.push x
    let mut rhs ← `($ctor $mapped*)
    if vars && name == ``bvar then rhs ← `(bv d i)
    if vars && name == ``fvar then rhs ← `(fv d i)
    if shared then
      let hs ← binds.mapM fun (_, _, h, _) => `(Parser.Tactic.simpLemma| $h:term)
      let proof ← if inst then
          `(by simp [spec, instL, rewriteCore, InstLevel.inst, $hs,*])
        else
          `(by simp [spec, replace, rewriteCore, Nat.succ_iterate, $hs,*])
      let node := rhs
      rhs ← `(WalkResult.done m $node $proof)
      if !inst then
        let es ← binds.mapM fun (x, _, _, _) =>
          `(Parser.Tactic.simpLemma| $(mkIdent (x.getId.appendBefore "he")):term)
        let mut same ← `(WalkResult.done m $fe (Eq.trans (b := $node)
          (by simp [hfe, $es,*]) $proof))
        for (x, y, _, _) in binds.reverse do
          let he := mkIdent (x.getId.appendBefore "he")
          same ← `(reuse $x $y
            (fun _ => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) $x $y fun _ => inferInstance)
            (fun $he => $same) miss)
        rhs ← if binds.isEmpty then pure same else `(let miss := fun _ : Unit => $rhs; $same)
      for (_, y, h, call) in binds.reverse do
        rhs ← `(WalkResult.bind $call fun $y $h m => $rhs)
      rhs ← `(fun go => $rhs)
    alts := alts.push (← `(matchAltExpr| | $ctor $args* => $rhs))
  let t ← if shared then `(match hfe : $fe:ident with $alts:matchAlt*)
    else `(match $fe:ident with $alts:matchAlt*)
  elabTerm t expected

@[inline] def openStep (base k off : Nat) (fe : FExpr) : Option FExpr :=
  if fe.data.looseBVarRange.toNat ≤ off ∧ fe.data.looseBVarRange.toNat < Data.maxRange then some fe
  else match fe with
    | .bvar i =>
      some (if i < off then fe
        else if i < off + k then .fvar (base + (k - 1 - (i - off)))
        else .bvar (i - k))
    | _ => none

@[inline] def closeStep (base k off : Nat) (fe : FExpr) : Option FExpr :=
  if fe.fvarRange ≤ base then some fe
  else match fe with
    | .fvar i => some (if base ≤ i ∧ i < base + k then .bvar (k - 1 - (i - base) + off) else fe)
    | _ => none

variable {δ : Type*}

mutual

def rewrite (under : δ → δ) (pre : δ → FExpr → Option FExpr) (level : FLevel → FLevel)
    (d : δ) (fe : FExpr) : FExpr :=
  match pre d fe with
  | some r => r
  | none => rewriteCore under pre level d fe
termination_by (sizeOf fe, 1)

def rewriteCore (under : δ → δ) (pre : δ → FExpr → Option FExpr) (level : FLevel → FLevel)
    (d : δ) (fe : FExpr) : FExpr :=
  map_fexpr fe using rewrite
termination_by (sizeOf fe, 0)

end

def replace (pre : Nat → FExpr → Option FExpr) (d : Nat) (fe : FExpr) : FExpr :=
  rewrite Nat.succ pre id d fe

@[inline] def replaceCoreShared (pre : Nat → FExpr → Option FExpr) (off : Nat)
    (fe : @& FExpr) (m : WalkMemo (replace pre)) :
    ((d : Nat) → (x : FExpr) → sizeOf x < sizeOf fe → WalkMemo (replace pre) →
      WalkResult (replace pre) (replace pre d x)) →
    WalkResult (replace pre) (rewriteCore Nat.succ pre id off fe) :=
  let spec := replace pre
  map_fexpr fe using replace

@[specialize] def replaceCached (pre : Nat → FExpr → Option FExpr) (off : Nat)
    (fe : @& FExpr) (m : WalkMemo (replace pre)) : WalkResult (replace pre) (replace pre off fe) :=
  match h : pre off fe with
  | some r => .done m r (by rw [replace, rewrite, h])
  | none => walkCached m off fe 3 fun _ =>
    (replaceCoreShared pre off fe m fun d x _ m => replaceCached pre d x m).bind fun r hr m =>
      .done m r (by rw [replace, rewrite, h, hr])
termination_by fe

@[specialize] def replaceShared (pre : Nat → FExpr → Option FExpr) (d : Nat) (fe : FExpr) :
    FExpr :=
  match pre d fe with
  | some r => r
  | none => (replaceCoreShared pre d fe ∅ fun k x _ m => replaceCached pre k x m).result.val

@[csimp] theorem replace_eq_replaceShared : @replace = @replaceShared := by
  funext pre d fe
  unfold replaceShared
  rw [replace, rewrite]
  split
  · rfl
  · exact (replaceCoreShared pre d fe ∅ fun k x _ m => replaceCached pre k x m).result.property.symm

def closeFVars (base k : Nat) (fe : FExpr) : FExpr :=
  if k = 0 then fe else replace (closeStep base k) 0 fe

def wkN (k : Nat) (fe : FExpr) : FExpr :=
  if k = 0 || fe.data.looseBVarRange == 0 then fe else
  replace (fun off e =>
    if e.data.looseBVarRange.toNat ≤ off ∧ e.data.looseBVarRange.toNat < Data.maxRange then some e
    else match e with
      | .bvar i => some (if i < off then e else .bvar (i + k))
      | _ => none) 0 fe

@[inline] def instAtStep (fa : FExpr) (d : Nat) (fe : FExpr) : Option FExpr :=
  if fe.data.looseBVarRange.toNat ≤ d ∧ fe.data.looseBVarRange.toNat < Data.maxRange then some fe
  else match fe with
    | .bvar i => some (if i < d then fe else if i = d then fa else .bvar (i - 1))
    | .fvar _ => some fe
    | _ => none

def instAt (fa : FExpr) (d : Nat) (fe : FExpr) : FExpr :=
  replace (instAtStep fa) d fe

@[inline] def abstractAtStep (x d : Nat) (fe : FExpr) : Option FExpr :=
  if fe.fvarRange ≤ x then some fe
  else match fe with
    | .fvar i => some (if i = x then .bvar d else fe)
    | _ => none

def abstractAt (x d : Nat) (fe : FExpr) : FExpr :=
  replace (abstractAtStep x) d fe

def openBVarsShared (base : Nat) (fe : FExpr) (k : Nat) : FExpr :=
  if k = 0 then fe else replace (openStep base k) 0 fe

def openBVars (base : Nat) (fe : FExpr) : (k : Nat) → FExpr
  | 0 => fe
  | k + 1 => openBVars (base + 1) (instAt (.fvar base) k fe) k

def mkPiClosed (m : Nat) (ty : FExpr) (j : Nat) : List FExpr → FExpr
  | [] => closeFVars m j ty
  | d :: ds => .forallE (closeFVars m j d) (mkPiClosed m ty (j + 1) ds)

def mkPiBatched (m : Nat) (ty : FExpr) (ds : List FExpr) : FExpr :=
  mkPiClosed m ty 0 ds

def mkPi (m : Nat) (ty : FExpr) : List FExpr → FExpr
  | [] => ty
  | d :: ds => .forallE d (abstractAt m 0 (mkPi (m + 1) ty ds))

def identityLevels (us : Array FLevel) : Bool :=
  decide (∀ i : Fin us.size, us[i] = .param i)

def instLStep (_ : Unit) : FExpr → Option FExpr
  | fe@(.bvar _) | fe@(.fvar _) => some fe
  | _ => none

def instL (us : Array FLevel) (fe : FExpr) : FExpr :=
  rewrite id instLStep (·{us}) () fe

theorem instL_of_identity {us : Array FLevel} (hu : identityLevels us) (fe : FExpr) :
    instL us fe = fe := by
  have hi : ∀ i : Fin us.size, us[i] = .param i := of_decide_eq_true hu
  have he (l : FLevel) : FLevel.inst us l = l := by
    induction l with
    | param p =>
      by_cases h : p < us.size
      · simpa [FLevel.inst, h] using hi ⟨p, h⟩
      · simp [FLevel.inst, h]
    | _ => simp [FLevel.inst, *]
  simp only [InstLevel.inst, instL, he]
  induction fe using (measure (α := FExpr) sizeOf).wf.induction with
  | h fe ih =>
    have hi (x : FExpr) (hx : sizeOf x < sizeOf fe) :
        rewrite id instLStep (fun l => l) () x = x := ih x hx
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe) :
        xs.map (rewrite id instLStep (fun l => l) ()) = xs :=
      (Array.map_congr_left fun x h =>
        hi x ((Array.sizeOf_lt_of_mem h).trans_le hx)).trans (Array.map_id xs)
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe) :
        xs.map (fun x => (x.1, rewrite id instLStep (fun l => l) () x.2)) = xs :=
      (Array.map_congr_left fun x h => by
        rw [hi x.2 ((sizeOf_scope_lt h).trans_le hx)]
        rfl).trans (Array.map_id xs)
    cases fe <;> rw [rewrite] <;> simp only [instLStep, rewriteCore] <;>
      simp +arith [hm, hs, hi]

theorem instL_of_no_params (us : Array FLevel) {fe : FExpr} (h : !fe.data.hasLevelParam) :
    instL us fe = fe := by
  have hl {l : FLevel} (h : l.hasParam = false) : FLevel.inst us l = l :=
    FLevel.inst_of_not_hasParam us h
  have hls {ls : Array FLevel} (h : ∀ l ∈ ls, l.hasParam = false) :
      ls.map (FLevel.inst us) = ls :=
    (Array.map_congr_left fun l hm => hl (h l hm)).trans (Array.map_id ls)
  simp only [Bool.not_eq_true'] at h
  simp only [InstLevel.inst, instL]
  induction fe using (measure (α := FExpr) sizeOf).wf.induction with
  | h fe ih =>
    have hi {x : FExpr} (hx : sizeOf x < sizeOf fe) (h : x.data.hasLevelParam = false) :
        rewrite id instLStep (FLevel.inst us) () x = x := ih x hx h
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe)
        (h : ∀ x ∈ xs, x.data.hasLevelParam = false) :
        xs.map (rewrite id instLStep (FLevel.inst us) ()) = xs :=
      (Array.map_congr_left fun x ha =>
        hi ((Array.sizeOf_lt_of_mem ha).trans_le hx) (h x ha)).trans (Array.map_id xs)
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe)
        (h : ∀ x ∈ xs, x.2.data.hasLevelParam = false) :
        xs.map (fun x => (x.1, rewrite id instLStep (FLevel.inst us) () x.2)) = xs :=
      (Array.map_congr_left fun x ha =>
        congrArg (Prod.mk x.1) (hi ((sizeOf_scope_lt ha).trans_le hx) (h x ha))).trans
          (Array.map_id xs)
    cases fe <;> rw [rewrite] <;> simp only [instLStep, rewriteCore] <;>
      simp only [data, Data.mkBinder, Data.mkLet, fold_hasLevelParam, fold_scoped_hasLevelParam,
        Data.hasLevelParam_mkApp, Data.hasLevelParam_mk, Bool.or_eq_false_iff,
        Array.any_eq_false', Bool.not_eq_true, and_assoc] at h
    case' const => simp only [const.injEq, true_and]
    case' ind => simp only [Function.iterate_id, id_eq, ind.injEq, true_and]
    case' ctor => simp only [Function.iterate_id, id_eq, ctor.injEq, true_and]
    case' recr => simp only [Function.iterate_id, id_eq, recr.injEq, true_and]
    case const => exact hls h
    case ind =>
      have ⟨hl, hp, ha, hi⟩ := h
      exact ⟨hls hl, hm (by simp +arith) hp, hs (by simp +arith) ha, hm (by simp +arith) hi⟩
    case ctor =>
      have ⟨hl, hp, ha, hf, hg⟩ := h
      exact ⟨hls hl, hm (by simp +arith) hp, hs (by simp +arith) ha, hm (by simp +arith) hf,
        hm (by simp +arith) hg⟩
    case recr =>
      have ⟨hls₁, hv, hu, hp, ha, hb, hc, hm₁, hm₂, his, hmaj⟩ := h
      exact ⟨hls hls₁, hm (by simp +arith) hp, hs (by simp +arith) ha, hls hv,
        hs (by simp +arith) hb, hs (by simp +arith) hc, hl hu,
        hm (by simp +arith) hm₁, hm (by simp +arith) hm₂, hm (by simp +arith) his,
        hi (by simp +arith) hmaj⟩
    all_goals simp +arith [hl, hi, h]

@[inline] def instLCoreShared (us : Array FLevel) (fe : @& FExpr)
    (m : WalkMemo (fun _ => instL us)) :
    (Nat → (x : FExpr) → sizeOf x < sizeOf fe → WalkMemo (fun _ => instL us) →
      WalkResult (fun _ => instL us) (instL us x)) →
    WalkResult (fun _ => instL us) (rewriteCore id instLStep (·{us}) () fe) :=
  let spec := fun _ : Nat => instL us
  map_fexpr fe using instL

def instLCached (us : Array FLevel) (fe : @& FExpr) (m : WalkMemo (fun _ => instL us)) :
    WalkResult (fun _ => instL us) (instL us fe) :=
  if h : !fe.data.hasLevelParam then .done m fe (instL_of_no_params us h).symm else
  walkCached m 0 fe 0 fun _ =>
    (instLCoreShared us fe m fun _ x _ m => instLCached us x m).bind fun r hr m =>
      .done m r (by
        rw [instL, rewrite, hr]
        cases fe <;> simp [instLStep, rewriteCore])
termination_by fe

@[noinline] def instLTraverse (us : Array FLevel) (fe : FExpr) : FExpr :=
  (instLCoreShared us fe ∅ fun _ x _ m => instLCached us x m).result.val

def instLShared (us : Array FLevel) (fe : FExpr) : FExpr :=
  if !fe.data.hasLevelParam || identityLevels us then fe else instLTraverse us fe

@[csimp] theorem instL_eq_instLShared : @instL = @instLShared := by
  funext us fe
  unfold instLShared
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact instL_of_no_params us h
    · exact instL_of_identity h fe
  · refine Eq.trans ?_
      (instLCoreShared us fe ∅ fun _ x _ m => instLCached us x m).result.property.symm
    rw [instL, rewrite]
    cases fe <;> simp [instLStep, rewriteCore]

instance : InstLevel (Array FLevel) FExpr FExpr := ⟨FExpr.instL⟩

@[simp] theorem instL_empty (fe : FExpr) : fe{(#[] : Array FLevel)} = fe :=
  instL_of_identity (by simp [identityLevels]) fe

theorem instAt_of_closed (a : FExpr) (d : Nat) {fe : FExpr}
    (h : fe.data.looseBVarRange.toNat ≤ d ∧ fe.data.looseBVarRange.toNat < Data.maxRange) :
    instAt a d fe = fe := by
  simp [instAt, replace, rewrite, instAtStep, h]

theorem instAt_lam (a : FExpr) (d : Nat) (t b : FExpr) :
    instAt a d (.lam t b) = .lam (instAt a d t) (instAt a (d + 1) b) := by
  by_cases hc : (FExpr.lam t b).data.looseBVarRange.toNat ≤ d ∧
      (FExpr.lam t b).data.looseBVarRange.toNat < Data.maxRange
  · have hc' := hc
    simp only [data] at hc'
    have ⟨ht, hb⟩ := Data.closed_of_mkBinder hc'.1 hc'.2
    rw [instAt_of_closed a d hc, instAt_of_closed a d ht, instAt_of_closed a (d + 1) hb]
  · unfold instAt replace
    rw [rewrite]
    simp only [instAtStep, ite_eq_right hc]
    simp [rewriteCore]

theorem instAt_forallE (a : FExpr) (d : Nat) (t b : FExpr) :
    instAt a d (.forallE t b) = .forallE (instAt a d t) (instAt a (d + 1) b) := by
  by_cases hc : (FExpr.forallE t b).data.looseBVarRange.toNat ≤ d ∧
      (FExpr.forallE t b).data.looseBVarRange.toNat < Data.maxRange
  · have hc' := hc
    simp only [data] at hc'
    have ⟨ht, hb⟩ := Data.closed_of_mkBinder hc'.1 hc'.2
    rw [instAt_of_closed a d hc, instAt_of_closed a d ht, instAt_of_closed a (d + 1) hb]
  · unfold instAt replace
    rw [rewrite]
    simp only [instAtStep, ite_eq_right hc]
    simp [rewriteCore]

def instManyAt (d : Nat) (b : FExpr) : List FExpr → FExpr
  | [] => b
  | a :: as => instManyAt d (instAt a (as.length + d) b) as

theorem instManyAt_forallE (d : Nat) (as : List FExpr) (t b : FExpr) :
    instManyAt d (.forallE t b) as = .forallE (instManyAt d t as) (instManyAt (d + 1) b as) := by
  induction as generalizing t b with
  | nil => rfl
  | cons a as ih =>
    simp only [instManyAt]
    rw [instAt_forallE, ih, Nat.add_assoc]

theorem instAt_instManyAt (d : Nat) (as : List FExpr) (a b : FExpr) :
    instAt a d (instManyAt (d + 1) b as) = instManyAt d b (as ++ [a]) := by
  induction as generalizing b with
  | nil => simp!
  | cons a' as ih =>
    simp only [instManyAt, List.cons_append, List.length_append, List.length_cons,
      List.length_nil]
    rw [ih]
    congr 2
    omega

theorem instAt_letE (a : FExpr) (d : Nat) (t v b : FExpr) :
    instAt a d (.letE t v b) = .letE (instAt a d t) (instAt a d v) (instAt a (d + 1) b) := by
  by_cases hc : (FExpr.letE t v b).data.looseBVarRange.toNat ≤ d ∧
      (FExpr.letE t v b).data.looseBVarRange.toNat < Data.maxRange
  · have hc' := hc
    simp only [data] at hc'
    have ⟨ht, hv, hb⟩ := Data.closed_of_mkLet hc'.1 hc'.2
    rw [instAt_of_closed a d hc, instAt_of_closed a d ht, instAt_of_closed a d hv,
      instAt_of_closed a (d + 1) hb]
  · unfold instAt replace
    rw [rewrite]
    simp only [instAtStep, ite_eq_right hc]
    simp [rewriteCore]

theorem instManyAt_letE (d : Nat) (as : List FExpr) (t v b : FExpr) :
    instManyAt d (.letE t v b) as =
      .letE (instManyAt d t as) (instManyAt d v as) (instManyAt (d + 1) b as) := by
  induction as generalizing t v b with
  | nil => rfl
  | cons a as ih =>
    simp only [instManyAt]
    rw [instAt_letE, ih, Nat.add_assoc]

def instManyIter (as : List FExpr) (b : FExpr) : FExpr :=
  instManyAt 0 b as

def instManyShared (as : List FExpr) (b : FExpr) : FExpr :=
  if b.data.looseBVarRange == 0 then b else
  if let [a] := as then instAt a 0 b else
  let args := as.toArray
  let m := args.size
  if m = 0 then b
  else if args.all (·.data.looseBVarRange == 0) then
    replace (fun off fe =>
      if fe.data.looseBVarRange.toNat ≤ off ∧ fe.data.looseBVarRange.toNat < Data.maxRange then
        some fe
      else match fe with
        | .bvar i =>
          some (if i < off then fe
            else if h : i - off < m then args[m - 1 - (i - off)]
            else .bvar (i - m))
        | _ => none) 0 b
  else instManyIter as b

def instMany (as : List FExpr) (b : FExpr) : FExpr :=
  instManyIter as b

private def mapVars (bv fv : Nat → Nat → FExpr) (d : Nat) (fe : FExpr) : FExpr :=
  map_fexpr fe using mapVars
termination_by fe

private theorem mapVars_comp (b₁ f₁ b₂ f₂ b₃ f₃ : Nat → Nat → FExpr) (i j : Nat)
    (hb : ∀ d n, mapVars b₂ f₂ (j + d) (b₁ (i + d) n) = b₃ d n)
    (hf : ∀ d n, mapVars b₂ f₂ (j + d) (f₁ (i + d) n) = f₃ d n)
    (d : Nat) (fe : FExpr) :
    mapVars b₂ f₂ (j + d) (mapVars b₁ f₁ (i + d) fe) = mapVars b₃ f₃ d fe := by
  induction fe using (measure (α := FExpr) sizeOf).wf.induction generalizing d with
  | h fe ih =>
    have hi {x : FExpr} (hx : sizeOf x < sizeOf fe) (d : Nat) :
        mapVars b₂ f₂ (j + d) (mapVars b₁ f₁ (i + d) x) = mapVars b₃ f₃ d x := ih x hx d
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe) :
        (xs.map (mapVars b₁ f₁ (i + d))).map (mapVars b₂ f₂ (j + d)) =
          xs.map (mapVars b₃ f₃ d) := by
      rw [Array.map_map]
      exact Array.map_congr_left fun x h => hi ((Array.sizeOf_lt_of_mem h).trans_le hx) _
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe) :
        (xs.map fun x => (x.1, mapVars b₁ f₁ (i + d + x.1) x.2)).map
            (fun x => (x.1, mapVars b₂ f₂ (j + d + x.1) x.2)) =
          xs.map fun x => (x.1, mapVars b₃ f₃ (d + x.1) x.2) := by
      rw [Array.map_map]
      exact Array.map_congr_left fun x h => by
        simp [Nat.add_assoc, hi ((sizeOf_scope_lt h).trans_le hx)]
    have hu {x : FExpr} (hx : sizeOf x < sizeOf fe) :
        mapVars b₂ f₂ (j + d + 1) (mapVars b₁ f₁ (i + d + 1) x) =
          mapVars b₃ f₃ (d + 1) x := hi hx (d + 1)
    cases fe <;> simp +arith [-Array.map_map, mapVars, hm, hs, hi, hu, hb, hf]

private theorem rewrite_eq_mapVars (under : δ → δ) (pre : δ → FExpr → Option FExpr)
    (cursor : Nat → δ) (bv fv : Nat → Nat → FExpr)
    (hu : ∀ d, under (cursor d) = cursor (d + 1))
    (hb : ∀ d i, pre (cursor d) (.bvar i) = some (bv d i))
    (hf : ∀ d i, pre (cursor d) (.fvar i) = some (fv d i))
    (hp : ∀ d e r, pre (cursor d) e = some r → mapVars bv fv d e = r)
    (d : Nat) (fe : FExpr) :
    rewrite under pre id (cursor d) fe = mapVars bv fv d fe := by
  have hk (k : Nat) (d : Nat) : under^[k] (cursor d) = cursor (d + k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hu]; rfl
  induction fe using (measure (α := FExpr) sizeOf).wf.induction generalizing d with
  | h fe ih =>
    rw [rewrite]
    split
    · exact (hp _ _ _ ‹_›).symm
    rename_i hn
    have hi {x : FExpr} (hx : sizeOf x < sizeOf fe) (d : Nat) :
        rewrite under pre id (cursor d) x = mapVars bv fv d x := ih x hx d
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe) :
        xs.map (rewrite under pre id (cursor d)) = xs.map (mapVars bv fv d) :=
      Array.map_congr_left fun x h => hi ((Array.sizeOf_lt_of_mem h).trans_le hx) _
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe) :
        xs.map (fun x => (x.1, rewrite under pre id (cursor (d + x.1)) x.2)) =
          xs.map fun x => (x.1, mapVars bv fv (d + x.1) x.2) :=
      Array.map_congr_left fun x h =>
        congrArg (Prod.mk x.1) (hi ((sizeOf_scope_lt h).trans_le hx) _)
    cases fe with
    | bvar => simp [hb] at hn
    | fvar => simp [hf] at hn
    | _ => simp +arith [-Array.map_inj_left, mapVars, rewriteCore, hk, hu, hi, hm, hs]

private theorem mapVars_fvarRange (fv : Nat → Nat → FExpr) (n : Nat)
    (hf : ∀ d i, i < n → fv d i = .fvar i) (d : Nat) {fe : FExpr} (h : fe.fvarRange ≤ n) :
    mapVars (fun _ => bvar) fv d fe = fe := by
  induction fe using (measure (α := FExpr) sizeOf).wf.induction generalizing d with
  | h fe ih =>
    have hi {x : FExpr} (hx : sizeOf x < sizeOf fe) (d : Nat) (h : x.fvarRange ≤ n) :
        mapVars (fun _ => bvar) fv d x = x := ih x hx d h
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe) (h : ∀ x ∈ xs, x.fvarRange ≤ n) :
        xs.map (mapVars (fun _ => bvar) fv d) = xs :=
      (Array.map_congr_left fun x ha =>
        hi ((Array.sizeOf_lt_of_mem ha).trans_le hx) d (h x ha)).trans (Array.map_id xs)
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe)
        (h : ∀ x ∈ xs, x.2.fvarRange ≤ n) :
        xs.map (fun x => (x.1, mapVars (fun _ => bvar) fv (d + x.1) x.2)) = xs :=
      (Array.map_congr_left fun x ha =>
        congrArg (Prod.mk x.1) (hi ((sizeOf_scope_lt ha).trans_le hx) _ (h x ha))).trans
          (Array.map_id xs)
    cases fe <;> simp only [fvarRange, fold_fvarRange, fold_scoped_fvarRange, max_le_iff,
      Nat.zero_le, true_and, and_assoc] at h
    case fvar => rw [mapVars]; exact hf d _ h
    case ind =>
      have ⟨hp, ha, hi⟩ := h
      simp [mapVars, hm (by simp +arith) hp, hs (by simp +arith) ha, hm (by simp +arith) hi]
    case ctor =>
      have ⟨hp, ha, hf, hg⟩ := h
      simp [mapVars, hm (by simp +arith) hp, hs (by simp +arith) ha,
        hm (by simp +arith) hf, hm (by simp +arith) hg]
    case recr =>
      have ⟨hp, ha, hb, hc, hm₁, hm₂, his, hmaj⟩ := h
      simp [mapVars, hm (by simp +arith) hp, hs (by simp +arith) ha, hs (by simp +arith) hb,
        hs (by simp +arith) hc, hm (by simp +arith) hm₁, hm (by simp +arith) hm₂,
        hm (by simp +arith) his, hi (by simp +arith) d hmaj]
    all_goals simp +arith [mapVars, hi, h]

private def ClosedAt (d : Nat) (a : Data) : Prop :=
  a.looseBVarRange.toNat ≤ d ∧ a.looseBVarRange.toNat < Data.maxRange

private theorem closed_app (d : Nat) (a b : Data) :
    ClosedAt d (Data.mkApp a b) ↔ ClosedAt d a ∧ ClosedAt d b := by
  simp [ClosedAt, Data.toNat_looseBVarRange_mkApp, and_and_and_comm]

private theorem closed_fold (d : Nat) (a : Data) (xs : Array FExpr) :
    ClosedAt d (xs.foldl (fun a x => Data.mkApp a x.data) a) ↔
      ClosedAt d a ∧ ∀ x ∈ xs, ClosedAt d x.data := by
  simp only [ClosedAt, fold_looseBVarRange, fold_looseBVarRange_lt]
  grind only

private theorem closed_fold_scope (d : Nat) (a : Data) (xs : Array (Nat × FExpr)) :
    ClosedAt d (xs.foldl (fun a x => Data.mkApp a (Data.mkScope x.1 x.2.data)) a) ↔
      ClosedAt d a ∧ ∀ x ∈ xs, ClosedAt d (Data.mkScope x.1 x.2.data) := by
  simp only [ClosedAt, fold_scoped_looseBVarRange, fold_scoped_looseBVarRange_lt]
  grind only

private theorem mapVars_closed (bv : Nat → Nat → FExpr)
    (hb : ∀ d i, i < d → bv d i = .bvar i) (d : Nat) {fe : FExpr} (h : ClosedAt d fe.data) :
    mapVars bv (fun _ => fvar) d fe = fe := by
  induction fe using (measure (α := FExpr) sizeOf).wf.induction generalizing d with
  | h fe ih =>
    have hi {x : FExpr} (hx : sizeOf x < sizeOf fe) (d : Nat) (h : ClosedAt d x.data) :
        mapVars bv (fun _ => fvar) d x = x := ih x hx d h
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe)
        (h : ∀ x ∈ xs, ClosedAt d x.data) :
        xs.map (mapVars bv (fun _ => fvar) d) = xs :=
      (Array.map_congr_left fun x ha =>
        hi ((Array.sizeOf_lt_of_mem ha).trans_le hx) d (h x ha)).trans (Array.map_id xs)
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe)
        (h : ∀ x ∈ xs, ClosedAt d (Data.mkScope x.1 x.2.data)) :
        xs.map (fun x => (x.1, mapVars bv (fun _ => fvar) (d + x.1) x.2)) = xs :=
      (Array.map_congr_left fun x ha =>
        congrArg (Prod.mk x.1) (hi ((sizeOf_scope_lt ha).trans_le hx) _
          (Data.closed_of_mkScope (h x ha).1 (h x ha).2))).trans (Array.map_id xs)
    cases fe <;> simp only [data, closed_app, closed_fold, closed_fold_scope, and_assoc] at h
    case bvar =>
      rw [mapVars]
      apply hb
      simp only [ClosedAt, Data.toNat_looseBVarRange_mk] at h
      omega
    case lam | forallE =>
      have ⟨ht, hb⟩ := Data.closed_of_mkBinder h.1 h.2
      simp [mapVars, hi (by simp +arith) d ht, hi (by simp +arith) (d + 1) hb]
    case letE =>
      have ⟨ht, hv, hb⟩ := Data.closed_of_mkLet h.1 h.2
      simp [mapVars, hi (by simp +arith) d ht, hi (by simp +arith) d hv,
        hi (by simp +arith) (d + 1) hb]
    case ind =>
      have ⟨_, hp, ha, hi⟩ := h
      simp [mapVars, hm (by simp +arith) hp, hs (by simp +arith) ha, hm (by simp +arith) hi]
    case ctor =>
      have ⟨_, hp, ha, hf, hg⟩ := h
      simp [mapVars, hm (by simp +arith) hp, hs (by simp +arith) ha,
        hm (by simp +arith) hf, hm (by simp +arith) hg]
    case recr =>
      have ⟨_, hp, ha, hb, hc, hm₁, hm₂, his, hmaj⟩ := h
      simp [mapVars, hm (by simp +arith) hp, hs (by simp +arith) ha, hs (by simp +arith) hb,
        hs (by simp +arith) hc, hm (by simp +arith) hm₁, hm (by simp +arith) hm₂,
        hm (by simp +arith) his, hi (by simp +arith) d hmaj]
    all_goals simp +arith [mapVars, hi, h]

private theorem replace_bound (pre : Nat → FExpr → Option FExpr) (bv : Nat → Nat → FExpr)
    (hb : ∀ d i, i < d → bv d i = .bvar i)
    (hpre : ∀ d fe, pre d fe =
      if fe.data.looseBVarRange.toNat ≤ d ∧ fe.data.looseBVarRange.toNat < Data.maxRange then
        some fe
      else match fe with
        | .bvar i => some (bv d i)
        | _ => none)
    (d : Nat) (fe : FExpr) :
    replace pre d fe = mapVars bv (fun _ => fvar) d fe := by
  refine rewrite_eq_mapVars Nat.succ pre id bv (fun _ => fvar) (fun _ => rfl) ?_ ?_ ?_ d fe
  · intro d i
    rw [hpre]
    split
    · rename_i h
      simp only [data, Data.toNat_looseBVarRange_mk] at h
      rw [hb _ _ (by simp only [id_eq] at h; omega)]
    · rfl
  · intro d i
    simp [hpre, Data.toNat_looseBVarRange_mk, Data.maxRange]
  · intro d e r h
    rw [hpre] at h
    split at h
    · rename_i hc
      cases h
      exact mapVars_closed bv hb d hc
    · cases e <;> simp_all [mapVars]

private def instVar (a : FExpr) (d i : Nat) : FExpr :=
  if i < d then .bvar i else if i = d then a else .bvar (i - 1)

private theorem instAt_eq_mapVars (a : FExpr) (d : Nat) (fe : FExpr) :
    instAt a d fe = mapVars (instVar a) (fun _ => fvar) d fe := by
  apply replace_bound
  · intro d i hi
    simp [instVar, hi]
  · intro d x
    cases x <;> simp [instAtStep, instVar, Data.toNat_looseBVarRange_mk, Data.maxRange]

private def openVar (base k d i : Nat) : FExpr :=
  if i < d then .bvar i
  else if i < d + k then .fvar (base + (k - 1 - (i - d))) else .bvar (i - k)

private theorem mapVars_id (d : Nat) (fe : FExpr) :
    mapVars (fun _ => bvar) (fun _ => fvar) d fe = fe :=
  mapVars_fvarRange _ fe.fvarRange (fun _ _ _ => rfl) d le_rfl

private theorem openBVars_eq_mapVars (base k : Nat) (fe : FExpr) :
    openBVars base fe k = mapVars (openVar base k) (fun _ => fvar) 0 fe := by
  induction k generalizing base fe with
  | zero =>
    have h : openVar base 0 = fun _ => bvar := by funext d i; simp [openVar]
    rw [h, mapVars_id, openBVars]
  | succ k ih =>
    rw [openBVars, ih, instAt_eq_mapVars]
    refine mapVars_comp _ _ _ _ _ _ k 0 ?_ (by intros; simp [mapVars]) 0 fe
    intro d i
    unfold instVar
    split_ifs <;> rw [mapVars] <;> grind [openVar]

@[csimp] theorem openBVars_eq_openBVarsShared : @openBVars = @openBVarsShared := by
  funext base fe k
  unfold openBVarsShared
  split
  · subst k; rfl
  · rw [openBVars_eq_mapVars]
    exact (replace_bound _ _ (fun d i h => by simp [openVar, h])
      (by intro d x; cases x <;> rfl) 0 fe).symm

private def closeVar (base k d i : Nat) : FExpr :=
  if base ≤ i ∧ i < base + k then .bvar (k - 1 - (i - base) + d) else .fvar i

private theorem closeStep_eq_mapVars (base k d : Nat) (fe : FExpr) :
    replace (closeStep base k) d fe = mapVars (fun _ => bvar) (closeVar base k) d fe := by
  refine rewrite_eq_mapVars Nat.succ _ id (fun _ => bvar) _ (fun _ => rfl) ?_ ?_ ?_ d fe
  · intro d i; simp [closeStep]
  · intro d i
    simp only [closeStep, fvarRange, id_eq, closeVar]
    split
    · rw [ite_eq_right (by omega)]
    · rfl
  · intro d e r h
    unfold closeStep at h
    split at h
    · rename_i hc
      cases h
      exact mapVars_fvarRange _ base (fun d i hi => by simp [closeVar, Nat.not_le.mpr hi]) d hc
    · cases e <;> simp only [Option.some.injEq, reduceCtorEq] at h
      simp [mapVars, closeVar, ← h]

private theorem closeFVars_eq_mapVars (base k : Nat) (fe : FExpr) :
    closeFVars base k fe = mapVars (fun _ => bvar) (closeVar base k) 0 fe := by
  unfold closeFVars
  split
  · subst k
    have h : closeVar base 0 = fun _ => fvar := by
      funext d i
      simp [closeVar]
    rw [h, mapVars_id]
  · exact closeStep_eq_mapVars ..

private theorem abstractAt_eq_mapVars (base d : Nat) (fe : FExpr) :
    abstractAt base d fe = mapVars (fun _ => bvar) (closeVar base 1) d fe := by
  have he : abstractAtStep base = closeStep base 1 := by
    funext d fe
    simp [abstractAtStep, closeStep, le_antisymm_iff, and_comm]
  rw [abstractAt, he, closeStep_eq_mapVars]

private theorem abstractAt_closeFVars (m j : Nat) (fe : FExpr) :
    abstractAt m j (closeFVars (m + 1) j fe) = closeFVars m (j + 1) fe := by
  rw [abstractAt_eq_mapVars, closeFVars_eq_mapVars, closeFVars_eq_mapVars]
  refine mapVars_comp _ _ _ _ _ _ 0 j (by intros; simp [mapVars]) ?_ 0 fe
  intro d i
  simp only [Nat.zero_add, closeVar]
  split <;> rw [mapVars] <;> grind [closeVar]

private theorem abstractAt_mkPiClosed (m j : Nat) (ty : FExpr) (ds : List FExpr) :
    abstractAt m j (mkPiClosed (m + 1) ty j ds) = mkPiClosed m ty (j + 1) ds := by
  induction ds generalizing j with
  | nil => exact abstractAt_closeFVars ..
  | cons t ts ih =>
    rw [mkPiClosed, mkPiClosed, abstractAt_eq_mapVars, mapVars,
      ← abstractAt_eq_mapVars, ← abstractAt_eq_mapVars, abstractAt_closeFVars, ih]

@[csimp] theorem mkPi_eq_mkPiBatched : @mkPi = @mkPiBatched := by
  funext m ty ds
  unfold mkPiBatched
  induction ds generalizing m with
  | nil => simp [mkPi, mkPiClosed, closeFVars]
  | cons t ts ih =>
    rw [mkPi, ih, abstractAt_mkPiClosed, mkPiClosed]
    simp [closeFVars]

private def manyVar (args : Array FExpr) (d i : Nat) : FExpr :=
  if i < d then .bvar i
  else if h : i - d < args.size then args[args.size - 1 - (i - d)]
  else .bvar (i - args.size)

private theorem manyVar_bound (args : Array FExpr) (d i : Nat) (hi : i < d) :
    manyVar args d i = .bvar i := by
  simp [manyVar, hi]

private theorem manyVar_cons (a : FExpr) (as : List FExpr) (ha : a.data.looseBVarRange = 0)
    (d i : Nat) :
    mapVars (manyVar as.toArray) (fun _ => fvar) d (instVar a (as.length + d) i) =
      manyVar (a :: as).toArray d i := by
  by_cases hi : i < d
  · rw [instVar, ite_eq_left (by omega), mapVars, manyVar_bound _ _ _ hi, manyVar_bound _ _ _ hi]
  by_cases hl : i < as.length + d
  · rw [instVar, ite_eq_left hl, mapVars]
    simp only [manyVar, ite_eq_right hi, List.size_toArray, List.length_cons,
      List.getElem_toArray]
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    have h : as.length + 1 - 1 - (i - d) = as.length - 1 - (i - d) + 1 := by omega
    rw [getElem_congr_idx h, List.getElem_cons_succ]
  by_cases he : i = as.length + d
  · subst i
    rw [instVar, ite_eq_right hl, ite_eq_left rfl, mapVars_closed _ (manyVar_bound _) d
      (by simp [ClosedAt, ha, Data.maxRange])]
    simp [manyVar]
  rw [instVar, ite_eq_right hl, ite_eq_right he, mapVars]
  simp only [manyVar, List.size_toArray, List.length_cons]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hi,
    dite_eq_right (by omega)]
  exact congrArg bvar (by omega)

private theorem instManyIter_eq_mapVars (as : List FExpr)
    (h : ∀ a ∈ as, a.data.looseBVarRange = 0) (b : FExpr) :
    instManyIter as b = mapVars (manyVar as.toArray) (fun _ => fvar) 0 b := by
  unfold instManyIter
  induction as generalizing b with
  | nil =>
    have h : manyVar #[] = fun _ => bvar := by funext d i; simp [manyVar]
    rw [instManyAt, show ([] : List FExpr).toArray = #[] from rfl, h, mapVars_id]
  | cons a as ih =>
    have ⟨ha, hs⟩ := List.forall_mem_cons.mp h
    rw [instManyAt, ih hs, instAt_eq_mapVars]
    refine mapVars_comp _ _ _ _ _ _ as.length 0 ?_ (by intros; simp [mapVars]) 0 b
    intro d i
    rw [Nat.zero_add]
    exact manyVar_cons a as ha d i

private theorem instManyIter_of_closed (as : List FExpr) (b : FExpr)
    (h : b.data.looseBVarRange = 0) : instManyIter as b = b := by
  unfold instManyIter
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [instManyAt, instAt_of_closed a _ (by simp [h, Data.maxRange]), ih]

@[csimp] theorem instMany_eq_instManyShared : @instMany = @instManyShared := by
  funext as b
  unfold instMany instManyShared
  split
  · exact instManyIter_of_closed as b (eq_of_beq ‹_›)
  split
  · rfl
  dsimp only
  split
  · rename_i h
    obtain rfl : as = [] := by simpa using h
    rfl
  split
  · rename_i h
    have hs : ∀ a ∈ as, a.data.looseBVarRange = 0 := by
      simpa [← Array.all_toList] using h
    rw [instManyIter_eq_mapVars as hs]
    symm
    exact replace_bound _ _ (manyVar_bound _) (by intro d x; cases x <;> rfl) 0 b
  · rfl

def instManyRev (rev : List FExpr) (b : FExpr) : FExpr :=
  instMany rev.reverse b

theorem instManyRev_cons_forallE (rev : List FExpr) (a t b : FExpr) :
    instManyRev rev (.forallE t b) =
        .forallE (instManyRev rev t) (instManyAt 1 b rev.reverse) ∧
      instAt a 0 (instManyAt 1 b rev.reverse) = instManyRev (a :: rev) b := by
  refine ⟨instManyAt_forallE 0 rev.reverse t b, ?_⟩
  rw [instManyRev, List.reverse_cons]
  exact instAt_instManyAt 0 rev.reverse a b

theorem instManyRev_letE (rev : List FExpr) (t v b : FExpr) :
    instManyRev rev (.letE t v b) =
        .letE (instManyRev rev t) (instManyRev rev v) (instManyAt 1 b rev.reverse) ∧
      instAt (instManyRev rev v) 0 (instManyAt 1 b rev.reverse) =
        instManyRev (instManyRev rev v :: rev) b := by
  refine ⟨instManyAt_letE 0 rev.reverse t v b, ?_⟩
  rw [instManyRev, instManyRev, List.reverse_cons]
  exact instAt_instManyAt 0 rev.reverse _ b

inductive LamBody : Nat → FExpr → FExpr → Prop where
  | zero {b : FExpr} :
    LamBody 0 b b
  | succ {m : Nat} {t f b : FExpr} :
    LamBody m f b →
    LamBody (m + 1) (.lam t f) b

theorem LamBody.instAt {m : Nat} {f b : FExpr} (a : FExpr) (d : Nat) :
    LamBody m f b →
    LamBody m (FExpr.instAt a d f) (FExpr.instAt a (d + m) b) := by
  intro h
  induction h generalizing d with
  | zero => exact .zero
  | @succ m _ _ _ _ ih =>
    rw [instAt_lam]
    have := ih (d + 1)
    rw [show d + 1 + m = d + (m + 1) by omega] at this
    exact .succ this

def instFVarsStep (args : Array FExpr) (_ : Unit) (fe : FExpr) : Option FExpr :=
  match fe with
  | .bvar _ => some fe
  | .fvar i => some (args[i]?.getD fe)
  | _ => none

@[inline] def instFVarsPre (args : Array FExpr) (_ : Nat) (fe : FExpr) : Option FExpr :=
  if fe.fvarRange = 0 then some fe else instFVarsStep args () fe

def instFVarsShared (args : Array FExpr) (fe : FExpr) : FExpr :=
  replace (instFVarsPre args) 0 fe

@[reducible]
def instFVars (args : Array FExpr) (fe : FExpr) : FExpr :=
  rewrite id (instFVarsStep args) id () fe

def instFVarsOpen (args : Array FExpr) (fe : FExpr) : FExpr :=
  replace (fun off e =>
    if e.fvarRange = 0 then some e
    else match e with
      | .fvar i => some ((args[i]?.map (wkN off)).getD e)
      | _ => none) 0 fe

@[csimp] theorem instFVars_eq_instFVarsShared : @instFVars = @instFVarsShared := by
  funext args fe
  let fv := fun (_ i : Nat) => args[i]?.getD (.fvar i)
  refine Eq.trans (b := mapVars (fun _ => bvar) fv 0 fe) ?_ ?_
  · refine rewrite_eq_mapVars id (instFVarsStep args) (fun _ => ()) _ _ (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ 0 fe
    intro d e r h
    cases e <;> simp [instFVarsStep] at h <;> subst r <;> simp [mapVars]
  · symm
    refine rewrite_eq_mapVars Nat.succ (instFVarsPre args) id _ _ (fun _ => rfl)
      (by intros; simp [instFVarsPre]) ?_ ?_ 0 fe
    · intro d i
      simp [instFVarsPre, instFVarsStep, fv]
    · intro d e r h
      rw [instFVarsPre] at h
      split at h
      · rename_i hc
        cases h
        exact mapVars_fvarRange fv 0 (by simp) d (by omega)
      · cases e <;> simp [instFVarsStep] at h <;> subst r <;> simp [mapVars, fv]

def apps (f : FExpr) (args : Array FExpr) : FExpr :=
  Fin.foldl args.size (fun e i => .app e args[i]) f

def fvars (n k : Nat) : Array FExpr :=
  Array.ofFn fun i : Fin k => .fvar (n + i.val)

def teleAux (binder : FExpr → FExpr → FExpr) (n : Nat) (tys : Array FExpr) :
    (j : Nat) → j ≤ tys.size → FExpr → FExpr
  | 0 => fun _ body => body
  | j + 1 => fun h body =>
    teleAux binder n tys j (by omega) (binder tys[j] (abstractAt (n + j) 0 body))

def piTele (n : Nat) (tys : Array FExpr) (body : FExpr) : FExpr :=
  teleAux .forallE n tys tys.size le_rfl body

def lamTele (n : Nat) (tys : Array FExpr) (body : FExpr) : FExpr :=
  teleAux .lam n tys tys.size le_rfl body

theorem teleAux_push (binder : FExpr → FExpr → FExpr) (n : Nat) (tys : Array FExpr) (ft : FExpr)
    (j : Nat) (h : j ≤ tys.size) (body : FExpr) :
    teleAux binder n (tys.push ft) j (by simp; omega) body = teleAux binder n tys j h body := by
  induction j generalizing body with
  | zero => rfl
  | succ j ih =>
    simp only [teleAux]
    rw [Array.getElem_push_lt (show j < tys.size by omega)]
    exact ih (by omega) _

@[simp] theorem size_fvars (n k : Nat) : (fvars n k).size = k := by
  simp [fvars]

@[simp] theorem getElem_fvars (n k i : Nat) (h : i < (fvars n k).size) :
    (fvars n k)[i] = .fvar (n + i) := by
  simp [fvars]

def peelLams : (max : Nat) → (f : FExpr) → (m : Nat) × {b : FExpr // LamBody m f b ∧ m ≤ max}
  | max + 1, .lam _ f =>
    let ⟨m, b, h⟩ := peelLams max f
    ⟨m + 1, b, .succ h.1, by omega⟩
  | _, f => ⟨0, f, .zero, Nat.zero_le _⟩

def spineAux (acc : List FExpr) : FExpr → FExpr × List FExpr
  | .app f a => spineAux (a :: acc) f
  | f => (f, acc)

theorem appList_spineAux (e : FExpr) (acc : List FExpr) :
    appList (spineAux acc e).1 (spineAux acc e).2 = appList e acc := by
  fun_induction spineAux acc e with
  | case1 f a acc ih => exact ih
  | case2 f acc _ => rfl

def spine (e : FExpr) : {p : FExpr × List FExpr // appList p.1 p.2 = e} :=
  ⟨spineAux [] e, appList_spineAux e []⟩

def appHead : FExpr → FExpr
  | .app f _ => appHead f
  | fe => fe

theorem appList_appHead (e : FExpr) (acc : List FExpr) :
    appList e.appHead (spineAux acc e).2 = appList e acc := by
  fun_induction spineAux acc e with
  | case1 f a acc ih => exact ih
  | case2 f acc h => cases f <;> simp_all [appHead]

def appArity : FExpr → Nat
  | .app f _ => appArity f + 1
  | _ => 0

end FExpr

end Metalean.Checker.UnsafeFast

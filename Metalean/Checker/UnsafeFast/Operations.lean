/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.FExpr

meta import Lean.Elab.Term

@[expose] public section

namespace Metalean.Checker.UnsafeFast

namespace FExpr

open Lean Elab Term Parser.Term in
set_option hygiene false in
local elab "map_fexpr " fe:ident " using " mode:ident : term <= expected => do
  let shared := mode.getId == `replace
  let inst := mode.getId == `instL
  let mut alts := #[]
  for name in (← getConstInfoInduct ``FExpr).ctors do
    let ctor := mkIdent name
    let mut args : Array Term := #[]
    let mut mapped : Array Term := #[]
    let mut binds : Array (Ident × Term) := #[]
    let mut same ← `(true)
    for (n, ty, binder) in ← fields name do
      let x := mkIdent n
      args := args.push x
      let arr := ty.isAppOf ``Array
      let elem := if arr then ty.appArg! else ty
      if elem.isConstOf ``FExpr then
        if shared then
          let y := mkIdent (n.appendAfter "'")
          let k ← if binder then `(off + 1) else `(off)
          binds :=
            binds.push (y, ← if arr then `(replaceArray pre $k $x) else `(replaceCached pre $k $x))
          same ← `($same && ptrAddrUnsafe $x == ptrAddrUnsafe $y)
          mapped := mapped.push y
        else if inst then
          mapped :=
            mapped.push (← if arr then `((← instLArray us $x)) else `((← instLCached us $x)))
        else
          let k ← if binder then `(under d) else `(d)
          let f ← `(rewrite under pre level $k)
          mapped := mapped.push (← if arr then `(Array.map $f $x) else `($f $x))
      else if arr && elem.isAppOf ``Prod then
        if shared then
          let y := mkIdent (n.appendAfter "'")
          binds := binds.push (y, ← `(replaceScopes pre off $x))
          same ← `($same && ptrAddrUnsafe $x == ptrAddrUnsafe $y)
          mapped := mapped.push y
        else if inst then
          mapped := mapped.push (← `((← instLScopes us $x)))
        else
          mapped := mapped.push (← `(Array.map (fun a => (a.1,
            rewrite under pre level (under^[a.1] d) a.2)) $x))
      else if elem.isConstOf ``FLevel && !shared then
        mapped := mapped.push (← if inst then `($x{us}) else if arr then
          `(Array.map level $x) else `(level $x))
      else
        mapped := mapped.push x
    let mut rhs ← `($ctor $mapped*)
    if shared then
      rhs ← if binds.isEmpty then `(pure $fe) else `(if $same then pure $fe else pure $rhs)
      for (y, v) in binds.reverse do
        rhs ← `(do let $y ← ($v); ($rhs))
    else if inst then
      rhs ← if args == mapped then `(pure $fe) else `(do pure $rhs)
    alts := alts.push (← `(matchAltExpr| | $ctor $args* => $rhs))
  elabTerm (← `(match $fe:ident with $alts:matchAlt*)) expected

abbrev ReplaceM (ω : Type) := StateRefT (Std.HashMap (USize × Nat) FExpr) (ST ω)

variable {ω : Type}

mutual

@[specialize] unsafe def replaceCached (pre : Nat → FExpr → Option FExpr) (off :
    Nat) (fe : @& FExpr) :
    ReplaceM ω FExpr := do
  if let some r := pre off fe then return r
  if fe.data.approxDepth ≤ 3 || isExclusiveUnsafe fe then
    return ← replaceCoreShared pre off fe
  let key := (ptrAddrUnsafe fe, off)
  if let some r := (← get).get? key then return r
  let r ← replaceCoreShared pre off fe
  modify (·.insert key r)
  return r

@[specialize] unsafe def replaceArray (pre : Nat → FExpr → Option FExpr) (off :
    Nat) (xs : @& Array FExpr) :
    ReplaceM ω (Array FExpr) :=
  xs.mapMonoM (replaceCached pre off)

@[specialize] unsafe def replaceScopes (pre : Nat → FExpr → Option FExpr) (off : Nat)
    (xs : @& Array (Nat × FExpr)) : ReplaceM ω (Array (Nat × FExpr)) :=
  xs.mapMonoM fun p => do
    let y ← replaceCached pre (off + p.1) p.2
    return if ptrAddrUnsafe p.2 == ptrAddrUnsafe y then p else (p.1, y)

@[specialize] unsafe def replaceCoreShared (pre : Nat → FExpr → Option FExpr)
    (off : Nat) (fe : @& FExpr) :
    ReplaceM ω FExpr :=
  map_fexpr fe using replace

end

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

@[specialize] unsafe def replaceShared (pre : Nat → FExpr → Option FExpr) (d : Nat) (fe : FExpr) :
    FExpr :=
  match pre d fe with
  | some r => r
  | none => runST fun _ => (replaceCoreShared pre d fe).run' ∅

@[implemented_by replaceShared]
def replace (pre : Nat → FExpr → Option FExpr) (d : Nat) (fe : FExpr) : FExpr :=
  rewrite Nat.succ pre id d fe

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

@[implemented_by openBVarsShared]
def openBVars (base : Nat) (fe : FExpr) : (k : Nat) → FExpr
  | 0 => fe
  | k + 1 => openBVars (base + 1) (instAt (.fvar base) k fe) k

def mkPiClosed (m : Nat) (ty : FExpr) (j : Nat) : List FExpr → FExpr
  | [] => closeFVars m j ty
  | d :: ds => .forallE (closeFVars m j d) (mkPiClosed m ty (j + 1) ds)

def mkPiBatched (m : Nat) (ty : FExpr) (ds : List FExpr) : FExpr :=
  mkPiClosed m ty 0 ds

@[implemented_by mkPiBatched]
def mkPi (m : Nat) (ty : FExpr) : List FExpr → FExpr
  | [] => ty
  | d :: ds => .forallE d (abstractAt m 0 (mkPi (m + 1) ty ds))

abbrev InstLM (ω : Type) := StateRefT (Std.HashMap USize FExpr) (ST ω)

mutual

unsafe def instLCached (us : Array FLevel) (fe : @& FExpr) : InstLM ω FExpr := do
  if !fe.data.hasLevelParam then return fe
  if fe.data.approxDepth == 0 || isExclusiveUnsafe fe then return ← instLCoreShared us fe
  let key := ptrAddrUnsafe fe
  if let some r := (← get).get? key then return r
  let r ← instLCoreShared us fe
  modify (·.insert key r)
  return r

unsafe def instLArray (us : Array FLevel) (xs : Array FExpr) : InstLM ω (Array FExpr) :=
  xs.mapMonoM (instLCached us)

unsafe def instLScopes (us : Array FLevel) (xs : Array (Nat × FExpr)) :
    InstLM ω (Array (Nat × FExpr)) :=
  xs.mapMonoM fun p => do
    let y ← instLCached us p.2
    return if ptrAddrUnsafe p.2 == ptrAddrUnsafe y then p else (p.1, y)

unsafe def instLCoreShared (us : Array FLevel) (fe : @& FExpr) : InstLM ω FExpr :=
  map_fexpr fe using instL

end

def identityLevels (us : Array FLevel) : Bool := Id.run do
  for u in us, i in [:us.size] do
    let .param j := u | return false
    unless i == j do return false
  return true

@[noinline] unsafe def instLTraverse (us : Array FLevel) (fe : FExpr) : FExpr :=
  runST fun _ => (instLCoreShared us fe).run' ∅

unsafe def instLShared (us : Array FLevel) (fe : FExpr) : FExpr :=
  if !fe.data.hasLevelParam || identityLevels us then fe else instLTraverse us fe

def instLStep (_ : Unit) : FExpr → Option FExpr
  | fe@(.bvar _) | fe@(.fvar _) => some fe
  | _ => none

@[implemented_by instLShared]
def instL (us : Array FLevel) (fe : FExpr) : FExpr :=
  rewrite id instLStep (·{us}) () fe

instance : InstLevel (Array FLevel) FExpr FExpr := ⟨FExpr.instL⟩

@[simp] theorem instL_empty (fe : FExpr) : fe{(#[] : Array FLevel)} = fe := by
  simp only [InstLevel.inst, instL, FLevel.inst_empty]
  induction fe using (measure (α := FExpr) sizeOf).wf.induction with
  | h fe ih =>
    have hi (x : FExpr) (hx : sizeOf x < sizeOf fe) :
        rewrite id instLStep (fun l => l) () x = x := ih x hx
    have hm {xs : Array FExpr} (hx : sizeOf xs ≤ sizeOf fe) :
        xs.map (rewrite id instLStep (fun l => l) ()) = xs :=
      (Array.map_congr_left (g := id) fun x h =>
        hi x ((Array.sizeOf_lt_of_mem h).trans_le hx)).trans (Array.map_id xs)
    have hs {xs : Array (Nat × FExpr)} (hx : sizeOf xs ≤ sizeOf fe) :
        xs.map (fun x => (x.1, rewrite id instLStep (fun l => l) () x.2)) = xs :=
      (Array.map_congr_left (g := id) fun x h => by
        rw [hi x.2 ((sizeOf_scope_lt h).trans_le hx)]
        rfl).trans (Array.map_id xs)
    cases fe <;> rw [rewrite] <;> simp only [instLStep, rewriteCore] <;>
      simp +arith [hm, hs, hi]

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

@[implemented_by instManyShared]
def instMany (as : List FExpr) (b : FExpr) : FExpr :=
  instManyIter as b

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

@[reducible, implemented_by instFVarsShared]
def instFVars (args : Array FExpr) (fe : FExpr) : FExpr :=
  rewrite id (instFVarsStep args) id () fe

def instFVarsOpen (args : Array FExpr) (fe : FExpr) : FExpr :=
  replace (fun off e =>
    if e.fvarRange = 0 then some e
    else match e with
      | .fvar i => some ((args[i]?.map (wkN off)).getD e)
      | _ => none) 0 fe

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

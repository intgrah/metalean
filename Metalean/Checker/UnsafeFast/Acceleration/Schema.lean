/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Meta.Tactic.Simp
public import Lean.Meta.Tactic.Simp
public import Metalean.Checker.Acceleration.Presentation
public import Metalean.Checker.UnsafeFast.Acceleration.Check
public import Metalean.Checker.UnsafeFast.CheckInductive

public meta section

/-- FExpr builders unfolded by `fexpr_simp` -/
register_simp_attr fexpr_unfold

end

@[expose] public section

namespace Metalean.Checker.UnsafeFast

section

variable {ζ : Sigs} {E : Env ζ}

theorem FEq.trans {a b c t : FExpr} :
    FEq E a b t →
    FEq E b c t →
    FEq E a c t := by
  intro ⟨hda, hdb, hdt, d₁⟩ ⟨hdb', hdc, hdt', d₂⟩
  obtain rfl := hdb'.unique hdb
  obtain rfl := hdt'.unique hdt
  exact ⟨hda, hdc, hdt', d₁.trans d₂⟩

theorem FEq.conv {a b t t' : FExpr} {l : FLevel} :
    FEq E a b t →
    FEq E t t' (.sort l) →
    FEq E a b t' := by
  intro ⟨hda, hdb, hdt, d⟩ ⟨hdt₁, hdt', .sort _, dt⟩
  obtain rfl := hdt₁.unique hdt
  exact ⟨hda, hdb, hdt', .defeqDF dt d⟩

theorem FEq.symm {a b t : FExpr} :
    FEq E a b t →
    FEq E b a t := by
  intro ⟨hda, hdb, hdt, d⟩
  exact ⟨hdb, hda, hdt, d.symm⟩

private theorem FExpr.Denotes.instFVars_eq {n k : Nat} {fe : FExpr} {e : Expr ζ 0 n}
    (args : Array FExpr) :
    FExpr.Denotes E k fe e →
    n = k →
    fe.instFVars args = fe := by
  have hcore {a : FExpr} (ha : FExpr.instFVarsStep args () a = none) :
      a.instFVars args = FExpr.rewriteCore id (FExpr.instFVarsStep args) id () a := by
    simp [FExpr.instFVars, FExpr.rewrite, ha]
  have hfold : FExpr.rewrite id (FExpr.instFVarsStep args) id () = FExpr.instFVars args := rfl
  have hiter (k : Nat) : (id : Unit → Unit)^[k] () = () := Subsingleton.elim _ _
  have hmap {α : Type} {xs : Array α} {m : Nat} (f : α → α) (hs : xs.size = m)
      (hx : ∀ i : Fin m, f (xs[i.val]'(hs.symm ▸ i.isLt)) = xs[i.val]'(hs.symm ▸ i.isLt)) :
      xs.map f = xs := by
    apply Array.ext (by simp)
    intro i _ hi
    simpa using hx ⟨i, hs ▸ hi⟩
  have hargs {xs : Array FExpr} {m : Nat} (hs : xs.size = m)
      (hx : ∀ i : Fin m, (xs[i.val]'(hs.symm ▸ i.isLt)).instFVars args =
        xs[i.val]'(hs.symm ▸ i.isLt)) :
      xs.map (FExpr.instFVars args) = xs :=
    hmap _ hs hx
  have hscopes {xs : Array (Nat × FExpr)} {m : Nat} (hs : xs.size = m)
      (hx : ∀ i : Fin m, (xs[i.val]'(hs.symm ▸ i.isLt)).2.instFVars args =
        (xs[i.val]'(hs.symm ▸ i.isLt)).2) :
      xs.map (fun x => (x.1, x.2.instFVars args)) = xs :=
    hmap _ hs fun i => Prod.ext rfl (hx i)
  intro hd
  induction hd with
  | bvar => simp [FExpr.instFVars, FExpr.rewrite, FExpr.instFVarsStep]
  | fvar hi => intro hn; omega
  | ind _ hps has his _ _ _ _ _ _ _ ihps ihas ihis =>
    intro hn
    rw [hcore rfl]
    simp [FExpr.rewriteCore, hfold, hiter, hargs hps (fun i => ihps i hn),
      hscopes has (fun i => ihas i (congrArg (· + _) hn)), hargs his (fun i => ihis i hn)]
  | ctor _ hps has hfs hrs _ _ _ _ _ _ _ _ _ ihps ihas ihfs ihrs =>
    intro hn
    rw [hcore rfl]
    simp [FExpr.rewriteCore, hfold, hiter, hargs hps (fun i => ihps i hn),
      hscopes has (fun i => ihas i (congrArg (· + _) hn)),
      hargs hfs (fun i => ihfs i hn), hargs hrs (fun i => ihrs i hn)]
  | recr _ hps has _ hpreds hsecs his _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    intro hn
    rw [hcore rfl]
    simp [FExpr.rewriteCore, hfold, hiter, hargs hps (fun i => ihps i hn),
      hscopes has (fun i => ihas i (congrArg (· + _) hn)),
      hscopes hpreds (fun i => ihpreds i (congrArg (· + _ + 1) hn)),
      hscopes hsecs (fun i => ihsecs i (congrArg (· + _ + 1) hn)),
      hargs rfl (fun i => ihms i hn), hargs rfl (fun i => ihmins i hn),
      hargs his (fun i => ihis i hn), ihmaj hn]
  | lam _ _ iht ihb | forallE _ _ iht ihb =>
    intro hn
    rw [hcore rfl]
    simp [FExpr.rewriteCore, iht hn, ihb (congrArg (· + 1) hn)]
  | letE _ _ _ iht ihv ihb =>
    intro hn
    rw [hcore rfl]
    simp [FExpr.rewriteCore, iht hn, ihv hn, ihb (congrArg (· + 1) hn)]
  | sort | const | quot | quotMk | quotLift | quotInd | proj | app | natLit |
      strLit | byteArrayLit =>
    intro hn
    rw [hcore rfl]
    simp_all [FExpr.rewriteCore]

theorem FEq.instFVars {e e' t : FExpr}
    (h : FEq E e e' t) (args : Array FExpr) : e.instFVars args = e := by
  have ⟨hd, _, _, _⟩ := h
  exact hd.instFVars_eq args rfl

end

structure Schema where
  ctx : FCtx
  ty : FExpr
  lhs : FExpr
  rhs : FExpr

declare_syntax_cat schemaBinder

syntax "(" ident " : " term ")" : schemaBinder
syntax "schema% " schemaBinder* " ⊢ " term:51 " ≡ " term:51 " : " term : term
syntax "schema% " schemaBinder* " ⊢ " term:51 " : " term : term

macro_rules
  | `(schema% $bs:schemaBinder* ⊢ $lhs ≡ $rhs : $ty) => do
    let mut names : Array (Lean.TSyntax `ident) := #[]
    let mut tys : Array Lean.Term := #[]
    for b in bs do
      match b with
      | `(schemaBinder| ($x:ident : $t)) =>
        names := names.push x
        tys := tys.push t
      | _ => Lean.Macro.throwUnsupported
    let mut ctx ← `((#[] : FCtx))
    for t in tys do
      ctx ← `(($ctx).push $t)
    let mut body ← `(({ ctx := $ctx, ty := $ty, lhs := $lhs, rhs := $rhs } : Schema))
    for i in (List.range names.size).reverse do
      body ← `(let $(names[i]!) : FExpr := .fvar $(Lean.quote i); $body)
    return body
  | `(schema% $bs:schemaBinder* ⊢ $e : $ty) => `(schema% $bs:schemaBinder* ⊢ $e ≡ $e : $ty)

def Schema.Spec (F : FEnv) (s : Schema) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  E ⊢ ok →
  ∃ (Γ : Ctx ζ 0 0 s.ctx.size) (a b t : Expr ζ 0 s.ctx.size),
    Sem F s.ctx E Γ ∧ FExpr.Denotes E 0 s.lhs a ∧ FExpr.Denotes E 0 s.rhs b ∧
    FExpr.Denotes E 0 s.ty t ∧ Acceleration.Rule E Γ a b t

def Schema.check (F : FEnv) (hints : PArray Export.Hints) (s : Schema) (accel : Accel F := {}) :
    OptionT BaseIO (PLift (s.Spec F)) := do
  let hctx ← Fin.sequenceM fun j : Fin s.ctx.size => FExpr.wf F 0 (0 + j.val) 0 s.ctx[j]
  let ⟨htele⟩ ← (checkTele F 0 hints accel #[] (fun _ => True) (fun _ => true)
    (fun _ _ => trivial) s.ctx).eval
  let ⟨ht⟩ ← FExpr.wf F 0 s.ctx.size 0 s.ty
  let ⟨hl⟩ ← FExpr.wf F 0 s.ctx.size 0 s.lhs
  let ⟨hr⟩ ← FExpr.wf F 0 s.ctx.size 0 s.rhs
  let ⟨hd⟩ ← (isDefEqAt F 0 hints accel s.ctx s.ty s.lhs s.rhs).eval
  pure ⟨fun {ζ E} hF hE => by
    have ⟨Γ, hΓ⟩ := TeleWF.of (ts := s.ctx) hctx.down hF (Nat.zero_add _)
    have hnil := Sem.nil (ℓ := 0) hF hE
    have hS : Sem F s.ctx E Γ := by simpa using hnil.append hΓ (htele hnil hΓ)
    have ⟨_, htd⟩ := ht hF
    have ⟨_, hld⟩ := hl hF
    have ⟨_, hrd⟩ := hr hF
    exact ⟨_, _, _, _, hS, hld, hrd, htd, hS.ctxWF, hd hS htd hld hrd⟩⟩

variable {F : FEnv}

theorem Schema.Spec.rule {s : Schema} (h : s.Spec F) {ζ : Sigs} {E : Env ζ}
    (hF : FEnv.Denotes F E) (hE : E ⊢ ok)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}
    (hΓ : FCtx.Denotes E s.ctx Γ) (ha : FExpr.Denotes E 0 s.lhs a)
    (hb : FExpr.Denotes E 0 s.rhs b) (ht : FExpr.Denotes E 0 s.ty t) :
    Acceleration.Rule E Γ a b t := by
  obtain rfl : s.ctx.size = n := by simpa using hΓ.size
  have ⟨_, _, _, _, hS, h₁, h₂, h₃, d⟩ := h hF hE
  exact hS.ctx.unique hΓ ▸ h₁.unique ha ▸ h₂.unique hb ▸ h₃.unique ht ▸ d

structure Model (F : FEnv) where
  {ζ : Sigs}
  env : Env ζ
  denotes : FEnv.Denotes F env
  wf : env ⊢ ok

def Model.head {p : Nat} {sig : Sig}
    (h : ∃ fe, F[p]? = some fe ∧ fe.sig = sig) (w : Model F) : Head w.ζ sig :=
  ⟨p, by
    have ⟨_, h₁, h₂⟩ := h
    have ⟨η, he⟩ := w.denotes.lookup h₁ h₂
    exact Sigs.position_of_lookup he ▸ η.valid⟩

def presentation (F : FEnv) : Acceleration.Presentation 0 where
  Model := Model F
  sigs := Model.ζ
  env := Model.env
  Term _ := FExpr
  Context _ := FCtx
  Denotes w _ t e := FExpr.Denotes w.env 0 t e
  Interprets w _ G Γ := FCtx.Denotes w.env G Γ

def modelSyntax (F : FEnv) : (presentation F).Syntax where
  nil := ⟨#[], fun _ => .nil⟩
  snoc G a := ⟨Array.push G.val a.val, fun w => .snoc (G.property w) (a.property w)⟩
  var i := ⟨FExpr.fvar i.val, fun _ => .fvar i.isLt⟩
  app g a := ⟨FExpr.app g.val a.val, fun w => .app (g.property w) (a.property w)⟩

def modelDef {pos : Nat} (h : ∃ t v, F[pos]? = some (.def 0 t v)) :
    (presentation F).Definition where
  head := Model.head (F := F) (p := pos) (sig := .const .def 0) (by
    have ⟨_, _, hd⟩ := h
    exact ⟨_, hd, rfl⟩)
  code := ⟨FExpr.const pos #[], fun _ => FExpr.Denotes.const₀ (by apply Sigs.At.lookup)⟩

def modelCheck (F : FEnv) (hints : PArray Export.Hints) :
    (presentation F).Check (OptionT BaseIO) := fun G _ x y t => do
  let ⟨h⟩ ← Schema.check F hints ⟨G.val, t.val, x.val, y.val⟩
  pure ⟨fun w => h.rule w.denotes w.wf (G.property w) (x.property w) (y.property w) (t.property w)⟩

theorem Schema.Spec.inst {s : Schema} (h : s.Spec F) {ζ : Sigs} {E : Env ζ}
    (hF : FEnv.Denotes F E) (hE : E ⊢ ok)
    {as bs : Array FExpr} (has : as.size = s.ctx.size) (hbs : bs.size = s.ctx.size)
    (hargs : ∀ i (hi : i < s.ctx.size),
      FEq E (as[i]'(has ▸ hi)) (bs[i]'(hbs ▸ hi)) (s.ctx[i].instFVars as)) :
    FEq E (s.lhs.instFVars as) (s.rhs.instFVars bs) (s.ty.instFVars as) := by
  have ⟨Γ, _, _, _, hS, he₁, he₂, ht, d⟩ := h hF hE
  have ⟨σ₁, h₁⟩ := Fin.exists_forall fun i : Fin s.ctx.size => (hargs i i.isLt).at (ℓ := 0) .nil
  have ⟨σ₂, hd⟩ := Fin.exists_forall h₁
  have hA : ArgsDenote E as σ₁ := ⟨has, fun i => (hd i).elim fun _ h => h.1⟩
  have hB : ArgsDenote E bs σ₂ := ⟨hbs, fun i => (hd i).elim fun _ h => h.2.1⟩
  have hσ : E[.nil] ⊢ σ₁ ≡ σ₂ ⊣ Γ := fun v => by
    have ⟨_, _, _, hτ, d⟩ := hd v
    rw [← hτ.unique ((hS.ctx.get v.val v.isLt).instFVars hA)]
    exact d
  exact ⟨he₁.instFVars hA, he₂.instFVars hB, ht.instFVars hA, d.inst hσ⟩

theorem Schema.Spec.closed {ty lhs rhs : FExpr} (h : Schema.Spec F ⟨#[], ty, lhs, rhs⟩)
    {ζ : Sigs} {E : Env ζ} (hF : FEnv.Denotes F E) (hE : E ⊢ ok) :
    FEq E lhs rhs ty := by
  have ⟨Γ, _, _, _, _, ha, hb, ht, d⟩ := h hF hE
  cases Γ
  exact ⟨ha, hb, ht, d.defeq⟩

end Metalean.Checker.UnsafeFast

/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Telescope
public import Metalean.SetSemantics.Inductive.Universe
public import Metalean.SetSemantics.Inductive.Motive
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Syntax.Substitution

/-! # Semantic models for constructors -/

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {nfields arity bound bound₁ level : Nat}
  {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  {s s₁ : Fin ι.nsorts} {csig : CtorSig ι.nsorts} {ctor : Ctor ζ₁ ι s csig}
  {recFd : RecField ζ₁ ι nfields arity s₁}
  {Γ : Ctx ζ₁ 0 0 (ι.nparams + nfields)}

namespace RecField

noncomputable abbrev code (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (ls : Fin ι.nlevels → Level 0)
    (Γ : Ctx ζ₁ 0 0 (ι.nparams + nfields)) (recFd : RecField ζ₁ ι nfields arity s₁) :
    CtorRecCode (ι.nparams + nfields) where
  arity := arity
  tele := Ctx.interpret ε₁ ![] Γ recFd.tele{ls}
  index γ := sortKey s₁.val (encode (ε₁[γ]⟦recFd.indices{ls} ·⟧))

theorem instantiatedIndices_denote
    (recFd : RecField ζ₁ ι nfields arity s₁)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
    {n : Nat} {σ : Subst ζ₂ 0 (ι.nparams + nfields) n}
    {γ : Slots n} {δ : Slots (ι.nparams + nfields)}
    (hσ : (ε₂[γ]⟦σ ·⟧) = δ) (values : Slots arity) (i : Fin (ι.nindices s₁)) :
    ε₂[Fin.append γ values]⟦(recFd.map pre.sigs).instantiatedIndices ls σ i⟧ =
      ε₁[Fin.append δ values]⟦(recFd.indices i){ls}⟧ := by
  rw [instantiatedIndices, Expr.denote_substLiftN_append, hσ]
  simp only [RecField.map]
  rw [← Expr.map_instL]
  exact Expr.denote_map pre.sigs hatoms _ _

theorem type_denotes
    (recFd : RecField ζ₁ ι nfields arity s₁)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
    {n : Nat} {σ : Subst ζ₂ 0 (ι.nparams + nfields) n}
    {block : Dom ι.nparams}
    (γ : Slots n) (δ : Slots (ι.nparams + nfields))
    (hδ : ε₁[![]] ⊨ δ : Γ)
    (hσ : (ε₂[γ]⟦σ ·⟧) = δ)
    (hsort : ∀ vps vis, ε₂ (.ind η s₁ ls vps vis) =
      propSet level (fibreOp (block vps) (sortKey s₁.val (encode vis)))) :
    ε₂[γ]⟦(recFd.map pre.sigs).instantiatedType η ls
        (fun param => σ (param.castAdd nfields)) σ⟧ =
      typedRecFieldSet (code ε₁ ls Γ recFd).tele (code ε₁ ls Γ recFd).index
        (block fun p => δ (p.castAdd nfields)) level δ := by
  refine (Realizes.mapInst (Realizes.interpret Γ recFd.tele{ls}) pre hatoms).denotes_fold_subst
    Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
    σ γ δ hδ hσ (e := .ind η s₁ ls (fun p => (σ (p.castAdd nfields)).wkN arity)
      ((recFd.map pre.sigs).instantiatedIndices ls σ)) ?_
  intro values _
  simp only [Expr.denote, Expr.denote_wkN, Fin.append_left, hsort,
    recFd.instantiatedIndices_denote pre hatoms hσ, ← hσ]
  rfl

theorem recMap_mem_ihType
    (recFd : RecField ζ₁ ι nfields arity s₁)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
    {n : Nat} {σ : Subst ζ₂ 0 (ι.nparams + nfields) n}
    {ms : Fin ι.nsorts → Expr ζ₂ 0 n}
    {e : Expr ζ₂ 0 n} {raw children : ZFSet} {run : ZFSet → ZFSet}
    (γ : Slots n) (δ : Slots (ι.nparams + nfields))
    (hδ : ε₁[![]] ⊨ δ : Γ)
    (hσ : (ε₂[γ]⟦σ ·⟧) = δ)
    (he : ε₂[γ]⟦e⟧ = propVal level raw)
    (hraw : raw ∈ recFieldSet (code ε₁ ls Γ recFd).tele (code ε₁ ls Γ recFd).index children δ)
    (hrun : ∀ x ∈ children, run x ∈ bundleMotive level ι.nindices (ε₂[γ]⟦ms ·⟧) x) :
    recMap (code ε₁ ls Γ recFd).tele (code ε₁ ls Γ recFd).index run δ raw ∈
      ε₂[γ]⟦(recFd.map pre.sigs).ihType ls ms σ e⟧ := by
  let motive := bundleMotive level ι.nindices (ε₂[γ]⟦ms ·⟧)
  let Δ := (code ε₁ ls Γ recFd).tele
  have hden := (Realizes.mapInst (Realizes.interpret Γ recFd.tele{ls}) pre hatoms).denotes_fold_subst
    Expr.forallE Aczel.pi (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.pi_congr h)
    σ γ δ hδ hσ
    (e := Inductive.motiveResult ((ms s₁).wkN arity)
      ((recFd.map pre.sigs).instantiatedIndices ls σ) (e.applyBound arity))
    (leaf := fun final => motive (pair ((code ε₁ ls Γ recFd).index final)
      (SemTele.app Δ final raw)))
    (fun values _ => by
      have his := recFd.instantiatedIndices_denote (ls := ls) pre hatoms hσ values
      have hv : SemTele.app Δ (Fin.append δ values) ε₂[γ]⟦e⟧ =
          propVal level (SemTele.app Δ (Fin.append δ values) raw) := by
        rw [he]
        cases level <;> simp [SemTele.app_empty]
      simp only [SemTele.app_eq_apps, Fin.append_right] at hv
      simp [Inductive.motiveResult, Expr.denote, his, -Expr.denote_instL,
        motive, code, SemTele.app_eq_apps, bundleMotive_apply, hv])
  simp only [RecField.ihType, Ctx.pi, instantiatedTelescope, RecField.map] at hden ⊢
  rw [hden]
  exact Reachable.lam_mem_pi (reach := (· = δ))
    (fun _ hf => hrun _ (mem_fibre.mp (Reachable.app_mem hf hraw))) δ rfl

end RecField

theorem RecFieldWF.index_mem
    (hdecl : SemDecls E₁ ε₁ ![]) (hrule : SemDeclRules E₁ ε₁ ![]) (hE : EnvWF E₁)
    {Θ : Ctx ζ₁ ι.nlevels 0 (ι.nparams + nfields)}
    (hfield : RecFieldWF E₁ I Θ recFd)
    (γ : Slots (ι.nparams + nfields + arity))
    (hγ : ε₁[![]] ⊨ γ : (Θ{ls} ++ recFd.tele{ls})) (i : Fin (ι.nindices s₁)) :
    ε₁[γ]⟦(recFd.indices i){ls}⟧ ∈ ε₁[γ]⟦I.indexType ls s₁
      (fun param => .var ⟨param.val, by omega⟩) recFd.indices{ls} i⟧ :=
  (soundness hdecl hrule hE (hfield.recursiveIndex i) γ hγ).mem

theorem Inductive.indexValuesReachable {m : Nat}
    {reach : Slots ι.nparams → Prop}
    {indicesSem : SemTele ι.nparams (ι.nparams + ι.nindices s)}
    (his : Realizes ε₁ ![] reach (I.indices s){ls} indicesSem)
    (ps : Fin ι.nparams → Expr ζ₁ 0 m) (is : Fin (ι.nindices s) → Expr ζ₁ 0 m) (γ : Slots m)
    (hps : reach (ε₁[γ]⟦ps ·⟧))
    (interp : ∀ index, ε₁[γ] ⊨ is index ≡ is index : I.indexType ls s ps is index) :
    Reachable reach indicesSem
      (Fin.append (ε₁[γ]⟦ps ·⟧) (ε₁[γ]⟦is ·⟧)) := by
  apply his.reachable_subst ps is hps
  intro index
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry]
  exact (interp index).mem

end Metalean

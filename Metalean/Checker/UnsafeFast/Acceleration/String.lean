/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.ByteArray
public import Std.Sync.Mutex

@[expose] public section

namespace Metalean.Checker.UnsafeFast.StringLit

open FExpr

variable (P : StrPos) (Q : ByteArrayPos) (pos : Nat)

attribute [local fexpr_unfold] char listChar uint8 listUInt8 byteCons byteArrayMk byteArray op₁

@[fexpr_unfold] def cons (x xs : FExpr) : FExpr :=
  .ctor P.list 0 1 #[.zero] #[] #[(0, char P.char)] #[] #[op₁ P.ofNat x, xs]

@[fexpr_unfold] def bytes (xs : FExpr) : FExpr :=
  .proj pos 0 0 (op₁ P.ofList xs)

@[fexpr_unfold] def data (xs : FExpr) : FExpr :=
  .proj Q.array 0 0 (.proj Q.byteArray 0 0 (bytes P pos xs))

def prepend (bs : List UInt8) (tail : FExpr) : FExpr :=
  bs.foldr (fun b t => byteCons Q (.natLit Q.nat b.toNat) t) tail

theorem instFVars_prepend (args : Array FExpr) (bs : List UInt8) (tail : FExpr) :
    (prepend Q bs tail).instFVars args = prepend Q bs (tail.instFVars args) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold prepend at *
    fexpr_simp at ih ⊢
    exact ih

def nilType : Schema :=
  schema% ⊢ charList P [] : listChar P

def consType : Schema :=
  schema% (x : nat P.nat) (xs : listChar P) ⊢ cons P x xs : listChar P

def nilData : Schema :=
  schema% ⊢ data P Q pos (charList P []) ≡ byteNil Q : listUInt8 Q

def consData (c : Char) : Schema :=
  schema% (xs : listChar P) ⊢
    data P Q pos (cons P (.natLit P.nat c.toNat) xs) ≡
    prepend Q (String.ofList [c]).toByteArray.data.toList (data P Q pos xs) : listUInt8 Q

def mkData : Schema :=
  schema% (xs : listChar P) ⊢ bytes P pos xs ≡ byteArrayMk Q (data P Q pos xs) : byteArray Q

def mkType : Schema :=
  schema% (bs : listUInt8 Q) ⊢ byteArrayMk Q bs : byteArray Q

structure Spec (F : FEnv) (P : StrPos) (Q : ByteArrayPos) (pos : Nat) : Prop where
  nat : NatSpec F P.nat
  array : ByteArrayLit.Spec F Q
  nil : Schema.Spec F (nilType P)
  cons : Schema.Spec F (consType P)
  empty : Schema.Spec F (nilData P Q pos)
  wrap : Schema.Spec F (mkData P Q pos)
  congr : Schema.Spec F (mkType Q)

variable {P Q pos} {F : FEnv} {ζ : Sigs} {E : Env ζ}

theorem prepend_congr (h : ByteArrayLit.Spec F Q) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    (bs : List UInt8) {a b : FExpr} (he : FEq E a b (listUInt8 Q)) :
    FEq E (prepend Q bs a) (prepend Q bs b) (listUInt8 Q) := by
  induction bs with
  | nil => exact he
  | cons x xs ih =>
    have hx := FEq.natLit hF h.nat x.toNat
    apply_schema hc := h.cons using hx, ih
    exact hc

theorem Spec.encode (h : Spec F P Q pos) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    (cs : List Char) (hc : ∀ c ∈ cs, Schema.Spec F (consData P Q pos c)) :
    FEq E (charList P cs) (charList P cs) (listChar P) ∧
    FEq E (data P Q pos (charList P cs))
      (byteListExpand Q (cs.flatMap String.utf8EncodeChar)) (listUInt8 Q) := by
  induction cs with
  | nil => exact ⟨h.nil.closed hF hE, h.empty.closed hF hE⟩
  | cons c cs ih =>
    have ⟨ht, he⟩ := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hx := FEq.natLit hF h.nat c.toNat
    apply_schema ht' := h.cons using hx, ht
    have hs : Schema.Spec F (consData P Q pos c) := hc c List.mem_cons_self
    apply_schema hd := hs using ht unfolding instFVars_prepend
    simp [List.utf8Encode] at hd
    refine ⟨ht', ?_⟩
    rw [List.flatMap_cons, byteListExpand, List.foldr_append]
    exact hd.trans (prepend_congr h.array hF hE _ he)

theorem Spec.project (h : Spec F P Q pos) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    (s : String) (hc : ∀ c ∈ s.toList, Schema.Spec F (consData P Q pos c)) :
    FEq E (.proj pos 0 0 (strLitExpand P s))
      (.byteArrayLit Q s.toByteArray) (byteArray Q) := by
  have ⟨ht, he⟩ := h.encode hF hE s.toList hc
  apply_schema hm := h.wrap using ht
  apply_schema hb := h.congr using he
  have ⟨ha, hd, ht, d⟩ := hm.trans hb
  rw [← String.utf8Encode_toList]
  exact ⟨ha, h.array.compact hF hd, ht, d⟩

variable (P Q pos F) (hints : PArray Export.Hints) (accel : Accel F)

abbrev Cache := Std.DHashMap Char fun c => PLift (Schema.Spec F (consData P Q pos c))

def checkChars (cache : Std.Mutex (Cache P Q pos F)) (s : String) :
    OptionT BaseIO (PLift (∀ c ∈ s.toList, Schema.Spec F (consData P Q pos c))) :=
  OptionT.mk (cache.atomically fun ref =>
    (go s.startPos (fun _ hi => absurd hi String.Pos.not_lt_startPos) ref).run)
where
  go (i : s.Pos) (hs : ∀ j, ∀ hj : j < i,
      Schema.Spec F (consData P Q pos (j.get (String.Pos.ne_endPos_of_lt hj)))) :
      Std.AtomicT (Cache P Q pos F) (OptionT BaseIO)
        (PLift (∀ c ∈ s.toList, Schema.Spec F (consData P Q pos c))) := do
    if hi : i = s.endPos then
      return ⟨by
        intro c hc
        obtain ⟨j, hj, rfl⟩ := String.mem_toList_iff_exists_get.mp hc
        exact hs j (hi ▸ j.lt_endPos_iff.mpr hj)⟩
    else
      let c := i.get hi
      let hc ← match (← get).get? c with
        | some h => pure h
        | none => do
          let h ← (consData P Q pos c).check F hints accel
          modify (·.insert c h)
          pure h
      go (i.next hi) fun j hj => by
        by_cases h : j = i
        · subst j
          exact hc.down
        · exact hs j (String.Pos.lt_of_le_of_ne (String.Pos.lt_next_iff_le.mp hj) h)
  termination_by i

def Projection (F' : FEnv) : Prop :=
  ∀ s : String, (∀ c ∈ s.toList, Schema.Spec F (consData P Q pos c)) →
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F' E → EnvWF E →
  FEq E (.proj pos 0 0 (strLitExpand P s)) (.byteArrayLit Q s.toByteArray) (byteArray Q)

def project (cache : Std.Mutex (Cache P Q pos F)) (F' : FEnv) (ℓ : Nat) (G : FCtx)
    (h : Projection P Q pos F F') : Reduction F' ℓ G
  | .proj p 0 0 (.strLit S s) => do
    let .isTrue hp := decEq p pos | failure
    let .isTrue hS := decEq S P | failure
    let some ⟨hs⟩ ← (checkChars P Q pos F hints accel cache s).run | failure
    return ⟨.byteArrayLit Q s.toByteArray, by
      subst p S
      exact (RedSpec.frame (.proj pos 0 0) RedSpec.strLit).trans
        (.ofFEq fun {_ _} hF hE => ⟨_, h s hs hF hE⟩)⟩
  | _ => failure

def verify : OptionT BaseIO (Accel F) := do
  have h : Spec F P Q pos := ⟨(← natAt F P.nat).down, (← ByteArrayLit.check Q F hints).down,
    (← (nilType P).check F hints).down, (← (consType P).check F hints).down,
    (← (nilData P Q pos).check F hints).down, (← (mkData P Q pos).check F hints).down,
    (← (mkType Q).check F hints).down⟩
  let cache ← Std.Mutex.new (∅ : Cache P Q pos F)
  return accel.insert pos {
    Valid := Projection P Q pos F
    push := by
      intro F' fe hp s hs ζ E hF hE
      have ⟨_, _, pre, h₀⟩ := hF.pushInv rfl
      exact (hp s hs h₀ (EnvWF.comap pre hE)).map pre
    run F' h ℓ G _ := project P Q pos F hints accel cache F' ℓ G h
  } (fun s hc {_ _} hF hE => h.project hF hE s hc)

end Metalean.Checker.UnsafeFast.StringLit

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Enc
public import QLStatement.Base.Data.Enc

/-! # Every tree is read as an element

The outcome of a measurement may be any string. `Dec α` reads every tree as an element of `α`, and encodings as the
elements that they encode. -/

public section

namespace QL

open QL.BinaryTree

/-- A left inverse of the encoding. -/
class Dec (α : Type) [Enc α] where
  dec : BinaryTree → α
  dec_enc : ∀ a, dec (enc a) = a

export Dec (dec dec_enc)

attribute [simp] dec_enc

instance (priority := low) Dec.inj {α : Type} [Enc α] [Dec α] : Enc.Injective α :=
  ⟨Function.LeftInverse.injective dec_enc⟩

section
variable {α β ι : Type} [Enc α] [Enc β] [Dec α] [Dec β]

instance : Dec BinaryTree := ⟨fun v => v, fun _ => rfl⟩
instance : Dec Unit := ⟨fun _ => (), fun _ => rfl⟩
instance : Dec Bool := ⟨fun v => v ≠ nil, by decide⟩
instance : Dec (α × β) := ⟨fun v => (dec v.hd, dec v.tl), by simp⟩
instance {γ : α → Type} [∀ a, Enc (γ a)] [∀ a, Dec (γ a)] : Dec (Σ a, γ a) :=
  ⟨fun v => ⟨dec v.hd, dec v.tl⟩, fun p =>
    have key (a) (h : p.1 = a) : (⟨a, dec (enc p.2)⟩ : Σ a, γ a) = p := by subst h; rw [dec_enc]
    key _ (dec_enc _).symm⟩
instance : Dec (α ⊕ β) := ⟨fun v => if v.hd = nil then .inl (dec v.tl) else .inr (dec v.tl), by simp⟩
instance : Dec (Option α) := ⟨fun v => if v.hd = nil then none else some (dec v.tl), fun a => by cases a <;> simp⟩
instance : Dec (List α) := ⟨fun v => v.items.map dec, fun l => by induction l <;> simp_all [items]⟩
instance : Dec ℕ := ⟨fun v => (dec v : List Bool).foldr Nat.bit 0, fun n => by
  rw [show enc n = enc n.bits from rfl, dec_enc]
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]⟩
instance : Dec ℤ := ⟨fun v => bif dec v.hd then -(dec v.tl : ℕ) else (dec v.tl : ℕ), fun z => by
  rw [show enc z = enc (decide (z < 0), z.natAbs) from rfl]
  simp only [enc_mk, hd_cons, tl_cons, dec_enc, Bool.cond_decide]; omega⟩
instance : Dec ℚ :=
  ⟨fun v => mkRat (dec v.hd) (dec v.tl), fun q => by rw [show enc q = enc (q.num, q.den) from rfl]; simp⟩
instance {q : ℕ} : Dec (ZMod q) := ⟨fun v => (dec v.tl : ℤ), fun x => by
  rw [show enc x = enc (q, (x.cast : ℤ)) from rfl]; simp⟩
instance [Enumeration ι] [Enc ι] [DecidableEq ι] : Dec (ι → α) :=
  ⟨fun v i => dec (v.items.getD ((Enumeration.list : List ι).idxOf i) nil).tl, fun f => funext fun i => by
    rw [show enc f = enc ((Enumeration.list : List ι).map fun i => (i, f i)) from
      (enc_eq_list _).trans (by rw [enc_eq_list, List.map_map, List.map_map]; rfl)]
    simp [items_enc, List.idxOf_lt_length_of_mem]⟩
instance (priority := low) Dec.dpi [Enumeration ι] [Enc ι] [DecidableEq ι] {γ : ι → Type} [∀ i, Enc (γ i)]
    [∀ i, Dec (γ i)] : Dec (∀ i, γ i) :=
  ⟨fun v i => dec ((dec v : ι → BinaryTree) i), fun f => funext fun i => by
    rw [show enc f = enc fun i => enc (f i) from enc_map_congr fun _ _ => rfl, dec_enc, dec_enc]⟩
instance {κ : Type} [Enumeration ι] [Enc ι] [DecidableEq ι] [Enumeration κ] [Enc κ] [DecidableEq κ] :
    Dec (Matrix ι κ α) :=
  inferInstanceAs (Dec (ι → κ → α))

end

end QL

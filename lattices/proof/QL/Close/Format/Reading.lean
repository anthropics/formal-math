/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Formats
public import QLStatement.Base.Model.Quantum
public import QL.Close.Format.Marks
public import QL.Data.Read.Decode

/-! # Reading inputs and results

A string begins with at most one object; the output that a result spells; the size of what a program is told and
given. -/

public section

namespace QL

open Machine

section
variable {γ : Type} [Enc γ] {l : List Bool} {y : γ} {m : ℕ} {r : BitVec m}

theorem Common.prefix_of_reading (h : Common.reading l = some y) : true :: bitsOf y <+: l := by
  unfold Common.reading at h
  split at h <;> cases h
  exact Exists.choose_spec ‹_›

/-- The output that a result spells. -/
@[expose] noncomputable def Common.said (r : BitVec m) : Option γ := Common.reading (bitList r)

theorem Machine.length_markO_le {β : Type} [Enc β] (o : Option β) : (markO o).length ≤ 2 * leafCount o := by
  obtain _ | y := o
  · exact Nat.zero_le _
  · have length_prefixCode : (enc y).prefixCode.length + 1 = 2 * (enc y).size := (enc y).length_prefixCode
    simp [markO, mark, leafCount]
    omega

@[poly] theorem Poly.markO {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {o : ∀ i, Option (β i)} (h : Poly Γ o) :
    Poly Γ fun i => markO (o i) := by
  poly [Machine.markO, mark]

/-- What is told and given is not longer than the words that hold it. -/
theorem Common.sz_told_le {κ input} (h : Gives κ input y) (u : ℕ) :
    leafCount (UnaryNumber.mk u, y) + 2 ≤ 32 * (κ + u + 2) := by
  have fits : (enc y).size ≤ 32 * κ := h.begins.size_le
  change (BinaryTree.ofUnary u ⫶ enc y).size + 2 ≤ _
  simp only [BinaryTree.size_cons, BinaryTree.size_ofUnary]
  omega

/-- A bound in a size below `2^c b` as a power of `b`; constants are paid by `2^3 ≤ 3^2`. -/
theorem PBd.exists_le_base {Γ : Ctx} {n : Γ.ι → ℕ} (h : PBd Γ n) (c : ℕ := 5) :
    ∃ᵈ e : ℕ, e ≠ 0 ∧ ∀ i b, 3 ≤ b → Γ.sz i < 2 ^ c * b → n i ≤ b ^ e := by
  obtain ⟨e, h⟩ := h.exists_each fun d => 2 * ((d.1 + c * d.2) / 3 + 1) + d.2
  refine ⟨Max.max e 1, by omega, fun i b three size => ?_⟩
  obtain ⟨d, le, h⟩ := h i
  refine h.le.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (le.trans (le_max_left ..))))
  calc 2 ^ d.1 * (Γ.sz i + 1) ^ d.2 ≤ 2 ^ d.1 * (2 ^ c * b) ^ d.2 := by gcongr; omega
    _ = 2 ^ (d.1 + c * d.2) * b ^ d.2 := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    _ ≤ (2 ^ 3) ^ ((d.1 + c * d.2) / 3 + 1) * b ^ d.2 := by
      rw [← pow_mul]
      gcongr
      omega
    _ ≤ (b ^ 2) ^ ((d.1 + c * d.2) / 3 + 1) * b ^ d.2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = _ := by rw [← pow_mul, ← pow_add]

theorem Common.said_zero : said (0 : BitVec m) = (none : Option γ) :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h => Says.ne_zero (Common.prefix_of_reading h) rfl

variable [Enc.Injective γ]

theorem Common.reading_eq_some : Common.reading l = some y ↔ true :: bitsOf y <+: l := by
  refine ⟨prefix_of_reading, fun h => ?_⟩
  have spelled : ∃ y : γ, true :: bitsOf y <+: l := ⟨y, h⟩
  rw [Common.reading, dite_eq_left spelled, eq_of_marked_prefix spelled.choose_spec h]

theorem Common.said_eq_some : said r = some y ↔ Says r y := Common.reading_eq_some

open Classical in
/-- The probability that a result with the law `ν` spells `y`. -/
theorem Common.map_said_apply (ν : PMF (BitVec m)) (y : γ) :
    ν.map said (some y) = ∑' r, ν r * if Says r y then 1 else 0 := by
  simp [PMF.map_apply, ← said_eq_some, eq_comm]
  congr!

omit [Enc.Injective γ] in
theorem Common.orFailure_word {o : Option γ} (h : (markO o).length ≤ m) :
    orFailure Says (Common.word m (markO o)) o := by
  cases o
  exacts [word_nil m, prefix_bitList_word h]

theorem Common.said_word {o : Option γ} (h : (markO o).length ≤ m) : said (Common.word m (markO o)) = o := by
  cases o with
  | none => exact (congrArg said (word_nil m)).trans said_zero
  | some y => exact said_eq_some.2 (prefix_bitList_word h)

end

/-! ## Reading in polynomial time -/

/-- The object that the bits spell after a leading one, computed. -/
@[expose] def readOut {γ : Type} [Enc γ] [Dec γ] (l : List Bool) : Option γ :=
  if (true :: (enc (dec (BinaryTree.parse l.tail) : γ)).prefixCode).isPrefixOf l then
    some (dec (BinaryTree.parse l.tail)) else none

theorem readOut_eq {γ : Type} [Enc γ] [Dec γ] (l : List Bool) :
    (readOut l : Option γ) = Common.reading l := by
  unfold readOut
  split_ifs with h
  · exact (Common.reading_eq_some.2 (bitsOf_eq (α := γ) _ ▸ List.isPrefixOf_iff_prefix.1 h)).symm
  · rw [Common.reading, dite_eq_right]
    rintro ⟨y, e⟩
    obtain ⟨rest, rfl⟩ := e
    simp [bitsOf_eq, BinaryTree.parse_prefixCode_append] at h

variable {Γ : Ctx} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {l : Γ.ι → List Bool}

theorem poly_readOut (hd : PolyDec Γ γ) (hl : Poly Γ l) : Poly Γ fun i => (readOut (l i) : Option (γ i)) := by
  have object := hd.app hl.list_tail.val_parse
  have spelled := (Poly.const true).cons (Poly.val_prefixCode object.enc)
  refine ((spelled.eq (Poly.list_take_un spelled.un_length hl)).ite' object.some .none).congr fun _ => ?_
  simp only [readOut, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]

theorem Poly.reading (hd : PolyDec Γ γ) (hl : Poly Γ l) :
    Poly Γ fun i => (Common.reading (l i) : Option (γ i)) :=
  (poly_readOut hd hl).congr fun _ => readOut_eq _

end QL

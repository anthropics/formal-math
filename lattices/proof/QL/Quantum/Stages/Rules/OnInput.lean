/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Inputs
public import QL.Quantum.Stages.Rules.Family

/-! # Rows of places that hold an input -/

public section

namespace QL

variable {Y : Type} {a d c e i j n : ℕ} {l : List Bool} {F : InputTrial Y}

/-- Wires that are blank off the range of `f`. -/
theorem extend_blank_iff {ι κ : Type} {f : ι → κ} (hf : f.Injective) {u : ι → Bool} {k : κ} :
    Function.extend f u (fun _ => false) k = true ↔ ∃ i, f i = k ∧ u i = true := by
  by_cases mem : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := mem
    simp [hf.extend_apply, hf.eq_iff]
  · simpa [Function.extend_apply' _ _ _ mem] using fun i e => (mem ⟨i, e⟩).elim

open Classical in
/-- The places `a`, `a + d`, `a + 2 d`, … hold the bits `l`; all other places are blank. -/
@[expose] noncomputable def strided (a d : ℕ) (l : List Bool) (i : ℕ) : Bool :=
  decide (∃ k, i = a + d * k ∧ l.getD k false)

theorem strided_iff : strided a d l i ↔ ∃ k, i = a + d * k ∧ l.getD k false := by simp [strided]

@[simp] theorem strided_nil : strided a d [] i = false := by simp [strided]

theorem strided_zero_one : strided 0 1 l i = l.getD i false := Bool.eq_iff_iff.2 (by simp [strided_iff])

/-- The row lies on the places `c`, `c + e`, `c + 2 e`, … of another row. -/
theorem strided_within : strided (c + e * a) (e * d) l j ↔ ∃ i, j = c + e * i ∧ strided a d l i := by
  simp only [strided_iff, ← exists_and_left]
  rw [exists_comm]
  simp [mul_add, add_assoc, mul_assoc]

/-- All inputs find room on the places `a`, `a + d`, `a + 2 d`, … below `n`. -/
@[expose] def InputTrial.FitsIn (F : InputTrial Y) (a d n : ℕ) : Prop :=
  0 < d ∧ ∀ x, ∀ k < (F.bits x).length, a + d * k < n

theorem InputTrial.FitsIn.lt (h : F.FitsIn a d n) {x} (set : strided a d (F.bits x) i) : i < n := by
  obtain ⟨k, rfl, bit⟩ := strided_iff.1 set
  refine h.2 x k (by_contra fun high => ?_)
  simp [List.getElem?_eq_none (not_lt.1 high)] at bit

/-- The place `y` is seen as `z` if `V y z`: a wire is one of the old wires or a constant, among those that stay and
among those that are gone. -/
theorem InputTrial.Erased.view {Λ Λ' ι ι' κ κ' : Type} {bit : Λ → ι → Bool} {bit' : Λ' → ι' → Bool}
    {gone : Λ → κ → Bool} {gone' : Λ' → κ' → Bool} {lay lay'} (h : F.Erased bit gone lay) {V : Λ → Λ' → Prop}
    (mem : ∀ t, ∀ z ∈ lay' t, ∃ y ∈ lay t, V y z)
    (wires : ∀ j, (∃ i, ∀ y z, V y z → bit' z j = bit y i) ∨ ∀ y y' z z', V y z → V y' z' → bit' z j = bit' z' j)
    (told : ∀ j, (∃ i, ∀ y z, V y z → gone' z j = gone y i) ∨ ∀ y y' z z', V y z → V y' z' → gone' z j = gone' z' j) :
    F.Erased bit' gone' lay' := by
  refine h.imp (fun only erases => ?_) fun only => ?_
  case' refine_1 => replace only := only erases
  all_goals refine (only.sole.view (rest' := ⊤) mem (fun j => ?_) fun _ _ _ _ _ _ _ => trivial).only
  · exact (wires j).imp_right fun const y y' z z' r r' _ => const y y' z z' r r'
  · exact (told j).imp_right fun const y y' z z' r r' _ => const y y' z z' r r'

theorem Acts.applies_nil {G Λ ι : Type} {O : Acts G Λ ι} (y) :
    O.Applies (Θ := Unit) [] (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ => some y) fun _ => some y :=
  .idle fun ⟨_, _⟩ ⟨_, _⟩ _ _ _ => rfl

end QL

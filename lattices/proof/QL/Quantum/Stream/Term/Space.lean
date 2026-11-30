/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Act

/-! # The space of a circuit (P01 Definition 32.1)

The time `t` is that of the gate with the number `t`, from `0` on; the output register is measured at the time
`C.length`. -/

public section

namespace QL

namespace Circ

variable {ι : Type} [DecidableEq ι]

/-- The qubits in use at the time `t`: those of the input register; those on which a gate acts not later than `t`, and
on which a gate acts not earlier than `t` or which belong to the output register; at the end, the output register. -/
@[expose] def inUse (C : Circ ι) (inp out : Finset ι) (t : ℕ) : Finset ι :=
  inp ∪ (wires (C.take (t + 1))).toFinset ∩ ((wires (C.drop t)).toFinset ∪ out) ∪ if C.length ≤ t then out else ∅

theorem mem_inUse {C : Circ ι} {inp out : Finset ι} {t : ℕ} {w : ι} : w ∈ C.inUse inp out t ↔
    w ∈ inp ∨ w ∈ wires (C.take (t + 1)) ∧ (w ∈ wires (C.drop t) ∨ w ∈ out) ∨ C.length ≤ t ∧ w ∈ out := by
  simp [inUse, apply_ite (w ∈ ·)]

/-- The space, as in Definition 32.1, of a circuit with the input register `inp` and the output register `out`. -/
@[expose]
def space (C : Circ ι) (inp out : Finset ι) : ℕ := (Finset.range (C.length + 1)).sup fun t => (C.inUse inp out t).card

/-- Gates with times: a wire lies in `A`, or it has a number among the last `W` below the time. Then `A` and the wires
with `W` consecutive numbers are all that is in use. -/
theorem space_le_of_window {l : List (Gate ι × ℕ)} {A inp out : Finset ι} {ring : ℕ → Finset ι} {W c : ℕ}
    (times : l.Pairwise (·.2 ≤ ·.2)) (few : ∀ k, (ring k).card ≤ c)
      (apart : ∀ w k k', w ∈ ring k → w ∈ ring k' → k = k')
    (wires : ∀ p ∈ l, ∀ w ∈ p.1.wires, w ∈ A ∨ ∃ k < p.2, p.2 ≤ k + W ∧ w ∈ ring k) (registers : inp ∪ out ⊆ A) :
    space (l.map (·.1)) inp out ≤ A.card + W * c := by
  refine Finset.sup_le fun t _ => ?_
  let T := l[t]?.elim 0 (·.2)
  refine (Finset.card_le_card (t := A ∪ (Finset.Ico (T - W) T).biUnion ring) fun w hw => ?_).trans
    ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left ((Finset.card_biUnion_le_card_mul _ _ _ fun k _ => few k).trans
      (Nat.mul_le_mul_right _ (by simp; omega))) _))
  refine by_contra fun off => ?_
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, not_or, not_exists, not_and] at off
  have outside : w ∉ inp ∧ w ∉ out := not_or.1 fun h => off.1 (registers (Finset.mem_union.2 h))
  simp only [mem_inUse, outside, false_or, or_false, and_false, Circ.wires, ← List.map_take, ← List.map_drop,
    List.mem_flatMap, List.mem_map] at hw
  obtain ⟨⟨_, ⟨p, hp, rfl⟩, early⟩, _, ⟨p', hp', rfl⟩, late⟩ := hw
  obtain ⟨k, lt, -, mem⟩ := (wires p (List.mem_of_mem_take hp) w early).resolve_left off.1
  obtain ⟨k', -, near, mem'⟩ := (wires p' (List.mem_of_mem_drop hp') w late).resolve_left off.1
  obtain rfl := apart w k k' mem mem'
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hp'
  have now : T = (l[t]'(by omega)).2 := by simp [T, show t < l.length by omega]
  have before := times.rel_get_of_le (a := ⟨i, by omega⟩) (b := ⟨t, by omega⟩) (show i ≤ t by omega)
  have after := times.rel_get_of_le (a := ⟨t, by omega⟩) (b := ⟨t + j, by omega⟩) (Nat.le_add_right ..)
  simp only [List.get_eq_getElem] at before after
  exact off.2 k ⟨by omega, by omega⟩ mem

end Circ

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Time.Enc
public import QL.Circuit.Wiring.Formed
import QL.Comb.List.Basic

/-! # The length of the description of a circuit -/

public section

namespace QL

namespace Circuit

/-- The number in a wire. -/
@[expose] def Wire.num : Wire → ℕ
  | .input i => i
  | .gate j => j
  | .const _ => 0

variable {G : Type} [Enc G] {C : Circuit G} {K K' : ℕ}

/-- All numbers in wires are at most `K`. -/
@[expose]
def Nums {G : Type} (C : Circuit G) (K : ℕ) : Prop := (∀ g ∈ C.gates, ∀ w ∈ g.2, w.num ≤ K) ∧ ∀ w ∈ C.outputs, w.num ≤ K

/-- The length of the description of the gates, a wire being counted as one. -/
@[expose] def mass (C : Circuit G) : ℕ := (C.gates.map fun g => leafCount g.1 + g.2.length).sum

theorem Wire.leafCount_le_of_num_le {w : Wire} {k : ℕ} (h : w.num ≤ 2 ^ k) : leafCount w ≤ 2 * k + 7 := by
  have (n) (h : n ≤ 2 ^ k) := leafCount_nat_le_of_le h
  change leafCount w.toSum ≤ _
  rcases w with i | i | _ | _ <;> simp [toSum, leafCount, num] at * <;> grind

theorem Wire.Below.num_le {w : Wire} {n m : ℕ} (h : w.Below n m) : w.num ≤ n + m := by
  cases w <;> simp [Below, num] at * <;> omega

theorem leafCount_eq_add : leafCount C = C.inputs + 1 + (leafCount C.gates + leafCount C.outputs) := by
  simp [leafCount_eq C, leafCount]

omit [Enc G] in
theorem Nums.mono (h : C.Nums K) (e : K ≤ K') : C.Nums K' :=
  ⟨fun g hg w hw => (h.1 g hg w hw).trans e, fun w hw => (h.2 w hw).trans e⟩

omit [Enc G] in
theorem WellFormed.nums {fan} (h : C.WellFormed fan) : C.Nums C.size :=
  ⟨fun g hg w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have := ((h.gates j hj).2 w hw).num_le; rw [size_eq]; omega, fun w hw => by
      have := (h.outs w hw).num_le; rw [size_eq]; omega⟩

theorem leafCount_le {k : ℕ} (h : C.Nums (2 ^ k)) :
    leafCount C ≤ (C.inputs + C.mass + C.outputs.length + 1) * (2 * k + 7) := by
  have : leafCount C.gates ≤ C.mass * (2 * k + 7) + 1 := by
    have := h.1
    unfold mass
    generalize C.gates = l at *
    induction l with
    | nil => simp [leafCount]
    | cons g l ih =>
      have h₁ := ih fun g hg => this g (.tail _ hg)
      have h₂ := leafCount_le_mul fun w hw => Wire.leafCount_le_of_num_le (this g (.head _) w hw)
      have := (enc g.1).size_pos
      have : leafCount (g :: l) = leafCount g.1 + leafCount g.2 + leafCount l := rfl
      rw [List.map_cons, List.sum_cons]
      unfold leafCount at *
      nlinarith
  have := leafCount_le_mul fun w hw => Wire.leafCount_le_of_num_le (h.2 w hw)
  rw [leafCount_eq_add]; nlinarith

theorem mass_le {k : ℕ} (h : ∀ g ∈ C.gates, leafCount g.1 + g.2.length ≤ k) : C.mass ≤ C.gates.length * k := by
  simpa [mass] using List.sum_le_length_nsmul (C.gates.map fun g => leafCount g.1 + g.2.length) k
    (List.forall_mem_map.2 h)

/-! ## Circuits with given numbers of inputs and outputs -/

end Circuit

theorem BoolCircuit.Has.mass_le {C : BoolCircuit} {n m : ℕ} (h : C.Has n m) : C.mass ≤ C.gates.length * 10 :=
  Circuit.mass_le fun g hg => by
    rw [h.wellFormed.fanIn g hg]
    rcases g.1 with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-- The description of a Boolean circuit is almost linear in its size. -/
theorem BoolCircuit.Has.leafCount_le {C : BoolCircuit} {n m : ℕ} (h : C.Has n m) :
    leafCount C ≤ (10 * C.size + 1) * (2 * Nat.clog 2 C.size + 7) :=
  (Circuit.leafCount_le (h.wellFormed.nums.mono (Nat.le_pow_clog one_lt_two _))).trans (by
    have := h.mass_le; rw [Circuit.size_eq]; gcongr ?_ * _; omega)

end QL

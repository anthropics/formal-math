/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Wiring
import QL.Comb.List.Basic
import QL.Comb.List.Related

/-! # The values on the wires of a circuit, for all gates and all carriers

The lemmas hold for malformed circuits too, unless they say otherwise. -/

public section

namespace QL.Circuit

variable {G α : Type} {C : Circuit G} {op : G → List α → α} {cst : Bool → α} {x : List α} {fan : G → ℕ}
  {gs : List (G × List Wire)} {g : G} {n : ℕ}

theorem values_concat {o o' w} : (⟨n, gs ++ [(g, w)], o⟩ : Circuit G).values op cst x =
    (⟨n, gs, o'⟩ : Circuit G).values op cst x ++
      [op g (w.map (Wire.value cst x ((⟨n, gs, o'⟩ : Circuit G).values op cst x)))] := by
  simp [values]

@[simp] theorem length_values : (C.values op cst x).length = C.card := by
  obtain ⟨n, gs, o⟩ := C
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => rw [values_concat (o' := o)]; simp_all [card]

/-- Further gates do not change the values of the first ones. -/
theorem values_prefix {gs' o o'} :
    (⟨n, gs, o⟩ : Circuit G).values op cst x <+: (⟨n, gs ++ gs', o'⟩ : Circuit G).values op cst x := by
  induction gs' using List.reverseRecOn with
  | nil => simp [values]
  | append_singleton u g ih =>
    rw [← List.append_assoc, values_concat (o' := o')]
    exact ih.trans (List.prefix_append ..)

/-- The value of a gate from the values of the gates before it. -/
theorem values_getElem {j} (h : j < C.gates.length) : (C.values op cst x)[j]'(by simpa using h) =
    op C.gates[j].1 (C.gates[j].2.map (Wire.value cst x ((C.values op cst x).take j))) := by
  obtain ⟨n, gs, o⟩ := C
  have e : gs = (gs.take j ++ [(gs[j].1, gs[j].2)]) ++ gs.drop (j + 1) := by simp
  obtain ⟨t, ht⟩ := values_prefix (op := op) (cst := cst) (x := x) (n := n) (gs := gs.take j ++ [(gs[j].1, gs[j].2)])
    (gs' := gs.drop (j + 1)) (o := o) (o' := o)
  rw [← e, values_concat (o' := o)] at ht
  have l : (values (⟨n, gs.take j, o⟩ : Circuit G) op cst x).length = j := by simp [card]; exact h.le
  simp only [← ht, List.append_assoc]
  rw [List.getElem_append_right l.le, List.take_left' l]
  simp [l]

/-- The value of a gate from the values of its operands. -/
theorem WellFormed.value_gate (hC : C.WellFormed fan) {j} (h : j < C.gates.length) :
    Wire.value cst x (C.values op cst x) (.gate j) =
    op C.gates[j].1 (C.gates[j].2.map (Wire.value cst x (C.values op cst x))) := by
  rw [Wire.value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h), Option.getD_some,
    values_getElem h]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have := (hC.gates j h).2 w hw
  cases w <;> simp_all [Wire.value, Wire.Below]

end QL.Circuit

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Vegas.Solves
import QL.Num.Series.Basic
import QL.Text.Alg.Vegas.Composition
import QL.Text.Alg.Runs.Attained
import QL.Text.Alg.Law.Weights
import QL.Text.Alg.Hosted.Attempted
import QL.Text.Alg.Value.Always

/-! # A text that solves a problem gives a Las Vegas execution -/

public section

open scoped ENNReal Topology

namespace QL

open QL.BinaryTree Alg Filter

variable {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {α β : Type} [Enc α] [Enc β]

variable {𝒪 : Oracles S} {L : Laws S} {ans : AllowedAnswers S} {c c' d z w x x' : BinaryTree} {t u : Alg S α}
  {P P' : α → Prop} {T T' B : ℝ≥0∞} {K r s m : ℕ}

open Function

section

variable [InterfaceCode.Inj S] [Enc.Injective α] (h : Solves 𝒪 c x t P T)

include h

/-- The steps of the execution; the calls and its end are counted once more. -/
theorem Solves.wp_execution : (Machine.execution S α c x).wp (𝒪.laws.fn fun q => 𝒪.price q) 1 0 ≤ 2 * T + 1 := by
  have calls : t.wp (𝒪.laws.fn fun q => 1 + 𝒪.price q) 0 0 ≤ T :=
    (wp_mono_laws (fun _ => le_rfl) (fun _ => by simp) zero_le_one).trans h.cost
  grw [h.takes.wp_execution 𝒪.le, wp_le_add (c := 1) (g := 0) (𝒪.laws.good _) fun _ _ => le_rfl, calls]
  exact le_of_eq (by ring)

/-- The execution of a program that solves a problem is a Las Vegas algorithm in the sense of P01 Definition 9.7. -/
theorem Solves.lasVegas (hT : T ≠ ⊤) :
    Counting.LasVegas 𝒪.ans 𝒪.laws 𝒪.price (Machine.execution S α c x) P (2 * T + 1) :=
  .of_wp h.sure_execution h.wp_execution (by finiteness)

end

end QL

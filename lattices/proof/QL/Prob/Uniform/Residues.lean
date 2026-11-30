/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Uniform
import QL.Prob.Uniform.Group
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Uniform residues: neighborhoods -/

public section

open Finset

namespace QL

open Common

private theorem pr_exists_eq_add_le {q : ℕ} [NeZero q] (c : ZMod q) (s : Finset ℤ) :
    (uniformLaw (ZMod q)).prob {x | ∃ z ∈ s, x = c + z} ≤ #s / q :=
  (PMF.pr_exists_le _ _ (x := 1 / q) fun z _ => by simp [PMF.real]).trans_eq (mul_one_div ..)

/-- At most `2 T + 1` residues are within `T` of a given one. -/
theorem pr_uniformLaw_near {q : ℕ} [NeZero q] (c : ZMod q) (T : ℕ) :
    (uniformLaw (ZMod q)).prob {x | ∃ z ∈ Icc (-T : ℤ) T, x = c + z} ≤ (2 * T + 1) / q := by
  have count : #(Icc (-T : ℤ) T) = 2 * T + 1 := by
    rw [Int.card_Icc]
    omega
  simpa [count] using pr_exists_eq_add_le c (Icc (-T) T)

theorem pr_uniformLaw_abs_valMinAbs_le {q : ℕ} [NeZero q] (T : ℕ) :
    (uniformLaw (ZMod q)).prob {x | |x.valMinAbs| ≤ T} ≤ (2 * T + 1) / q := by
  refine le_trans (PMF.pr_mono _ fun x hx => ?_) (pr_uniformLaw_near 0 T)
  exact ⟨x.valMinAbs, Finset.mem_Icc.2 (abs_le.1 hx), by simp⟩

end QL

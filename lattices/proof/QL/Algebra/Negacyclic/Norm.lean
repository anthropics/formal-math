/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Embed
public import QL.Algebra.Negacyclic.Mod

/-! # Norms on `R = ℤ[X]/(X^N + 1)` -/

public section

namespace QL.Negacyclic

variable {ι : Type} {N : ℕ} [NeZero N]

/-- `‖a b‖_∞ ≤ ‖a‖₁ ‖b‖_∞`, with a bound `c` on the coefficients of `b`. -/
theorem abs_coefficients_mul_le {S : Type} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] (a b : Negacyclic S N)
    {c : S} (hb : ∀ j, |coefficients b j| ≤ c) (j : Fin N) :
    |coefficients (a * b) j| ≤ (∑ i, |coefficients a i|) * c := by
  rw [coefficients_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simpa [abs_mul] using mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

/-! ## Vectors -/

variable [Fintype ι]

theorem vectorNorm_nonneg (v : ι → Negacyclic ℤ N) : 0 ≤ vectorNorm v := Real.sqrt_nonneg _

theorem vectorNorm_eq_norm_embedVec (v : ι → Negacyclic ℤ N) : vectorNorm v = ‖embedVec 1 v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_embedVec_sq, vectorNorm]
  simp [norm_embed_sq, squaredNorm]

end QL.Negacyclic

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QL.Tactic.Small

/-! # Orthonormal families near a subspace of finite dimension -/

public section

open Module
open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The orthogonal projection is the best approximation, so it is long if some point of the subspace is near. -/
theorem Submodule.sub_le_norm_starProjection_sq (W : Submodule 𝕜 E) [W.HasOrthogonalProjection] (x : E) {w : E}
    (hw : w ∈ W) : ‖x‖ ^ 2 - ‖x - w‖ ^ 2 ≤ ‖W.starProjection x‖ ^ 2 := by
  have best : ‖x - W.starProjection x‖ ≤ ‖x - w‖ :=
    W.starProjection_minimal x ▸ ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨w, hw⟩ : W)
  have pythagoras := W.norm_sq_eq_add_norm_sq_starProjection x
  rw [W.starProjection_orthogonal_val] at pythagoras
  linarith [pow_le_pow_left₀ (norm_nonneg _) best 2]

/-- The squared lengths of the projections of an orthonormal family to `W` add up to at most `dim W`: Bessel's
inequality for each member of an orthonormal basis of `W`. -/
theorem Orthonormal.sum_norm_starProjection_sq_le [Fintype ι] {v : ι → E} (hv : Orthonormal 𝕜 v) (W : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 W] : ∑ i, ‖W.starProjection (v i)‖ ^ 2 ≤ finrank 𝕜 W := by
  let b := stdOrthonormalBasis 𝕜 W
  have parseval (x : E) : ‖W.starProjection x‖ ^ 2 = ∑ j, ‖⟪x, (b j : E)⟫_𝕜‖ ^ 2 := by
    simpa only [W.inner_orthogonalProjectionOnto_eq_of_mem_right] using!
      (b.sum_sq_norm_inner_left (W.orthogonalProjectionOnto x)).symm
  calc ∑ i, ‖W.starProjection (v i)‖ ^ 2 = ∑ j, ∑ i, ‖⟪v i, (b j : E)⟫_𝕜‖ ^ 2 := by
        simp only [parseval]
        exact Finset.sum_comm
    _ ≤ ∑ j, ‖(b j : E)‖ ^ 2 := Finset.sum_le_sum fun j _ => hv.sum_inner_products_le _
    _ = finrank 𝕜 W := by simp [Submodule.norm_coe]

/-- An orthonormal family whose members have squared distance at most `1/2` from a subspace `W` has at most
`2 dim W` members. -/
theorem Orthonormal.card_le_two_mul_finrank [Fintype ι] {v : ι → E} (hv : Orthonormal 𝕜 v) (W : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 W] (near : ∀ i, ∃ w ∈ W, ‖v i - w‖ ^ 2 ≤ 1 / 2) : Fintype.card ι ≤ 2 * finrank 𝕜 W := by
  have long (i : ι) : 1 / 2 ≤ ‖W.starProjection (v i)‖ ^ 2 := by
    obtain ⟨w, hw, close⟩ := near i
    have := W.sub_le_norm_starProjection_sq (v i) hw
    rw [hv.norm_eq_one, one_pow] at this
    linarith
  have total := (Finset.sum_le_sum fun i _ => long i).trans (hv.sum_norm_starProjection_sq_le W)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  exact_mod_cast (show (Fintype.card ι : ℝ) ≤ 2 * finrank 𝕜 W by linarith)

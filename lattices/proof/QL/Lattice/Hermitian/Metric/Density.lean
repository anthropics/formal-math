/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Module.Rank
public import QL.NumberField.Place.Vector
import QL.NumberField.Place.Span

/-! # Quadratic inequalities at a place can be tested on the module -/

public section

namespace QL

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι : Type} {X : Submodule (𝓞 E) (ι → E)}

/-- Density: a quadratic inequality on `X_v` can be tested on `X`. -/
theorem nonneg_on_realSpan [Fintype ι] {v : Place E 𝕜} {F : Matrix ι ι 𝕜}
    (h : ∀ x ∈ X, 0 ≤ RCLike.re (star (atPlace v x) ⬝ᵥ F *ᵥ atPlace v x)) :
    ∀ x ∈ realSpan X v, 0 ≤ RCLike.re (star x ⬝ᵥ F *ᵥ x) := by
  intro x hx
  rw [realSpan, Set.image_eq_range] at hx
  obtain ⟨c, s, rfl⟩ : ∃ (c : X → ℝ) (s : Finset X), x = ∑ y ∈ s, c y • atPlace v (y : ι → E) := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
    exact ⟨c, c.support, rfl⟩
  refine (DenseRange.piMap fun _ : X => Rat.denseRange_cast (𝕜 := ℝ)).induction_on c
    (isClosed_le continuous_const (by fun_prop)) fun q => ?_
  obtain ⟨d, hd, hm⟩ := exists_nsmul_mem (sum_mem fun (y : X) (_ : y ∈ s) =>
    Submodule.smul_mem (Submodule.span E (X : Set (ι → E))) (q y : E) (Submodule.subset_span y.2))
  have e := h _ hm
  rw [map_smulₛₗ, map_natCast, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_natCast,
    ← Nat.cast_mul, smul_eq_mul, ← RCLike.ofReal_natCast, RCLike.re_ofReal_mul, map_sum] at e
  simp only [map_smulₛₗ, map_ratCast] at e
  simpa [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using nonneg_of_mul_nonneg_right e (by positivity)

/-- For a form that is symmetric if `v` is real, the inequality holds on `X ⊗_v 𝕜`. -/
theorem nonneg_on_spanAt [Fintype ι] {v : Place E 𝕜} {F : Matrix ι ι 𝕜} (hs : star v = v → F.IsSymm)
    (h : ∀ x ∈ X, 0 ≤ RCLike.re (star (atPlace v x) ⬝ᵥ F *ᵥ atPlace v x)) :
    ∀ x ∈ spanAt X v, 0 ≤ RCLike.re (star x ⬝ᵥ F *ᵥ x) := by
  intro x hx
  by_cases hv : star v = v
  swap
  · exact nonneg_on_realSpan h x (realSpan_eq_spanAt hv X ▸ hx)
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_add_I_smul hx
  have ha' := nonneg_on_realSpan h a ha
  have hb' := nonneg_on_realSpan h b hb
  have e : b ⬝ᵥ F *ᵥ a = a ⬝ᵥ F *ᵥ b := by rw [dotProduct_mulVec, ← mulVec_transpose, (hs hv).eq, dotProduct_comm]
  simp only [star_add, star_smul, star_eq_of_mem_realSpan hv ha, star_eq_of_mem_realSpan hv hb] at ha' hb' ⊢
  rw [show (a + star (RCLike.I : 𝕜) • b) ⬝ᵥ F *ᵥ (a + (RCLike.I : 𝕜) • b) =
      a ⬝ᵥ F *ᵥ a + (‖(RCLike.I : 𝕜)‖ ^ 2 : ℝ) * b ⬝ᵥ F *ᵥ b by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e,
      smul_eq_mul, RCLike.ofReal_pow, ← RCLike.mul_conj, RCLike.star_def, RCLike.conj_I]
    ring, map_add, RCLike.re_ofReal_mul]
  positivity

end QL

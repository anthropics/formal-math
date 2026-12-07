/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/ZeroSumLimit.lean — consumed by Zeta23/WeilEF/FullLine.lean (full_line_identity).

The zero-side limit: along heights R_j ∈ [j+7, j+8] the finite sums Σ_{|γ_ρ| < R_j} m_ρ H(ρ)
(the zero term of rectangle_identity, Zeta23/WeilEF/Contour.lean) converge to the absolutely
convergent tsum over all nontrivial zeros (EF_zero_sum_summable,
Zeta23/WeilEF/ZeroSummability.lean), since the windows {|Im ρ| < R_j} increase and exhaust the carrier.
-/
import Zeta23.WeilEF.Contour
import Zeta23.WeilEF.ZeroSummability

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Topology Filter Set

/-- **Generic zero-sum limit**: finite sums over `{|Im ρ| < R_j} ∩ Zset` (for monotone `R_j ≥ j`)
converge to the tsum of an absolutely convergent `g` over `Zset`. -/
theorem zero_sum_limit_of {Zset : Set ℂ} (g : ℂ → ℂ) (hsum : Summable (fun ρ : Zset => g ρ))
    {R : ℕ → ℝ} (hRmono : Monotone R) (hRge : ∀ j : ℕ, (j : ℝ) ≤ R j)
    {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | ρ ∈ Zset ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, g ρ) atTop (𝓝 (∑' ρ : Zset, g ρ)) := by
  classical
  have hmemZ : ∀ j ρ, ρ ∈ Z j ↔ ρ ∈ Zset ∧ -R j < ρ.im ∧ ρ.im < R j := fun j ρ => by
    rw [← Finset.mem_coe, hZ j]; rfl
  set s : ℕ → Finset Zset := fun j => (Z j).subtype (· ∈ Zset) with hsdef
  have hsum_eq : ∀ j, ∑ x ∈ s j, g x = ∑ ρ ∈ Z j, g ρ := fun j => by
    have h1 := Finset.sum_subtype_eq_sum_filter (s := Z j) (p := (· ∈ Zset)) g
    have h2 : (Z j).filter (· ∈ Zset) = Z j :=
      Finset.filter_true_of_mem fun ρ hρ => ((hmemZ j ρ).mp hρ).1
    rw [h2] at h1; rw [← h1]
  have hmono : Monotone s := fun i j hij x hx => by
    rw [Finset.mem_subtype, hmemZ] at hx ⊢
    have := hRmono hij; exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hexh : ∀ B : Finset Zset, ∃ j, B ≤ s j := fun B => by
    set M : ℝ := ∑ x ∈ B, |((x : ℂ)).im|
    obtain ⟨j, hj⟩ := exists_nat_gt M
    refine ⟨j, fun x hx => ?_⟩
    rw [Finset.mem_subtype, hmemZ]
    have habs := abs_le.mp (Finset.single_le_sum (f := fun x : Zset => |((x : ℂ)).im|)
      (fun _ _ => abs_nonneg _) hx)
    have hRj := hRge j
    exact ⟨x.2, by linarith [habs.1], by linarith [habs.2]⟩
  exact (hsum.hasSum.comp (tendsto_atTop_atTop_of_monotone hmono hexh)).congr fun j => hsum_eq j

/-- **Zero-sum limit.** The truncated zero sums over `|Im ρ| < R_j` converge to the full
tsum over all nontrivial zeros. -/
theorem zero_sum_limit (hs : ZetaSeam) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8)
    {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * Hfn k ρ) atTop
      (𝓝 (∑' ρ : (zetaZeros hs).carrier, ((zetaZeros hs).mult ρ : ℂ) * Hfn k ρ)) :=
  zero_sum_limit_of (Zset := (zetaZeros hs).carrier) (fun ρ => (zeroMult ρ : ℂ) * Hfn k ρ)
    (EF_zero_sum_summable hs hk hkc)
    (monotone_of_unit_intervals (m := 7) fun j => ⟨(hR j).1, by linarith [(hR j).2]⟩)
    (fun j => by linarith [(hR j).1]) hZ

end WeilEF
end Zeta23

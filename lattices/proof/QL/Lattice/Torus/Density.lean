/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Torus.Haar
public import QL.Prob.Measure.Unfold

/-! # Densities modulo a lattice -/

public section

namespace QL.Euclid

open MeasureTheory
open scoped ENNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {L : Submodule ℤ V}
  [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace V] [BorelSpace V]

/-- Lebesgue measure is the integral over the torus of the counting measures of the cosets. -/
theorem unfolds_pr :
    Unfolds volume (pr L) (ENNReal.ofReal (covolume L) • haar L) fun t => .sum fun v : L => .dirac (v + t.out) := by
  obtain ⟨F, -, -, hF⟩ := exists_isAddFundamentalDomain L
  have pos : ENNReal.ofReal (covolume L) ≠ 0 := by simpa using IsDiscreteLattice.covol_pos L
  rw [← map_pr_cond hF, ← Measure.map_smul _ measurable_pr.aemeasurable, ProbabilityTheory.cond, volume_eq_covol hF,
    smul_smul, ENNReal.mul_inv_cancel pos ENNReal.ofReal_ne_top, one_smul]
  exact hF.unfolds measurable_pr QuotientAddGroup.measurable_from_quotient.2 (fun v => pr_mem_add v.2) fun y =>
    (QuotientAddGroup.mk_out_eq_add L.toAddSubgroup y).imp fun _ e => e.trans (add_comm ..)

/-- Unfolding. -/
theorem lintegral_eq_haar {p : V → ℝ≥0∞} (hp : Measurable p) :
    ∫⁻ y, p y = .ofReal (covolume L) * ∫⁻ t, ∑' v : L, p (v + t.out) ∂haar L := by
  simp [(unfolds_pr (L := L)).lintegral hp, lintegral_sum_measure]

/-- A vector with the density `p` has the density `det L · ∑_v p(v + ·)` modulo `L`. -/
theorem map_pr_withDensity {p : V → ℝ≥0∞} (hp : Measurable p) :
    (volume.withDensity p).map (pr L) =
      (haar L).withDensity fun t => .ofReal (covolume L) * ∑' v : L, p (v + t.out) := by
  rw [unfolds_pr.map_withDensity hp, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp [lintegral_sum_measure, Pi.smul_def]

theorem map_pr_withDensity_ofReal {p : V → ℝ} (hp : Measurable p) (h0 : ∀ y, 0 ≤ p y)
    (hs : ∀ y, Summable fun v : L => p (v + y)) :
    (volume.withDensity fun y => .ofReal (p y)).map (pr L) =
      (haar L).withDensity fun t => .ofReal (covolume L * ∑' v : L, p (v + t.out)) := by
  rw [map_pr_withDensity hp.ennreal_ofReal]
  congr with t
  rw [ENNReal.ofReal_mul (IsDiscreteLattice.covol_pos L).le, ENNReal.ofReal_tsum_of_nonneg (fun _ => h0 _) (hs _)]

end QL.Euclid

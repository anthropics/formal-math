/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/FullLineAssembly.lean — R → ∞ assembly of `full_line_identity` via
`Zeta23.WeilEF.full_line_limit_of`.
-/
import Zeta23.WeilEF.Horizontal
import Zeta23.WeilEF.ZeroSumLimit

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Topology Filter Set MeasureTheory

/-- **Full-line identity** (R → ∞ along good heights). -/
theorem full_line_identity (hs : ZetaSeam) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (Hfn k ((c:ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv completedRiemannZeta ((c:ℂ) + t * I)
      = (∑' ρ : (zetaZeros hs).carrier, ((zetaZeros hs).mult ρ : ℂ) * Hfn k ρ)
        - Hfn k 0 - Hfn k 1 := by
  obtain ⟨Cg, hCg, R, hR⟩ := good_heights
  have hrect : ∀ j : ℕ, ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv completedRiemannZeta s)
        (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I)
        = (∑ ρ ∈ Z, (zeroMult ρ : ℂ) * Hfn k ρ) - Hfn k 0 - Hfn k 1 := fun j =>
    rectangle_identity hk hkc hc1 hc2 (R := R j) (by linarith [(hR j).1])
      (completedZeta_ne_zero_on_horizontals hc1 hc2 (fun s him hr1 hr2 => ((hR j).2.2 s him hr1 hr2).1))
  choose Z hZ hE using hrect
  obtain ⟨hHtop, hHbot⟩ := horizontal_vanish hk hkc hc1 hc2 hCg hR
  exact full_line_limit_of hE (fun j => verticals_eq hk hkc hc1 hc2 (R j)) hHtop hHbot
    (tendsto_interval_Fline hk hkc hc1 hc2 (fun j => by linarith [(hR j).1]))
    (((zero_sum_limit hs hk hkc (fun j => ⟨(hR j).1, (hR j).2.1⟩) hZ).sub_const _).sub_const _)

end WeilEF
end Zeta23

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Degree
public import QL.Lattice.Slope.Scale
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import QL.Comb.Sequence
import QL.Comb.Flag

/-! # `nd_min` and `η_det` through the extreme slopes (P01 (11.1), Corollary 11.2 (c)) -/

public section

namespace QL.Euclid

open Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W : Submodule ℤ F}
  {l : ℝ} {x : F}

private theorem ofReal_eq_exp (hl : 0 < l) : ENNReal.ofReal l = EReal.exp (-(-log l : ℝ)) := by
  rw [← EReal.coe_neg, neg_neg, EReal.exp_coe, exp_log hl]

theorem IsDiscreteLattice.ndMax_eq (h : IsDiscreteLattice X) :
    .ofReal (determinantSmoothing X) = EReal.exp (-(degree h).muMin) := by
  rw [h.ndMax_eq_inv, h.isLat_dual.ndMin_eq, h.muMax_dual, neg_neg, EReal.exp_neg]

theorem IsDiscreteLattice.etaDet_eq_exp (h : IsDiscreteLattice X) (e : (degree h).muMin = l) :
    determinantSmoothing X = exp (-l) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (etaDet_nonneg X) (exp_pos _).le, h.ndMax_eq, e, ← EReal.coe_neg, EReal.exp_coe]

theorem IsDiscreteLattice.ndMax_le_iff (h : IsDiscreteLattice X) (hl : 0 < l) :
    determinantSmoothing X ≤ l ↔ ((-log l : ℝ) : EReal) ≤ (degree h).muMin := by
  rw [← ENNReal.ofReal_le_ofReal_iff hl.le, h.ndMax_eq, ofReal_eq_exp hl, EReal.exp_le_exp_iff, EReal.neg_le_neg_iff]

theorem IsDiscreteLattice.lt_ndMin_iff (h : IsDiscreteLattice X) (hl : 0 < l) :
    .ofReal l < extendedMinNormalizedDet X ↔ (degree h).muMax < (-log l : ℝ) := by
  rw [h.ndMin_eq, ofReal_eq_exp hl, EReal.exp_lt_exp_iff, EReal.neg_lt_neg_iff]

omit [FiniteDimensional ℝ F] in
/-- P01 Definition 11.1: `η_det(0) = 0`. -/
@[simp] theorem ndMax_bot : determinantSmoothing (⊥ : Submodule ℤ F) = 0 := by simp [determinantSmoothing]

/-! ## The remarks after Definition 11.1 -/

/-- PAPER. After P01 Definition 11.1: `η_det (X / W) ≤ η_det X` for primitive sublattices `W`. -/
theorem _root_.QL.IsSaturated.ndMax_along_le (hs : IsSaturated W X) (h : IsDiscreteLattice X) :
    determinantSmoothing (quotientLattice W X) ≤ determinantSmoothing X := by
  rw [← ENNReal.ofReal_le_ofReal_iff (etaDet_nonneg X), (hs.isLat_along h).ndMax_eq, h.ndMax_eq,
    muMin_along h ⟨W, hs⟩ ⊤ le_top, EReal.exp_le_exp_iff, EReal.neg_le_neg_iff]
  exact le_iInf₂ fun x hx => (degree h).muMinOn_le_slope bot_le hx.2

/-- PAPER. After P01 Definition 11.1: `ℤ x` is semistable. -/
theorem semistable_span_singleton (hx : x ≠ 0) : Semistable (ℤ ∙ x) :=
  (isLat_span_singleton hx).semistable_iff.2 ((degree _).semistableOn_of_rk bot_le
    (by rw [(degree _).rk_bot]; exact latticeRank_span_singleton hx))

/-- PAPER. P01 (11.1): `nd X ≤ η_det X`. -/
theorem IsDiscreteLattice.nd_le_ndMax (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    normalizedDet X ≤ determinantSmoothing X := by
  rw [← ENNReal.ofReal_le_ofReal_iff (etaDet_nonneg X), h.ndMax_eq, h.ofReal_nd, EReal.exp_le_exp_iff,
    EReal.neg_le_neg_iff, ← h.mu_degree]
  exact (degree h).muMinOn_le_slope le_rfl (Sat.lt_iff.2 (bot_lt_iff_ne_bot.2 h0))

theorem Semistable.ndMax_eq (hs : Semistable X) (h : IsDiscreteLattice X) :
    determinantSmoothing X = normalizedDet X := by
  rw [h.nd_eq_exp, ← h.mu_degree]
  exact h.etaDet_eq_exp ((degree h).semistableOn_iff_muMinOn.1 (h.semistable_iff.1 hs)).2

/-! ## Chains -/

private theorem ndMin_along (h : IsDiscreteLattice X) {a b : Sat X} (hab : a ≤ b) :
    extendedMinNormalizedDet (quotientLattice a.1 b.1) = EReal.exp (-(degree h).muMaxOn a b) := by
  rw [(Sat.isLat_along h hab).ndMin_eq, muMax_along h a b hab]

private theorem ndMax_along (h : IsDiscreteLattice X) {a b : Sat X} (hab : a ≤ b) :
    .ofReal (determinantSmoothing (quotientLattice a.1 b.1)) = EReal.exp (-(degree h).muMinOn a b) := by
  rw [(Sat.isLat_along h hab).ndMax_eq, muMin_along h a b hab]

variable {Y : ℕ → Sat X} {i j p : ℕ}

/-- P01 Corollary 11.2(c) for the part `Y_i ⊆ … ⊆ Y_j` of a chain: `nd_min (Y_j / Y_i) ≥ min nd_min P`. -/
theorem iInf_le_ndMin_along (h : IsDiscreteLattice X) (hY : ∀ m, i ≤ m → m < j → Y m ≤ Y (m + 1)) (hij : i ≤ j) :
    ⨅ m ∈ Set.Ico i j, extendedMinNormalizedDet (quotientLattice (Y m).1 (Y (m + 1)).1) ≤
      extendedMinNormalizedDet (quotientLattice (Y i).1 (Y j).1) := by
  generalize hc : ⨅ m ∈ Set.Ico i j, extendedMinNormalizedDet (quotientLattice (Y m).1 (Y (m + 1)).1) = c
  rw [ndMin_along h (le_of_steps hY hij), ← c.exp_log, EReal.exp_le_exp_iff, EReal.le_neg]
  refine ((degree h).muMaxOn_le_iSup hY hij).trans (iSup₂_le fun m hm => ?_)
  rw [EReal.le_neg, ← EReal.exp_le_exp_iff, c.exp_log, ← ndMin_along h (hY m hm.1 hm.2), ← hc]
  exact iInf₂_le m hm

/-- P01 Corollary 11.2(c) for the part `Y_i ⊆ … ⊆ Y_j` of a chain: `η_det (Y_j / Y_i) ≤ max η_det P`. -/
theorem ndMax_along_le_iSup (h : IsDiscreteLattice X) (hY : ∀ m, i ≤ m → m < j → Y m ≤ Y (m + 1)) (hij : i ≤ j) :
    .ofReal (determinantSmoothing (quotientLattice (Y i).1 (Y j).1)) ≤ ⨆ m ∈ Set.Ico i j,
      ENNReal.ofReal (determinantSmoothing (quotientLattice (Y m).1 (Y (m + 1)).1)) := by
  generalize hc : ⨆ m ∈ Set.Ico i j, ENNReal.ofReal (determinantSmoothing (quotientLattice (Y m).1 (Y (m + 1)).1)) = c
  rw [ndMax_along h (le_of_steps hY hij), ← c.exp_log, EReal.exp_le_exp_iff, EReal.neg_le]
  refine le_trans (le_iInf₂ fun m hm => ?_) ((degree h).iInf_le_muMinOn hY hij)
  rw [EReal.neg_le, ← EReal.exp_le_exp_iff, c.exp_log, ← ndMax_along h (hY m hm.1 hm.2), ← hc]
  exact le_iSup₂_of_le m hm le_rfl

/-- P01 Corollary 11.2 (c): `nd_min X ≥ min_i nd_min P_i`; `P_{m+1} = Y_{m+1} / Y_m`. -/
theorem iInf_le_ndMin (h : IsDiscreteLattice X) (hY : IsFlag Y p) :
    ⨅ m < p, extendedMinNormalizedDet (quotientLattice (Y m).1 (Y (m + 1)).1) ≤ extendedMinNormalizedDet X := by
  simpa [hY.zero, hY.last] using iInf_le_ndMin_along h (fun m _ hm => (hY.lt m hm).le) p.zero_le

/-- P01 Corollary 11.2 (c): `η_det X ≤ max_i η_det P_i`; `P_{m+1} = Y_{m+1} / Y_m`. -/
theorem ndMax_le_iSup (h : IsDiscreteLattice X) (hY : IsFlag Y p) :
    .ofReal (determinantSmoothing X) ≤
      ⨆ m < p, ENNReal.ofReal (determinantSmoothing (quotientLattice (Y m).1 (Y (m + 1)).1)) := by
  simpa [hY.zero, hY.last] using ndMax_along_le_iSup h (fun m _ hm => (hY.lt m hm).le) p.zero_le

end QL.Euclid

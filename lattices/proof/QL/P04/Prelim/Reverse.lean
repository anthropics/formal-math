/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Prelim.Par
import QL.P04.Prelim.Lattice
import QL.Lattice.Filtration.Polygon
import QL.Lattice.Smoothing.Smooth
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic
public import QL.Lattice.ReverseMinkowski.RS24

/-! # Paper 4, Fact 2.3: the reverse Minkowski theorem, and its use in Lemmas 3.9 and 4.6, also for Remark 1.5 -/

public section

namespace QL.P04

open Real Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}

/-- PAPER. P04, the text after Fact 2.3: the bound for the sum at `t` gives the bound at `s`, as replacing `t` by `s`
multiplies every term by at most `ε`; here `t` is the printed `t · nd_min(L^*)`. -/
theorem smoothing_le_of_sum (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {ε s t : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) (key : gaussianMass (minNormalizedDet (dual L) / t) (dual L : Set F) ≤ 3 / 2)
    (hts : t + √(log (1 / ε)) ≤ s * minNormalizedDet (dual L)) :
    smoothingParameter ε L ≤ s := by
  have hD := h.isLat_dual
  have hd := hD.minNormalizedDet_pos (h.dual_ne_bot h0)
  have hu : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set d := minNormalizedDet (dual L)
  have hu' := sqrt_nonneg (log (1 / ε))
  have hs0 : 0 < s := pos_of_mul_pos_left (a := s) (b := d) (by linarith) hd.le
  have narrow : 1 / s ≤ d / t := (div_le_div_iff₀ hs0 ht).2 (by linarith)
  have factor : exp (-π * (d ^ 2 / (1 / s) ^ 2 - t ^ 2)) ≤ ε := by
    have gap : log (1 / ε) ≤ (s * d) ^ 2 - t ^ 2 := by nlinarith [sq_sqrt hu]
    rw [show d ^ 2 / (1 / s) ^ 2 = (s * d) ^ 2 by field, ← le_log_iff_exp_le hε]
    rw [one_div, log_inv] at gap hu
    nlinarith [two_le_pi]
  rw [← flatness_le_iff h hs0 hε, flatness]
  linarith [RS24.gaussianMass_diff_le hD hd (fun _ => hD.minNormalizedDet_le_norm) ht key (one_div_pos.2 hs0) narrow]

/-- PAPER. P04 Fact 2.3, from [RS24, Theorem 1.2] for the lattice `nd_min(L^*)⁻¹ L^*`. -/
theorem fact_rm (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {r : ℕ} (hr : latticeRank L ≤ r) {ε s : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) (hs : 10 * (log r + 2) + √(log (1 / ε)) ≤ s * minNormalizedDet (dual L)) :
    smoothingParameter ε L ≤ s := by
  have dual_ne := h.dual_ne_bot h0
  have cited : gaussianMass (minNormalizedDet (dual L) / (10 * (log (latticeRank L) + 2))) (dual L : Set F) ≤ 3 / 2 :=
    h.rk_dual ▸ RS24.reverse_minkowski h.isLat_dual dual_ne
      (h.isLat_dual.minNormalizedDet_pos dual_ne) (ofReal_minNormalizedDet dual_ne).le
  have rank : log (latticeRank L) ≤ log r := log_le_log (by positivity) (by exact_mod_cast hr)
  exact smoothing_le_of_sum h h0 (by positivity) hε hε' cited (by linarith)

/-- PAPER. P04 Remark 1.5: Fact 2.3 with a bound of the order `√(log r)`, by `ReverseMinkowski.gaussianMass_le` [LRR26].
Nothing is assumed. -/
theorem fact_rm_sharp (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {r : ℕ} (hr : latticeRank L ≤ r) {ε s : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) (hs : √(130 * log (r + 1)) + √(log (1 / ε)) ≤ s * minNormalizedDet (dual L)) :
    smoothingParameter ε L ≤ s := by
  have hD := h.isLat_dual
  have hd := hD.minNormalizedDet_pos (h.dual_ne_bot h0)
  have rank : √(130 * log (latticeRank L + 1)) ≤ √(130 * log (r + 1)) := by gcongr
  have log_pos : 0 < log (latticeRank L + 1) := log_pos (mod_cast Nat.lt_add_one_of_le (h.one_le_rk h0))
  have ht : 0 < √(130 * log (latticeRank L + 1)) := by positivity
  exact smoothing_le_of_sum h h0 ht hε hε' (RS24.rhoSet_div_le hD (h.dual_ne_bot h0) hd ht
    (ofReal_minNormalizedDet (h.dual_ne_bot h0)).le (by rw [h.rk_dual, sq_sqrt (by positivity)])) (by linarith)

/-- `T` suffices for lattices of rank at most `n²`. -/
theorem Par.smoothing_le {P : Par} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (hr : latticeRank L ≤ P.n ^ 2)
    (hT : P.T ≤ minNormalizedDet (dual L)) : smoothingParameter (P.eps / (8 * P.ms)) L ≤ 1 := by
  have hε : (P.eps / (8 * P.ms) : ℝ) ≤ 1 / 2 := by logs [@Par.eps_le_one P]
  have := (Par.rm_le_T.trans hT).trans_eq (one_mul _).symm
  split at this
  · exact fact_rm_sharp h h0 hr (by positivity) hε this
  · exact fact_rm h h0 hr (by positivity) hε this

end QL.P04

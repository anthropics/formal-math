/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Walk
public import QL.Run.Party.Texts.Lines
public import QL.Crypto.Lwe.Gadget
public import QL.Prob.Hash.Leftover
public import QL.Text.Alg.Compare.Loops
import QL.Algo.Draw.Lattice.Bits
import QL.Algo.Lattice.Basis.ListsPoly
public import QL.Algo.Draw.Klein.Centers
import QL.Algo.Draw.Klein.Rules
import QL.Gauss.Int.Mass
import QL.Lattice.Euclid.Flag.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # [GPV08, Section 4.2]: the algorithm SampleD, with a routine in place of the oracle for `D_(ℤ, s', c')`

The vector `y = c + ∑ z_i b_i` is held by `z`; `G` is the Gram matrix of the basis and `t` are the coefficients of `c`.
(For the center `-c`, the algorithm of the source outputs `y - c`.) -/

public section

namespace QL.Cryptography.GPV08

open Real Matrix P02 Draw Klein Common
open Euclid (norm_gramSchmidtVector_le_maxGramSchmidtNorm)

variable {k m : ℕ}

/-- The choices `z_k, …, z_1` of SampleD, with the oracle `D (s'²) c'`. -/
@[expose] noncomputable def choices (D : ℚ → ℚ → PMF ℤ) (G : Matrix (Fin k) (Fin k) ℚ) (t : Fin k → ℚ) (sq : ℚ) :
    PMF (Fin k → ℤ) :=
  inTurn (fun i z => D (sqAt G sq i) (ctr G t z i)) (List.finRange k).reverse

/-- The algorithm SampleD: the point `c + ∑ z_i b_i`. -/
@[expose] noncomputable def sampleD (D : ℚ → ℚ → PMF ℤ) (B : List (QVec m)) (sq : ℚ) (c : QVec m) : PMF (QVec m) :=
  (choices D (gramL B) (coords B c) sq).map fun z => c + (fun i => (z i : ℚ)) ᵥ* rowsOf B

variable {D : ℚ → ℚ → PMF ℤ} {G : Matrix (Fin k) (Fin k) ℚ} {t : Fin k → ℚ} {sq : ℚ} {B : List (QVec m)} {c : QVec m}
  {a e : ℝ}

/-- With the exact oracle, the choices have the law of Klein's sampler. -/
private theorem choices_integerGaussianAt :
    choices (fun s c => integerGaussianAt √s c) G t sq = law (fun i => √(sqAt G sq i : ℚ)) fun z i =>
      (ctr G t z i : ℚ) := by
  simp only [choices, law]

/-- GPV08 Theorem 4.1 in coordinates, for widths `s_i = s / ‖b̃_i‖ ≥ a` and an oracle within `e` of the exact one at
these widths. Lemmas 4.4 and 4.5 are `quad_eq_sum_ctr` and `Klein.Splits.real_law`. -/
theorem tv_choices (hG : G.PosDef) (hs : 0 < sq) (ha : 1 ≤ a) (wide : ∀ i, a ≤ √(sqAt G sq i : ℚ))
    (hD : ∀ i c', (D (sqAt G sq i) c').totalVariation (integerGaussianAt √(sqAt G sq i : ℚ) c') ≤ e) :
    (choices D G t sq).totalVariation (gaussianLaw fun z : Fin k → ℤ => (quad G fun j => t j + z j : ℚ) / (sq : ℝ)) ≤
      k * (e + 4.02 * exp (-π * a ^ 2)) := by
  let ideal := choices (fun s c => integerGaussianAt √s c) G t sq
  let target := gaussianLaw fun z : Fin k → ℤ => (quad G fun j => t j + z j : ℚ) / (sq : ℝ)
  have oracle_error : (choices D G t sq).totalVariation ideal ≤ k * e := by
    simpa [ideal, choices] using tv_inTurn (fun i z => hD i (ctr G t z i)) (List.finRange k).reverse
  have small : 2.01 * exp (-π * a ^ 2) ≤ 1 / 2 := by linarith [exp_neg_pi_mul_sq_le ha]
  have smoothing_error : ideal.totalVariation target ≤ k * (2 * (2.01 * exp (-π * a ^ 2))) := by
    unfold ideal
    rw [choices_integerGaussianAt]
    exact (splits_rat hG hs).tv_law_le (by positivity) small fun i x => intMass_mem ha (wide i) x
  calc (choices D G t sq).totalVariation target ≤
    (choices D G t sq).totalVariation ideal + ideal.totalVariation target := PMF.tv_triangle ..
    _ ≤ k * e + k * (2 * (2.01 * exp (-π * a ^ 2))) := add_le_add oracle_error smoothing_error
    _ = k * (e + 4.02 * exp (-π * a ^ 2)) := by ring

/-- GPV08 Theorem 4.1, for `s ≥ ‖B̃‖ a` and an oracle within `e` of the exact one at the widths `s_i = s / ‖b̃_i‖`. -/
theorem theorem_4_1 (h : Indep B) (hc : c ∈ listSpan ℚ B) (hs : 0 < sq) (ha : 1 ≤ a)
    (le : maxGramSchmidtNorm (fam B) * a ≤ √sq)
    (hD : ∀ i c', (D (sqAt (gramL B) sq i) c').totalVariation (integerGaussianAt √(sqAt (gramL B) sq i : ℚ) c') ≤ e) :
    (sampleD D B sq c).totalVariation (Draw.exact B √sq c) ≤ B.length * (e + 4.02 * exp (-π * a ^ 2)) := by
  have wide i : a ≤ √(sqAt (gramL B) sq i : ℚ) := by
    rw [sqrt_sqAt h, le_div_iff₀' (norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i h))]
    exact (mul_le_mul_of_nonneg_right (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i)
      (zero_le_one.trans ha)).trans le
  refine (PMF.tv_map_le ..).trans (le_of_eq_of_le ?_ (tv_choices (t := coords B c) h.posDef hs ha wide hD))
  simp only [norm_vecR_sq, normSq_point h hc, sq_sqrt (Rat.cast_nonneg.2 hs.le)]

end QL.Cryptography.GPV08

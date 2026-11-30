/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.BLPRS13.Basic
public import QL.Algo.Draw.Gaussian.Half
public import QL.Algo.Draw.Lattice.Bits
public import QL.Close.Party.Next
import QL.Num.Logs.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # The hypotheses of [BLPRS13] Corollary 3.2 and Theorem 4.1 can hold, with a positive bound -/

public section

namespace QL.BLPRS

open Common MeasureTheory Matrix Real

variable {n m q : ℕ} [NeZero q] {β : ℝ}

/-- The sample is within `1/8` of its value for the secret `s` and no error. -/
private def Near (s : Fin n → ZMod q) : Set (Pair n q) := {z | ‖z.2 - ZMod.toAddCircle (z.1 ⬝ᵥ s)‖ ≤ 1 / 8}

private theorem measurableSet_near (s : Fin n → ZMod q) : MeasurableSet (Near s) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem preimage_near (s : Fin n → ZMod q) :
    shiftPair s ⁻¹' Near s = Prod.snd ⁻¹' Metric.closedBall 0 (1 / 8) := by
  ext z
  simp [Near, shiftPair]

private theorem unifPair_near (s : Fin n → ZMod q) : (unifPair n q).real (Near s) = 1 / 4 := by
  rw [Measure.real, ← unifPair_map_shiftPair (s' := s),
    Measure.map_apply (measurable_shiftPair s) (measurableSet_near s), preimage_near, unifPair_snd,
    AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem le_torusSample_near (pos : 0 < β) (le : β ≤ 1 / 16) (s : Fin n → ZMod q) :
    1 - 1 / 160 ≤ (torusSample β s).real (Near s) := by
  have far : (realGaussian β).real {e | 1 / 8 < |e|} ≤ 1 / 160 :=
    calc _ ≤ (realGaussian β).real {e | 2 * β ≤ |e|} := measureReal_mono fun e (he : 1 / 8 < |e|) => by
          change 2 * β ≤ |e|
          linarith
      _ ≤ exp (-π * 2 ^ 2) := realGaussian_abs_tail_sharp pos zero_le_two
      _ ≤ _ := by interval
  have noise : (torusSample β s).real (Near s) =
      (realGaussian β).real ((↑) ⁻¹' Metric.closedBall (0 : UnitAddCircle) (1 / 8)) := by
    rw [Measure.real, torusSample, noisySample, Measure.map_apply (measurable_shiftPair s) (measurableSet_near s),
      preimage_near, ← Measure.map_apply measurable_snd measurableSet_closedBall, Measure.map_snd_prod, measure_univ,
      one_smul, Lwe.torusNoise, Measure.map_apply (by fun_prop) measurableSet_closedBall]
    rfl
  rw [noise, sub_le_comm, ← probReal_compl_eq_one_sub (measurableSet_closedBall.preimage (by fun_prop))]
  refine le_trans (measureReal_mono fun e he => ?_) far
  exact (not_le.1 (mt mem_closedBall_zero_iff.2 he)).trans_le QuotientAddGroup.norm_mk_le_norm

/-- The test accepts if all samples are near their values for one binary secret. -/
private def Fits (n m q : ℕ) [NeZero q] : Set (Fin m → Pair n q) :=
  ⋃ z : Fin n → Bool, Set.univ.pi fun _ => Near fun j => ((z j).toNat : ℤ)

private theorem measurableSet_fits : MeasurableSet (Fits n m q) :=
  .iUnion fun _ => .univ_pi fun _ => measurableSet_near _

private theorem real_pi {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X) :
    (Measure.pi fun _ : Fin m => μ).real (Set.univ.pi fun _ => S) = μ.real S ^ m := by
  simp [Measure.real, Measure.pi_pi]

/-- With `40` samples in dimension `40`, binary secrets and error rates up to `1/16` are told from uniform samples. -/
private theorem wins_fits (le : β ≤ 1 / 16) : Wins ((Fits 40 40 q).indicator 1) (binSecret 40) β (1 / 2) := by
  intro γ hγ
  have uniform : (unifLaw 40 40 q).real (Fits 40 40 q) ≤ 1 / 4 := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp only [unifLaw, real_pi, unifPair_near]
    norm_num
  have noisy : (3 / 4 : ℝ) ≤ ∫ x, (Fits 40 40 q).indicator 1 x ∂lweLaw 40 q (binSecret 40) γ := by
    refine le_trans ?_ ((IsAcceptanceFunction.indicator measurableSet_fits).integral_mix (binSecret 40) _).ge
    refine PMF.le_ex (fun s hs => ?_)
      (PMF.Bdd.of_mem_Icc fun _ => (IsAcceptanceFunction.indicator measurableSet_fits).integral_mem _).hasEx
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    rw [integral_indicator_one measurableSet_fits]
    refine le_trans ?_ (measureReal_mono (Set.subset_iUnion _ z))
    calc (3 / 4 : ℝ) = 1 + (40 : ℕ) * (-(1 / 160)) := by norm_num
      _ ≤ (1 + -(1 / 160)) ^ 40 := one_add_mul_le_pow (by norm_num) _
      _ ≤ _ := by
        rw [real_pi, ← sub_eq_add_neg]
        gcongr
        exact le_torusSample_near (hγ _).1 ((hγ _).2.trans le) _
  rw [BLPRS.adv, integral_indicator_one measurableSet_fits (μ := unifLaw 40 40 q)]
  exact le_trans (by linarith) (le_abs_self _)

/-- The hypotheses of `BinarySecret` hold with a positive bound for the advantage. -/
theorem exists_binary : ∃ (k m n q : ℕ) (_ : NeZero q) (α₂ : ℚ) (ε δ ζ : ℝ) (T : (Fin m → Pair n q) → ℝ),
    1 ≤ k ∧ 1 ≤ n ∧ n ≤ m ∧ 0 < α₂ ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < δ ∧ (k + 1) * logb 2 q + 2 * logb 2 (1 / δ) ≤ n ∧
      √(log (2 * n * (1 + 1 / ε)) / π) / q ≤ √α₂ ∧ IsAcceptanceFunction T ∧ Wins T (binSecret n) (√(10 * n) * √α₂) ζ ∧
      0 < (ζ - δ) / (3 * m) - 41 * ε / 2 - ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1) := by
  have root : √((1 / 2 ^ 28 : ℚ) : ℝ) = 1 / 2 ^ 14 := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    norm_num
  refine ⟨1, 40, 40, 65537, inferInstance, 1 / 2 ^ 28, 1 / 10 ^ 5, 1 / 4, 1 / 2, _, le_rfl, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, IsAcceptanceFunction.indicator measurableSet_fits,
    wins_fits ?_, ?_⟩
  · interval
  · rw [root]
    interval
  · rw [root]
    interval
  · rw [Nat.Prime.primeFactors (by norm_num), Finset.sum_singleton]
    norm_num

/-- The hypotheses of `ModulusSwitching` hold, for every `q ≥ q'`, with a positive bound for the advantage. -/
theorem exists_switching : ∃ (m n q' : ℕ) (_ : NeZero q') (ρ B₂ : ℚ) (D : PMF (Fin n → ℤ)) (δ α β ε ζ : ℝ)
    (T : (Fin m → Pair n q') → ℝ), 1 ≤ n ∧ 0 < ρ ∧ 0 < B₂ ∧ D.prob {s | B₂ < (s ⬝ᵥ s : ℤ)} ≤ δ ∧ 0 < α ∧ 0 < β ∧
      0 < ε ∧ ε < 1 / 2 ∧ 2 / π * log (2 * n * (1 + 1 / ε)) / q' ^ 2 ≤ ρ ∧ α ^ 2 + 2 * ρ * B₂ ≤ β ^ 2 ∧
        IsAcceptanceFunction T ∧
      Wins T D β ζ ∧ 0 < ζ - (δ + 14 * ε * m) := by
  refine ⟨40, 40, 65537, inferInstance, 1 / 2 ^ 28, 40, binSecret 40, 0, 1 / 2 ^ 14, 1 / 16, 1 / 10 ^ 5, 1 / 2, _,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    IsAcceptanceFunction.indicator measurableSet_fits, wins_fits le_rfl, by norm_num⟩
  · refine (PMF.pr_le_of_support (B := ∅) fun s hs long => ?_).trans (PMF.pr_empty _).le
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    have short : ((fun j => ((z j).toNat : ℤ)) ⬝ᵥ fun j => ((z j).toNat : ℤ)) ≤ ∑ _ : Fin 40, 1 :=
      Finset.sum_le_sum fun j _ => by cases h : z j <;> simp [h]
    exact absurd long.out (not_lt.2 (mod_cast short))
  · interval

end QL.BLPRS

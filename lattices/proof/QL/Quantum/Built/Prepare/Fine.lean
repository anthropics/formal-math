/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Fixed
public import QL.Quantum.Built.Prepare.Klein
import QL.Gauss.Int.Mass
import QL.Gauss.Form.Tail
import QL.LinAlg.Positive.Factor
import QL.Num.Logs.Basic
import QL.Gauss.Schmidt.Mass
import QL.Num.ZMod.Basic

/-! # Gaussian states of arbitrary precision (P01 Lemma 34.2, Appendix E): the circuit and the estimates

The registers, `kᵢ` and `cᵢ'` are those of Lemma A.11. With `𝖲 = s⁻² G`, the number `ρ_s(e_z)` is `exp (-π 𝖲(z, z))`,
the mass `ρ_s(L)` is `formMass 𝖲 0` and `D_{L,s}` is `formLaw 𝖲 0`. -/

public section

namespace QL

open Crypto Quantum Matrix Ket Real
open scoped Kronecker

namespace Fine

open Klein (width place prepare)

variable (m : ℕ) (aSq ε : ℚ)

/-- `n₁`, the number of rotations and phase shifts in `𝖠_t`. -/
@[expose] def gates : ℕ := 3 ^ levels ε * (m * (depth m aSq ε + 1)) + (3 ^ levels ε - 1)

instance {K w : ℕ} : DecidableEq (Regs m aSq ε K w) := inferInstance

variable {m} {K w : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (i : Fin m)

/-- `v̄ᵢ / Vᵢ` -/
@[expose] noncomputable def ratio (c' : ℚ) : ℚ :=
  (∑ t ∈ Finset.range (2 * half m aSq ε), weights m aSq ε (width aSq G sSq i) c' t) / bound m ε (width aSq G sSq i)

/-- The rotation that prepares the state `(v̄ᵢ / Vᵢ)^(1/2) |0⟩ + (1 - v̄ᵢ / Vᵢ)^(1/2) |1⟩` of the flag qubit. -/
@[expose] noncomputable def flag : Apx (Regs m aSq ε K w) (Regs m aSq ε K w) Spare :=
  .ctl fun x => (ByBits.rotTo (acc m aSq ε) fun _ : {f : Bits m // f i = 0} =>
    1 - ratio aSq ε G sSq i (Klein.center aSq G sSq i x.1 (Bits.val x.2.1))).conj (split i)

/-- The preparation of `zᵢ` and of its flag qubit. -/
@[expose] noncomputable def round : Apx (Regs m aSq ε K w) (Regs m aSq ε K w) Spare :=
  (Apx.exact (place (half m aSq ε) aSq G sSq i ⊗ₖ 1)).mul ((flag aSq ε G sSq i).mul
    ((prepare (half m aSq ε) (acc m aSq ε) (weight m aSq ε) aSq G sSq i).left _))

/-- Step 1: the circuit `𝖠`; `i = m, m - 1, …, 1`. -/
@[expose] noncomputable def base : Apx (Regs m aSq ε K w) (Regs m aSq ε K w) Spare :=
  .prod fun l => round aSq ε G sSq l.rev

/-- Step 3: the circuit `𝖠_t`; in the phase shifts, `1/6` is replaced by a dyadic rational (Step 4). -/
@[expose] noncomputable def amplified : Apx (Regs m aSq ε K w) (Regs m aSq ε K w) Spare :=
  ByBits.fixedPoint (acc m aSq ε) (·.2 = 0) (base aSq ε G sSq) (levels ε)

/-- `yᵢ` -/
@[expose] def highPart (z : Fin m → ℤ) (i : Fin m) : ℤ := z i / 2 ^ Klein.exponent aSq G sSq i

/-- `cᵢ'` -/
@[expose] def offset (z : Fin m → ℤ) (i : Fin m) : ℚ :=
  (kleinCenter G z i + (z i % 2 ^ Klein.exponent aSq G sSq i : ℤ)) / 2 ^ Klein.exponent aSq G sSq i

/-- The position of `yᵢ` in `𝓘(cᵢ')`, counted from `0`. -/
@[expose]
def position (z : Fin m → ℤ) (i : Fin m) : ℤ := highPart aSq G sSq z i + ⌊offset aSq G sSq z i⌋ + half m aSq ε - 1

/-- `W(z) = ∏ᵢ v_(yᵢ) / (2^kᵢ Vᵢ)` for `z ∈ 𝒢`, and `0` for other `z`. -/
@[expose] noncomputable def mass (z : Fin m → ℤ) : ℚ :=
  ∏ i, if 0 ≤ position aSq ε G sSq z i then
    weights m aSq ε (width aSq G sSq i) (offset aSq G sSq z i) (position aSq ε G sSq z i).toNat /
      (2 ^ Klein.exponent aSq G sSq i * bound m ε (width aSq G sSq i)) else 0

end Fine

open Fine

noncomputable instance {m K : ℕ} {aSq ε : ℚ} : DecidableEq (FineAnc m aSq ε K) := inferInstance

noncomputable instance {m K : ℕ} {aSq ε : ℚ} : Fintype (FineAnc m aSq ε K) := inferInstance

/-- The circuit of Lemma 34.2. -/
@[expose] noncomputable def fineOp {m : ℕ} (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    Matrix ((Fin m → ZMod (2 ^ w)) × FineAnc m aSq ε K) ((Fin m → ZMod (2 ^ w)) × FineAnc m aSq ε K) ℂ :=
  (((amplified aSq ε G sSq).conj (Equiv.prodAssoc ..).symm).inside 1).op

namespace Fine

open Klein (width)

/-! ## The set `𝓘(c')` and the number of circuits in Step 3 -/

section
variable (m : ℕ) (aSq ε : ℚ)

/-- Appendix E: the set `𝓘(c')`. -/
@[expose] def interval (c' : ℚ) : Set ℤ := {y | -half m aSq ε < y + ⌊c'⌋ ∧ y + ⌊c'⌋ ≤ half m aSq ε}

/-- P01 Appendix E: `𝓘(c')` has `2 n₀` elements; they are numbered by the `t < 2 n₀`. -/
theorem bijOn_interval (c' : ℚ) : Set.BijOn (fun t : ℕ => (t : ℤ) - half m aSq ε + 1 - ⌊c'⌋)
    (Set.Iio (2 * half m aSq ε)) (interval m aSq ε c') := by
  refine ⟨fun t (ht : t < _) => ?_, fun _ _ _ _ e => by simpa using e, fun y ⟨lower, upper⟩ => ?_⟩
  · constructor <;> beta_reduce <;> omega
  · exact ⟨(y + ⌊c'⌋ + half m aSq ε - 1).toNat, Set.mem_Iio.2 (by omega), by beta_reduce; omega⟩

variable {m aSq ε} in
/-- Appendix E: `|y + c'| ≤ n₀ + 1` on `𝓘(c')`. -/
theorem abs_le_of_mem_interval {c' : ℚ} {y : ℤ} (hy : y ∈ interval m aSq ε c') : |y + c'| ≤ half m aSq ε + 1 := by
  logs [hy.1, hy.2]

theorem ceilLog_levels : ceilLog (2 ^ 4 / ε ^ 2) = ⌈logb 2 (2 ^ 4 / ε ^ 2)⌉₊ := by
  obtain rfl | ne := eq_or_ne ε 0
  · simp [ceilLog]
  · rw [← ceilLog_ratCast (K := ℝ), ceilLog_eq_ceil_logb (by positivity), Rat.cast_div, Rat.cast_pow,
      Rat.cast_pow, Rat.cast_ofNat]

/-- Appendix E, Step 3: `𝖠_t` has `3^t = O(log (1/ε))` factors `𝖠` or `𝖠⁻¹`. -/
theorem pow_levels_le : 3 ^ levels ε ≤ 3 * ⌈logb 2 (2 ^ 4 / ε ^ 2)⌉₊ + 1 :=
  ceilLog_levels ε ▸ Nat.pow_clog_le_mul_succ ..

end

/-! ## The numbers `n₀`, `v_y`, `Vᵢ` and the estimate of Step 1 -/

section
variable {m : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ} (h : KleinData aSq ε G sSq)
include h

private theorem mul_delta1 : m * delta1 m ε = ε ^ 2 / 2 ^ 6 := by
  rw [delta1]; field_simp

private theorem delta1_mem : 0 < delta1 m ε ∧ m * delta1 m ε ≤ 1 / 256 := by
  have := h.ε_pos
  exact ⟨by rw [delta1]; positivity, by rw [mul_delta1 h]; nlinarith [h.ε_le]⟩

private theorem one_lt_inv_delta1 : 1 < (delta1 m ε)⁻¹ := by
  have : (1 : ℚ) ≤ m := mod_cast h.rank_pos
  exact (one_lt_inv₀ (delta1_mem h).1).2 (by nlinarith [delta1_mem h])

private theorem bSq_pos : 0 < bSq m ε := lt_ceilLog_iff.2 (one_lt_inv_delta1 h)

private theorem pow_bSq_le : (2⁻¹ : ℝ) ^ bSq m ε ≤ delta1 m ε := half_pow_ceilLog_le (delta1_mem h).1

/-- Appendix E: `n₀ ≥ 2` is the least integer with `(n₀ - 2)² ≥ 4 a² 𝖻²`. -/
theorem half_isLeast : IsLeast {n : ℕ | 2 ≤ n ∧ 4 * (aSq : ℝ) * ⌈logb 2 (1 / delta1 m ε)⌉ ≤ ((n : ℝ) - 2) ^ 2}
    (half m aSq ε) := by
  simpa [half] using kleinHalf_isLeast h.a_pos (one_lt_inv_delta1 h)

/-- Appendix E, Step 3: the least `t` with `3^t ≥ log (2^4/ε²)`. -/
theorem levels_isLeast : IsLeast {t : ℕ | logb 2 (2 ^ 4 / ε ^ 2) ≤ 3 ^ t} (levels ε) := by
  have one_le : (1 : ℚ) ≤ 2 ^ 4 / ε ^ 2 := by logs [h.ε_pos, h.ε_le]
  have key (t : ℕ) : logb 2 (2 ^ 4 / ε ^ 2) ≤ 3 ^ t ↔ levels ε ≤ t := by
    rw [levels, Nat.clog_le_iff_le_pow (by norm_num), ← Nat.cast_le (α := ℤ), ← ceil_logb_two one_le, Int.ceil_le]
    simp
  exact ⟨(key _).2 le_rfl, fun t => (key t).1⟩

/-- Appendix E, Step 4: `ρ_{sᵢ'}(y + c') ≥ exp (-π (n₀ + 1)² / a²)` for `y ∈ 𝓘(c')`, so for `yᵢ` and `cᵢ'` on `𝒢`. -/
theorem le_gaussianWeight (i : Fin m) {c' : ℚ} {y : ℤ} (hy : y ∈ interval m aSq ε c') :
    exp (-π * (half m aSq ε + 1) ^ 2 / aSq) ≤ gaussianWeight √(width aSq G sSq i) (y + c' : ℝ) := by
  have near := (Rat.cast_le (K := ℝ)).2 (abs_le_of_mem_interval hy)
  push_cast at near
  rw [gaussianWeight, norm_eq_abs, sq_sqrt (h.width_pos i).le, mul_div_assoc, neg_mul, neg_mul]
  gcongr
  exact mod_cast (h.width_mem i).1

/-- For numbers that are at least `exp (-π (n₀ + 1)²)`, polynomially many bits give a relative error of at most `δ₁`. -/
theorem weight_mem {x : ℚ} (hx : exp (-π * (half m aSq ε + 1) ^ 2) ≤ exp (-π * x)) :
    exp (-π * x) ≤ weight m aSq ε x ∧ weight m aSq ε x ≤ (1 + delta1 m ε) * exp (-π * x) := by
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  have digits : (2⁻¹ : ℝ) ^ bSq m ε * _ ≤ _ := half_pow_le_mul_exp (n₀ := half m aSq ε) (delta1_mem h).1 le_rfl
  push_cast at digits
  have relative := digits.trans (mul_le_mul_of_nonneg_left hx δ₁_pos.le)
  have near := abs_le.1 (abs_gaussQ_sub_le (bSq m ε + 1 + 5 * (half m aSq ε + 1) ^ 2) x)
  rw [show weight m aSq ε x = gaussQ _ x + _ from rfl]
  push_cast
  rw [pow_add, pow_succ _ (bSq m ε)] at near ⊢
  constructor <;> linarith [near.1, near.2]

/-- Appendix E: `(1 + δ₁)(1 + δ₀) sᵢ' ≤ Vᵢ ≤ (1 + δ₁)² (1 + δ₀) sᵢ'`. -/
theorem bound_mem (i : Fin m) :
    (1 + delta1 m ε) * (1 + delta0 m) * √(width aSq G sSq i) ≤ bound m ε (width aSq G sSq i) ∧
      bound m ε (width aSq G sSq i) ≤ (1 + delta1 m ε) ^ 2 * (1 + delta0 m) * √(width aSq G sSq i) := by
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  have δ₀_nonneg : (0 : ℝ) ≤ delta0 m := by rw [delta0]; positivity
  have one_le : 1 ≤ √(width aSq G sSq i : ℝ) := one_le_sqrt.2 (mod_cast h.one_le_width i)
  have near := abs_le.1 (abs_sqrtQ_sub_le (bSq m ε + 1) (width aSq G sSq i))
  rw [show bound m ε (width aSq G sSq i) = _ * (sqrtQ _ _ + _) from rfl, sq, mul_right_comm _ _ (1 + _ : ℝ),
    mul_assoc _ (1 + delta1 m ε : ℝ)]
  push_cast
  rw [pow_succ] at near ⊢
  constructor <;> gcongr <;> nlinarith [near.1, near.2, pow_bSq_le h]

/-- Step 1: `ρ_{sᵢ'}(y + c') ≤ v_y ≤ (1 + δ₁) ρ_{sᵢ'}(y + c')`. -/
private theorem weights_mem (i : Fin m) (c' : ℚ) {t : ℕ} (ht : t < 2 * half m aSq ε) :
    exp (-π * kleinArg (half m aSq ε) (width aSq G sSq i) c' t) ≤ weights m aSq ε (width aSq G sSq i) c' t ∧
      weights m aSq ε (width aSq G sSq i) c' t ≤
        (1 + delta1 m ε) * exp (-π * kleinArg (half m aSq ε) (width aSq G sSq i) c' t) := by
  have inside : (t - half m aSq ε + 1 - ⌊c'⌋ : ℤ) ∈ interval m aSq ε c' := (bijOn_interval m aSq ε c').mapsTo ht
  have ha : (1 : ℝ) ≤ aSq := one_le_sqrt.1 h.one_le_sqrt
  rw [weights, kleinWeight, ite_eq_left ht]
  refine weight_mem h ?_
  calc _ ≤ exp (-π * (half m aSq ε + 1) ^ 2 / aSq) := by logs
    _ ≤ _ := le_gaussianWeight h i inside
    _ = _ := by simp [gaussianWeight, kleinArg, sq_sqrt (h.width_pos i).le]

theorem weights_pos (i : Fin m) (c' : ℚ) {t : ℕ} (ht : t < 2 * half m aSq ε) :
    0 < weights m aSq ε (width aSq G sSq i) c' t :=
  mod_cast (exp_pos _).trans_le (weights_mem h i c' ht).1

private theorem bound_pos (i : Fin m) : (0 : ℝ) < bound m ε (width aSq G sSq i) := by
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  have δ₀_nonneg : (0 : ℝ) ≤ delta0 m := by rw [delta0]; positivity
  have width_pos := h.width_pos i
  exact lt_of_lt_of_le (by positivity) (bound_mem h i).1

/-- Step 1: `ρ_{1/sᵢ'}(ℤ ∖ 0) ≤ 3 exp (-π a²) ≤ δ₀`, by (A.1). -/
private theorem dual_le_delta0 (i : Fin m) : intMass (√(width aSq G sSq i))⁻¹ 0 - 1 ≤ delta0 m :=
  have hw : (aSq : ℝ) ≤ width aSq G sSq i := mod_cast (h.width_mem i).1
  calc _ ≤ 2.01 * exp (-π * √(width aSq G sSq i) ^ 2) :=
    intMass_inv_sub_one_le (one_le_sqrt.2 (mod_cast h.one_le_width i))
    _ ≤ 3 * exp (-π * aSq) := by logs [h.width_pos i]
    _ ≤ _ := by logs [delta0, h.a_large, h.rank_pos]

/-- Step 1: `ρ_{sᵢ'}(ℤ + cᵢ') ≤ (1 + δ₀) sᵢ'`, by (Poisson) for `ℤ`. -/
private theorem intMass_le (i : Fin m) (c : ℝ) :
    intMass √(width aSq G sSq i) c ≤ (1 + delta0 m) * √(width aSq G sSq i) :=
  (intMass_mem_Icc (sqrt_pos.2 (h.width_pos i)) (dual_le_delta0 h i) c).2

/-- Step 1: `v̄ᵢ ≤ (1 + δ₁) ρ_{sᵢ'}(ℤ + cᵢ')`. -/
private theorem sum_weights_le (i : Fin m) (c' : ℚ) : ∑ t ∈ Finset.range (2 * half m aSq ε),
    (weights m aSq ε (width aSq G sSq i) c' t : ℝ) ≤ (1 + delta1 m ε) * intMass √(width aSq G sSq i) (-c') := by
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  have hσ := h.width_pos i
  have part_le := (gaussSummable_int (sqrt_pos.2 hσ) (-c')).sum_le_tsum ((Finset.range (2 * half m aSq ε)).image
    fun t : ℕ => (t : ℤ) - half m aSq ε + 1 - ⌊c'⌋) fun _ _ => (exp_pos _).le
  rw [Finset.sum_image (Finset.coe_range _ ▸ (bijOn_interval m aSq ε c').injOn)] at part_le
  refine (Finset.sum_le_sum fun t ht => (weights_mem h i c' (Finset.mem_range.1 ht)).2).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  refine le_of_eq_of_le ?_ part_le
  simp [kleinArg, sq_sqrt hσ.le]

/-- Step 1: `0 < v̄ᵢ ≤ Vᵢ`. -/
theorem ratio_mem (i : Fin m) (c' : ℚ) : 0 < ratio aSq ε G sSq i c' ∧ ratio aSq ε G sSq i c' ≤ 1 := by
  have hV : 0 < bound m ε (width aSq G sSq i) := mod_cast bound_pos h i
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  refine ⟨div_pos (Finset.sum_pos (fun _ ht => weights_pos h i _ (Finset.mem_range.1 ht))
    ⟨0, by simp [half, kleinHalf]⟩) hV, (div_le_one hV).2 ((Rat.cast_le (K := ℝ)).1 ?_)⟩
  calc _ ≤ (1 + delta1 m ε) * intMass √(width aSq G sSq i) (-c') := (Rat.cast_sum ..).trans_le (sum_weights_le h i c')
    _ ≤ (1 + delta1 m ε) * ((1 + delta0 m) * √(width aSq G sSq i)) := by gcongr; exact intMass_le h i _
    _ ≤ _ := (mul_assoc ..).ge.trans (bound_mem h i).1

theorem mass_nonneg (z : Fin m → ℤ) : 0 ≤ mass aSq ε G sSq z := Finset.prod_nonneg fun i _ => by
  have hV : 0 < bound m ε (width aSq G sSq i) := mod_cast bound_pos h i
  have (c' : ℚ) (t : ℕ) : 0 ≤ weights m aSq ε (width aSq G sSq i) c' t :=
    if ht : t < 2 * half m aSq ε then (weights_pos h i c' ht).le else (ite_eq_right ht).ge
  split
  · exact div_nonneg (this ..) (by positivity)
  · rfl

end

/-! ## The set `𝒢` and the estimates of Steps 2 and 4 -/

/-- Weights `W` that vanish outside `𝒢` and lie between `κ q` and `γ κ q` on `𝒢`. -/
private structure Enclosed {α : Type*} (q : PMF α) (𝒢 : Set α) (W : α → ℝ) (κ γ : ℝ) : Prop where
  factor_pos : 0 < κ
  pr_pos : 0 < q.prob 𝒢
  outside : ∀ z ∉ 𝒢, W z = 0
  inside : ∀ z ∈ 𝒢, κ * q.real z ≤ W z ∧ W z ≤ γ * κ * q.real z

namespace Enclosed

variable {α : Type*} {q : PMF α} {𝒢 : Set α} {W : α → ℝ} {κ γ : ℝ}

private theorem between (h : Enclosed q 𝒢 W κ γ) (z : α) :
    κ * 𝒢.indicator q.real z ≤ W z ∧ W z ≤ γ * κ * 𝒢.indicator q.real z := by
  by_cases hz : z ∈ 𝒢
  · simpa only [Set.indicator_of_mem hz] using h.inside z hz
  · simp [hz, h.outside z hz]

private theorem nonneg (h : Enclosed q 𝒢 W κ γ) (z : α) : 0 ≤ W z :=
  (mul_nonneg h.factor_pos.le (Set.indicator_nonneg (fun z _ => q.real_nonneg z) z)).trans (h.between z).1

private theorem summable (h : Enclosed q 𝒢 W κ γ) : Summable W :=
  .of_nonneg_of_le h.nonneg (fun z => (h.between z).2) ((q.hasSum_pr 𝒢).mul_left _).summable

private theorem le_tsum (h : Enclosed q 𝒢 W κ γ) : κ * q.prob 𝒢 ≤ ∑' z, W z :=
  hasSum_le (fun z => (h.between z).1) ((q.hasSum_pr 𝒢).mul_left κ) h.summable.hasSum

private theorem tsum_le (h : Enclosed q 𝒢 W κ γ) : ∑' z, W z ≤ γ * κ * q.prob 𝒢 :=
  hasSum_le (fun z => (h.between z).2) h.summable.hasSum ((q.hasSum_pr 𝒢).mul_left _)

private theorem tsum_pos (h : Enclosed q 𝒢 W κ γ) : 0 < ∑' z, W z := (mul_pos h.factor_pos h.pr_pos).trans_le h.le_tsum

private theorem sub_sq_eq (h : Enclosed q 𝒢 W κ γ) (z : α) : (√(W z / ∑' z, W z) - √(q.real z)) ^ 2 =
    W z / (∑' z, W z) + q.real z - 2 * (√(W z / ∑' z, W z) * √(q.real z)) := by
  rw [sub_sq, sq_sqrt (div_nonneg (h.nonneg z) h.tsum_pos.le), sq_sqrt (q.real_nonneg z)]
  ring

private theorem summable_overlap (h : Enclosed q 𝒢 W κ γ) : Summable fun z => √(W z / ∑' z, W z) * √(q.real z) := by
  refine .of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
    ((h.summable.div_const (∑' z, W z)).add q.summable_real)
  have nonneg : 0 ≤ √(W z / ∑' z, W z) * √(q.real z) := by positivity
  linarith [h.sub_sq_eq z, sq_nonneg (√(W z / ∑' z, W z) - √(q.real z))]

/-- `⟨g, g^*⟩ ≥ (κ / p)^(1/2) D_𝒢 ≥ γ^(-1/2) D_𝒢^(1/2)`, as `p ≤ γ κ D_𝒢`. -/
private theorem le_overlap (h : Enclosed q 𝒢 W κ γ) :
    √(q.prob 𝒢) / √γ ≤ ∑' z, √(W z / ∑' z, W z) * √(q.real z) := by
  have κ_pos := h.factor_pos
  have D_pos := h.pr_pos
  have p_pos := h.tsum_pos
  have p_le := h.tsum_le
  have γ_pos : 0 < γ :=
    (mul_pos_iff_of_pos_right (mul_pos κ_pos D_pos)).1 ((p_pos.trans_le p_le).trans_eq (mul_assoc ..))
  have term (z) : √(κ / ∑' z, W z) * 𝒢.indicator q.real z ≤ √(W z / ∑' z, W z) * √(q.real z) := by
    by_cases hz : z ∈ 𝒢
    · rw [Set.indicator_of_mem hz]
      generalize ∑' z, W z = p at *
      logs [(h.inside z hz).1, q.real_nonneg z]
    · rw [Set.indicator_of_notMem hz, mul_zero]
      positivity
  calc √(q.prob 𝒢) / √γ ≤ √(κ / ∑' z, W z) * q.prob 𝒢 := by
        generalize ∑' z, W z = p, q.prob 𝒢 = D at *
        logs
    _ ≤ _ := hasSum_le term ((q.hasSum_pr 𝒢).mul_left _) h.summable_overlap.hasSum

/-- `‖g - g^*‖² = 2 - 2 ⟨g, g^*⟩` for unit vectors. -/
private theorem tsum_sub_sq (h : Enclosed q 𝒢 W κ γ) : ∑' z, (√(W z / ∑' z, W z) - √(q.real z)) ^ 2 =
    2 - 2 * ∑' z, √(W z / ∑' z, W z) * √(q.real z) := by
  have squares := (h.summable.hasSum.div_const (∑' z, W z)).add q.hasSum_real
  simp only [h.sub_sq_eq]
  rw [(squares.sub (h.summable_overlap.hasSum.mul_left 2)).tsum_eq, div_self h.tsum_pos.ne', one_add_one_eq_two]

end Enclosed

/-- Step 2: Lemma A.2 (b), in the form of Remark A.3, for `y ↦ ⟨y, ẽᵢ⟩ ẽᵢ` and `c = 0`; here `1 + 2 x ≤ π x`. -/
private theorem tail {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (i : Fin m) {x : ℝ} (hx : 1 ≤ x) :
    (formLaw S 0).prob {z | x ≤ gsSq S i * (z i - gsCenter S (fun j => z j) i) ^ 2} ≤ exp (-x) := by
  have hg := gsSq_pos hS
  let w : Fin m → ℝ := Pi.single i 1 + fun j => gsMu S j i
  have hw (y) : w ⬝ᵥ y = y i - gsCenter S y i := by
    simp [w, gsCenter, dotProduct, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  have hQ : quad S⁻¹ w ≤ (gsSq S i)⁻¹ := by
    have := gsSq_mul_sub_sq_le_quad hS (S⁻¹ *ᵥ w) i
    rw [← hw, quad_inv_mulVec_self hS w, ← quad_apply] at this
    by_contra! lt
    rw [inv_lt_iff_one_lt_mul₀' (hg i)] at lt
    nlinarith [hS.inv.quad_nonneg w, hg i]
  have linear_tail := formLaw_linear_tail_weak hS (inv_pos.2 (hg i)) hQ (zero_le_one.trans hx) 0
  rw [div_self (formMass_pos hS 0).ne', one_mul] at linear_tail
  refine (PMF.pr_mono _ fun z hz => ?_).trans linear_tail
  have threshold : 1 + 2 * x ≤ π * x := by nlinarith [pi_gt_three]
  rw [← div_le_iff₀' pi_pos] at threshold
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, hw, mul_inv_le_iff₀' (hg i)] at hz ⊢
  linarith

section
variable {m : ℕ} (aSq ε : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ)

/-- `sᵢ = s / ‖ẽᵢ‖` -/
@[expose] noncomputable def scale (i : Fin m) : ℝ := √(sSq / gsSq G i)

/-- Appendix E, Step 2: the set `𝒢`. -/
@[expose] def kept : Set (Fin m → ℤ) := {z | ∀ i, highPart aSq G sSq z i ∈ interval m aSq ε (offset aSq G sSq z i)}

/-- Appendix E, Step 2: `P = ∏ᵢ 2^kᵢ Vᵢ`. -/
@[expose] noncomputable def divisor : ℝ := ∏ i, (2 ^ Klein.exponent aSq G sSq i * bound m ε (width aSq G sSq i) : ℝ)

end

variable {m : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ} {z : Fin m → ℤ}

private theorem mem_kept : z ∈ kept aSq ε G sSq ↔
    ∀ i, 0 ≤ position aSq ε G sSq z i ∧ position aSq ε G sSq z i < 2 * half m aSq ε :=
  forall_congr' fun i => by simp only [interval, position, Set.mem_ofPred_eq]; omega

private theorem position_lt (hz : z ∈ kept aSq ε G sSq) (i : Fin m) :
    (position aSq ε G sSq z i).toNat < 2 * half m aSq ε :=
  (Int.toNat_lt (mem_kept.1 hz i).1).2 (mod_cast (mem_kept.1 hz i).2)

private theorem mass_of_notMem (hz : z ∉ kept aSq ε G sSq) : mass aSq ε G sSq z = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt mem_kept.2 hz)
  refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.2 fun nonneg => ?_)
  rw [weights, kleinWeight, ite_eq_right fun l => hi ⟨nonneg, ((Int.toNat_lt nonneg).1 l).trans_eq (Nat.cast_mul ..)⟩,
    zero_div]

private theorem mass_of_mem (hz : z ∈ kept aSq ε G sSq) : (mass aSq ε G sSq z : ℝ) =
    (∏ i, (weights m aSq ε (width aSq G sSq i) (offset aSq G sSq z i) (position aSq ε G sSq z i).toNat : ℝ)) /
      divisor aSq ε G sSq := by
  rw [mass, Rat.cast_prod, divisor, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (congrArg _ (ite_eq_left (mem_kept.1 hz i).1)).trans (by push_cast; rfl)

/-- `zᵢ + cᵢ = 2^kᵢ (yᵢ + cᵢ')` -/
theorem add_kleinCenter (i : Fin m) : z i + kleinCenter G z i =
    2 ^ Klein.exponent aSq G sSq i * (highPart aSq G sSq z i + offset aSq G sSq z i) := add_eq_two_pow_mul ..

/-- `sᵢ = 2^kᵢ sᵢ'` -/
theorem scale_eq (i : Fin m) : scale G sSq i = 2 ^ Klein.exponent aSq G sSq i * √(width aSq G sSq i) := by
  rw [← sqrt_sq (show (0 : ℝ) ≤ 2 ^ _ by positivity), ← sqrt_mul (sq_nonneg _), scale, width, pow_right_comm]
  push_cast
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_cancel₀ _ (by positivity)]

variable (h : KleinData aSq ε G sSq)
include h

/-- Appendix E: `𝓘(c')` contains all integers `y` with `|y + c'| ≤ 2 a 𝖻`. -/
theorem mem_interval {c' : ℚ} {y : ℤ} (hy : |(y : ℝ) + c'| ≤ 2 * √aSq * √(bSq m ε)) : y ∈ interval m aSq ε c' := by
  obtain ⟨two_le, sq_le⟩ := (half_isLeast h).1
  replace two_le : (2 : ℝ) ≤ half m aSq ε := mod_cast two_le
  rw [one_div, ← Rat.cast_inv, ceil_logb_two (one_lt_inv_delta1 h).le, ← bSq, Int.cast_natCast] at sq_le
  have radius_le : 2 * √aSq * √(bSq m ε) ≤ half m aSq ε - 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    rwa [mul_pow, mul_pow, sq_sqrt (mod_cast h.a_pos.le), sq_sqrt (Nat.cast_nonneg _), show (2 : ℝ) ^ 2 = 4 by norm_num]
  have near := abs_le.1 (hy.trans radius_le)
  have floor_le : (⌊c'⌋ : ℝ) ≤ c' := mod_cast Int.floor_le c'
  have lt_floor : (c' : ℝ) < ⌊c'⌋ + 1 := mod_cast Int.lt_floor_add_one c'
  exact ⟨mod_cast (by linarith : -(half m aSq ε : ℝ) < y + ⌊c'⌋),
    mod_cast (by linarith : (y : ℝ) + ⌊c'⌋ ≤ half m aSq ε)⟩

private theorem divisor_pos : 0 < divisor aSq ε G sSq :=
  Finset.prod_pos fun i _ => mul_pos (by positivity) (bound_pos h i)

/-- Appendix E, Step 2: `W(z) ≠ 0` exactly on `𝒢`. -/
theorem mass_ne_zero_iff : mass aSq ε G sSq z ≠ 0 ↔ z ∈ kept aSq ε G sSq := by
  refine ⟨not_imp_comm.1 mass_of_notMem, fun hz => (Rat.cast_pos (K := ℝ)).1 ?_ |>.ne'⟩
  rw [mass_of_mem hz]
  exact div_pos (Finset.prod_pos fun i _ => mod_cast weights_pos h i _ (position_lt hz i)) (divisor_pos h)

local notation "𝖲" => ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ))

private theorem gsSq_eq (i : Fin m) : gsSq 𝖲 i = (scale G sSq i ^ 2)⁻¹ := by
  have cast := gsSq_map (Rat.castHom ℝ) G i
  have pos : (0 : ℝ) < sSq := mod_cast h.sSq_pos
  rw [Rat.coe_castHom] at cast
  rw [gsSq_smul (inv_pos.2 pos).ne', cast, scale, sq_sqrt (div_pos pos (mod_cast gsSq_pos h.pos i)).le, inv_div,
    div_eq_inv_mul]

private theorem arg_eq (z : Fin m → ℤ) (i : Fin m) : gsSq 𝖲 i * (z i - gsCenter 𝖲 (fun j => z j) i) ^ 2 =
    (highPart aSq G sSq z i + offset aSq G sSq z i) ^ 2 / width aSq G sSq i := by
  rw [gsSq_mul_sq_eq h.pos h.sSq_pos, sq_div_eq (Klein.exponent aSq G sSq i)]
  simp [highPart, offset, width]

private theorem gaussianWeight_eq (z : Fin m → ℤ) (i : Fin m) :
    gaussianWeight √(width aSq G sSq i) (highPart aSq G sSq z i + offset aSq G sSq z i : ℝ) =
      exp (-π * ((highPart aSq G sSq z i + offset aSq G sSq z i) ^ 2 / width aSq G sSq i)) := by
  rw [gaussianWeight, norm_eq_abs, sq_abs, sq_sqrt (h.width_pos i).le]

/-- Appendix E: `ρ_s(e_z) = ∏ᵢ ρ_{sᵢ'}(yᵢ + cᵢ')`. -/
theorem exp_eq_prod_gaussianWeight (z : Fin m → ℤ) : exp (-π * quad 𝖲 fun j => z j) =
    ∏ i, gaussianWeight √(width aSq G sSq i) (highPart aSq G sSq z i + offset aSq G sSq z i : ℝ) := by
  simp only [exp_quad_eq_prod h.posDef, arg_eq h, gaussianWeight_eq h]

/-- Appendix E, Step 2: `ρ_s(e_z) ≤ P W(z) ≤ (1 + δ₁)^m ρ_s(e_z)` on `𝒢`. -/
theorem mass_mem (hz : z ∈ kept aSq ε G sSq) :
    exp (-π * quad 𝖲 fun j => z j) ≤ divisor aSq ε G sSq * mass aSq ε G sSq z ∧
      divisor aSq ε G sSq * mass aSq ε G sSq z ≤ (1 + delta1 m ε) ^ m * exp (-π * quad 𝖲 fun j => z j) := by
  have ht := position_lt hz
  have e (i) : exp (-π * kleinArg (half m aSq ε) (width aSq G sSq i) (offset aSq G sSq z i)
      (position aSq ε G sSq z i).toNat) =
      gaussianWeight √(width aSq G sSq i) (highPart aSq G sSq z i + offset aSq G sSq z i : ℝ) := by
    rw [gaussianWeight_eq h, kleinArg, ← Int.cast_natCast, Int.toNat_of_nonneg (mem_kept.1 hz i).1, position]
    push_cast
    ring_nf
  rw [mass_of_mem hz, mul_div_cancel₀ _ (divisor_pos h).ne', exp_eq_prod_gaussianWeight h, ← Fin.prod_const,
    ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => (gaussianWeight_pos ..).le) fun i _ => e i ▸ (weights_mem h i _ (ht i)).1,
    Finset.prod_le_prod₀ (fun i _ => mod_cast (weights_pos h i _ (ht i)).le) fun i _ =>
      e i ▸ (weights_mem h i _ (ht i)).2⟩

/-- Appendix E, Step 2: if `z ∉ 𝒢`, then `|yᵢ + cᵢ'| > 𝖻 sᵢ'` for some `i`, as `2 a 𝖻 ≥ 𝖻 sᵢ'`. -/
theorem exists_lt_of_notMem (hz : z ∉ kept aSq ε G sSq) :
    ∃ i, √(bSq m ε) * √(width aSq G sSq i) < |(highPart aSq G sSq z i + offset aSq G sSq z i : ℝ)| :=
  (not_forall.1 hz).imp fun i hi => lt_of_le_of_lt
    (by rw [mul_comm]; gcongr; exact (h.sqrt_width_mem i).2) (not_le.1 (mt (mem_interval h) hi))

/-- Appendix E, Step 2: `|yᵢ + cᵢ'| > 𝖻 sᵢ'` holds with probability at most `exp (-𝖻²) ≤ δ₁`. -/
theorem pr_lt_le (i : Fin m) : (formLaw 𝖲 0).prob {z | √(bSq m ε) * √(width aSq G sSq i) <
    |(highPart aSq G sSq z i + offset aSq G sSq z i : ℝ)|} ≤ exp (-bSq m ε) ∧ exp (-bSq m ε) ≤ delta1 m ε := by
  have exp_le : exp (-bSq m ε) ≤ 2⁻¹ ^ bSq m ε := by logs
  refine ⟨(PMF.pr_mono _ fun z hz => ?_).trans (tail h.posDef i (mod_cast bSq_pos h)), exp_le.trans (pow_bSq_le h)⟩
  have := pow_le_pow_left₀ (by positivity) (Set.mem_ofPred_eq ▸ hz).le 2
  rwa [mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (h.width_pos i).le, sq_abs, ← le_div_iff₀ (h.width_pos i),
    ← arg_eq h] at this

/-- Appendix E, Step 2: `D_𝒢 ≥ 1 - m δ₁ = 1 - ε² / 2^6`. -/
theorem le_pr_kept : 1 - m * delta1 m ε ≤ (formLaw 𝖲 0).prob (kept aSq ε G sSq) ∧
    (1 - m * delta1 m ε : ℝ) = 1 - ε ^ 2 / 2 ^ 6 := by
  have := (PMF.pr_le_sum_of_subset _ fun z (hz : z ∈ (kept aSq ε G sSq)ᶜ) => exists_lt_of_notMem h hz).trans
    (Finset.sum_le_sum fun i _ => (pr_lt_le h i).1.trans (pr_lt_le h i).2)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, PMF.pr_compl] at this
  exact ⟨by linarith, congrArg _ (mod_cast mul_delta1 h)⟩

/-- Appendix E, Step 2: `ρ_s(L) ≥ ∏ᵢ sᵢ`. -/
theorem prod_scale_le : ∏ i, scale G sSq i ≤ formMass 𝖲 0 := by
  refine le_of_eq_of_le ?_ (inv_sqrt_det_le_formMass h.posDef)
  rw [det_eq_prod_gsSq (gsSq_ne_zero h.posDef), sqrt_prod _ fun i _ => (gsSq_pos h.posDef i).le,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [gsSq_eq h, sqrt_inv, inv_inv, scale, sqrt_sq (sqrt_nonneg _)]

/-- Appendix E, Step 2: `P ≤ (1 + δ₁)^(2m) (1 + δ₀)^m ∏ᵢ sᵢ`. -/
theorem divisor_le : divisor aSq ε G sSq ≤ (1 + delta1 m ε) ^ (2 * m) * (1 + delta0 m) ^ m * ∏ i, scale G sSq i := by
  rw [pow_mul, ← mul_pow, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => (mul_pos (by positivity) (bound_pos h i)).le) fun i _ => ?_
  rw [scale_eq (aSq := aSq), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound_mem h i).2 (by positivity)

local notation "𝗉" => (∑' z, (mass aSq ε G sSq z : ℝ))
local notation "𝖣" => PMF.prob (formLaw 𝖲 0) (kept aSq ε G sSq)

private theorem mul_delta1_le : (m * delta1 m ε : ℝ) ≤ 1 / 256 := by
  simpa using (Rat.cast_le (K := ℝ)).2 (delta1_mem h).2

/-- Step 2: `D_𝒢 ≥ 1 - 2^(-8)`. -/
private theorem one_sub_le_pr_kept : 1 - 1 / 2 ^ 8 ≤ 𝖣 := by linarith [(le_pr_kept h).1, mul_delta1_le h]

private theorem enclosed : Enclosed (formLaw 𝖲 0) (kept aSq ε G sSq) (fun z => (mass aSq ε G sSq z : ℝ))
    (formMass 𝖲 0 / divisor aSq ε G sSq) ((1 + delta1 m ε) ^ m) where
  factor_pos := div_pos (formMass_pos h.posDef 0) (divisor_pos h)
  pr_pos := lt_of_lt_of_le (by norm_num) (one_sub_le_pr_kept h)
  outside z hz := mod_cast mass_of_notMem hz
  inside z hz := by
    have cancel (x P : ℝ) : formMass 𝖲 0 / P * (x / formMass 𝖲 0) = x / P := by
      rw [div_mul_div_comm, mul_comm P, mul_div_mul_left _ _ (formMass_pos h.posDef 0).ne']
    simp only [formLaw_real h.posDef, mul_assoc, Pi.zero_apply, sub_zero, cancel]
    rw [div_le_iff₀' (divisor_pos h), ← mul_div_assoc, le_div_iff₀' (divisor_pos h)]
    exact mass_mem h hz

/-- Appendix E, Step 2: `D_𝒢 ρ_s(L) / P ≤ p ≤ (1 + δ₁)^m D_𝒢 ρ_s(L) / P`. -/
theorem tsum_mass_mem : 𝖣 * formMass 𝖲 0 / divisor aSq ε G sSq ≤ 𝗉 ∧
    𝗉 ≤ (1 + delta1 m ε) ^ m * 𝖣 * formMass 𝖲 0 / divisor aSq ε G sSq :=
  ⟨le_of_eq_of_le (by ring) (enclosed h).le_tsum, (enclosed h).tsum_le.trans_eq (by ring)⟩

/-- Step 2: `P ≤ exp (2 m δ₁ + m δ₀) ρ_s(L)`. -/
private theorem divisor_le_exp :
    divisor aSq ε G sSq ≤ exp (2 * m * delta1 m ε + m * delta0 m) * formMass 𝖲 0 := by
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  have δ₀_nonneg : (0 : ℝ) ≤ delta0 m := by rw [delta0]; positivity
  have scales_nonneg := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => (sqrt_nonneg _ : 0 ≤ scale G sSq i)
  rw [exp_add, ← Nat.cast_ofNat, ← Nat.cast_mul]
  refine (divisor_le h).trans ?_
  gcongr
  exacts [one_add_pow_le_exp (by linarith) _, one_add_pow_le_exp (by linarith) _, prod_scale_le h]

/-- Appendix E, Step 2: `p ≥ (1 - 2^(-8)) exp (-2 m δ₁ - m δ₀) ≥ (1 - 2^(-8)) exp (-1/128 - 1/8)`. -/
theorem le_tsum_mass : (1 - 1 / 2 ^ 8) * exp (-1 / 128 - 1 / 8) ≤ 𝗉 := by
  have δ₀_eq : (m * delta0 m : ℝ) = 1 / 8 := by logs [delta0, h.rank_pos]
  have δ₁_le := mul_delta1_le h
  have ratio_ge : exp (-(2 * m * delta1 m ε) - m * delta0 m) ≤ formMass 𝖲 0 / divisor aSq ε G sSq := by
    rw [le_div_iff₀ (divisor_pos h), ← neg_add', exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact divisor_le_exp h
  calc _ ≤ (1 - 1 / 2 ^ 8) * exp (-(2 * m * delta1 m ε) - m * delta0 m) := by gcongr ?_ * exp ?_; linarith
    _ ≤ 𝖣 * (formMass 𝖲 0 / divisor aSq ε G sSq) :=
      mul_le_mul (one_sub_le_pr_kept h) ratio_ge (exp_pos _).le (PMF.pr_nonneg ..)
    _ ≤ _ := (mul_div_assoc ..).ge.trans (tsum_mass_mem h).1

/-- Appendix E, Step 2: `p ≥ 1/2`. -/
theorem half_le_tsum_mass : 1 / 2 ≤ ∑' z, (mass aSq ε G sSq z : ℝ) :=
  le_trans (by linarith [add_one_le_exp (-1 / 128 - 1 / 8)]) (le_tsum_mass h)

/-- Appendix E, Step 2: `⟨g, g^*⟩ ≥ (1 + δ₁)^(-m/2) D_𝒢^(1/2)`. -/
theorem le_tsum_sqrt_mul :
    √𝖣 / √((1 + delta1 m ε) ^ m) ≤ ∑' z, √(mass aSq ε G sSq z / 𝗉) * √((formLaw 𝖲 0).real z) :=
  (enclosed h).le_overlap

/-- Appendix E, Step 2: `‖g - g^*‖² ≤ 3 ε² / 2^6`. -/
theorem tsum_sq_sub_le_three :
    ∑' z, (√(mass aSq ε G sSq z / 𝗉) - √((formLaw 𝖲 0).real z)) ^ 2 ≤ 3 * ε ^ 2 / 2 ^ 6 := by
  have δ₁_pos : (0 : ℝ) < delta1 m ε := mod_cast (delta1_mem h).1
  have small := mul_delta1_le h
  obtain ⟨pr_ge, value⟩ := le_pr_kept h
  have pow_le : (1 + delta1 m ε : ℝ) ^ m * (1 - m * delta1 m ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (one_add_pow_le_exp (by linarith) m) (by linarith)).trans (exp_mul_one_sub_le _)
  have overlap_ge : 1 - m * delta1 m ε ≤ √𝖣 / √((1 + delta1 m ε) ^ m) := by
    rw [← sqrt_div (PMF.pr_nonneg ..), le_sqrt' (by linarith), le_div_iff₀ (by positivity)]
    calc _ = (1 + delta1 m ε : ℝ) ^ m * (1 - m * delta1 m ε) * (1 - m * delta1 m ε) := by ring
      _ ≤ 1 * (1 - m * delta1 m ε) := mul_le_mul_of_nonneg_right pow_le (by linarith)
      _ ≤ 𝖣 := (one_mul _).trans_le pr_ge
  calc _ = 2 - 2 * ∑' z, √(mass aSq ε G sSq z / 𝗉) * √((formLaw 𝖲 0).real z) := (enclosed h).tsum_sub_sq
    _ ≤ 2 - 2 * (1 - ε ^ 2 / 2 ^ 6) := by linarith [le_tsum_sqrt_mul h]
    _ ≤ _ := by linarith [sq_nonneg (ε : ℝ)]

/-- Appendix E, Step 2: `‖g - g^*‖² ≤ ε² / 2^4`. -/
theorem tsum_sq_sub_le : ∑' z, (√(mass aSq ε G sSq z / ∑' z, (mass aSq ε G sSq z : ℝ)) -
    √((formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0).real z)) ^ 2 ≤ ε ^ 2 / 2 ^ 4 :=
  (tsum_sq_sub_le_three h).trans (by linarith [sq_nonneg (ε : ℝ)])

/-- Appendix E, Step 4: `|zᵢ + cᵢ| ≤ (n₀ + 1) sᵢ / a` on `𝒢`. -/
theorem abs_add_le (hz : z ∈ kept aSq ε G sSq) (i : Fin m) :
    |(z i + kleinCenter G z i : ℝ)| ≤ (half m aSq ε + 1) * scale G sSq i / √aSq := by
  have scaled := congrArg (Rat.cast : ℚ → ℝ) (add_kleinCenter (aSq := aSq) (sSq := sSq) (G := G) (z := z) i)
  have near := (Rat.cast_le (K := ℝ)).2 (abs_le_of_mem_interval (hz i))
  push_cast at scaled near
  rw [scaled, abs_mul, abs_of_nonneg (by positivity), scale_eq (aSq := aSq),
    le_div_iff₀ (sqrt_pos.2 (mod_cast h.a_pos)), mul_left_comm, mul_assoc]
  gcongr
  exact (h.width_mem i).1

/-- Appendix E, Step 4: hence the registers hold the coordinates of all `z ∈ 𝒢`. -/
theorem valMinAbs_of_mem {K w : ℕ} (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w)
    (hz : z ∈ kept aSq ε G sSq) (i : Fin m) : (z i : ZMod (2 ^ w)).valMinAbs = z i := by
  refine ZMod.valMinAbs_intCast (two_mul_abs_lt_of_abs_add_le hK.mu fun j _ => ?_) hw
  suffices |(z j + kleinCenter G z j : ℝ)| ≤ 2 ^ (K + 1 + half m aSq ε) from mod_cast this
  calc _ ≤ (half m aSq ε + 1) * scale G sSq j / √aSq := abs_add_le h hz j
    _ ≤ 2 ^ half m aSq ε * (2 ^ K * (2 * √aSq)) / √aSq := by
      rw [scale_eq (aSq := aSq)]
      gcongr
      exacts [mod_cast (half m aSq ε).lt_two_pow_self, one_le_two, hK.exp j, (h.sqrt_width_mem j).2]
    _ = _ := by field_simp; ring

end Fine

end QL

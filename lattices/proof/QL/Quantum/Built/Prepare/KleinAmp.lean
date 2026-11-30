/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Schmidt.Klein
public import QLStatement.Base.Routines.Klein
import QL.Algo.Lattice.Rat.GsList
import Mathlib.Algebra.Order.Star.Real
import QL.Num.Logs.Basic
import QL.Gauss.Schmidt.Mass
import QL.LinAlg.Form.Rational
import QL.Gauss.Int.Law
import QL.Num.Rat.Root

/-! # The amplitudes that the circuit of P01 Lemma A.11 prepares, and their distance from the Gaussian ones

All data are rational: `σ = sᵢ²`, `σ' = sᵢ'²`, and `w x` stands for `exp(-π x)`. -/

public section

namespace QL

open Klein
open scoped Real

/-- The amplitude of the value `z = 2^k y + u` of one coordinate, for the center `c`. -/
@[expose] noncomputable def kleinAmp₁ (w : ℚ → ℚ) (n₀ k : ℕ) (σ c : ℚ) (z : ℤ) : ℝ :=
  let c' : ℚ := (c + (z % 2 ^ k : ℤ)) / 2 ^ k
  let t : ℤ := z / 2 ^ k + ⌊c'⌋ + n₀ - 1
  if 0 ≤ t then
    √(kleinWeight w n₀ (σ / 4 ^ k) c' t.toNat / ∑ t' ∈ Finset.range (2 * n₀), kleinWeight w n₀ (σ / 4 ^ k) c' t' : ℚ) /
      √2 ^ k
  else 0

variable {m : ℕ}

namespace Klein

variable (aSq : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (i : Fin m)

/-- `kᵢ` -/
@[expose] def exponent : ℕ := kleinExp (sSq / gsSq G i) aSq

/-- `sᵢ'²` -/
@[expose] def width : ℚ := sSq / gsSq G i / 4 ^ exponent aSq G sSq i

theorem numbers_eq : numbers aSq G sSq i = (exponent aSq G sSq i, width aSq G sSq i, fun j => gsMu G j i) := rfl

end Klein

/-- The factor of the coordinate `i`. -/
@[expose]
noncomputable def kleinFactor (w : ℚ → ℚ) (n₀ : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq aSq : ℚ) (z : Fin m → ℤ)
    (i : Fin m) : ℝ :=
  kleinAmp₁ w n₀ (kleinExp (sSq / gsSq G i) aSq) (sSq / gsSq G i) (kleinCenter G z i) (z i)

/-- The amplitude of `z`. -/
@[expose] noncomputable def kleinAmp (w : ℚ → ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq aSq ε : ℚ) (z : Fin m → ℤ) : ℝ :=
  ∏ i, kleinFactor w (half m aSq ε) G sSq aSq z i

variable {w : ℚ → ℚ} {G : Matrix (Fin m) (Fin m) ℚ} {σ σ' c c' sSq aSq η ε : ℚ} {n₀ k : ℕ}

/-- PAPER. P01 Lemma A.11, proof: `sᵢ' = sᵢ / 2^kᵢ ∈ [a, 2a)`, in squares, for `σ = sᵢ²`. -/
theorem kleinExp_spec {σ aSq : ℚ} (ha : 0 < aSq) (h : aSq ≤ σ) :
    aSq ≤ σ / 4 ^ kleinExp σ aSq ∧ σ / 4 ^ kleinExp σ aSq < 4 * aSq := by
  have h0 : ⌊σ / aSq⌋₊ ≠ 0 := (Nat.floor_pos.2 ((one_le_div ha).2 h)).ne'
  have hq : 0 ≤ σ / aSq := div_nonneg (ha.le.trans h) ha.le
  have lower : (4 : ℚ) ^ kleinExp σ aSq ≤ σ / aSq := mod_cast (Nat.le_floor_iff hq).1 (Nat.pow_log_le_self 4 h0)
  have upper : σ / aSq < 4 ^ (kleinExp σ aSq + 1) :=
    mod_cast (Nat.floor_lt hq).1 (Nat.lt_pow_succ_log_self (b := 4) (by norm_num) ⌊σ / aSq⌋₊)
  rw [le_div_iff₀ ha] at lower
  rw [div_lt_iff₀ ha, pow_succ] at upper
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- PAPER. P01 Lemma A.11, proof, Step 2: `kleinHalf` is the least integer `n₀ ≥ 2` with `(n₀ - 2)² ≥ 4 a² ⌈log x⌉`. -/
theorem kleinHalf_isLeast {aSq x : ℚ} (ha : 0 < aSq) (hx : 1 < x) :
    IsLeast {n : ℕ | 2 ≤ n ∧ 4 * (aSq : ℝ) * ⌈Real.logb 2 x⌉ ≤ ((n : ℝ) - 2) ^ 2} (kleinHalf aSq x) := by
  have hl : 0 < ceilLog x := lt_ceilLog_iff.2 hx
  have key (n : ℕ) : 4 * (aSq : ℝ) * ⌈Real.logb 2 x⌉ ≤ (((n + 2 : ℕ) : ℝ) - 2) ^ 2 ↔
      ceilSqrt (4 * aSq * ceilLog x) ≤ n := by
    rw [ceil_logb_two hx.le, ceilSqrt_le_iff, ← Rat.cast_le (K := ℝ)]
    simp
  rw [show kleinHalf aSq x = ceilSqrt (4 * aSq * ceilLog x) + 2 by
    rw [← sqrtUp_of_pos (by positivity), sqrtUp_eq, kleinHalf]]
  refine ⟨⟨by omega, (key _).2 le_rfl⟩, fun n ⟨h2, hn⟩ => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
  exact Nat.add_le_add_right ((key n).1 hn) 2

theorem kleinCenter_congr (G : Matrix (Fin m) (Fin m) ℚ) {z z' : Fin m → ℤ} {i : Fin m} (h : ∀ j, i < j → z j = z' j) :
    kleinCenter G z i = kleinCenter G z' i :=
  Finset.sum_congr rfl fun j _ => by
    rcases lt_or_ge i j with l | l
    · rw [h j l]
    · simp [gsMu_eq_zero G l]

/-- The contribution of the coordinate `i` to the exponent of `ρ_s`. -/
theorem gsSq_mul_sq_eq (hG : G.PosDef) (hs : 0 < sSq) (z : Fin m → ℤ) (i : Fin m) :
    gsSq ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) i *
      (z i - gsCenter ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) (fun j => z j) i) ^ 2 =
      ((z i + kleinCenter G z i) ^ 2 / (sSq / gsSq G i) : ℚ) := by
  have scale : (sSq : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mod_cast hs.ne')
  have length := gsSq_map (Rat.castHom ℝ) G i
  have coeff (j) := gsMu_map (Rat.castHom ℝ) G j i
  have pos : ((gsSq G i : ℚ) : ℝ) ≠ 0 := mod_cast (gsSq_pos hG i).ne'
  rw [Rat.coe_castHom] at length coeff
  rw [gsSq_smul scale, length, gsCenter]
  simp only [gsMu_smul scale, coeff, kleinCenter]
  push_cast
  field

/-- `z + c = 2^k (y + c')` for `z = 2^k y + u` and `c' = (c + u) / 2^k`. -/
theorem add_eq_two_pow_mul (k : ℕ) (c : ℚ) (z : ℤ) :
    z + c = 2 ^ k * ((z / 2 ^ k : ℤ) + (c + (z % 2 ^ k : ℤ)) / 2 ^ k) := by
  have digits : (z : ℚ) = 2 ^ k * (z / 2 ^ k : ℤ) + (z % 2 ^ k : ℤ) := mod_cast (Int.mul_ediv_add_emod z _).symm
  rw [mul_add, mul_div_cancel₀ _ (by positivity)]
  linarith

/-- Proof of A.11: `ρ_{sᵢ}(zᵢ + cᵢ) = ρ_{sᵢ'}(yᵢ + cᵢ')`, in the exponents. -/
theorem sq_div_eq (k : ℕ) (σ c : ℚ) (z : ℤ) :
    (z + c) ^ 2 / σ = ((z / 2 ^ k : ℤ) + (c + (z % 2 ^ k : ℤ)) / 2 ^ k) ^ 2 / (σ / 4 ^ k) := by
  rw [add_eq_two_pow_mul k, mul_pow, pow_right_comm, div_div_eq_mul_div, mul_comm]
  norm_num

/-- The hypotheses of P01 Lemma A.11. -/
@[sign] structure KleinData (aSq ε : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) : Prop where
  pos : G.PosDef
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  a_pos : 0 < aSq
  a_large : Real.exp (-π * aSq) ≤ 1 / (24 * m)
  wide : ∀ i, aSq * gsSq G i ≤ sSq

namespace KleinData

variable (h : KleinData aSq ε G sSq)
include h

@[sign] theorem rank_pos : 0 < m := Nat.pos_of_ne_zero fun e => by
  simpa [e, (Real.exp_pos _).not_ge] using h.a_large

theorem eta_mem : 0 < eta m ε ∧ eta m ε ≤ 1 / 64 := by logs [eta, h.ε_le]

theorem eta_lt_one : eta m ε < 1 := h.eta_mem.2.trans_lt (by norm_num)

/-- Proof of A.11, Step 2: `n₀ ≥ 2` is the least integer with `(n₀ - 2)² ≥ 4 a² ⌈log(8/η²)⌉`. -/
theorem half_isLeast : IsLeast
    {n : ℕ | 2 ≤ n ∧ 4 * (aSq : ℝ) * ⌈Real.logb 2 (8 / eta m ε ^ 2 : ℚ)⌉ ≤ ((n : ℝ) - 2) ^ 2} (half m aSq ε) :=
  kleinHalf_isLeast h.a_pos ((one_lt_div (pow_pos h.eta_mem.1 2)).2 (by nlinarith [h.eta_mem]))

/-- Proof of A.11: `a ≥ 1`. -/
theorem one_le_sqrt : 1 ≤ √(aSq : ℝ) :=
  one_le_of_exp_le h.rank_pos (by positivity) (by rw [Real.sq_sqrt (by positivity)]; exact h.a_large)

theorem width_mem (i : Fin m) : aSq ≤ width aSq G sSq i ∧ width aSq G sSq i < 4 * aSq :=
  kleinExp_spec h.a_pos ((le_div_iff₀ (gsSq_pos h.pos i)).2 (h.wide i))

theorem one_le_width (i : Fin m) : 1 ≤ width aSq G sSq i :=
  le_trans (mod_cast Real.one_le_sqrt.1 h.one_le_sqrt) (h.width_mem i).1

theorem width_pos (i : Fin m) : (0 : ℝ) < width aSq G sSq i := mod_cast one_pos.trans_le (h.one_le_width i)

theorem sqrt_width_mem (i : Fin m) : √aSq ≤ √(width aSq G sSq i) ∧ √(width aSq G sSq i) ≤ 2 * √aSq := by
  logs [(h.width_mem i).1, (h.width_mem i).2]

theorem sSq_pos : 0 < sSq := (mul_pos h.a_pos (gsSq_pos h.pos ⟨0, h.rank_pos⟩)).trans_le (h.wide _)

theorem posDef : ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)).PosDef :=
  (Matrix.posDef_map_ratCast_iff.2 h.pos).smul (by positivity [h.sSq_pos])

end KleinData

/-- The arguments of `w` lie in `[0, (n₀ + 1)²]`. -/
theorem kleinArg_mem (hσ : 1 ≤ σ') (c' : ℚ) {t : ℕ} (ht : t < 2 * n₀) :
    0 ≤ kleinArg n₀ σ' c' t ∧ kleinArg n₀ σ' c' t ≤ (n₀ + 1) ^ 2 := by
  have ht' : (t : ℚ) + 1 ≤ 2 * n₀ := by exact_mod_cast ht
  have floor_le := Int.floor_le c'
  have lt_floor := Int.lt_floor_add_one c'
  exact ⟨div_nonneg (sq_nonneg _) (by linarith),
    (div_le_self (sq_nonneg _) hσ).trans (sq_le_sq' (by linarith) (by linarith))⟩

/-- `w` agrees with `exp(-π x)` up to a factor in `[1 - η, 1 + η]` on the arguments that occur. -/
@[expose] def KleinApprox (w : ℚ → ℚ) (η : ℚ) (n₀ : ℕ) : Prop :=
  ∀ x : ℚ, 0 ≤ x → x ≤ (n₀ + 1) ^ 2 → (1 - η) * Real.exp (-π * x) ≤ w x ∧ w x ≤ (1 + η) * Real.exp (-π * x)

theorem KleinApprox.weight_pos (hw : KleinApprox w η n₀) (hη : η < 1) (hσ : 1 ≤ σ') (c' : ℚ) {t : ℕ}
    (ht : t < 2 * n₀) : 0 < kleinWeight w n₀ σ' c' t := by
  have h := kleinArg_mem hσ c' ht
  have hη' : (η : ℝ) < 1 := by exact_mod_cast hη
  rw [kleinWeight, ite_eq_left ht, ← Rat.cast_pos (K := ℝ)]
  exact (mul_pos (sub_pos.2 hη') (Real.exp_pos _)).trans_le (hw _ h.1 h.2).1

/-- The state of `z = 2^k y + u` for the uniform superposition of the `u` and the state `F c'` of `y`. -/
private noncomputable def split (F : ℚ → ℤ → ℝ) (k : ℕ) (c : ℚ) (z : ℤ) : ℝ :=
  F ((c + (z % 2 ^ k : ℤ)) / 2 ^ k) (z / 2 ^ k) / √2 ^ k

private theorem split_digits (F : ℚ → ℤ → ℝ) (c : ℚ) (x : Fin (2 ^ k) × ℤ) :
    split F k c (((Equiv.prodComm _ _).trans (Int.divModEquiv (2 ^ k)).symm) x) =
      (√2 ^ k)⁻¹ * F ((c + (x.1 : ℤ)) / 2 ^ k) x.2 := by
  have h := (Int.ediv_emod_unique (a := x.2 * 2 ^ k + x.1) (b := 2 ^ k) (r := x.1) (q := x.2) (by positivity)).2
    ⟨by ring, by positivity, by exact_mod_cast x.1.2⟩
  simp [split, h.1, h.2, div_eq_inv_mul]

private theorem unitVec_uniform : UnitVec fun _ : Fin (2 ^ k) => (√2 ^ k)⁻¹ := by
  simpa [UnitVec, pow_right_comm _ k] using hasSum_fintype fun _ : Fin (2 ^ k) => ((2 : ℝ) ^ k)⁻¹

private theorem unitVec_split {F : ℚ → ℤ → ℝ} (h : ∀ c, UnitVec (F c)) (c : ℚ) : UnitVec (split F k c) :=
  ((Equiv.prodComm _ _).trans (Int.divModEquiv (2 ^ k)).symm).hasSum_iff.1 <| by
    simpa only [Function.comp_def, split_digits] using
      (unitVec_uniform (k := k)).mul fun u => h ((c + (u : ℤ)) / 2 ^ k)

private theorem l2Le_split {F F' : ℚ → ℤ → ℝ} {δ : ℝ} (h : ∀ c, L2Le (fun y => F c y - F' c y) δ) (c : ℚ) :
    L2Le (fun z => split F k c z - split F' k c z) δ :=
  .of_equiv ((Equiv.prodComm _ _).trans (Int.divModEquiv (2 ^ k)).symm) <| by
    simpa only [split_digits, one_mul, mul_sub] using
      (unitVec_uniform (k := k)).l2Le.mul (fun u => h ((c + (u : ℤ)) / 2 ^ k)) (h c).nonneg

/-- The `2 n₀` integers of Step 2. -/
private def window (n₀ : ℕ) (c' : ℚ) : Finset ℤ := Finset.Ioc (-n₀ - ⌊c'⌋) (n₀ - ⌊c'⌋)

/-- The state of `y` after the truncation. -/
private noncomputable def truncated (w : ℚ → ℚ) (n₀ : ℕ) (σ' c' : ℚ) (y : ℤ) : ℝ :=
  if y ∈ window n₀ c' then √(w ((y + c') ^ 2 / σ') / ∑ u ∈ window n₀ c', (w ((u + c') ^ 2 / σ') : ℝ)) else 0

private theorem kleinArg_toNat {y : ℤ} (h : 0 ≤ y + ⌊c'⌋ + n₀ - 1) :
    kleinArg n₀ σ' c' (y + ⌊c'⌋ + n₀ - 1).toNat = (y + c') ^ 2 / σ' := by
  rw [kleinArg, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  push_cast
  ring

private theorem kleinAmp₁_eq : kleinAmp₁ w n₀ k σ c = split (truncated w n₀ (σ / 4 ^ k)) k c := by
  funext z
  simp only [kleinAmp₁, split, truncated]
  generalize (c + (z % 2 ^ k : ℤ)) / 2 ^ k = c'
  generalize z / 2 ^ k = y
  have hs : ∑ t ∈ Finset.range (2 * n₀), kleinWeight w n₀ (σ / 4 ^ k) c' t =
      ∑ u ∈ window n₀ c', w ((u + c') ^ 2 / (σ / 4 ^ k)) :=
    (Finset.sum_nbij' (fun u => (u + ⌊c'⌋ + n₀ - 1).toNat) (fun t => t - n₀ + 1 - ⌊c'⌋) (by grind [window])
      (by grind [window]) (by grind [window]) (by grind) fun u hu => by
        rw [kleinWeight, ite_eq_left (by grind [window]), kleinArg_toNat (by grind [window])]).symm
  rw [hs, kleinWeight]
  by_cases h : y ∈ window n₀ c'
  · rw [ite_eq_left (by grind [window]), ite_eq_left (by grind [window]), ite_eq_left h,
      kleinArg_toNat (by grind [window])]
    simp
  · rw [ite_eq_right h]
    split_ifs
    · grind [window]
    · simp
    · simp

private theorem KleinApprox.window (hw : KleinApprox w η n₀) (hσ : 1 ≤ σ') {y : ℤ} (hy : y ∈ window n₀ c') :
    (1 - η) * Real.exp (-π * ((y + c') ^ 2 / σ')) ≤ w ((y + c') ^ 2 / σ') ∧
      w ((y + c') ^ 2 / σ') ≤ (1 + η) * Real.exp (-π * ((y + c') ^ 2 / σ')) := by
  have h := kleinArg_mem (n₀ := n₀) hσ c' (t := (y + ⌊c'⌋ + n₀ - 1).toNat) (by grind [QL.window])
  rw [kleinArg_toNat (by grind [QL.window])] at h
  exact_mod_cast hw _ h.1 h.2

private theorem KleinApprox.unitVec (hw : KleinApprox w η n₀) (hη : η < 1) (hn : 1 ≤ n₀) (hσ : 1 ≤ σ') (c' : ℚ) :
    UnitVec (truncated w n₀ σ' c') := by
  have hη' : (η : ℝ) < 1 := by exact_mod_cast hη
  have hp (y : ℤ) (hy : y ∈ QL.window n₀ c') : (0 : ℝ) < w ((y + c') ^ 2 / σ') :=
    (mul_pos (sub_pos.2 hη') (Real.exp_pos _)).trans_le (hw.window hσ hy).1
  have hW := Finset.sum_pos hp (Finset.nonempty_Ioc.2 (by omega))
  have e : ∑ y ∈ QL.window n₀ c', truncated w n₀ σ' c' y ^ 2 = 1 := by
    rw [← div_self hW.ne', Finset.sum_div]
    exact Finset.sum_congr rfl fun y hy => by
      rw [truncated, ite_eq_left hy, Real.sq_sqrt (div_pos (hp y hy) hW).le]
  simp only [UnitVec, Real.norm_eq_abs, sq_abs]
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero fun y hy => by simp [truncated, hy]

theorem window_of_kleinAmp₁_ne_zero {z t : ℤ} (h : kleinAmp₁ w n₀ k σ c z ≠ 0)
    (ht : t = z / 2 ^ k + ⌊(c + (z % 2 ^ k : ℤ)) / 2 ^ k⌋ + n₀ - 1) : 0 ≤ t ∧ t.toNat < 2 * n₀ :=
  have ⟨h₀, h⟩ := ite_ne_right_iff.1 h
  ht ▸ ⟨h₀, by_contra fun ht => h (by rw [kleinWeight, ite_eq_right ht]; simp)⟩

/-- The support of one register. -/
theorem abs_add_le_of_kleinAmp₁_ne_zero {K : ℕ} (hk : k ≤ K) {z : ℤ} (h : kleinAmp₁ w n₀ k σ c z ≠ 0) :
    |z + c| ≤ 2 ^ (K + 1 + n₀) := by
  obtain ⟨low, high⟩ := window_of_kleinAmp₁_ne_zero h rfl
  rw [Int.toNat_lt low, ← Int.add_one_le_iff] at high
  rw [add_eq_two_pow_mul k, abs_mul, abs_of_pos (by positivity), pow_add _ _ n₀]
  generalize (c + (z % 2 ^ k : ℤ)) / 2 ^ k = c', z / 2 ^ k = y at *
  have window : (n₀ + 1 : ℚ) ≤ 2 ^ n₀ := mod_cast n₀.lt_two_pow_self
  qify at low high
  gcongr
  exacts [one_le_two, hk.trans K.le_succ,
    abs_le.2 ⟨by linarith [Int.floor_le c'], by linarith [Int.lt_floor_add_one c']⟩]

/-- A bound for integers that are near their centers, from the last coordinate to the `i`-th. -/
theorem two_mul_abs_lt_of_abs_add_le {K e : ℕ} (hμ : ∀ j i, |gsMu G j i| ≤ 2 ^ K) {z : Fin m → ℤ} {i : Fin m}
    (h : ∀ j, i ≤ j → |z j + kleinCenter G z j| ≤ 2 ^ (K + 1 + e)) : 2 * |z i| < 2 ^ kleinWidth m K e := by
  let x : Fin m → ℚ := fun j => if i ≤ j then z j else 0
  have near (j) : |x j| ≤ 2 ^ (K + 1 + e) + |∑ l, gsMu G l j * x l| := by
    by_cases hj : i ≤ j
    · have e : ∑ l, gsMu G l j * x l = kleinCenter G z j := Finset.sum_congr rfl fun l _ => by
        rcases le_total l j with hl | hl
        · simp [gsMu_eq_zero G hl]
        · simp [x, hj.trans hl]
      have := abs_sub (z j + kleinCenter G z j) (kleinCenter G z j)
      simp only [e, x, hj, ite_true, add_sub_cancel_right] at this ⊢
      linarith [h j hj]
    · simp only [x, hj, ite_false, abs_zero]
      positivity
  have sum := sum_abs_le_of_later (by positivity) (by positivity) (fun j i => gsMu_eq_zero G) hμ near
  have one : (1 : ℚ) ≤ 2 ^ K := one_le_pow₀ one_le_two
  qify
  calc (2 * |(z i : ℚ)|) = 2 * |x i| := by simp [x]
    _ ≤ 2 * (2 ^ (K + 1 + e) * (2 + 2 ^ K) ^ m) := by
      gcongr
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans sum
    _ ≤ 2 * (2 ^ (K + 1 + e) * (2 ^ (K + 2)) ^ m) := by gcongr; linarith [pow_add (2 : ℚ) K 2]
    _ < 2 * (2 ^ (K + 2 + e) * (2 ^ (K + 2)) ^ m) := by gcongr; exacts [one_lt_two, by omega]
    _ = _ := by rw [kleinWidth, ← pow_mul]; ring

/-- The same for a new value `v` of the `i`-th integer. -/
theorem two_mul_abs_lt_of_later {K e : ℕ} (hμ : ∀ j i, |gsMu G j i| ≤ 2 ^ K) {z : Fin m → ℤ} {i : Fin m} {v : ℤ}
    (later : ∀ j, i < j → |z j + kleinCenter G z j| ≤ 2 ^ (K + 1 + e))
    (here : |v + kleinCenter G z i| ≤ 2 ^ (K + 1 + e)) : 2 * |v| < 2 ^ kleinWidth m K e := by
  refine lt_of_eq_of_lt (by simp) (two_mul_abs_lt_of_abs_add_le hμ (z := Function.update z i v) (i := i) fun j hj => ?_)
  rw [kleinCenter_congr G fun l hl => Function.update_of_ne (hj.trans_lt hl).ne' ..]
  obtain rfl | hj := hj.eq_or_lt
  exacts [by rwa [Function.update_self], by rw [Function.update_of_ne hj.ne']; exact later j hj]

theorem kleinFactor_congr {z z' : Fin m → ℤ} {i : Fin m} (h : ∀ j, i ≤ j → z j = z' j) :
    kleinFactor w n₀ G sSq aSq z i = kleinFactor w n₀ G sSq aSq z' i := by
  rw [kleinFactor, h i le_rfl, kleinCenter_congr G fun j hj => h j hj.le, kleinFactor]

/-- The amplitude of `y` in the Gaussian state on `ℤ` of squared width `σ'` and center `-c'`. -/
@[expose] noncomputable def intAmp (σ' c' : ℚ) (y : ℤ) : ℝ := √((integerGaussianAt √σ' (-c')).real y)

theorem intAmp_sq (hσ : 0 < σ') (c' : ℚ) (y : ℤ) :
    intAmp σ' c' y ^ 2 = Real.exp (-π * ((y + c') ^ 2 / σ')) / intMass √σ' (-c') := by
  have h : (0 : ℝ) < σ' := by exact_mod_cast hσ
  rw [intAmp, Real.sq_sqrt (PMF.real_nonneg ..), integerGaussianAt_eq (Real.sqrt_pos.2 h),
      gaussianLaw_real (gaussSummable_int (Real.sqrt_pos.2 h) _),
    Real.sq_sqrt h.le, sub_neg_eq_add, intMass, Real.sq_sqrt h.le]

theorem unitVec_intAmp (σ' c' : ℚ) : UnitVec (intAmp σ' c') := by
  simpa only [UnitVec, Real.norm_eq_abs, sq_abs, intAmp, Real.sq_sqrt (PMF.real_nonneg ..)] using
    (integerGaussianAt √σ' (-c')).hasSum_real

/-- Proof of A.11, Step 2: the state of the register of a coordinate is prepared within `2η`. -/
private theorem KleinData.l2Le_truncated (h : KleinData aSq ε G sSq) (hw : KleinApprox w (eta m ε) (half m aSq ε))
    (i : Fin m) (c' : ℚ) : L2Le (fun y => truncated w (half m aSq ε) (width aSq G sSq i) c' y -
      intAmp (width aSq G sSq i) c' y) (2 * eta m ε) := by
  have square := Real.sq_sqrt (x := aSq) (by positivity)
  have hη0 : (0 : ℝ) < eta m ε := mod_cast h.eta_mem.1
  have hη1 : (eta m ε : ℝ) ≤ 1 / 64 := by simpa using Rat.cast_le (K := ℝ).2 h.eta_mem.2
  obtain ⟨hn, hn'⟩ := h.half_isLeast.1
  push_cast at hn'
  have omitted := klein_omitted (c := c') h.one_le_sqrt (h.sqrt_width_mem i).1 (h.sqrt_width_mem i).2 hη0 hη1 hn
    (square.symm ▸ hn')
  have wide := h.one_le_width i
  have hK := intMass_pos (Real.sqrt_pos.2 (h.width_pos i)) (-c')
  generalize half m aSq ε = n₀, width aSq G sSq i = σ' at *
  set q := integerGaussianAt √σ' (-c')
  refine .of_le (by positivity) (fun _ => (sq_abs _).le) ?_ (klein_window q (window n₀ c')
    (w := fun y => w ((y + c') ^ 2 / σ')) hK hη0 hη1
    (le_of_eq_of_le (congrArg _ (by ext; simp [window]; omega)) omitted) fun y hy => ?_)
  · rw [PMF.pr_eq_tsum]
    convert (hasSum_sum_of_ne_finset_zero (s := window n₀ c')
      (f := fun y => if y ∈ window n₀ c' then (truncated w n₀ σ' c' y - intAmp σ' c' y) ^ 2 else 0)
      fun y hy => ite_eq_right hy).add (q.summable_real.indicator _).hasSum using 2 with y
    · by_cases hy : y ∈ window n₀ c' <;> simp [hy, truncated, intAmp, q, PMF.real_nonneg]
    · exact Finset.sum_congr rfl fun y hy => by simp only [truncated, hy, ite_true, intAmp, q]
  · have e := intAmp_sq (one_pos.trans_le wide) c' y
    rw [intAmp, Real.sq_sqrt (PMF.real_nonneg ..)] at e
    rw [e, mul_div_cancel₀ _ hK.ne']
    exact hw.window wide hy

/-- The coordinates are prepared from the last to the first, each within `δ` of the state `g i cᵢ`; the law of the
product of these states is within `δ'` of `D`. -/
theorem l2Le_prod_sub_sqrt {f g : Fin m → ℚ → ℤ → ℝ} {D : PMF (Fin m → ℤ)} {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i c, UnitVec (f i c)) (hg : ∀ i c, UnitVec (g i c)) (nonneg : ∀ i c y, 0 ≤ g i c y)
    (near : ∀ i c, L2Le (fun y => f i c y - g i c y) δ)
    (ideal : ∀ {p : PMF _}, (∀ z, p.real z = ∏ i, g i (kleinCenter G z i) (z i) ^ 2) →
      L2Le (fun z => √(p.real z) - √(D.real z)) δ') :
    L2Le (fun z => ∏ i, f i (kleinCenter G z i) (z i) - √(D.real z)) (m * δ + δ') := by
  obtain ⟨unit, errors_add⟩ := l2Le_prod hδ (fun _ _ _ => kleinCenter_congr G) hf hg near
  have close := ideal (p := .ofHasSum (fun _ => sq_nonneg _) unit) fun z => by
    rw [PMF.real_ofHasSum, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  simp only [PMF.real_ofHasSum, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (Finset.prod_nonneg fun i _ => nonneg ..)]
    at close
  simpa only [sub_add_sub_cancel] using errors_add.add close

/-- Proof of Lemma A.11, Steps 1 and 2: the prepared amplitudes are within `5 m e^(-π a²) + ε/2` of the square roots of
`D_{L,s}`. -/
theorem KleinData.kleinAmp_close (h : KleinData aSq ε G sSq) (hw : KleinApprox w (eta m ε) (half m aSq ε)) :
    L2Le (fun z => kleinAmp w G sSq aSq ε z - √((formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0).real z))
      (5 * m * Real.exp (-π * aSq) + ε / 2) := by
  have square := Real.sq_sqrt (x := aSq) (by positivity)
  have step₁ {p : PMF (Fin m → ℤ)} (hp : ∀ z, p.real z =
      ∏ i, split (intAmp (width aSq G sSq i)) (exponent aSq G sSq i) (kleinCenter G z i) (z i) ^ 2) :=
    klein_ideal (p := p) h.posDef h.one_le_sqrt (square.symm ▸ h.a_large) (k := exponent aSq G sSq)
      (fun i => (h.sqrt_width_mem i).1)
      (c' := fun z i => offset (exponent aSq G sSq i) (kleinCenter G z i) (z i % 2 ^ exponent aSq G sSq i)) fun z => by
        rw [hp, exp_quad_eq_prod h.posDef, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [split, div_pow, intAmp_sq (mod_cast h.width_pos i), pow_right_comm, Real.sq_sqrt zero_le_two,
          gsSq_mul_sq_eq h.pos h.sSq_pos, sq_div_eq (exponent aSq G sSq i), offset, div_div, mul_comm (intMass ..),
          div_mul_cancel₀ _ (mul_pos (by positivity) (intMass_pos (Real.sqrt_pos.2 (h.width_pos i)) _)).ne']
        simp [width]
  have step₂ (i) := l2Le_split (k := exponent aSq G sSq i) (h.l2Le_truncated hw i)
  have close := l2Le_prod_sub_sqrt (G := G) (by positivity [h.eta_mem.1])
    (fun i => unitVec_split (hw.unitVec h.eta_lt_one (Nat.succ_pos _) (h.one_le_width i)))
    (fun i => unitVec_split (unitVec_intAmp _)) (fun _ _ _ => div_nonneg (Real.sqrt_nonneg _) (by positivity))
    step₂ step₁
  have errors : (m : ℝ) * (2 * eta m ε) ≤ ε / 2 :=
    calc (m : ℝ) * (2 * eta m ε) = ε / 16 := by rw [eta]; push_cast; field [h.rank_pos.ne']
      _ ≤ ε / 2 := by gcongr; norm_num
  simp only [kleinAmp, kleinFactor, kleinAmp₁_eq]
  exact close.mono (by rw [square]; linarith)

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Strings
public import QLStatement.P01.Text.Five.Four
import QL.P01.Adjoint.Chains.Params
import QL.P01.Adjoint.Chains.ParamsTime
public import QL.Poly.Basic
import QL.Num.Logs.Basic

/-! # The numbers of Section 37 -/

public section

namespace QL.Four

open Real QL.Adjoint

/-- PAPER. Construction 37.11: `w_W = 6 μ_c + 2 μ_b² + (2d + 4) μ_b + 6d`. -/
theorem wW_eq (c b d : ℕ) : wW c b d = 6 * c + 2 * b ^ 2 + (2 * d + 4) * b + 6 * d := by
  unfold wW n₀; ring

theorem hh_pos {c b d κ : ℕ} (hd : 1 ≤ d) : 0 < hh c b d κ :=
  Nat.mul_pos (by positivity) (Nat.pow_pos (by unfold wW; omega))

/-- Step 3 of the proof of Theorem 37.13: the number `p(i)` of applications of `Prep` in `𝒰²(i)`, for
`i = κ - 2 - h`. -/
@[expose] def pairCount (c b d : ℕ) : ℕ → ℕ
  | 0 => 2 * (c + 1) ^ 2
  | 1 => 2 * ((c + 1) ^ 3 * (b + 1))
  | h + 2 => wW c b d * pairCount c b d h

/-- The number of applications of `Prep` in `𝒰(2^j 𝔯)`, for `2 ≤ j ≤ κ`. -/
@[expose] def singleCount (c b d κ j : ℕ) : ℕ :=
  if κ - 3 ≤ j then (c + b + 1) ^ (κ - j)
  else (if j = 2 then c + b + 1 else 1) * ((b + 1) ^ 2 * (c + 1) * pairCount c b d (κ - 2 - max j 3))

/-- The number `μ̄ ∑ (1 + μ_(<i)) h_i` of applications of `Prep` in the circuit of Theorem 37.13. -/
@[expose] def prepCount₂ (c b d κ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (κ - 1), muBar₂ (c + b) κ * (1 + j * (c + b)) * singleCount c b d κ (j + 2)

theorem pairCount_add (c b d h : ℕ) : ∀ k, pairCount c b d (h + 2 * k) = wW c b d ^ k * pairCount c b d h
  | 0 => (one_mul _).symm
  | k + 1 => by rw [Nat.mul_succ, ← add_assoc, pairCount, pairCount_add c b d h k, pow_succ', mul_assoc]

/-- `p(i) ≤ 2 (D + 1)⁴` for `i ≥ κ - 3`, … -/
private theorem pairCount_bottom (c b d : ℕ) : ∀ h ≤ 1, pairCount c b d h ≤ 2 * (c + b + 1) ^ 4
  | 0, _ => calc
    2 * (c + 1) ^ 2 ≤ 2 * (c + b + 1) ^ 2 := by gcongr; omega
    _ ≤ 2 * (c + b + 1) ^ 4 := by gcongr; omega
  | 1, _ => calc
    2 * ((c + 1) ^ 3 * (b + 1)) ≤ 2 * ((c + b + 1) ^ 3 * (c + b + 1)) := by gcongr <;> omega
    _ = 2 * (c + b + 1) ^ 4 := by ring

/-- … hence `p(i) ≤ 2 (D + 1)⁴ w_W^⌊(κ - 2 - i) / 2⌋`. -/
theorem pairCount_le (c b d : ℕ) : ∀ h, pairCount c b d h ≤ 2 * (c + b + 1) ^ 4 * wW c b d ^ (h / 2)
  | 0 => by simpa using pairCount_bottom c b d 0 zero_le_one
  | 1 => by simpa using pairCount_bottom c b d 1 le_rfl
  | h + 2 => by
    rw [pairCount, Nat.add_div_right _ two_pos, pow_succ' (wW c b d), mul_left_comm]
    exact Nat.mul_le_mul_left _ (pairCount_le c b d h)

/-- Step 3 of the proof of Theorem 37.13: every `𝒰_i` applies `Prep` at most `h` times. For `j ≥ κ - 3` the number is at
most `(D + 1)³`; for `3 ≤ j ≤ κ - 4` it is at most `(D + 1)³ p(j)`, with a further factor `D + 1` for `j = 2`. -/
theorem singleCount_le {c b d κ j : ℕ} (hd : 1 ≤ d) : singleCount c b d κ j ≤ hh c b d κ := by
  have hw : 1 ≤ wW c b d := by unfold wW; omega
  unfold singleCount hh
  split
  · calc (c + b + 1) ^ (κ - j) ≤ (c + b + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 1 * (c + b + 1) ^ 8 * 1 := by simpa using Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := by gcongr; exacts [one_le_two, Nat.one_le_pow _ _ hw]
  · have three : (b + 1) ^ 2 * (c + 1) ≤ (c + b + 1) ^ 3 := by rw [pow_succ _ 2]; gcongr <;> omega
    have further : (if j = 2 then c + b + 1 else 1) ≤ c + b + 1 := by split <;> omega
    have pairs : pairCount c b d (κ - 2 - max j 3) ≤ 2 * (c + b + 1) ^ 4 * wW c b d ^ ((κ - 5) / 2) :=
      (pairCount_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by omega)))
    calc _ ≤ (c + b + 1) * ((c + b + 1) ^ 3 * (2 * (c + b + 1) ^ 4 * wW c b d ^ ((κ - 5) / 2))) := by gcongr
      _ = _ := by ring

/-- `δ = 4 · 2^(-d/2)` -/
@[expose] noncomputable def delta (d : ℕ) : ℝ := 4 * 2 ^ (-(d : ℝ) / 2)

theorem inv_two_pow_le_delta (d : ℕ) : 2⁻¹ ^ d ≤ delta d := by logs [delta]

/-- The bound `𝖲` for the number of copies of the class state in the circuit of Theorem 37.14. -/
@[expose] def szUsed (k r D : ℕ) (Rsq : ℚ) : ℕ :=
  if UseSecond k r D Rsq then sz₂ (D - 2 * k * r) (2 * k * r) (dd r Rsq) (kap Rsq) else sz r D [] Rsq

variable {k r D : ℕ} {R₁sq Rsq : ℚ}

/-- Step 1 of the proof of Theorem 37.14: `w_W ≤ 2 r⁴ + (2 d + 4) r² + 6 d`, as `6 ≤ 2 d + 4` and `μ_c + μ_b ≤ r²`. -/
private theorem wW_le_mid {c b d : ℕ} (hd : 1 ≤ d) (h : c + b ≤ r ^ 2) :
    wW c b d ≤ 2 * r ^ 4 + (2 * d + 4) * r ^ 2 + 6 * d :=
  have h6 : 6 ≤ 2 * d + 4 := by omega
  calc wW c b d = 6 * c + 2 * b ^ 2 + (2 * d + 4) * b + 6 * d := wW_eq c b d
    _ ≤ (2 * d + 4) * c + 2 * b ^ 2 + (2 * d + 4) * b + 6 * d := by gcongr
    _ = 2 * b ^ 2 + (2 * d + 4) * (c + b) + 6 * d := by ring
    _ ≤ 2 * (r ^ 2) ^ 2 + (2 * d + 4) * r ^ 2 + 6 * d := by gcongr; omega
    _ = _ := by ring

/-- Step 1 of the proof of Theorem 37.14: `w_W ≤ 24 d r⁴`. -/
theorem wW_le {c b d : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (h : c + b ≤ r ^ 2) : wW c b d ≤ 24 * d * r ^ 4 := by
  have fourth : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right hr (by omega)
  have one_le : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ hr
  calc wW c b d ≤ 2 * r ^ 4 + (2 * d + 4) * r ^ 2 + 6 * d := wW_le_mid hd h
    _ ≤ 2 * d * r ^ 4 + 6 * d * r ^ 4 + 6 * d * r ^ 4 := by
        gcongr ?_ * _ + ?_ * ?_ + ?_
        exacts [by omega, by omega, Nat.le_mul_of_pos_right _ one_le]
    _ ≤ _ := by rw [← add_mul, ← add_mul]; gcongr; omega

/-- Step 2 of the proof of Theorem 37.14: `w_W ≤ 6 D + 2 μ_b² + 12 d μ_b` -/
theorem wW_le_add {c b d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) : wW c b d ≤ 6 * (c + b) + 2 * b ^ 2 + 12 * d * b := by
  rw [wW_eq]
  nlinarith [Nat.mul_le_mul_left d hb]

/-- Step 2 of the proof of Theorem 37.14: `w_W^(1/2) ≤ 𝗐 = 79 (D^(1/2) + μ_b + μ_b^(1/2) λ)` for `d = 2^9 λ²`. -/
theorem sqrt_wW_le {c b : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r) (hR : 1 ≤ Rsq) :
    √(wW c b (dd r Rsq)) ≤ 79 * (√(c + b) + b + √b * lam r Rsq) := by
  have h : (wW c b (dd r Rsq) : ℝ) ≤ 6 * (c + b) + 2 * b ^ 2 + 12 * (2 ^ 9 * lam r Rsq ^ 2) * b := by
    exact_mod_cast wW_le_add hb (d := dd r Rsq) (by have := nine_le_dd hr hR; omega)
  have e₁ : √(c + b : ℝ) ^ 2 = c + b := Real.sq_sqrt (by positivity)
  have e₂ : (√b * lam r Rsq : ℝ) ^ 2 = b * lam r Rsq ^ 2 := by rw [mul_pow, Real.sq_sqrt b.cast_nonneg]
  have h₂ : 0 ≤ (√b * lam r Rsq : ℝ) := by positivity
  have h₁ := Real.sqrt_nonneg (c + b : ℝ)
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  generalize √(c + b : ℝ) = x at *
  generalize (√b * lam r Rsq : ℝ) = y at *
  nlinarith [mul_nonneg h₁ h₂, mul_nonneg h₁ b.cast_nonneg, mul_nonneg h₂ b.cast_nonneg, sq_nonneg x, sq_nonneg (b : ℝ)]

/-- Step 2 of the proof of Theorem 37.14: `𝗐 ≤ 237 (k r + (k r)^(1/2) λ)` for `μ_b = 2 k r`. -/
theorem sum_sqrt_le (hk : 1 ≤ k) (hD : D ≤ r ^ 2) :
    79 * (√D + (2 * k * r : ℕ) + √(2 * k * r : ℕ) * lam r Rsq) ≤ 237 * (k * r + √(k * r) * lam r Rsq) := by
  have root : √D ≤ r := Real.sqrt_le_iff.2 ⟨r.cast_nonneg, mod_cast hD⟩
  have rank : (r : ℝ) ≤ k * r := mod_cast Nat.le_mul_of_pos_left r hk
  have double : √(2 * k * r : ℕ) ≤ 3 * √(k * r) := by logs
  calc _ ≤ 79 * (k * r + (2 * k * r : ℕ) + 3 * √(k * r) * lam r Rsq) := by grw [root, rank, double]
    _ = _ := by
      push_cast
      ring

/-- `μ̄ ℓ (1 + ℓ D) ≤ C λ³ (D + 1)²` -/
private theorem front_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) :
    muBar₂ D (kap Rsq) * (kap Rsq - 1) * (1 + (kap Rsq - 1) * D) ≤ 81 * lam r Rsq ^ 3 * (D + 1) ^ 2 := by
  have h7 := seven_le_kap (Rsq := Rsq)
  have hl : kap Rsq - 1 ≤ 3 * lam r Rsq := by
    have := kap_le_max hr hR
    have := two_le_lam hr hR
    omega
  calc _ ≤ 3 * (kap Rsq - 1) ^ 3 * (D + 1) ^ 2 :=
        head_le_cube (by omega) D.lt_succ_self (by rw [mul_add, add_comm]; gcongr; omega)
    _ ≤ 3 * (3 * lam r Rsq) ^ 3 * (D + 1) ^ 2 := by gcongr
    _ = _ := by ring

private theorem muBar_nil : muBar D [] Rsq = muBar₂ D (kap Rsq) := by
  have : (Finset.range (kap Rsq - 1)).Nonempty := ⟨0, by have := seven_le_kap (Rsq := Rsq); simp; omega⟩
  have hg : gens D [] = fun _ => D := rfl
  simp [muBar, muBar₂, muSum, len, hg, Finset.sup_const this]

private theorem sz_nil : sz r D [] Rsq =
    muBar₂ D (kap Rsq) * (kap Rsq - 1) * (1 + (kap Rsq - 1) * D) * (D + 1) ^ (kap Rsq - 2) := by
  simp [sz, muBar_nil, muSum, len, ww, ww', gens]

/-- `D + 1 ≤ 𝗐²` for `𝗐 = 79 (D^(1/2) + μ_b + μ_b^(1/2) λ)`. -/
private theorem succ_le_sq {c b : ℕ} (hb : 1 ≤ b) :
    ((c + b + 1 : ℕ) : ℝ) ≤ (79 * (√(c + b) + b + √b * lam r Rsq)) ^ 2 := by
  have e : √(c + b : ℝ) ^ 2 = c + b := sq_sqrt (by positivity)
  logs

/-- Step 2 of the proof of Theorem 37.14: `(D + 1)^8 ≤ 𝗐^16`. -/
private theorem succ_pow_le {c b : ℕ} (hb : 1 ≤ b) :
    ((c + b + 1 : ℕ) : ℝ) ^ 8 ≤ (79 * (√(c + b) + b + √b * lam r Rsq)) ^ 16 :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (succ_le_sq hb) 8).trans_eq (by rw [← pow_mul])

/-- Step 2 of the proof of Theorem 37.14: `μ̄ ℓ (1 + ℓ D) ≤ C λ³ 𝗐⁴`. -/
private theorem front_le_pow {c b : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r) (hR : 1 ≤ Rsq) :
    ((muBar₂ (c + b) (kap Rsq) * (kap Rsq - 1) * (1 + (kap Rsq - 1) * (c + b)) : ℕ) : ℝ) ≤
      81 * lam r Rsq ^ 3 * (79 * (√(c + b) + b + √b * lam r Rsq)) ^ 4 :=
  calc _ ≤ 81 * (lam r Rsq : ℝ) ^ 3 * ((c + b + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast front_le hr hR
    _ ≤ 81 * lam r Rsq ^ 3 * ((79 * (√(c + b) + b + √b * lam r Rsq)) ^ 2) ^ 2 := by gcongr; exact succ_le_sq hb
    _ = _ := by rw [← pow_mul]

/-- Step 2 of the proof of Theorem 37.14: `𝖲 ≤ C λ³ 𝗐^(κ + 15)`. -/
private theorem sz₂_le {c b : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : sz₂ c b (dd r Rsq) (kap Rsq) ≤
    162 * lam r Rsq ^ 3 * (79 * (√(c + b) + b + √b * lam r Rsq)) ^ (kap Rsq + 15) := by
  have h7 := seven_le_kap (Rsq := Rsq)
  have h₁ := front_le_pow (c := c) hb hr hR
  have h₂ := succ_pow_le (c := c) (r := r) (Rsq := Rsq) hb
  have h₃ := (sqrt_le_iff.1 (sqrt_wW_le (c := c) hb hr hR)).2
  have hw : 1 ≤ 79 * (√(c + b) + b + √b * lam r Rsq : ℝ) := by logs
  generalize 79 * (√(c + b) + b + √b * lam r Rsq : ℝ) = w at *
  rw [sz₂, hh, Nat.cast_mul, Nat.cast_mul _ (_ ^ _), Nat.cast_mul 2, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ 81 * lam r Rsq ^ 3 * w ^ 4 * (2 * w ^ 16 * (w ^ 2) ^ ((kap Rsq - 5) / 2)) := by gcongr
    _ = 162 * lam r Rsq ^ 3 * w ^ (2 * ((kap Rsq - 5) / 2) + 20) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (by positivity)

/-- PAPER. After Table 36.1, second sentence, and Step 1 of the proof of Theorem 37.14: `𝖲_max` bounds the number `𝖲` of
Theorem 37.13. As in the proof of 36.2 (a), each of `μ̄`, `ℓ`, `1 + ℓ D`, `D + d` and `w_W` is at most `𝖺 = 24 d r⁴`. -/
theorem sz₂_le_szMax {c b : ℕ} (h : Params r (c + b) [] R₁sq Rsq) :
    sz₂ c b (dd r Rsq) (kap Rsq) ≤ szMax r Rsq := by
  have hd := nine_le_dd h.one_le_r h.one_le_R
  have hW := wW_le (d := dd r Rsq) (by omega) h.one_le_r h.D_le
  have h₁ := muBar_nil.ge.trans h.muBar_le_base
  have h₂ : kap Rsq - 1 ≤ 24 * dd r Rsq * r ^ 4 := by simpa only [len, List.length_nil, zero_add] using h.len_le_base
  have h₃ : 1 + (kap Rsq - 1) * (c + b) ≤ 24 * dd r Rsq * r ^ 4 := by
    simpa only [len, List.length_nil, zero_add] using h.one_add_le_base
  have h₄ := h.add_dd_le_base
  unfold szMax sz₂ hh
  generalize 24 * dd r Rsq * r ^ 4 = a at *
  calc _ ≤ a * a * a * (a * a ^ 8 * a ^ ((kap Rsq - 5) / 2)) := by gcongr <;> omega
    _ = a ^ ((kap Rsq - 5) / 2 + 12) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- Step 1 of the proof of Theorem 37.14: the probability of failure is at most
`2^(-4) + 𝖲 ε₁ + 𝖲 · 4 · 2^(-d/2) ≤ 2^(-4) + 2^(-4) + 2^(-5)`. -/
theorem failure_le {c b : ℕ} (h : Params r (c + b) [] R₁sq Rsq) :
    (2 ^ 4)⁻¹ + sz₂ c b (dd r Rsq) (kap Rsq) * (eps₁ r Rsq + delta (dd r Rsq)) ≤ (2 ^ 4)⁻¹ + (2 ^ 4)⁻¹ + (2 ^ 5)⁻¹ := by
  have size : (sz₂ c b (dd r Rsq) (kap Rsq) : ℝ) ≤ szMax r Rsq := by exact_mod_cast sz₂_le_szMax h
  have pos : (0 : ℝ) < szMax r Rsq := by exact_mod_cast szMax_pos h.one_le_r h.one_le_R
  have copies : (sz₂ c b (dd r Rsq) (kap Rsq) : ℝ) * eps₁ r Rsq ≤ (2 ^ 4)⁻¹ := by logs [eps₁]
  have stages : (sz₂ c b (dd r Rsq) (kap Rsq) : ℝ) * delta (dd r Rsq) ≤ (2 ^ 5)⁻¹ := by
    logs [h.valid.szMax_le, delta]
  linarith

private theorem one_le_min (hk : 1 ≤ k) (hr : 1 ≤ r) {C x : ℝ} (hC : 1 ≤ C) (hx : 0 ≤ x) :
    1 ≤ min ((r : ℝ) ^ 2 + 1) (C * (k * r + x)) := by
  exact le_min (by logs) (by logs)

/-- The test of Theorem 37.14, which is made in integers, compares the two arguments of the minimum in `𝖲_k(r, R)`. -/
private theorem test_iff : C₄ ^ 2 * (k * r) * lam r Rsq ^ 2 < (r ^ 2 + 1 - C₄ * (k * r)) ^ 2 ↔
    (C₄ * (k * r + √(k * r) * lam r Rsq) : ℝ) < r ^ 2 + 1 := by
  have sq : (√(k * r) * lam r Rsq : ℝ) ^ 2 = k * r * lam r Rsq ^ 2 := by rw [mul_pow, sq_sqrt (by positivity)]
  rw [← Nat.cast_lt (α := ℝ), mul_add, ← lt_sub_iff_add_lt']
  push_cast
  rw [mul_assoc, ← sq, ← mul_pow, pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  rcases le_total (C₄ * (k * r)) (r ^ 2 + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    rfl
  · have : (r ^ 2 + 1 : ℝ) ≤ C₄ * (k * r) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact iff_of_false (not_lt.2 (by positivity)) (not_lt.2 ((sub_nonpos.2 this).trans (by positivity)))

/-- Step 1 of the proof of Theorem 37.14: `𝖲 ≤ C λ³ (D + 1)^κ` for the circuit of Theorem 36.3. -/
private theorem sz_nil_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : sz r D [] Rsq ≤ 81 * lam r Rsq ^ 3 * (D + 1) ^ kap Rsq :=
  calc sz r D [] Rsq ≤ 81 * lam r Rsq ^ 3 * (D + 1) ^ 2 * (D + 1) ^ (kap Rsq - 2) :=
        sz_nil.trans_le (Nat.mul_le_mul_right _ (front_le hr hR))
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_trans (by omega) seven_le_kap)]

/-- Step 1: hence `𝖲 ≤ x^(κ + C₄) · C λ³` for every `x ≥ D + 1`. -/
private theorem sz_nil_le_pow (hr : 1 ≤ r) (hR : 1 ≤ Rsq) {x : ℝ} (hx : D + 1 ≤ x) :
    sz r D [] Rsq ≤ x ^ (kap Rsq + C₄) * (162 * lam r Rsq ^ 3) :=
  calc (sz r D [] Rsq : ℝ) ≤ 81 * lam r Rsq ^ 3 * (D + 1) ^ kap Rsq := mod_cast sz_nil_le hr hR
    _ ≤ 162 * lam r Rsq ^ 3 * x ^ (kap Rsq + C₄) := by
        have one_le : 1 ≤ x := le_trans (by simp) hx
        gcongr ?_ * _ * ?_
        · norm_num
        · exact (pow_le_pow_left₀ (by positivity) hx _).trans (pow_le_pow_right₀ one_le le_self_add)
    _ = _ := mul_comm ..

/-- Step 1: for `D ≤ 2 k r` and `C₄ ≥ 3` the second argument of the minimum is at least `D + 1`. -/
private theorem succ_le_second (hk : 1 ≤ k) (hr : 1 ≤ r) (hD : D ≤ 2 * k * r) :
    (D + 1 : ℝ) ≤ C₄ * (k * r + √(k * r) * lam r Rsq) :=
  calc (D + 1 : ℝ) ≤ 3 * (k * r) := mod_cast by nlinarith [Nat.mul_pos hk hr]
    _ ≤ C₄ * (k * r) := by gcongr; norm_num [C₄]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- Step 2: the number `𝖲` of the second circuit is at most `(C₄ (k r + (k r)^(1/2) λ))^(κ + C₄) · C λ³`, as
`C₄ ≥ 237`. -/
private theorem sz₂_le_second (h : Params r D [] R₁sq Rsq) (hk : 1 ≤ k) (large : 2 * k * r ≤ D) :
    sz₂ (D - 2 * k * r) (2 * k * r) (dd r Rsq) (kap Rsq) ≤
      (C₄ * (k * r + √(k * r) * lam r Rsq) : ℝ) ^ (kap Rsq + C₄) * (162 * lam r Rsq ^ 3) := by
  have base := sum_sqrt_le (Rsq := Rsq) hk h.D_le
  have one_le := (one_le_min hk h.one_le_r (C := 237) (x := √(k * r) * lam r Rsq) (by norm_num) (by positivity)).trans
    (min_le_right ..)
  refine (sz₂_le (by nlinarith [h.one_le_r]) h.one_le_r h.one_le_R).trans ?_
  rw [← Nat.cast_add, Nat.sub_add_cancel large, mul_comm, C₄]
  gcongr ?_ * _
  exact (pow_le_pow_left₀ (by positivity) base _).trans (pow_le_pow_right₀ one_le (by omega))

/-- Steps 1 and 2 of the proof of Theorem 37.14: the bound `𝖲` is at most `𝖲_k(r, R) · C λ³`. -/
theorem exists_szUsed_le : ∃ᵈ C : ℕ, ∀ {k r D : ℕ} {R₁sq Rsq : ℚ}, Params r D [] R₁sq Rsq → 1 ≤ k → k ≤ r →
    (szUsed k r D Rsq : ℝ) ≤ szK k r Rsq * (C * lam r Rsq ^ 3) := by
  refine ⟨162, fun {k r D R₁sq Rsq} h hk _ => ?_⟩
  have all_values : (D + 1 : ℝ) ≤ r ^ 2 + 1 := mod_cast Nat.succ_le_succ h.D_le
  unfold szUsed szK
  split_ifs with used
  · rw [min_eq_right (test_iff.1 used.2).le]
    exact sz₂_le_second h hk used.1.le
  · refine sz_nil_le_pow h.one_le_r h.one_le_R (le_min all_values ?_)
    obtain small | first_is_least := not_and_or.1 used
    · exact succ_le_second hk h.one_le_r (not_lt.1 small)
    · exact all_values.trans (not_lt.1 (mt test_iff.2 first_is_least))

private theorem pow_kap_le (hR : 1 ≤ Rsq) {x y e : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (he : logb 2 √Rsq + 244 ≤ e) :
    x ^ (kap Rsq + C₄) ≤ y ^ e := by logs [kap_le_logb hR, C₄]

theorem one_le_szK (hk : 1 ≤ k) (hr : 1 ≤ r) : 1 ≤ szK k r Rsq :=
  one_le_pow₀ (one_le_min hk hr (C := C₄) (by norm_num [C₄]) (by positivity))

/-- The bound in the proof of Theorem 31.2 (a):
`𝖲_k(r, R) ≤ min(r² + 1, C (k r + (k r)^(1/2) lg(4 r R)))^(lg R + C)`. -/
theorem exists_szK_le : ∃ᵈ C : ℕ, ∀ {k r : ℕ} {Rsq : ℚ}, 1 ≤ k → k ≤ r → 1 ≤ Rsq →
    szK k r Rsq ≤
      min ((r : ℝ) ^ 2 + 1) (C * (k * r + √(k * r) * logb 2 (4 * r * √Rsq))) ^ (logb 2 √Rsq + C) := by
  refine ⟨474, fun {k r Rsq} hk hkr hR => ?_⟩
  have hr := hk.trans hkr
  have hl := lam_le_two_mul hr hR
  have hx : (0 : ℝ) ≤ √(k * r) * lam r Rsq := by positivity
  have hM := one_le_min hk hr (C := C₄) (by norm_num [C₄]) hx
  have hle : min ((r : ℝ) ^ 2 + 1) (C₄ * (k * r + √(k * r) * lam r Rsq)) ≤
      min ((r : ℝ) ^ 2 + 1) ((474 : ℕ) * (k * r + √(k * r) * logb 2 (4 * r * √Rsq))) := by logs [C₄]
  exact pow_kap_le hR hM hle (by push_cast; linarith)

variable {a b m k' : ℕ}

/-- Proof of 37.15 (a): `lg 2m ≤ C (k m)^(1/2)`. -/
private theorem logb_le_sqrt (hk : 1 ≤ k) (hm : 1 ≤ m) : logb 2 (2 * m) ≤ 5 * √(k * m) := by
  logs [log √(k * m) ≤ √(k * m)]

/-- The constant of the next step. -/
private def cA (a b : ℕ) : ℕ := C₄ * (a ^ 2 + a * ((Nat.clog 2 (a * b) + 3) * 5))

/-- Proof of 37.15 (a): as `λ ≤ C lg 2m`, the second argument of the minimum in `𝖲_k'(r, R)` is at most `C k m`. -/
private theorem second_le (hk : 1 ≤ k) (hm : 1 ≤ m) (h₁ : 1 ≤ r) (hR : 1 ≤ Rsq) (hk' : k' ≤ a * k) (hr : r ≤ a * m)
    (h : √(Rsq : ℝ) ≤ b * m ^ 2) : (C₄ * (k' * r + √(k' * r) * lam r Rsq) : ℝ) ≤ cA a b * (k * m) := by
  have hl : (lam r Rsq : ℝ) ≤ (Nat.clog 2 (a * b) + 3 : ℕ) * (5 * √(k * m)) :=
    (Adjoint.lam_le_logb (D := 1) (μ := []) (R₁sq := 1) (Nat.le_pow_clog one_lt_two _)
      ⟨h₁, le_rfl, Nat.one_le_pow _ _ h₁, Nat.mul_pos four_pos (Nat.pow_pos h₁), nofun, one_pos, hR⟩ hm hr h).trans
      (mul_le_mul_of_nonneg_left (logb_le_sqrt hk hm) (Nat.cast_nonneg _))
  have hn : (k' * r : ℝ) ≤ a ^ 2 * (k * m) := by
    norm_cast; exact (Nat.mul_le_mul hk' hr).trans_eq (by ring)
  calc _ ≤ C₄ * (a ^ 2 * (k * m) + √(a ^ 2 * (k * m)) * ((Nat.clog 2 (a * b) + 3 : ℕ) * (5 * √(k * m))) : ℝ) := by
        gcongr
    _ = C₄ * (a ^ 2 * (k * m) + a * ((Nat.clog 2 (a * b) + 3 : ℕ) * 5) * √(k * m) ^ 2 : ℝ) := by
      rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]; ring
    _ = _ := by
      rw [sq_sqrt (by positivity), cA]
      push_cast
      ring

/-- `lg R ≤ 2 lg m + lg C'` -/
private theorem logb_le_add {x : ℝ} (h₀ : 0 < x) (h : x ≤ b * m ^ 2) : logb 2 x ≤ 2 * logb 2 m + logb 2 b := by logs

/-- Proof of 37.15 (a): the factor `C^(κ + C₄)` is at most `(2m)^C`. -/
private theorem const_pow_le (A : ℕ) (hR : 1 ≤ Rsq) (h : √(Rsq : ℝ) ≤ b * m ^ 2) :
    (A : ℝ) ^ (kap Rsq + C₄) ≤ 2 ^ ((C₄ + 7 + Nat.clog 2 b) * Nat.clog 2 A) * m ^ (2 * Nat.clog 2 A) := by
  have pos : (0 : ℝ) < √Rsq := sqrt_pos.2 (mod_cast one_pos.trans_le hR)
  have exponent : (kap Rsq + C₄ : ℝ) ≤ 2 * logb 2 m + (C₄ + 7 + Nat.clog 2 b) := by
    linarith [kap_le_logb hR, logb_le_add pos h, show logb 2 b ≤ Nat.clog 2 b from (clog_bounds 2 b).1]
  logs

/-- Proof of 37.15 (a): as `k m ≤ 2 m²`, the factor `(k m)^(C₄ + 7 + lg C')` is at most `(2m)^C`. -/
private theorem rpow_le (hk : 1 ≤ k) (hkm : k ≤ 2 * m) :
    (k * m : ℝ) ^ (C₄ + 7 + logb 2 b) ≤ 2 ^ (C₄ + 7 + Nat.clog 2 b) * m ^ (2 * (C₄ + 7 + Nat.clog 2 b)) := by
  have base : (k * m : ℝ) ≤ 2 * m ^ 2 := by logs
  exact (rpow_le_rpow (by positivity) base (by logs)).trans (by logs)

/-- Proof of 37.15 (a): the size of one circuit. In the paper `a` and `b` are one constant `C'`, and `2^K m^d` is
written `(2m)^C`. -/
theorem exists_szK_le_pow (a b : ℕ) : ∃ᵈ (K : ℕ) (d : ℕ), ∀ {m k k' r : ℕ} {Rs : ℝ} {Rsq : ℚ}, 1 ≤ k → k ≤ 2 * m →
    1 ≤ k' → k' ≤ r → k' ≤ a * k → r ≤ a * m → 1 ≤ Rsq → √(Rsq : ℝ) ≤ Rs → Rs ≤ b * m ^ 2 →
      szK k' r Rsq ≤ (k * m : ℝ) ^ logb 2 Rs * (2 ^ K * m ^ d) ∧
      szK k' r Rsq ≤ (k * m : ℝ) ^ (2 * logb 2 m) * (2 ^ K * m ^ d) := by
  let n := C₄ + 7 + Nat.clog 2 b
  let l := Nat.clog 2 (cA a b)
  refine ⟨n * l + n, 2 * l + 2 * n, fun {m k k' r Rs Rsq} hk hkm hk' hk'r hCk hr hR hRs hRm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have h1 : (1 : ℝ) ≤ k * m := by exact_mod_cast Nat.mul_pos hk hm1
  have h0 : (0 : ℝ) < √Rsq := sqrt_pos.2 (by exact_mod_cast one_pos.trans_le hR)
  have hl : logb 2 √Rsq ≤ logb 2 Rs := logb_le_logb_of_le one_lt_two h0 hRs
  have hl' := logb_le_add (h0.trans_le hRs) hRm
  have hb : 0 ≤ logb 2 (b : ℝ) := div_nonneg (log_natCast_nonneg b) (log_nonneg one_le_two)
  have key {e : ℝ} (he : logb 2 √Rsq ≤ e + logb 2 b) :
      szK k' r Rsq ≤ (k * m : ℝ) ^ e * (2 ^ (n * l + n) * m ^ (2 * l + 2 * n)) :=
    calc _ ≤ (cA a b * (k * m) : ℝ) ^ (kap Rsq + C₄) := pow_le_pow_left₀ (le_min (by positivity) (by positivity))
          ((min_le_right ..).trans (second_le hk hm1 (hk'.trans hk'r) hR hCk hr (hRs.trans hRm))) _
      _ ≤ (cA a b : ℝ) ^ (kap Rsq + C₄) * ((k * m : ℝ) ^ e * (k * m : ℝ) ^ (C₄ + 7 + logb 2 b)) := by
          rw [mul_pow, ← rpow_add (by positivity), ← rpow_natCast (k * m : ℝ)]
          gcongr
          push_cast; linarith [kap_le_logb hR]
      _ ≤ 2 ^ (n * l) * m ^ (2 * l) * ((k * m : ℝ) ^ e * (2 ^ n * m ^ (2 * n))) := by
          gcongr
          exacts [const_pow_le _ hR (hRs.trans hRm), rpow_le hk hkm]
      _ = _ := by ring
  exact ⟨key (by linarith), key (by linarith)⟩

/-- Proof of 37.15 (b): `w^(lg R) ≤ w^(2 lg m) w^(lg C')`, and likewise for `D`. -/
private theorem rpow_logb_le {x y : ℝ} (hx : 1 ≤ x) (h₀ : 0 < y) (h : y ≤ b * m ^ 2) :
    x ^ logb 2 y ≤ x ^ (2 * logb 2 m) * x ^ logb 2 b :=
  (rpow_le_rpow_of_exponent_le hx (logb_le_add h₀ h)).trans_eq (rpow_add (by linarith) ..)

/-- Proof of 37.15 (b): the size of one circuit, from Lemma 36.2 (c), with the constants named apart as there. -/
theorem exists_sz_le_pow (a b c : ℕ) : ∃ᵈ (C : ℕ) (K : ℕ) (K' : ℕ) (d : ℕ), ∀ {m r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ},
    Params r D μ R₁sq Rsq → 1 ≤ m → r ≤ a * m → √(Rsq : ℝ) ≤ b * m ^ 2 →
      (dd r Rsq : ℝ) ≤ C * logb 2 (4 * m) ^ 2 ∧ ∀ w₀ d₀ : ℕ, ww r D μ Rsq ≤ w₀ → dd r Rsq ≤ d₀ →
      (sz r D μ Rsq : ℝ) ≤ (w₀ : ℝ) ^ (2 * logb 2 m) * (μ.map (· + d₀)).prod * (2 ^ K * m ^ d) ∧
      (m ≤ c * D → (sz r D μ Rsq : ℝ) ≤ (D : ℝ) ^ (2 * logb 2 m) * (μ.map (· + d₀)).prod * (2 ^ K' * m ^ d)) := by
  obtain ⟨C₁, C₂, C₃, hC⟩ := exists_time a b c
  let n := Nat.clog 2 b
  let l := Nat.clog 2 (a ^ 2 + 2 ^ 11 * (Nat.clog 2 (a * b) + 3) ^ 2)
  refine ⟨C₁, 0 + l * n + C₂, C₃ + l * n + C₂, 2 * n + 36, fun {m r D μ R₁sq Rsq} h hm hr hR => ?_⟩
  obtain ⟨hd, hsz, hD⟩ := hC h hm hr hR
  refine ⟨hd, fun w₀ d₀ hw₀ hd₀ => ?_⟩
  have h0 : (0 : ℝ) < √Rsq := sqrt_pos.2 (by exact_mod_cast one_pos.trans_le h.one_le_R)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast h.one_le_D
  have hDw : (D : ℝ) ≤ ww r D μ Rsq := by exact_mod_cast h.succ_le_ww.trans' D.le_succ
  have hμ : (((μ.map (· + dd r Rsq)).prod : ℕ) : ℝ) ≤ (μ.map (· + d₀)).prod := by
    exact_mod_cast List.prod_le_prod fun x _ => Nat.add_le_add_left hd₀ x
  have hw : ww r D μ Rsq ≤ 2 ^ l * m ^ 2 := (ww_le_mul (Nat.le_pow_clog one_lt_two _) h hm hr hR).trans
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _))
  have small {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ ww r D μ Rsq) : x ^ logb 2 b ≤ 2 ^ (l * n) * m ^ (2 * n) :=
    calc _ ≤ x ^ n := (rpow_le_rpow_of_exponent_le h₁ ((Real.clog_bounds 2 b).1)).trans_eq (rpow_natCast ..)
      _ ≤ (2 ^ l * m ^ 2 : ℝ) ^ n := by gcongr; exact h₂.trans (by exact_mod_cast hw)
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have key {y : ℝ} {C : ℕ} (hy : 0 ≤ y)
      (h' : (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq ≤ 2 ^ C * (y * (2 ^ (l * n) * m ^ (2 * n)))) :
      (sz r D μ Rsq : ℝ) ≤ y * (μ.map (· + d₀)).prod * (2 ^ (C + l * n + C₂) * m ^ (2 * n + 36)) :=
    hsz.trans ((mul_le_mul_of_nonneg_right (mul_le_mul h' hμ (by positivity) (by positivity))
      (by positivity)).trans_eq (by ring))
  refine ⟨key (by positivity) ?_, fun hmD => key (by positivity) ((hD hmD).trans ?_)⟩
  · rw [pow_zero, one_mul]
    refine (rpow_logb_le (hD1.trans hDw) h0 hR).trans ?_
    gcongr
    exact small (hD1.trans hDw) le_rfl
  · gcongr
    exact (rpow_logb_le hD1 h0 hR).trans (mul_le_mul_of_nonneg_left (small hD1 hDw) (by positivity))

end QL.Four

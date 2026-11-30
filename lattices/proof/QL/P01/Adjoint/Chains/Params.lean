/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Numbers
import QL.Num.Logs.Basic

/-! # The parameters of the circuit for the generators of `O(L; 𝔮)` (Section 36.1)

The real numbers `R₁` and `R` are given by their squares `R₁²`, `R²`, which are rational. The numbers `μ₀, …, μ_(j₀-1)`
are the list `μ`, and `j₀` is its length. -/

public section

namespace QL.Adjoint

open Real

attribute [sign] Params

variable {r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ}

/-! ## The definitions are those of the table -/

private theorem clog_le_iff {x : ℚ} {c : ℝ} (hc : 0 ≤ c) (hx : c ^ 2 * Rsq = x) (hR : 1 ≤ Rsq) {k : ℕ} :
    Nat.clog 4 ⌈x⌉₊ ≤ k ↔ c * √(Rsq : ℝ) ≤ 2 ^ k := by
  have h0 : (0 : ℝ) ≤ Rsq := by exact_mod_cast zero_le_one.trans hR
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le, ← Rat.cast_le (K := ℝ), ← hx,
    ← pow_le_pow_iff_left₀ (a := c * √(Rsq : ℝ)) (by positivity) (by positivity) two_ne_zero, mul_pow, sq_sqrt h0,
    ← pow_mul, mul_comm k, pow_mul]
  norm_num

theorem lam_le_iff (hR : 1 ≤ Rsq) {l : ℕ} : lam r Rsq ≤ l ↔ 4 * r * √(Rsq : ℝ) ≤ 2 ^ l :=
  clog_le_iff (by positivity) (by push_cast; ring) hR

theorem kap_le_iff (hR : 1 ≤ Rsq) {k : ℕ} : kap Rsq ≤ k ↔ 7 ≤ k ∧ 8 * √(Rsq : ℝ) ≤ 2 ^ k := by
  rw [kap, max_le_iff, clog_le_iff (c := 8) (by norm_num) (by push_cast; ring) hR]

theorem one_le_sqrt_R (hR : 1 ≤ Rsq) : 1 ≤ √(Rsq : ℝ) := one_le_sqrt.2 (by exact_mod_cast hR)

/-- PAPER. Definition 36.1, Table 36.1, the row of `λ`. -/
theorem lam_eq (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : (lam r Rsq : ℤ) = ⌈logb 2 (4 * r * √Rsq)⌉ := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : (1 : ℝ) ≤ 4 * r * √Rsq := by nlinarith [one_le_sqrt_R hR]
  rw [eq_of_forall_ge_iff fun _ => (lam_le_iff hR).trans (ceil_logb_le_iff (by linarith)).symm,
    Int.natCast_ceil_eq_ceil (logb_nonneg one_lt_two h0)]

/-- PAPER. Definition 36.1, Table 36.1, the row of `κ`. -/
theorem isLeast_kap (hR : 1 ≤ Rsq) : IsLeast {κ : ℕ | 7 ≤ κ ∧ 8 * √(Rsq : ℝ) ≤ 2 ^ κ} (kap Rsq) :=
  ⟨(kap_le_iff hR).1 le_rfl, fun _ => (kap_le_iff hR).2⟩

/-- PAPER. Definition 36.1, Table 36.1, the row of `a²`. -/
theorem isLeast_aSq : IsLeast {a : ℕ | 169 * r ^ 2 * (r + 2 * dd r Rsq) ≤ 4 ^ a} (aSq r Rsq) :=
  ⟨Nat.le_pow_clog (by norm_num) _, fun _ => (Nat.clog_le_iff_le_pow (by norm_num)).2⟩

/-- PAPER. Definition 36.1, Table 36.1, the row of `ν`. -/
theorem nu_eq : nu r Rsq = 8 * dd r Rsq * (r + 2 * dd r Rsq) * 2 ^ ⌈(aSq r Rsq / 7 : ℚ)⌉₊ := by
  have key (k : ℕ) : ⌈(aSq r Rsq / 7 : ℚ)⌉₊ ≤ k ↔ (aSq r Rsq + 6) / 7 ≤ k := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    norm_cast
    omega
  rw [nu, le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)]

/-- `𝖲` is the number of Theorem 32.16: `w^(κ-2) w' = w₂ ⋯ w_ℓ`, where `w_(j+1)` is the number of generators of
`φ_(j+1)` plus `1` (for `j₀ = 0`) or `d`. -/
theorem ww_pow_mul_ww' : ww r D μ Rsq ^ (kap Rsq - 2) * ww' r D μ Rsq =
    ∏ j ∈ Finset.Ico 1 (len μ Rsq), (gens D μ j + if μ.length = 0 then 1 else dd r Rsq) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ kap Rsq from le_max_of_le_left (by norm_num))
  rw [Finset.prod_Ico_eq_prod_range]
  rcases μ with _ | ⟨x, μ⟩
  · simp [ww, ww', len, gens, hk]
  · have : ∏ j ∈ Finset.range μ.length, (μ.getD j D + dd r Rsq) = (μ.map (· + dd r Rsq)).prod := by
      rw [Finset.prod_range, ← List.prod_ofFn]
      exact congrArg _ (List.ext_getElem (by simp) fun i _ _ => by simp)
    rw [show len (x :: μ) Rsq - 1 = μ.length + (k + 1) by simp [len, hk]; omega, Finset.prod_range_add]
    simp [ww, ww', gens, hk, add_comm 1, ← this, pow_succ, mul_comm, mul_left_comm, mul_assoc]

/-! ## The inequalities at the start of the proof of 36.2 -/

theorem seven_le_kap : 7 ≤ kap Rsq := le_max_left ..

theorem cast_dd : (dd r Rsq : ℝ) = 2 ^ 9 * (lam r Rsq : ℝ) ^ 2 := by
  rw [dd]
  norm_cast

theorem four_mul_le_two_pow_lam (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 4 * r ≤ 2 ^ lam r Rsq := by
  logs [(lam_le_iff (r := r) hR).1 le_rfl]

/-- Proof of 36.2, opening: `λ ≥ 2`. -/
theorem two_le_lam (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 2 ≤ lam r Rsq :=
  (Nat.pow_le_pow_iff_right one_lt_two).1 (by have := four_mul_le_two_pow_lam hr hR; omega)

private theorem logb_add_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 2 + logb 2 r + logb 2 √(Rsq : ℝ) ≤ lam r Rsq := by
  logs [(lam_le_iff (r := r) hR).1 le_rfl]

/-- Proof of 36.2, opening: `lg R ≤ λ - 2`. -/
theorem logb_R_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 √(Rsq : ℝ) ≤ lam r Rsq - 2 := by
  linarith [logb_add_le hr hR, logb_nonneg one_lt_two (show (1 : ℝ) ≤ r by exact_mod_cast hr)]

/-- Proof of 36.2, opening: `lg r ≤ λ - 2`. -/
private theorem logb_r_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 r ≤ (lam r Rsq : ℝ) - 2 := by
  linarith [logb_add_le hr hR, logb_nonneg one_lt_two (one_le_sqrt_R hR)]

/-- Proof of 36.2, opening: `κ ≤ max(7, λ + 1)`, as `lg R ≤ λ - 2`. -/
theorem kap_le_max (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : kap Rsq ≤ max 7 (lam r Rsq + 1) := by
  refine (kap_le_iff hR).2 ⟨le_max_left .., le_trans ?_ (pow_le_pow_right₀ one_le_two (le_max_right ..))⟩
  logs [logb_R_le hr hR]

/-- Proof of 36.2, opening: `κ ≤ max(7, λ + 1) ≤ λ + 5`. -/
private theorem kap_le_lam (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : kap Rsq ≤ lam r Rsq + 5 :=
  (kap_le_max hr hR).trans (by have := two_le_lam hr hR; omega)

theorem lam_le_add_kap (hR : 1 ≤ Rsq) : lam r Rsq ≤ r + kap Rsq := by
  have rank : (r : ℝ) ≤ 2 ^ r := mod_cast r.lt_two_pow_self.le
  refine (lam_le_iff hR).2 ?_
  logs [(isLeast_kap hR).1.2]

@[sign] theorem nine_le_dd (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 9 ≤ dd r Rsq := by
  unfold dd; nlinarith [two_le_lam hr hR]

@[sign] theorem szMax_pos (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 0 < szMax r Rsq := by
  unfold szMax; positivity

theorem eps₁_pos (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 0 < eps₁ r Rsq := by
  unfold eps₁; positivity

theorem eps₁_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : eps₁ r Rsq ≤ 1 / 16 := by logs [eps₁]

/-! ## 36.2 (a) -/

/-- Proof of 36.2 (a): `2^(3-κ) R ≤ 1`. -/
private theorem eight_mul_div_le (hR : 1 ≤ Rsq) : 8 * √(Rsq : ℝ) / 2 ^ kap Rsq ≤ 1 :=
  (div_le_one (by positivity)).2 (isLeast_kap hR).1.2

/-- (Product of norms) for `R_M = 2^(-κ) R₂`: `8 R₁ R_M ≤ 2^(3-κ) R ≤ 1`. -/
private theorem modulus (hR : 1 ≤ Rsq) {R₁ R₂ : ℝ} (h : R₁ * R₂ ≤ √Rsq) : 8 * R₁ * (R₂ / 2 ^ kap Rsq) ≤ 1 :=
  calc _ = 8 * (R₁ * R₂) / 2 ^ kap Rsq := by ring
    _ ≤ 8 * √(Rsq : ℝ) / 2 ^ kap Rsq := by gcongr
    _ ≤ 1 := eight_mul_div_le hR

/-- Proof of 36.2 (a): this gives `R < 2^(κ-1)`. -/
private theorem sqrt_lt_two_pow_kap (hR : 1 ≤ Rsq) : √(Rsq : ℝ) < 2 ^ (kap Rsq - 1) := by logs [eight_mul_div_le hR]

/-- Proof of 36.2 (a): `π / log 2 > 64/15`. -/
private theorem lt_pi_div_log_two : 64 / 15 < π / log 2 := by interval

/-- Proof of 36.2 (a): `π a² ≥ (π / log 2) log (13 r (r + 2d)^(1/2))`, by the choice of `a²`. -/
private theorem pi_div_mul_log_le (hr : 1 ≤ r) : π / log 2 * log (13 * r * √(r + 2 * dd r Rsq)) ≤ π * aSq r Rsq := by
  have h : (169 * r ^ 2 * (r + 2 * dd r Rsq) : ℝ) ≤ 4 ^ aSq r Rsq := by exact_mod_cast isLeast_aSq.1
  logs

/-- (Smoothing) -/
theorem width (hr : 1 ≤ r) : 64 / 15 * log (13 * r * √(r + 2 * dd r Rsq)) ≤ π * aSq r Rsq :=
  (mul_le_mul_of_nonneg_right lt_pi_div_log_two.le (by logs)).trans (pi_div_mul_log_le hr)

/-- Proof of 36.2 (a): `e^(π/32) ≤ 2^(1/7)`. -/
private theorem exp_pi_div_le : exp (π / 32) ≤ 2 ^ (1 / 7 : ℝ) := by interval

/-- (Samples) -/
theorem number : 8 * dd r Rsq * (r + 2 * dd r Rsq) * exp (π * aSq r Rsq / 32) ≤ nu r Rsq := by
  have ceiling : (aSq r Rsq / 7 : ℝ) ≤ ⌈(aSq r Rsq / 7 : ℚ)⌉₊ := by
    simpa using (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (aSq r Rsq / 7 : ℚ))
  have growth : exp (π * aSq r Rsq / 32) ≤ 2 ^ ⌈(aSq r Rsq / 7 : ℚ)⌉₊ :=
    calc _ = exp (π / 32) ^ aSq r Rsq := by rw [← exp_nat_mul, mul_comm π, mul_div_assoc]
      _ ≤ (2 ^ (1 / 7 : ℝ)) ^ aSq r Rsq := by gcongr; exact exp_pi_div_le
      _ ≤ _ := by logs
  rw [nu_eq]
  push_cast
  gcongr

/-! ### The numbers `𝖲_max` and `ν` -/

private theorem logb_le_sub_one {l : ℕ} (hl : 2 ≤ l) : logb 2 l ≤ (l : ℝ) - 1 := by logs

private theorem logb_dd (hl : 2 ≤ lam r Rsq) : logb 2 (dd r Rsq) = 9 + 2 * logb 2 (lam r Rsq) := by
  logs [cast_dd (r := r) (Rsq := Rsq)]

/-- Proof of 36.2 (a): `2 lg λ + 5.6 ≤ 3.8 λ`. -/
private theorem two_logb_lam_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 2 * logb 2 (lam r Rsq) + 5.6 ≤ 3.8 * (lam r Rsq : ℝ) := by
  have h2 : (2 : ℝ) ≤ lam r Rsq := by exact_mod_cast two_le_lam hr hR
  linarith [logb_le_sub_one (two_le_lam hr hR)]

/-- Proof of 36.2 (a): `lg (24 d r⁴) ≤ 4λ + 2 lg λ + 5.6`. -/
private theorem logb_base_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) :
    logb 2 (24 * dd r Rsq * r ^ 4 : ℝ) ≤ 4 * lam r Rsq + 2 * logb 2 (lam r Rsq) + 5.6 := by
  have factor : logb 2 24 ≤ 4.6 := by interval
  calc _ = logb 2 24 + logb 2 (dd r Rsq) + 4 * logb 2 r := by logs
    _ ≤ 4.6 + (9 + 2 * logb 2 (lam r Rsq)) + 4 * (lam r Rsq - 2) := by
        grw [factor, logb_dd (two_le_lam hr hR), logb_r_le hr hR]
    _ = _ := by ring

/-- Proof of 36.2 (a): `lg (24 d r⁴) ≤ 7.8 λ`. -/
private theorem logb_base_le' (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 (24 * dd r Rsq * r ^ 4 : ℝ) ≤ 7.8 * lam r Rsq := by
  linarith [logb_base_le hr hR, two_logb_lam_le hr hR]

/-- Proof of 36.2 (a): `κ + 2λ + 20 ≤ 15.5 λ`. -/
private theorem exponent_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : (kap Rsq + 2 * lam r Rsq + 20 : ℝ) ≤ 15.5 * lam r Rsq := by
  num [two_le_lam hr hR, kap_le_lam hr hR]

/-- Proof of 36.2 (a): `lg 𝖲_max ≤ 121 λ²`. -/
private theorem logb_szMax_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 (szMax r Rsq) ≤ 121 * (lam r Rsq : ℝ) ^ 2 :=
  calc _ = (kap Rsq + 2 * lam r Rsq + 20 : ℝ) * logb 2 (24 * dd r Rsq * r ^ 4 : ℝ) := by simp [szMax, logb_pow]
    _ ≤ 15.5 * lam r Rsq * (7.8 * lam r Rsq) := by grw [logb_base_le' hr hR, exponent_le hr hR]
    _ ≤ _ := by nlinarith

/-- Proof of 36.2 (a): `121 λ² ≤ d/2 - 7`. -/
private theorem sq_le_half_dd (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 121 * (lam r Rsq : ℝ) ^ 2 ≤ dd r Rsq / 2 - 7 := by
  logs [two_le_lam hr hR, dd]

/-- Proof of 36.2 (a): `lg (r + 2d) ≤ 2λ + 10`. -/
private theorem logb_add_dd_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 (r + 2 * dd r Rsq) ≤ 2 * (lam r Rsq : ℝ) + 10 := by
  logs [logb_r_le hr hR, logb_dd (two_le_lam hr hR)]

/-- Proof of 36.2 (a): `a² ≤ 2λ + 8`. -/
theorem aSq_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : aSq r Rsq ≤ 2 * lam r Rsq + 8 := by
  have : (169 * r ^ 2 * (r + 2 * dd r Rsq) : ℝ) ≤ 2 ^ (2 * (2 * lam r Rsq + 8)) := by
    logs [logb_r_le hr hR, logb_add_dd_le hr hR]
  rw [pow_mul] at this
  exact isLeast_aSq.2 (by exact_mod_cast this)

/-- Proof of 36.2 (a): `lg ν ≤ 4λ + 25`. -/
theorem logb_nu_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 (nu r Rsq) ≤ 4 * (lam r Rsq : ℝ) + 25 := by
  have two_le := two_le_lam hr hR
  calc _ = 3 + logb 2 (dd r Rsq) + logb 2 (r + 2 * dd r Rsq) + ((aSq r Rsq + 6) / 7 : ℕ) := by logs [nu]
    _ ≤ 3 + (9 + 2 * logb 2 (lam r Rsq)) + (2 * lam r Rsq + 10) + ((2 * lam r Rsq + 8 + 6) / 7 : ℕ) := by
        grw [logb_dd two_le, logb_add_dd_le hr hR, aSq_le hr hR]
    _ ≤ _ := by logs

/-- Proof of 36.2 (a): `lg (2^13 r ν 𝖲_max²) ≤ 5λ + 36 + 242 λ²`. -/
private theorem logb_prod_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : logb 2 (2 ^ 13 * r * nu r Rsq * szMax r Rsq ^ 2 : ℝ) ≤
    5 * lam r Rsq + 36 + 242 * (lam r Rsq : ℝ) ^ 2 :=
  calc _ = 13 + logb 2 r + logb 2 (nu r Rsq) + 2 * logb 2 (szMax r Rsq) := by logs [nu]
    _ ≤ 13 + (lam r Rsq - 2) + (4 * lam r Rsq + 25) + 2 * (121 * lam r Rsq ^ 2) := by
        grw [logb_r_le hr hR, logb_nu_le hr hR, logb_szMax_le hr hR]
    _ = _ := by ring

/-- Proof of 36.2 (a): `5λ + 36 + 242 λ² ≤ d`. -/
private theorem poly_le_dd (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 5 * lam r Rsq + 36 + 242 * (lam r Rsq : ℝ) ^ 2 ≤ dd r Rsq := by
  have h2 : (2 : ℝ) ≤ lam r Rsq := by exact_mod_cast two_le_lam hr hR
  nlinarith [cast_dd (r := r) (Rsq := Rsq)]

/-- Proof of 36.2 (a): `8 r ν 2^(-d) ≤ 2^(-10) 𝖲_max^(-2)`. -/
private theorem error_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) :
    (8 * r * nu r Rsq / 2 ^ dd r Rsq : ℝ) ≤ 1 / (2 ^ 10 * szMax r Rsq ^ 2) := by
  have digits : logb 2 (2 ^ 13 * r * nu r Rsq * szMax r Rsq ^ 2 : ℝ) ≤ dd r Rsq :=
    (logb_prod_le hr hR).trans (poly_le_dd hr hR)
  logs

/-- Proof of 36.2 (a): the error of Theorem 34.3. -/
theorem sqrt_error_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : √(8 * r * nu r Rsq * exp (-dd r Rsq)) ≤ eps₁ r Rsq / 2 := by
  have error : 8 * r * nu r Rsq * exp (-dd r Rsq) ≤ 1 / (2 ^ 10 * szMax r Rsq ^ 2) :=
    calc _ ≤ (8 * r * nu r Rsq / 2 ^ dd r Rsq : ℝ) := by logs
      _ ≤ _ := error_le hr hR
  logs [eps₁]

/-- Proof of 36.2 (a): `lg 𝖲_max ≤ 121 λ² ≤ d/2 - 7`. -/
theorem szMax_le (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : 2 ^ 7 * (szMax r Rsq : ℝ) ≤ 2 ^ (dd r Rsq / 2 : ℝ) := by
  have digits : logb 2 (szMax r Rsq) ≤ dd r Rsq / 2 - 7 := (logb_szMax_le hr hR).trans (sq_le_half_dd hr hR)
  logs

theorem gens_le_of (h : ∀ x ∈ μ, x ≤ D) (j : ℕ) : gens D μ j ≤ D := by
  rw [gens, List.getD_eq_getElem?_getD]
  cases hj : μ[j]? with
  | none => rfl
  | some x => exact h x (List.mem_of_getElem? hj)

namespace Params

variable (h : Params r D μ R₁sq Rsq)
include h

/-- Proof of 36.2, opening: `j₀ ≤ 2 + 2 lg r`. -/
private theorem length_le_logb : μ.length ≤ 2 + 2 * logb 2 r := by logs [h.len_le]

/-- Proof of 36.2, opening: `j₀ ≤ 2 + 2 lg r ≤ 2λ - 2`. -/
theorem length_le : μ.length + 2 ≤ 2 * lam r Rsq := by
  have : (μ.length + 2 : ℝ) ≤ 2 * lam r Rsq := by linarith [h.length_le_logb, logb_r_le h.one_le_r h.one_le_R]
  exact_mod_cast this

/-- Proof of 36.2, opening: `ℓ ≤ 3λ + 2`. -/
theorem len_le_lam : len μ Rsq ≤ 3 * lam r Rsq + 2 := by
  have := kap_le_lam h.one_le_r h.one_le_R
  have := h.length_le
  unfold len; omega

/-! ### The bound `𝖲 ≤ 𝖲_max`, with `𝖺 = 24 d r⁴` -/

/-- Proof of 36.2 (a): `ℓ ≤ d`. -/
private theorem len_le_dd : len μ Rsq ≤ dd r Rsq := by
  have := two_le_lam h.one_le_r h.one_le_R
  have := h.len_le_lam
  unfold dd; nlinarith

theorem gens_le (j : ℕ) : gens D μ j ≤ D := gens_le_of (fun x hx => (h.mem x hx).2) j

/-- Proof of 36.2 (a): `1 + μ_Σ ≤ 1 + ℓ D`. -/
theorem muSum_le : 1 + muSum D μ Rsq ≤ 1 + len μ Rsq * D :=
  Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h.gens_le j).trans (by simp)) _

private theorem le_base : r ^ 2 ≤ dd r Rsq * r ^ 2 ∧ dd r Rsq ≤ dd r Rsq * r ^ 2 ∧
    dd r Rsq * r ^ 2 ≤ dd r Rsq * r ^ 4 :=
  ⟨Nat.le_mul_of_pos_left _ (by have := nine_le_dd h.one_le_r h.one_le_R; omega),
    Nat.le_mul_of_pos_right _ (pow_pos h.one_le_r _),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.one_le_r (by norm_num))⟩

/-- Proof of 36.2 (a): `ℓ ≤ 𝖺`. -/
theorem len_le_base : len μ Rsq ≤ 24 * dd r Rsq * r ^ 4 := by
  have := h.le_base
  have := h.len_le_dd
  rw [mul_assoc]; omega

/-- Proof of 36.2 (a): `1 + ℓ D ≤ 𝖺`. -/
theorem one_add_le_base : 1 + len μ Rsq * D ≤ 24 * dd r Rsq * r ^ 4 := by
  have := h.le_base
  have := Nat.mul_le_mul h.len_le_dd h.D_le
  have := nine_le_dd h.one_le_r h.one_le_R
  rw [mul_assoc]; omega

/-- Proof of 36.2 (a): `D + d ≤ 𝖺`. -/
theorem add_dd_le_base : D + dd r Rsq ≤ 24 * dd r Rsq * r ^ 4 := by
  have := h.le_base
  have := h.D_le
  rw [mul_assoc]; omega

/-- Proof of 36.2 (a): `μ̄ ≤ r² + 5 + 2 lg 𝖺`. -/
private theorem muBar_le : (muBar D μ Rsq : ℝ) ≤ r ^ 2 + 5 + 2 * logb 2 (24 * dd r Rsq * r ^ 4 : ℕ) := by
  have largest : (Finset.range (len μ Rsq)).sup (gens D μ) ≤ r ^ 2 :=
    Finset.sup_le fun j _ => (h.gens_le j).trans h.D_le
  have choices : 16 * len μ Rsq * (1 + muSum D μ Rsq) ≤ 16 * (24 * dd r Rsq * r ^ 4) * (24 * dd r Rsq * r ^ 4) := by
    grw [h.len_le_base, h.muSum_le, h.one_add_le_base]
  generalize 24 * dd r Rsq * r ^ 4 = a at *
  calc (muBar D μ Rsq : ℝ) ≤ (r ^ 2 + Nat.clog 2 (16 * a * a) : ℕ) :=
        mod_cast add_le_add largest (Nat.clog_mono_right 2 choices)
    _ ≤ r ^ 2 + (logb 2 (16 * a * a : ℕ) + 1) := by grw [Nat.cast_add, Nat.cast_pow, (clog_bounds ..).2, Nat.cast_ofNat]
    _ ≤ _ := by logs

/-- Proof of 36.2 (a): `μ̄ ≤ r² + 5 + 2 lg 𝖺 ≤ 𝖺`. -/
theorem muBar_le_base : muBar D μ Rsq ≤ 24 * dd r Rsq * r ^ 4 := by
  have two_le : (2 : ℝ) ≤ lam r Rsq := mod_cast two_le_lam h.one_le_r h.one_le_R
  have square : (r ^ 2 : ℝ) ≤ dd r Rsq * r ^ 4 := mod_cast h.le_base.1.trans h.le_base.2.2
  have error : (dd r Rsq : ℝ) ≤ dd r Rsq * r ^ 4 := mod_cast h.le_base.2.1.trans h.le_base.2.2
  rw [← Nat.cast_le (α := ℝ)]
  calc _ ≤ _ := h.muBar_le
    _ ≤ r ^ 2 + 5 + 2 * (7.8 * lam r Rsq : ℝ) := by
        push_cast
        grw [logb_base_le' h.one_le_r h.one_le_R]
    _ ≤ r ^ 2 + dd r Rsq := by nlinarith [cast_dd (r := r) (Rsq := Rsq)]
    _ ≤ _ := by
        push_cast
        linarith [(dd r Rsq).cast_nonneg (α := ℝ)]

/-- Proof of 36.2 (a): `𝖲 ≤ 𝖺^(3 + κ + j₀)`. -/
private theorem sz_le_pow : sz r D μ Rsq ≤ (24 * dd r Rsq * r ^ 4) ^ (3 + kap Rsq + μ.length) := by
  have h1 := h.add_dd_le_base
  have h9 := nine_le_dd h.one_le_r h.one_le_R
  rw [sz, mul_assoc, ww_pow_mul_ww']
  calc _ ≤ (24 * dd r Rsq * r ^ 4) ^ 3 * (24 * dd r Rsq * r ^ 4) ^ (len μ Rsq - 1) := by
        rw [pow_three']
        gcongr ?_ * ?_ * ?_ * ?_
        exacts [h.muBar_le_base, h.len_le_base, h.muSum_le.trans h.one_add_le_base,
          (Finset.prod_le_pow_card _ _ (24 * dd r Rsq * r ^ 4) fun j _ => by
            have := h.gens_le j; split_ifs <;> omega).trans (by rw [Nat.card_Ico])]
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold len; omega)

/-- Proof of 36.2 (a): `𝖲 ≤ 𝖺^(3 + κ + j₀) ≤ 𝖲_max`. -/
private theorem sz_le_szMax : sz r D μ Rsq ≤ szMax r Rsq := by
  have := h.length_le
  have := h.add_dd_le_base
  have := h.one_le_D
  exact h.sz_le_pow.trans (Nat.pow_le_pow_right (by omega) (by omega))

omit h in
/-- PAPER. Lemma 36.2 (a), first two sentences; the last one is `Parameters`. -/
theorem valid (h : Params r D μ R₁sq Rsq) : Valid r D μ R₁sq Rsq :=
  ⟨fun _ _ => modulus h.one_le_R, width h.one_le_r, number, h.sz_le_szMax,
    sqrt_error_le h.one_le_r h.one_le_R, szMax_le h.one_le_r h.one_le_R, sqrt_lt_two_pow_kap h.one_le_R⟩

end Params

end QL.Adjoint

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Chains.Params
public import QL.Poly.Basic
public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Text.Five.Pairs
import QL.Num.Logs.Basic

/-! # Bounds for the parameters `κ`, `d`, `𝖲`, `w` (36.2 (b), (c)) -/

public section

namespace QL.Adjoint

open Real

variable {r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ}

/-! ## 36.2 (b) -/

/-- Proof of 36.2 (b): `κ ≤ max(7, lg R + 4)`. -/
private theorem kap_le_max_logb (hR : 1 ≤ Rsq) : kap Rsq ≤ max 7 (logb 2 √Rsq + 4) := by
  rcases (seven_le_kap (Rsq := Rsq)).eq_or_lt with h | h
  · rw [← h]; exact le_max_left ..
  obtain ⟨k, hk⟩ : ∃ k, kap Rsq = k + 4 := ⟨kap Rsq - 4, by omega⟩
  have : (2 : ℝ) ^ (k + 3) < 8 * √(Rsq : ℝ) := by
    by_contra hc
    have := (isLeast_kap hR).2 (show k + 3 ∈ _ from ⟨by omega, not_lt.1 hc⟩)
    omega
  logs

/-- The first assertion of Lemma 36.2 (b), which needs `R ≥ 1` only. -/
theorem kap_le_logb (hR : 1 ≤ Rsq) : kap Rsq ≤ logb 2 √Rsq + 7 := by
  have h0 : 0 ≤ logb 2 √(Rsq : ℝ) := logb_nonneg one_lt_two (one_le_sqrt_R hR)
  exact (kap_le_max_logb hR).trans (max_le (by linarith) (by linarith))

/-- `λ < lg (4 r R) + 1` -/
theorem lam_lt (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : (lam r Rsq : ℝ) < logb 2 (4 * r * √Rsq) + 1 := by logs [lam_eq hr hR]

/-- Proof of Theorem 31.2 (a): `λ ≤ 2 lg (4 r R)`. -/
theorem lam_le_two_mul (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : (lam r Rsq : ℝ) ≤ 2 * logb 2 (4 * r * √Rsq) := by
  have two : (2 : ℝ) ≤ lam r Rsq := mod_cast two_le_lam hr hR
  linarith [lam_lt hr hR]

/-- Proof of Theorem 31.4: `d ≤ 2^11 lg² (4 r R)`. -/
theorem dd_le_logb (hr : 1 ≤ r) (hR : 1 ≤ Rsq) : (dd r Rsq : ℝ) ≤ 2 ^ 11 * logb 2 (4 * r * √Rsq) ^ 2 :=
  calc _ = 2 ^ 9 * (lam r Rsq : ℝ) ^ 2 := cast_dd
    _ ≤ 2 ^ 9 * (2 * logb 2 (4 * r * √Rsq)) ^ 2 := by grw [lam_le_two_mul hr hR]
    _ = _ := by ring

/-- `μ̄ ℓ (1 + μ_Σ) ≤ 3 ℓ³ w²`, if `ℓ ≥ 6`, `w` exceeds the numbers `μ_i`, and `1 + μ_Σ ≤ ℓ w`. -/
theorem head_le_cube {a l s w : ℕ} (hl : 6 ≤ l) (ha : a < w) (hs : s ≤ l * w) :
    (a + Nat.clog 2 (16 * l * s)) * l * s ≤ 3 * l ^ 3 * w ^ 2 := by
  have digits : Nat.clog 2 (16 * l * s) ≤ 4 + l + (l + w) := by logs [l.lt_two_pow_self, w.lt_two_pow_self]
  calc _ ≤ 3 * (l * w) * l * (l * w) := by gcongr; nlinarith
    _ = _ := by ring

namespace Params

variable (h : Params r D μ R₁sq Rsq)
include h

theorem succ_le_ww : D + 1 ≤ ww r D μ Rsq := by
  have := nine_le_dd h.one_le_r h.one_le_R
  unfold ww; split <;> omega

private theorem ww_le : ww r D μ Rsq ≤ D + dd r Rsq := by
  have := nine_le_dd h.one_le_r h.one_le_R
  unfold ww; split <;> omega

private theorem ww'_le : ww' r D μ Rsq ≤ ww r D μ Rsq * (μ.map (· + dd r Rsq)).prod := by
  have h1 := h.succ_le_ww
  have h9 := nine_le_dd h.one_le_r h.one_le_R
  cases μ with
  | nil => simp [ww']; omega
  | cons a l =>
    simp only [ww', List.length_cons, Nat.add_one_ne_zero, ite_false, List.tail_cons, List.map_cons, List.prod_cons]
    gcongr
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- Proof of 36.2 (b): `μ̄ ℓ (1 + μ_Σ) ≤ C λ³ w²`, with `C = 2^8`. -/
private theorem head_le : muBar D μ Rsq * len μ Rsq * (1 + muSum D μ Rsq) ≤
    2 ^ 8 * lam r Rsq ^ 3 * ww r D μ Rsq ^ 2 := by
  have h1 := h.succ_le_ww
  have h2 := two_le_lam h.one_le_r h.one_le_R
  have h3 : len μ Rsq ≤ 4 * lam r Rsq := by have := h.len_le_lam; omega
  have h4 : 6 ≤ len μ Rsq := by
    have := seven_le_kap (Rsq := Rsq)
    unfold len
    omega
  calc _ ≤ 3 * len μ Rsq ^ 3 * ww r D μ Rsq ^ 2 :=
        head_le_cube h4 ((Finset.sup_le fun j _ => h.gens_le j).trans_lt h1) (h.muSum_le.trans (by nlinarith))
    _ ≤ 4 * (4 * lam r Rsq) ^ 3 * ww r D μ Rsq ^ 2 := by gcongr; norm_num
    _ = _ := by ring

omit h in
/-- PAPER. Lemma 36.2 (b), with `C = 12`. -/
theorem bounds (h : Params r D μ R₁sq Rsq) : kap Rsq ≤ logb 2 √Rsq + 7 ∧
    (sz r D μ Rsq : ℝ) ≤ (lam r Rsq : ℝ) ^ 12 * (ww r D μ Rsq : ℝ) ^ (logb 2 √Rsq + 12) *
      (μ.map (· + dd r Rsq)).prod := by
  refine ⟨kap_le_logb h.one_le_R, ?_⟩
  have one_le : (1 : ℝ) ≤ ww r D μ Rsq := mod_cast le_add_self.trans h.succ_le_ww
  have factor : 2 ^ 8 * lam r Rsq ^ 3 ≤ lam r Rsq ^ 12 := by logs [two_le_lam h.one_le_r h.one_le_R]
  have exponent : ((kap Rsq + 1 : ℕ) : ℝ) ≤ logb 2 √Rsq + 12 := by
    push_cast
    linarith [kap_le_logb h.one_le_R]
  have size : sz r D μ Rsq ≤ lam r Rsq ^ 12 * ww r D μ Rsq ^ (kap Rsq + 1) * (μ.map (· + dd r Rsq)).prod :=
    calc _ ≤ 2 ^ 8 * lam r Rsq ^ 3 * ww r D μ Rsq ^ 2 * ww r D μ Rsq ^ (kap Rsq - 2) *
          (ww r D μ Rsq * (μ.map (· + dd r Rsq)).prod) := by grw [sz, h.head_le, h.ww'_le]
      _ = 2 ^ 8 * lam r Rsq ^ 3 * ww r D μ Rsq ^ (kap Rsq - 2 + 2 + 1) * (μ.map (· + dd r Rsq)).prod := by ring
      _ ≤ _ := by grw [factor, Nat.sub_add_cancel (le_trans (by norm_num) seven_le_kap)]
  grw [size, ← exponent, rpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

end Params

/-! ## 36.2 (c) -/

/-- Proof of 36.2 (c): `lg³ (4m) / m` is bounded. -/
private theorem logb_cube_le {m : ℕ} (hm : 1 ≤ m) : logb 2 (4 * m) ^ 3 / m ≤ 17 := by
  obtain ⟨y, y_pos, cube⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 3 = 4 * m :=
    ⟨_, by positivity, rpow_inv_natCast_pow (by positivity) three_ne_zero⟩
  have logb_le : logb 2 (4 * m) ≤ 8 / 5 * y := by rw [← cube]; logs
  calc _ ≤ (8 / 5 * y) ^ 3 / m := by gcongr; logs
    _ ≤ 17 := by logs

section
variable {a b c t m : ℕ} (hC : a * b ≤ 2 ^ t) (h : Params r D μ R₁sq Rsq) (hm : 1 ≤ m) (hr : r ≤ a * m)
  (hR : √(Rsq : ℝ) ≤ b * m ^ 2)
include hC h hm hr hR

/-- `λ ≤ t + 3 lg 2m`; here and below `r ≤ a m`, `R ≤ b m²` and `a b ≤ 2^t`. -/
private theorem lam_le_add : (lam r Rsq : ℝ) ≤ t + 3 * logb 2 (2 * m) := by logs [lam_lt h.one_le_r h.one_le_R]

/-- Proof of 36.2 (c): `λ ≤ C lg 2m`. -/
theorem lam_le_logb : (lam r Rsq : ℝ) ≤ (t + 3 : ℕ) * logb 2 (2 * m) := by logs [lam_le_add hC h hm hr hR]

private theorem lam_le_mul : lam r Rsq ≤ (t + 3) * (2 * m) := by logs [lam_le_logb hC h hm hr hR]

/-- Proof of 36.2 (c): `w ≤ C m²`, which is `w ≤ (2m)^C` with the constant named apart. -/
theorem ww_le_mul : ww r D μ Rsq ≤ (a ^ 2 + 2 ^ 11 * (t + 3) ^ 2) * m ^ 2 :=
  calc _ ≤ r ^ 2 + 2 ^ 9 * lam r Rsq ^ 2 := h.ww_le.trans (Nat.add_le_add_right h.D_le _)
    _ ≤ (a * m) ^ 2 + 2 ^ 9 * ((t + 3) * (2 * m)) ^ 2 := by gcongr; exact lam_le_mul hC h hm hr hR
    _ = _ := by ring

/-- `λ ≤ C lg 4m`, as `lg 4m ≥ 2`. -/
private theorem lam_le_logb' : (lam r Rsq : ℝ) ≤ (t + 6 : ℕ) / 2 * logb 2 (4 * m) := by logs [lam_le_add hC h hm hr hR]

/-- Proof of 36.2 (c): `d ≤ C lg² (4m)`. -/
private theorem dd_le_sq : (dd r Rsq : ℝ) ≤ (2 ^ 7 * (t + 6) ^ 2 : ℕ) * logb 2 (4 * m) ^ 2 :=
  calc _ = 2 ^ 9 * (lam r Rsq : ℝ) ^ 2 := cast_dd
    _ ≤ 2 ^ 9 * ((t + 6 : ℕ) / 2 * logb 2 (4 * m)) ^ 2 := by grw [lam_le_logb' hC h hm hr hR]
    _ = _ := by
      push_cast
      ring

/-- Proof of 36.2 (c): the bound for `𝖲`, from (b). -/
private theorem sz_le_mul_pow {K : ℕ} (hK : (t + 3) * 2 * (a ^ 2 + 2 ^ 11 * (t + 3) ^ 2) ≤ 2 ^ K) :
    (sz r D μ Rsq : ℝ) ≤
      (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq * (μ.map (· + dd r Rsq)).prod * (2 ^ (K * 12) * m ^ 36) := by
  have pos : (0 : ℝ) < ww r D μ Rsq := mod_cast D.succ_pos.trans_le h.succ_le_ww
  have factor : lam r Rsq * ww r D μ Rsq ≤ 2 ^ K * m ^ 3 :=
    calc _ ≤ (t + 3) * (2 * m) * ((a ^ 2 + 2 ^ 11 * (t + 3) ^ 2) * m ^ 2) := by
          grw [lam_le_mul hC h hm hr hR, ww_le_mul hC h hm hr hR]
      _ = (t + 3) * 2 * (a ^ 2 + 2 ^ 11 * (t + 3) ^ 2) * m ^ 3 := by ring
      _ ≤ _ := by grw [hK]
  calc _ ≤ _ := h.bounds.2
    _ = (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq * (μ.map (· + dd r Rsq)).prod * (lam r Rsq * ww r D μ Rsq : ℕ) ^ 12 := by
        rw [rpow_add pos, rpow_ofNat, Nat.cast_mul]
        ring
    _ ≤ (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq * (μ.map (· + dd r Rsq)).prod * (2 ^ K * m ^ 3 : ℕ) ^ 12 := by grw [factor]
    _ = _ := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        ring

omit hC hm hr hR in
/-- Proof of 36.2 (c): `(w/D)^(lg R) ≤ exp (d lg R / D)`. -/
private theorem div_rpow_le_exp :
    (ww r D μ Rsq / D : ℝ) ^ logb 2 √Rsq ≤ exp (dd r Rsq * logb 2 √Rsq / D) := by
  have h0 : 0 ≤ logb 2 √(Rsq : ℝ) := logb_nonneg one_lt_two (one_le_sqrt_R h.one_le_R)
  have h1 : (ww r D μ Rsq / D : ℝ) ≤ dd r Rsq / D + 1 := by logs [h.ww_le]
  rw [mul_div_right_comm, exp_mul]
  exact rpow_le_rpow (by positivity) (h1.trans (add_one_le_exp _)) h0

/-- Proof of 36.2 (c): `d lg R / D ≤ C lg³ (4m) / m` if `D ≥ m / c`. -/
private theorem exponent_le_cube (hD : m ≤ c * D) :
    dd r Rsq * logb 2 √Rsq / D ≤ (2 ^ 6 * (t + 6) ^ 3 * c : ℕ) * logb 2 (4 * m) ^ 3 / m := by
  have nonneg : 0 ≤ logb 2 √(Rsq : ℝ) := logb_nonneg one_lt_two (one_le_sqrt_R h.one_le_R)
  have radius : logb 2 √(Rsq : ℝ) ≤ (t + 6 : ℕ) / 2 * logb 2 (4 * m) := by
    linarith [logb_R_le h.one_le_r h.one_le_R, lam_le_logb' hC h hm hr hR]
  have rank : (D : ℝ)⁻¹ ≤ c / m := by logs [h.one_le_D]
  have digits := nonneg.trans radius
  calc _ ≤ (2 ^ 7 * (t + 6) ^ 2 : ℕ) * logb 2 (4 * m) ^ 2 * ((t + 6 : ℕ) / 2 * logb 2 (4 * m)) * (c / m) := by
        grw [div_eq_mul_inv, dd_le_sq hC h hm hr hR, radius, rank]
    _ = _ := by
        push_cast
        ring

/-- Proof of 36.2 (c): `(w/D)^(lg R) ≤ exp (d lg R / D) ≤ exp (C lg³ (4m) / m) ≤ C`. -/
private theorem div_rpow_le (hD : m ≤ c * D) :
    (ww r D μ Rsq / D : ℝ) ^ logb 2 √Rsq ≤ exp ((2 ^ 6 * (t + 6) ^ 3 * c : ℕ) * 17) :=
  calc _ ≤ _ := div_rpow_le_exp h
    _ ≤ exp ((2 ^ 6 * (t + 6) ^ 3 * c : ℕ) * logb 2 (4 * m) ^ 3 / m) :=
      exp_le_exp.2 (exponent_le_cube hC h hm hr hR hD)
    _ ≤ _ := by
      rw [mul_div_assoc]
      gcongr
      exact logb_cube_le hm

end

/-- Lemma 36.2 (c) with the constants named apart, as Lemma 37.15 uses it: `a`, `b`, `c` are the `C'` of
the paper, and `C₁`, `max(C₂, 36)`, `2^C₃` are its `C`. The printed form is `exists_time_one`. -/
theorem exists_time (a b c : ℕ) : ∃ᵈ (C₁ : ℕ) (C₂ : ℕ) (C₃ : ℕ), ∀ {r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ} {m : ℕ},
    Params r D μ R₁sq Rsq → 1 ≤ m → r ≤ a * m → √(Rsq : ℝ) ≤ b * m ^ 2 →
      (dd r Rsq : ℝ) ≤ C₁ * logb 2 (4 * m) ^ 2 ∧
      (sz r D μ Rsq : ℝ) ≤ (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq * (μ.map (· + dd r Rsq)).prod * (2 ^ C₂ * m ^ 36) ∧
      (m ≤ c * D → (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq ≤ 2 ^ C₃ * (D : ℝ) ^ logb 2 √Rsq) := by
  refine ⟨2 ^ 7 * (Nat.clog 2 (a * b) + 6) ^ 2,
    Nat.clog 2 ((Nat.clog 2 (a * b) + 3) * 2 * (a ^ 2 + 2 ^ 11 * (Nat.clog 2 (a * b) + 3) ^ 2)) * 12,
    2 ^ 6 * (Nat.clog 2 (a * b) + 6) ^ 3 * c * 25, fun {r D μ R₁sq Rsq m} h hm hr hR => ?_⟩
  have hC := Nat.le_pow_clog one_lt_two (a * b)
  refine ⟨dd_le_sq hC h hm hr hR, sz_le_mul_pow hC h hm hr hR (Nat.le_pow_clog one_lt_two _), fun hD => ?_⟩
  rw [← div_le_iff₀ (by positivity), ← div_rpow (by positivity) (by positivity)]
  refine (div_rpow_le hC h hm hr hR hD).trans ?_
  logs

/-- PAPER. Lemma 36.2 (c). Lemma 37.15 uses `exists_time`, where the constants are apart. -/
theorem exists_time_one (C' : ℝ) : ∃ C : ℕ, ∀ {r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ} {m : ℕ}, Params r D μ R₁sq Rsq →
    1 ≤ m → r ≤ C' * m → √(Rsq : ℝ) ≤ C' * m ^ 2 →
      (dd r Rsq : ℝ) ≤ C * logb 2 (4 * m) ^ 2 ∧
      (sz r D μ Rsq : ℝ) ≤ (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq * (μ.map (· + dd r Rsq)).prod * (2 * m) ^ C ∧
      (m / C' ≤ D → (ww r D μ Rsq : ℝ) ^ logb 2 √Rsq ≤ C * (D : ℝ) ^ logb 2 √Rsq) := by
  obtain ⟨C₁, C₂, C₃, hC⟩ := exists_time ⌈C'⌉₊ ⌈C'⌉₊ ⌈C'⌉₊
  refine ⟨C₁ + (C₂ + 36) + 2 ^ C₃, fun {r D μ R₁sq Rsq m} h hm hr hR => ?_⟩
  have one_le : (1 : ℝ) ≤ m := mod_cast hm
  have pos : 0 < C' := pos_of_mul_pos_left ((Nat.cast_pos.2 h.one_le_r).trans_le hr) m.cast_nonneg
  have round (x : ℝ) (nonneg : 0 ≤ x) : C' * x ≤ ⌈C'⌉₊ * x := by grw [← Nat.le_ceil]
  obtain ⟨error, size, base⟩ := hC h hm (mod_cast hr.trans (round m m.cast_nonneg)) (hR.trans (round _ (sq_nonneg _)))
  refine ⟨error.trans ?_, size.trans ?_, fun hD => (base ?_).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_add_right le_self_add)) (sq_nonneg _)
  · rw [mul_pow]
    gcongr
    exacts [one_le_two, le_add_right (le_add_left le_self_add), le_add_right (le_add_left le_add_self)]
  · exact_mod_cast ((div_le_iff₀' pos).1 hD).trans (round D D.cast_nonneg)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left ..) (by positivity)

end QL.Adjoint

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Tower
import QL.Num.Logs.Basic
import QL.Algo.Draw.Lattice.Bits

/-! # Paper 2, Section 11.2: the parameters of Algorithm 11.8 (Table 11.1) -/

public section

namespace QL.P02

open Real

/-- P02, proof of Theorem 11.1: `1/ω ≤ 2 β²`, because either `ω ≥ 1/2`, or `q² < 2 β²`. -/
theorem one_div_omega_le {b q : ℕ} (hb : 1 ≤ b) (lt : b < q ^ 2) : 1 / (1 - b / q ^ 2 : ℚ) ≤ 2 * b := by
  rcases le_or_gt (1 / 2) (1 - b / q ^ 2 : ℚ) with large | small
  · logs
  · have sq_lt : (q : ℚ) ^ 2 < 2 * b := by logs
    calc 1 / (1 - b / q ^ 2 : ℚ) = q ^ 2 / (q ^ 2 - b) := by rw [one_sub_div (by num), one_div_div]
      _ ≤ q ^ 2 := by logs
      _ ≤ 2 * b := sq_lt.le

namespace Tw

variable {n m q : ℕ} (T : Tw n m q)

/-- The stage `τ` of the tuple number `s` of a batch, `0 ≤ s < a`. -/
@[expose] noncomputable def stage (s : ℕ) : ℕ := s / T.a₀ + 1

/-! ## Levels and indices -/

variable {T}

theorem modulus_of_level {l : Fin T.mb} {j} (hl : T.level l = j + 1) : T.modulus l = q ^ (T.E (j + 1) + T.d) := by
  rw [modulus, hl, ite_eq_right j.succ_ne_zero]

theorem level_mono : Monotone T.level := by
  intro l l' le
  unfold level
  split_ifs with h h'
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact min_le_min_right _ (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))

theorem level_le (l) : T.level l ≤ T.js + 1 := by
  unfold level
  split_ifs
  exacts [Nat.zero_le _, min_le_right ..]

theorem mem_indices {j l} : l ∈ T.indices j ↔ T.level l = j := by
  simp [indices]

theorem sorted_indices (j) : (T.indices j).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _

/-- A level whose indices form the interval `[a, b)`. -/
private theorem length_indices_of_Ico {j a b : ℕ} (hb : b ≤ T.mb) (mem : ∀ l < T.mb, T.level l = j ↔ a ≤ l ∧ l < b) :
    (T.indices j).length = b - a := by
  rw [← Nat.card_Ico, ← List.toFinset_card_of_nodup (sorted_indices j).nodup]
  refine Finset.card_bij (fun l _ => l.1) (fun l hl => ?_) (fun _ _ _ _ => Fin.ext) fun x hx => ?_
  · simpa using (mem l l.2).1 (mem_indices.1 (List.mem_toFinset.1 hl))
  · rw [Finset.mem_Ico] at hx
    exact ⟨⟨x, by omega⟩, List.mem_toFinset.2 (mem_indices.2 ((mem x (by omega)).2 hx)), rfl⟩

theorem E_le_E_zero (j) : T.E j ≤ T.E 0 := Nat.mul_le_mul_left _ (by omega)

/-- P02, proof of Lemma 11.9: `E_(j-1) = E_j + d`. -/
theorem E_succ {j} (hj : j ≤ T.js) : T.E j = T.E (j + 1) + T.d := by
  rw [E, E, ← Nat.mul_succ, Nat.succ_sub_succ, Nat.succ_sub hj]

theorem d_le_E {j} (hj : j ≤ T.js) : T.d ≤ T.E j := E_succ hj ▸ Nat.le_add_left ..

/-- The number `u_l`, which is `q` if `j ≤ j_*` and `1` otherwise, is the entry of `ŵ_l^(0)` at `l`. -/
theorem pow_mul_width [NeZero q] {l : Fin T.mb} {j} (hl : T.level l = j + 1) :
    q ^ T.E (j + 1) * T.width l = if j + 1 ≤ T.js then q else 1 := by
  rw [width, hl, ite_eq_right j.succ_ne_zero]
  split_ifs with h
  · field_simp [NeZero.ne (q : ℚ)]
  · simp [Tw.E, show T.js + 1 - (j + 1) = 0 by omega]

/-- P02, proof of Lemma 11.9: `q_l r_l = q^d u_l`. -/
theorem modulus_mul_width [NeZero q] {l : Fin T.mb} {j} (hl : T.level l = j + 1) :
    T.modulus l * T.width l = q ^ T.d * if j + 1 ≤ T.js then q else 1 := by
  rw [modulus_of_level hl, Nat.cast_pow, pow_add, mul_right_comm, pow_mul_width hl, mul_comm]

theorem ϑ_le : T.ϑ ≤ 1 - T.ω / 2 := by
  unfold ϑ
  nlinarith [sq_nonneg T.ω]

/-! ## Elementary properties of the parameters -/

namespace Valid

variable (h : T.Valid)
include h

theorem eq_ofNumbers : T = ofNumbers T.bsq T.δ := congrArg (Tw.mk _ _) h.ϱ₀_eq

@[sign] theorem ω_pos : 0 < T.ω := by logs [h.lt, ω]

theorem ω_lt_one : T.ω < 1 := by logs [h.one_le, h.two_le_q, ω]

theorem δ₁_pos : 0 < T.δ₁ := by
  unfold δ₁
  positivity [h.pos, h.two_le_q, h.two_le_m]

theorem δ₁_le : T.δ₁ ≤ 1 / 4 := by logs [h.two_le_m, h.two_le_q, h.le_one, δ₁]

theorem one_le_ϱ₀ : 1 ≤ T.ϱ₀ := by
  refine h.ϱ₀_eq ▸ Nat.ceil_pos.2 ?_
  unfold cRho
  positivity [h.ω_pos, h.two_le_n]

omit h in
/-- PAPER. P02 Table 11.1: `d` is the least integer `d ≥ 2` with `q^(d-1) ≥ ϱ₀`. -/
theorem isLeast_d (h : T.Valid) : IsLeast {d | 2 ≤ d ∧ T.ϱ₀ ≤ q ^ (d - 1)} T.d := by
  refine ⟨⟨le_max_left .., ?_⟩, fun d ⟨two_le, le_pow⟩ => max_le two_le ?_⟩
  · refine (Nat.le_pow_clog h.two_le_q _).trans (Nat.pow_le_pow_right (by linarith [h.two_le_q]) ?_)
    unfold d
    omega
  · rw [← Nat.clog_le_iff_le_pow h.two_le_q] at le_pow
    omega

theorem two_le_d : 2 ≤ T.d := h.isLeast_d.1.1

/-- `ϱ₀ ≤ q^(d-1)`, multiplied by `q`. -/
theorem ϱ₀_mul_le : (T.ϱ₀ * q : ℚ) ≤ q ^ T.d := by logs [h.isLeast_d.1.2, h.two_le_d, h.two_le_q]

@[sign] theorem ϑ_pos : 0 < T.ϑ := by logs [h.ω_lt_one, ϑ]

theorem ϑ_lt_one : T.ϑ < 1 := by linarith [ϑ_le (T := T), h.ω_pos]

omit h in
/-- PAPER. P02 Table 11.1: `j_*` is the least integer with `ϑ^j ϱ₀² ≤ 1`. -/
theorem isLeast_js (h : T.Valid) : IsLeast {j | T.ϑ ^ j * T.ϱ₀ ^ 2 ≤ 1} T.js := by
  have sq_pos : (0 : ℚ) < T.ϱ₀ ^ 2 := by positivity [h.one_le_ϱ₀]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 sq_pos) h.ϑ_lt_one
  exact ⟨Nat.sInf_mem ⟨j, ((lt_div_iff₀ sq_pos).1 hj).le⟩, fun _ => Nat.sInf_le⟩

@[sign] theorem R_pos (j) : 0 < T.R j := by
  induction j with
  | zero => unfold R; positivity [h.one_le_ϱ₀]
  | succ j ih => unfold R; positivity [h.ϑ_pos]

/-- P02, proof of Proposition 11.6: `R_j ≤ R₀ + j`. -/
theorem R_le (j) : T.R j ≤ T.R 0 + j := by
  induction j with
  | zero => simp
  | succ j ih => logs [h.ϑ_lt_one, R]

theorem R_le_pow (j) : T.R j ≤ T.ϑ ^ j * T.R 0 + 1 / (1 - T.ϑ) := by
  have gap : 0 < 1 - T.ϑ := sub_pos.2 h.ϑ_lt_one
  induction j with
  | zero => simpa using gap.le
  | succ j ih =>
    calc T.R (j + 1) = 1 + T.ϑ * T.R j := rfl
      _ ≤ 1 + T.ϑ * (T.ϑ ^ j * T.R 0 + 1 / (1 - T.ϑ)) := by gcongr
      _ = T.ϑ ^ (j + 1) * T.R 0 + 1 / (1 - T.ϑ) := by field

/-- `ϑ^(j_*) R₀ + 1/(1 - ϑ) ≤ 3/ω`, as `ϑ ≤ 1 - ω/2`. -/
theorem pow_add_le : T.ϑ ^ T.js * T.R 0 + 1 / (1 - T.ϑ) ≤ 3 / T.ω := by
  have gap : T.ω / 2 ≤ 1 - T.ϑ := by linarith [ϑ_le (T := T)]
  calc _ ≤ 1 + 1 / (T.ω / 2) := by
        gcongr
        exact h.isLeast_js.1
    _ ≤ 1 / T.ω + 1 / (T.ω / 2) := by grw [← one_le_one_div h.ω_pos h.ω_lt_one.le]
    _ = 3 / T.ω := by ring

theorem R_js_le : T.R T.js ≤ 3 / T.ω := (h.R_le_pow _).trans h.pow_add_le

omit h in
/-- PAPER. P02, after Proposition 11.6: `R_j` decreases from `ϱ₀²` to `O(1/ω)`. -/
theorem R_decreases (h : T.Valid) : StrictAnti T.R ∧ T.R 0 = T.ϱ₀ ^ 2 ∧ T.R T.js ≤ 3 / T.ω := by
  have large : 2 / T.ω < T.ϱ₀ ^ 2 := by
    rw [h.ϱ₀_eq]
    logs [cRho, h.two_le_n, 1 ≤ logb 2 n]
  refine ⟨strictAnti_nat_of_succ_lt fun j => ?_, rfl, h.R_js_le⟩
  induction j with
  | zero => logs [R, ϑ_le (T := T)]
  | succ j ih => logs [R]

theorem one_le_hsq : 1 ≤ T.hsq := le_add_of_nonneg_right (by positivity [h.ω_pos, h.ϑ_pos])

/-- `β² = (1 - ω) q²` -/
theorem bsq_eq : T.bsq = (1 - T.ω) * q ^ 2 := by
  have q_ne : (q : ℚ) ≠ 0 := by positivity [h.two_le_q]
  rw [ω, sub_sub_cancel, div_mul_cancel₀ _ (pow_ne_zero 2 q_ne)]

theorem ϑ_mul_sq : T.ϑ * q ^ 2 = (1 + T.ω / 2) * T.bsq := by rw [ϑ, mul_assoc, h.bsq_eq]

theorem ϑ_mul_sq_le : T.ϑ * q ^ 2 ≤ 3 / 2 * T.bsq := by
  grw [h.ϑ_mul_sq, h.ω_lt_one]
  norm_num

/-- `h² ≤ (11/2) β²/ω`, as `ϑ q² ≤ (3/2) β²`. -/
theorem hsq_le : T.hsq ≤ 11 / 2 * T.bsq / T.ω := by
  have mul_le := h.ϑ_mul_sq_le
  have one_le : 1 ≤ T.bsq / T.ω := by logs [h.one_le, h.ω_lt_one]
  calc T.hsq = 1 + 3 * (T.ϑ * q ^ 2) / T.ω := by rw [hsq, mul_assoc]
    _ ≤ T.bsq / T.ω + 3 * (3 / 2 * T.bsq) / T.ω := by gcongr
    _ = 11 / 2 * T.bsq / T.ω := by ring

omit h in
/-- PAPER. P02 Section 11.1 (Parameters). -/
theorem parameters (h : T.Valid) : T.ϑ ≤ 1 - T.ω / 2 ∧
    T.R T.js ≤ T.ϑ ^ T.js * T.R 0 + 1 / (1 - T.ϑ) ∧ T.ϑ ^ T.js * T.R 0 + 1 / (1 - T.ϑ) ≤ 3 / T.ω ∧
    T.ϑ * q ^ 2 = (1 + T.ω / 2) * T.bsq ∧ (1 + T.ω / 2) * T.bsq ≤ 3 / 2 * T.bsq ∧ T.hsq ≤ 11 / 2 * T.bsq / T.ω :=
  ⟨ϑ_le, h.R_le_pow _, h.pow_add_le, h.ϑ_mul_sq, h.ϑ_mul_sq ▸ h.ϑ_mul_sq_le, h.hsq_le⟩

theorem g_pos : 0 < T.g := by
  unfold g
  positivity [h.ω_pos, h.δ₁_pos]

theorem g_le_one : T.g ≤ 1 := by logs [h.δ₁_le, h.ω_lt_one, g]

theorem a₀_pos : 0 < T.a₀ := by
  have clog_pos : 0 < Nat.clog 2 (2 * T.d) := Nat.clog_pos one_lt_two (by linarith [h.two_le_d])
  exact Nat.ceil_pos.2 (by positivity [h.δ₁_pos])

theorem μ_pos : 0 < T.μ := by
  have clog_pos : 0 < Nat.clog 2 (40 * (T.js + 1)) := Nat.clog_pos one_lt_two (by omega)
  exact Nat.ceil_pos.2 (by positivity [h.g_pos])

theorem μ_le_p : T.μ ≤ T.p := by logs [h.two_le_m, p, a]

theorem target_pos {j} : 0 < T.target j := by
  unfold target
  split_ifs
  exacts [h.μ_pos.trans_le h.μ_le_p, one_pos]

theorem p'_pos : 0 < T.p' := Nat.ceil_pos.2 (by positivity [h.g_pos, h.μ_pos.trans_le h.μ_le_p])

theorem E_pos {j} (hj : j ≤ T.js) : 1 ≤ T.E j := (one_le_two.trans h.two_le_d).trans (d_le_E hj)

theorem lt_level_iff {j} (hj : j ≤ T.js) (l) : j < T.level l ↔ T.p + j * T.p' ≤ l := by
  have le_div := Nat.le_div_iff_mul_le (x := j) (y := l - T.p) h.p'_pos
  unfold level
  generalize (l - T.p) / T.p' = x at *
  split_ifs <;> omega

theorem length_indices (j) :
    (T.indices j).length = if j = 0 then T.p else if j ≤ T.js then T.p' else if j = T.js + 1 then T.p'' else 0 := by
  have mb_eq : T.mb = T.p + T.js * T.p' + T.p'' := rfl
  split_ifs with first middle last
  · refine length_indices_of_Ico (a := 0) (b := T.p) (by omega) fun l _ => ?_
    have pos_iff := h.lt_level_iff T.js.zero_le l
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero first
    have end_le : (j + 1) * T.p' ≤ T.js * T.p' := Nat.mul_le_mul_right _ middle
    rw [length_indices_of_Ico (a := T.p + j * T.p') (b := T.p + (j + 1) * T.p') (by omega) fun l _ => ?_, add_mul]
    · omega
    · have start := h.lt_level_iff (j := j) (by omega) l
      have stop := h.lt_level_iff middle l
      omega
  · rw [length_indices_of_Ico (a := T.p + T.js * T.p') le_rfl fun l _ => ?_]
    · omega
    · have start := h.lt_level_iff le_rfl l
      have le := level_le (T := T) l
      omega
  · refine length_indices_of_Ico (a := 0) (b := 0) (Nat.zero_le _) fun l _ => ?_
    have le := level_le (T := T) l
    omega

theorem stage_mem {s} (hs : s < T.a) : 1 ≤ T.stage s ∧ T.stage s ≤ T.d ∧ (T.stage s = T.d ↔ s = T.a - 1) := by
  have a₀_pos := h.a₀_pos
  have two_le := h.two_le_d
  have div_lt := Nat.div_lt_iff_lt_mul (x := s) (y := T.d) a₀_pos
  have le_div := Nat.le_div_iff_mul_le (x := T.d - 1) (y := s) a₀_pos
  have mul_eq : T.d * T.a₀ = (T.d - 1) * T.a₀ + T.a₀ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  unfold stage a at *
  generalize s / T.a₀ = x at *
  omega

theorem stage_of_mem_range' {τ k s} (hk : k ≤ T.a₀) (hs : s ∈ List.range' (τ * T.a₀) k) : T.stage s = τ + 1 := by
  obtain ⟨i, lt, rfl⟩ := List.mem_range'.1 hs
  rw [stage, one_mul, add_comm (τ * _), Nat.add_mul_div_right _ _ h.a₀_pos, Nat.div_eq_of_lt (lt.trans_le hk), zero_add]

theorem width_pos (l) : 0 < T.width l := by
  unfold width
  split_ifs <;> positivity [h.one_le_ϱ₀, h.two_le_q]

/-- P02, proof of Lemma 11.9: `q^(-E₀) ≤ r_l ≤ 1`, as `ϱ₀ ≤ q^(d-1)`. -/
theorem width_mem (l) : T.rs ≤ T.width l ∧ T.width l ≤ 1 := by
  have two_le_q := h.two_le_q
  unfold width rs
  split_ifs with first middle
  · logs [h.one_le_ϱ₀, h.ϱ₀_mul_le, d_le_E (T := T) T.js.zero_le]
  · logs [E_le_E_zero (T := T) (T.level l), h.E_pos middle]
  · logs

omit h in
/-- PAPER. P02 Section 11.1 (proof of Lemma 11.9): `q_l r_l ≥ q ϱ₀`, as `ϱ₀ ≤ q^(d-1)`. -/
theorem le_modulus_mul (h : T.Valid) (l : Fin T.mb) : (q * T.ϱ₀ : ℚ) ≤ T.modulus l * T.width l := by
  have : NeZero q := ⟨(two_pos.trans_le h.two_le_q).ne'⟩
  obtain first | ⟨j, hl⟩ := (T.level l).eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ j, T.level l = j + 1)
  · rw [modulus, width, ite_eq_left first, ite_eq_left first]
    logs [h.two_le_q]
  · rw [modulus_mul_width hl]
    split_ifs <;> logs [h.two_le_q, h.ϱ₀_mul_le]

/-- P02, proof of Lemma 11.9: `(1 - δ₁)^a₀ ≤ 1/(2d)`. -/
theorem pow_a₀_le : (1 - T.δ₁) ^ T.a₀ ≤ 1 / (2 * T.d) := by logs [a₀, h.δ₁_le, h.δ₁_pos, h.two_le_d]

/-- P02, proof of Lemma 11.9: `exp(-μ g/8) ≤ 1/(40 (j_* + 1))`. -/
theorem exp_μ_le : exp (-(T.μ * T.g / 8)) ≤ 1 / (40 * (T.js + 1)) := by logs [μ, h.g_pos]

/-- P02, proof of Lemma 11.9: `exp(-p/4) ≤ 1/(40 (j_* + 1))`, as `p ≥ μ`. -/
theorem exp_p_le : exp (-(T.p / 4)) ≤ 1 / (40 * (T.js + 1)) :=
  calc exp (-(T.p / 4)) ≤ exp (-(T.μ / 4)) := by gcongr; exact h.μ_le_p
    _ ≤ exp (-(T.μ * T.g / 8)) := by logs [h.g_le_one]
    _ ≤ _ := h.exp_μ_le

omit h in
/-- PAPER. P02 Proposition 11.6, proof, «The trials»: `q ϱ₀ ≥ 2 b √(ln(2n + 4)/π)` for `b ≤ 2 h √n`, as
`h² ≤ (11/2) β²/ω` and `β < q`. -/
theorem klein (h : T.Valid) {b : ℝ} (hb : b ≤ 2 * √T.hsq * √n) : 2 * b * √(log (2 * n + 4) / π) ≤ q * T.ϱ₀ := by
  have hsq_le : (T.hsq : ℝ) ≤ 11 / 2 * q ^ 2 / T.ω := by logs [h.lt, h.hsq_le]
  calc _ ≤ 2 * (2 * √(11 / 2 * q ^ 2 / T.ω) * √n) * √(logb 2 n) := by
        grw [hb, hsq_le, Draw.log_div_pi_le_logb h.two_le_n]
    _ ≤ q * (cRho * √(n * logb 2 n / T.ω)) := by logs [cRho]
    _ ≤ _ := by grw [h.ϱ₀_eq, ← Nat.le_ceil]

/-! ## The parameters are bounded by polynomials in `n`, `1/δ₁` and `1/ω` -/

/-- P02, proof of Proposition 11.6: `d = O(lg ϱ₀)`. -/
theorem d_le : T.d ≤ logb 2 T.ϱ₀ + 2 := by
  logs [d, h.one_le_ϱ₀, Nat.clog_anti_left (n := T.ϱ₀) one_lt_two h.two_le_q]

/-- P02, proof of Proposition 11.6: `j_* = O(ω⁻¹ ln ϱ₀)`. -/
theorem js_le : T.js ≤ 4 * log T.ϱ₀ / T.ω + 1 := by
  have one_le := h.one_le_ϱ₀
  have mem : T.ϑ ^ ⌈4 * log T.ϱ₀ / (T.ω : ℝ)⌉₊ * T.ϱ₀ ^ 2 ≤ 1 := by logs [ϑ_le (T := T)]
  logs [h.isLeast_js.2 mem]

end Valid

theorem valid_ofNumbers {bsq : ℕ} {δ : ℚ} (h : TowerNumbers n m q bsq δ) : (ofNumbers bsq δ : Tw n m q).Valid :=
  ⟨h, rfl⟩

/-- The number `x` is at least `n m / (δ₁ ω)`. -/
structure Below (T : Tw n m q) (x : ℝ) : Prop where
  valid : T.Valid
  le : n * m / (T.δ₁ * T.ω) ≤ x

namespace Below

variable {x : ℝ} (h : T.Below x)
include h

private theorem ranges : 2 ≤ n ∧ 2 ≤ m ∧ T.δ₁ ∈ Set.Ioc 0 (1 / 4) ∧ T.ω ∈ Set.Ioo 0 1 ∧ n * m / (T.δ₁ * T.ω) ≤ x :=
  ⟨h.valid.two_le_n, h.valid.two_le_m, ⟨h.valid.δ₁_pos, h.valid.δ₁_le⟩, ⟨h.valid.ω_pos, h.valid.ω_lt_one⟩, h.le⟩

@[sign] theorem sixteen_le : 16 ≤ x := by logs [h.ranges]

theorem inv_ω_le : 1 / (T.ω : ℝ) ≤ x := by logs [h.ranges]

private theorem ϱ₀_le_linear : T.ϱ₀ ≤ 10 * x + 1 := by
  have root_le : √(n * logb 2 n / T.ω) ≤ x := by logs [h.ranges]
  grw [h.valid.ϱ₀_eq, Nat.ceil_lt_add_one (by positivity [h.valid.ω_pos]), root_le, cRho, Nat.cast_ofNat]

theorem ϱ₀_le : T.ϱ₀ ≤ x ^ 2 := by logs [h.ϱ₀_le_linear]

theorem d_le : T.d ≤ x ^ 2 := by logs [h.valid.d_le, h.ϱ₀_le_linear]

theorem js_succ_le : T.js + 1 ≤ x ^ 4 := by
  have log_le : log T.ϱ₀ ≤ x ^ 2 := by logs [h.ϱ₀_le]
  logs [h.valid.js_le, h.inv_ω_le, h.valid.ω_pos]

theorem js_le : T.js ≤ x ^ 4 := by linarith [h.js_succ_le]

theorem a₀_le : T.a₀ ≤ x ^ 4 := by
  have digits : (Nat.clog 2 (2 * T.d) : ℝ) ≤ x ^ 2 := by logs [h.d_le]
  have inv_le : (T.δ₁ : ℝ)⁻¹ ≤ x := by logs [h.ranges]
  rw [a₀]
  generalize Nat.clog 2 (2 * T.d) = k at *
  logs [h.valid.δ₁_pos]

theorem a_le : T.a ≤ x ^ 7 := by logs [h.d_le, h.a₀_le, a]

private theorem inv_g_le : 1 / (T.g : ℝ) ≤ 2 * x := by logs [g, h.ranges]

theorem μ_le : T.μ ≤ x ^ 8 := by
  have digits : (Nat.clog 2 (40 * (T.js + 1)) : ℝ) ≤ x ^ 5 := by logs [h.js_succ_le]
  rw [μ]
  generalize Nat.clog 2 (40 * (T.js + 1)) = k at *
  logs [h.inv_g_le, h.valid.g_pos]

theorem p_le : T.p ≤ x ^ 16 := by logs [h.a_le, h.μ_le, h.ranges, p]

theorem p'_le : T.p' ≤ x ^ 18 := by logs [p', h.p_le, h.inv_g_le, h.valid.g_pos]

theorem p''_le : T.p'' ≤ x ^ 3 := by logs [p'', h.inv_g_le, h.valid.g_pos]

/-- P02, proof of Proposition 11.6: `m̄` is bounded by a polynomial in `1/δ₁`, `1/ω` and `n`. -/
theorem n_mul_mb_le : n * T.mb ≤ x ^ 24 := by
  have n_le : n ≤ x := by logs [h.ranges]
  logs [h.p_le, h.js_le, h.p'_le, h.p''_le, mb]

end Below

end Tw

end QL.P02

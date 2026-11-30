/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Logarithm
import QL.P04.Prelim.Lattice
public import QLStatement.P04.Par
import QL.Lattice.Filtration.Polygon
public import QLStatement.Base.Lattice.Basic
public import QL.Tactic.Num.Sign
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 4, the parameters -/

public section

namespace QL.P04

open Real Euclid

attribute [sign] Par

/-! ## Sections 3.2, 3.3, 6.2, 7: the parameters -/

theorem lgUp_eq (x : ℝ) : lgUp x = ceilLog x := by
  simp only [lgUp, ← ceilLog_le_iff]
  exact csInf_Ici

private theorem lgUp_spec {x : ℝ} (hx : 1 ≤ x) : x ≤ (2 ^ lgUp x : ℕ) ∧ ((2 ^ lgUp x : ℕ) : ℝ) < 2 * x := by
  rw [lgUp_eq, Nat.cast_pow, Nat.cast_two]
  exact ⟨le_two_pow_ceilLog x, two_pow_ceilLog_lt hx⟩

theorem powBelow_spec {x : ℝ} (hx : 0 < x) : x / 2 < powBelow x ∧ powBelow x ≤ x := by
  have lower := Int.zpow_log_le_self (b := 2) one_lt_two hx
  have upper := Int.lt_zpow_succ_log_self (b := 2) one_lt_two x
  logs [powBelow]

namespace Par

variable {P : Par}

/-- PAPER. P04 Section 3.2, after Definition 3.5: `m_* ≤ C (m p)⁴`, with `C = 2¹⁴`. -/
theorem ms_le : P.ms ≤ 2 ^ 14 * (P.m * P.p) ^ 4 := by
  rw [ms, rs]
  logs [cs]

instance : NeZero P.n := ⟨by have := P.two_le_n; omega⟩
instance : NeZero P.k := ⟨by have := P.one_le_k; omega⟩

/-- `positivity` unfolds `R`, the thresholds and `τ`. -/
@[positivity R _, θf _ _, θc _ _, η _ _, τ _ _]
meta def evalThreshold := QL.unfoldPositivity

theorem k_pos : (0 : ℝ) < P.k := by positivity
theorem n_pos : (0 : ℝ) < P.n := by positivity
theorem q_pos : (0 : ℝ) < P.q := by positivity
@[sign] theorem M_pos : 0 < P.M := Nat.two_pow_pos _
@[sign] theorem T_pos : 0 < P.T := Nat.two_pow_pos _
@[sign] theorem s_pos : 0 < P.s := Nat.two_pow_pos _
@[sign] theorem g_pos : 0 < P.g := Nat.two_pow_pos _
@[sign] theorem W_pos : 0 < P.W := Nat.two_pow_pos _
@[sign] theorem γ_pos : 0 < P.γ := by unfold γ; positivity
@[sign] theorem γi_pos (i : ℕ) : 0 < P.γi i := by
  unfold γi
  split
  exacts [one_pos, γ_pos]
@[sign] theorem ah_pos : 0 < P.ah := by unfold ah powBelow; positivity
@[sign] theorem κ_pos : 0 < P.κ := by unfold κ; positivity
@[sign] theorem F_pos : 0 < P.F := by unfold F; positivity
@[sign] theorem e_pos (i : ℕ) : 0 < P.e i := by unfold e; split <;> positivity
@[sign] theorem σ_pos (i : ℕ) : 0 < P.σ i := by unfold σ; positivity
@[sign] theorem eps_pos : 0 < P.eps := by unfold eps; positivity
theorem eps_real : (P.eps : ℝ) = 1 / 2 ^ P.lg := by simp [eps]
theorem eps_le_one : P.eps ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)

@[sign] theorem rs_pos : 0 < P.rs := by
  have : 0 < Nat.clog 2 (16 * (P.cs + 2)) := Nat.clog_pos one_lt_two (by omega)
  unfold rs; positivity

@[sign] theorem ms_pos : 0 < P.ms := by
  unfold ms
  positivity

theorem one_le_kn : (1 : ℝ) ≤ P.k * P.n := by logs

theorem two_le_log : 2 ≤ logb 2 (4 / P.α) := by logs [P.α_lt]

/-- PAPER. P04 Definition 3.7: `x ≤ M < 2 x` for the printed bound `x`; so `M` is the least power of 2 with `M ≥ x`. -/
theorem le_M : C₁ * P.n * P.k * logb 2 (4 / P.α) ≤ P.M ∧ (P.M : ℝ) < 2 * (C₁ * P.n * P.k * logb 2 (4 / P.α)) := by
  exact lgUp_spec (by logs [C₁, @two_le_log P])

/-- `M ≥ 2 C₁ n k`. -/
theorem nk_le_M : 2 ^ 31 * (P.n * P.k) ≤ P.M := by logs [(@le_M P).1, @two_le_log P, C₁]

theorem pow_le_M : 2 ^ 32 ≤ P.M := by logs [@nk_le_M P]

theorem n_le_R : P.n ≤ P.R := Nat.le_mul_of_pos_left _ (by have := P.one_le_k; omega)

theorem le_M' : (2 ^ 32 : ℝ) ≤ P.M := mod_cast pow_le_M

theorem n_le_M : (2 ^ 31 * P.n : ℝ) ≤ P.M :=
  mod_cast (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ P.one_le_k)).trans nk_le_M

theorem one_le_ratio : 1 ≤ 51 * √(P.k * P.n) / P.α := by logs [P.α_lt]

theorem le_lgM : 32 ≤ P.lgM := (Nat.pow_le_pow_iff_right one_lt_two).1 pow_le_M

theorem lead_le : 1 ≤ P.lead ∧ P.lead ≤ 20 * (Nat.clog 2 P.n + 1) := by
  unfold lead
  split
  · exact ⟨Nat.ceil_pos.2 (by positivity), Nat.ceil_le.2 (sqrt_le_iff.2 ⟨by positivity, mod_cast by nlinarith⟩)⟩
  · omega

theorem pow_T : P.T₁ ≤ P.T ∧ P.T < 2 * P.T₁ :=
  lgUp_spec (le_add_of_le_of_nonneg (Nat.one_le_cast.2 lead_le.1) (sqrt_nonneg _))

theorem pow_s : 3 * √(P.k * P.n) ≤ P.s ∧ P.s < 6 * √(P.k * P.n) := by
  have := lgUp_spec (x := 3 * √(P.k * P.n)) (by logs)
  exact ⟨this.1, this.2.trans_eq (by ring)⟩

theorem three_le_s : (3 : ℝ) ≤ P.s := by logs [(@pow_s P).1]

theorem pow_ah : P.α / 2 < P.ah ∧ P.ah ≤ P.α := powBelow_spec P.α_pos

private theorem sqrt_le_s : √P.n ≤ P.s := by logs [(@pow_s P).1]

/-- The text after (3.4): the lower bound for `g` is at least 1, because `s ≥ √n`. -/
private theorem one_le_base : 1 ≤ (8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ) := by
  logs [@sqrt_le_s P, (@pow_ah P).2, P.α_lt]

theorem pow_g : (8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ) ≤ P.g ∧
    P.g < 2 * (8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ) := lgUp_spec one_le_base

/-- PAPER. P04 Definition 3.7: the inequalities that define `T`, `s`, `α̂` and `g`. -/
theorem powers : (P.T₁ ≤ P.T ∧ P.T < 2 * P.T₁) ∧ (3 * √(P.k * P.n) ≤ P.s ∧ P.s < 6 * √(P.k * P.n)) ∧
    (P.α / 2 < P.ah ∧ P.ah ≤ P.α) ∧ ((8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ) ≤ P.g ∧
      P.g < 2 * (8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ)) := ⟨pow_T, pow_s, pow_ah, pow_g⟩

attribute [num n] two_le_n
attribute [num k] one_le_k
attribute [num M] pow_le_M

/-- PAPER. P04 Definition 3.7: `e_k = α̂ q / s` and `e_(k-1) = e_k / (8 T s)`. -/
theorem e_top_pred : P.e P.k = P.ah * P.q / P.s ∧ P.e (P.k - 1) = P.e P.k / (8 * P.T * P.s) := by
  have pred_lt : ¬P.k ≤ P.k - 1 := by have := P.one_le_k; omega
  simp [e, pred_lt]

/-- PAPER. P04 Definition 3.7: `e_(i-1) = g e_i` for `1 ≤ i < k`. -/
theorem e_pred {i : ℕ} (h₁ : 1 ≤ i) (h : i < P.k) : P.e (i - 1) = P.g * P.e i := by
  rw [e, e, ite_eq_right (by omega), ite_eq_right (by omega), show P.k - 1 - (i - 1) = P.k - 1 - i + 1 by omega]
  ring

/-- PAPER. P04 Section 3.3, after Definition 3.7: `T` is at least the right-hand side in Fact 2.3 (with `sharp`, in its
form for Remark 1.5) for `r = n²` and `ε / (8 m_*)`. -/
theorem rm_le_T : (if P.sharp then √(130 * log ((P.n ^ 2 : ℕ) + 1)) else 10 * (log (P.n ^ 2 : ℕ) + 2)) +
    √(log (1 / (P.eps / (8 * P.ms)))) ≤ P.T := by
  refine le_trans (add_le_add ?_ (sqrt_le_sqrt (by logs [@eps_real P]))) pow_T.1
  rw [lead]
  split
  · exact le_trans (sqrt_le_sqrt (by logs [((P.n ^ 2 : ℕ) + 1 : ℝ) ≤ 2 * P.n ^ 2])) (Nat.le_ceil _)
  · logs

theorem Ok.M_le (h : P.Ok) : P.M ≤ 2 ^ P.lg := by logs [h.eps_le, eps]

theorem Ok.k_le (h : P.Ok) : (P.k : ℝ) ≤ 2 ^ P.lg := by logs [@nk_le_M P, h.M_le]

theorem Ok.lgM_le (h : P.Ok) : P.lgM ≤ P.lg := (Nat.pow_le_pow_iff_right one_lt_two).1 h.M_le

theorem Ok.eps_real_le (h : P.Ok) : (P.eps : ℝ) ≤ 1 / P.M := by
  simpa using Rat.cast_le (K := ℝ).2 h.eps_le

theorem logb_eq : logb 2 (P.ms / P.eps) = logb 2 P.ms + P.lg := by
  rw [eps_real]
  logs

private theorem Ok.rank_le (h : P.Ok) : 2 ^ 30 * (logb 2 P.ms + P.lg) ≤ P.n := by
  logs [h.rank, logb_eq (P := P), LargeRank, C₁]

/-- (Large rank) gives `C₁ log₂(1/ε) ≤ n`. -/
theorem Ok.lg_le (h : P.Ok) : 2 ^ 30 * P.lg ≤ P.n := by logs [h.rank_le]

theorem Ok.pow_le_n (h : P.Ok) : 2 ^ 35 ≤ P.n := by
  have := h.lg_le
  have := h.lgM_le
  have := @le_lgM P
  omega

/-- (3.3), first inequality. -/
theorem Ok.T_le (h : P.Ok) : P.T ≤ √P.n := by
  have large : (2 : ℝ) ^ 17 ≤ √P.n := by logs [h.pow_le_n]
  have rank : Nat.clog 2 P.n ≤ √P.n / 2 ^ 7 := by logs [log_le_sub_one_of_pos (x := √P.n / 2 ^ 17) (by positivity)]
  have budget : Nat.clog 2 (8 * P.ms * 2 ^ P.lg) ≤ (2 + √P.n / 2 ^ 15) ^ 2 :=
    calc _ ≤ 4 + P.n / (2 ^ 30 : ℝ) := by logs [h.rank_le]
      _ ≤ _ := by nlinarith [sq_sqrt P.n_pos.le]
  have lead_le : (P.lead : ℝ) ≤ 20 * (Nat.clog 2 P.n + 1) := mod_cast lead_le.2
  linarith [(@pow_T P).2.trans_eq (congrArg _ (T₁.eq_def P)), sqrt_le_of_le_sq (by positivity) budget]

/-- (3.3), second inequality. -/
theorem Ok.exp_le (h : P.Ok) : exp (-P.n / 2) ≤ P.eps ^ 2 / (8 * P.ms) := by
  logs [h.pow_le_n, h.rank_le, @eps_real P]

private theorem s_sq : 9 * (P.k * P.n) ≤ P.s ^ 2 ∧ P.s ^ 2 ≤ 36 * (P.k * P.n) := by logs [(@pow_s P).1, (@pow_s P).2]

theorem κ_mul_le {y t : ℝ} (h0 : 0 ≤ y) (h : y ≤ t * P.s) : P.κ * y ^ 2 ≤ t ^ 2 := by
  rw [κ]; push_cast
  rw [one_div, inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm]
  gcongr

theorem κ_mul_kn_le : P.κ * (P.k * P.n) ≤ 1 / 9 := by logs [κ, (@s_sq P).1]

theorem four_le {f : ℕ} (hf : f ≤ P.n) : (4 * f * P.s ^ 2 : ℝ) ≤ P.M ^ 2 := by logs [(@s_sq P).2, @nk_le_M P]

/-- (3.3), third inequality. -/
theorem R_le_M : P.R ≤ P.M := by logs [R, @nk_le_M P]

/-- (3.3), fourth inequality. -/
theorem inv_M_le_κ : 1 / (P.M : ℚ) ≤ P.κ := by logs [κ, (@s_sq P).2, @nk_le_M P]

/-- (3.3), fifth inequality. -/
theorem κ_mul_R_le : P.κ * P.R ≤ 11 / 9 := by logs [R, @κ_mul_kn_le P]

/-- (3.3), last inequality, with `C = 10⁴`. -/
theorem γ_le : P.γ ≤ 10 ^ 4 * P.T * √(P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) := by
  have root : √P.k ≤ (96 : ℝ) ^ (P.k - 1 : ℝ) := by logs
  have base : 8 * P.T * P.s / (P.ah * √P.n) ≤ 96 ^ P.k * (P.T / P.α) := by logs [(@pow_s P).2, (@pow_ah P).1]
  logs [γ, (@pow_g P).2, (@pow_s P).2]

/-- PAPER. P04 (3.3), with `C = 10⁴`. -/
theorem Ok.sizes (h : P.Ok) : P.T ≤ √P.n ∧ exp (-P.n / 2) ≤ P.eps ^ 2 / (8 * P.ms) ∧ P.R ≤ P.M ∧ 1 / (P.M : ℚ) ≤ P.κ ∧
    P.κ * P.R ≤ 11 / 9 ∧ P.γ ≤ 10 ^ 4 * P.T * √(P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) :=
  ⟨h.T_le, h.exp_le, R_le_M, inv_M_le_κ, κ_mul_R_le, γ_le⟩

/-- PAPER. P04 Section 3.3, after Definition 3.7: `κ = (e_i/σ_i)²`. -/
theorem κ_eq (i : ℕ) : P.κ = (P.e i / P.σ i) ^ 2 := by
  rw [κ, σ]
  field_simp

/-- PAPER. P04 Section 3.3, before (3.4): `σ_k = α̂ q`. -/
theorem σ_top : P.σ P.k = P.ah * P.q := by
  rw [σ, e, ite_eq_left le_rfl]
  field_simp

/-- PAPER. P04 Section 3.3, before (3.4): `σ_k ≤ α q`. -/
theorem σ_top_le : P.σ P.k ≤ P.α * P.q := by
  rw [σ_top, Rat.cast_mul, Rat.cast_natCast]
  grw [pow_ah.2]

private theorem e_top : (P.e P.k : ℝ) = P.ah * P.q / P.s := by simp [e]

/-- (3.4), first identity. -/
theorem e_mul_γi {i : ℕ} (h₁ : 1 ≤ i) (hi : i ≤ P.k) : P.e i * P.γi i = 8 * P.T * P.σ (i - 1) := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [σ, γi, e, e, ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_right (by omega), Nat.sub_self]
    field_simp
    simp
  · rw [σ, γi, ite_eq_right hi.not_ge, e_pred h₁ hi, γ]
    push_cast
    ring

/-- The text after (3.4): `e_i γ = e_k g^(k-i)` for `i < k`. -/
private theorem e_mul_γ {i : ℕ} (h : i < P.k) : P.e i * P.γ = P.e P.k * P.g ^ (P.k - i) := by
  rw [e, e, ite_eq_right h.not_ge, ite_eq_left le_rfl, γ, show P.k - i = P.k - 1 - i + 1 by omega]
  push_cast
  field

/-- (3.4), second inequality. -/
theorem le_e_zero_mul_γ : 8 * P.q * P.T / √P.n ≤ P.e 0 * P.γ :=
  calc 8 * P.q * P.T / √P.n = P.ah * P.q / P.s * (8 * P.T * P.s / (P.ah * √P.n)) := by field_simp
    _ = P.e P.k * ((8 * P.T * P.s / (P.ah * √P.n)) ^ (1 / P.k : ℝ)) ^ P.k := by
      rw [e_top, one_div, rpow_inv_natCast_pow (by positivity) (NeZero.ne _)]
    _ ≤ P.e P.k * P.g ^ P.k := by gcongr; exact pow_g.1
    _ = P.e 0 * P.γ := mod_cast (e_mul_γ P.one_le_k).symm

/-- (3.4), third inequality. -/
theorem e_top_le {i : ℕ} (hi : i ≤ P.k) : P.e P.k ≤ P.e i * P.γi i := by
  rcases hi.eq_or_lt with rfl | hi
  · simp [γi]
  · have one_le_g : (1 : ℚ) ≤ P.g := by exact_mod_cast one_le_base.trans pow_g.1
    rw [γi, ite_eq_right hi.not_ge, e_mul_γ hi]
    exact le_mul_of_one_le_right (e_pos _).le (one_le_pow₀ one_le_g)

/-- (3.4), last inequality. -/
theorem Ok.F_div_le_ratio (h : P.Ok) {i : ℕ} (hi : i ≤ P.k) : P.F / (P.e i * P.γi i) ≤ 36 * √(P.k * P.n) / P.α :=
  calc P.F / (P.e i * P.γi i) ≤ P.F / P.e P.k := by gcongr; exact_mod_cast e_top_le hi
    _ = 3 * P.s / P.ah * (P.T / √P.n) := by rw [e_top, F]; field
    _ ≤ 3 * P.s / P.ah := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 h.T_le)
    _ ≤ 3 * (6 * √(P.k * P.n)) / (P.α / 2) := by gcongr; exacts [pow_s.2.le, pow_ah.1.le]
    _ = 36 * √(P.k * P.n) / P.α := by field

/-- PAPER. P04 (3.4). -/
theorem Ok.widths (h : P.Ok) : (∀ i, 1 ≤ i → i ≤ P.k → P.e i * P.γi i = 8 * P.T * P.σ (i - 1)) ∧
    8 * P.q * P.T / √P.n ≤ P.e 0 * P.γ ∧
    ∀ i ≤ P.k, P.e P.k ≤ P.e i * P.γi i ∧ P.F / (P.e i * P.γi i) ≤ 36 * √(P.k * P.n) / P.α :=
  ⟨fun _ => e_mul_γi, le_e_zero_mul_γ, fun _ hi => ⟨e_top_le hi, h.F_div_le_ratio hi⟩⟩

private theorem le_pow_h : 200 * P.n * P.k / P.α ≤ 2 ^ P.h := by logs [Par.h]

/-- (7.1), first inequality. -/
theorem eight_le_h : 8 ≤ P.h := by logs [@le_pow_h P, P.α_lt]

/-- (7.1), second inequality. -/
theorem n_le_pow_h : P.n ≤ 2 ^ P.h := by logs [@le_pow_h P, P.α_lt]

/-- (7.1), last inequality, by (3.4). -/
theorem Ok.F_div_le (h : P.Ok) {i : ℕ} (hi : i ≤ P.k) : 4 * P.F / (P.e i * P.γi i) ≤ 2 ^ P.h := by
  logs [@le_pow_h P, h.F_div_le_ratio hi]

/-- `h ≤ M` (proof of Theorem 7.15). -/
theorem h_le_M : P.h ≤ P.M := by
  refine Nat.ceil_le.2 (le_trans ?_ le_M.1)
  logs [C₁, @two_le_log P, logb 2 (50 * (P.n * P.k)) ≤ 50 * (P.n * P.k)]

/-- PAPER. P04 (7.1): the inequalities. -/
theorem Ok.h_spec (h : P.Ok) :
    8 ≤ P.h ∧ P.n ≤ 2 ^ P.h ∧ ∀ i ≤ P.k, 4 * P.F / (P.e i * P.γi i) ≤ 2 ^ P.h :=
  ⟨eight_le_h, n_le_pow_h, fun _ => h.F_div_le⟩

theorem Fine.eps_eq (h : P.Fine) : P.eps = 1 / P.M ^ (22 * P.k) := by
  rw [eps, h, M, mul_comm, pow_mul]
  simp

private theorem threshold {a : ℕ} (h : 2 * (a + 1) + 14 * P.lgM ≤ P.lg) : P.Threshold (1 / 2 / 2 ^ a) := by
  refine ⟨⟨a + 1, by omega, by ring⟩, ?_⟩
  rw [eps, ← pow_le_pow_iff_right₀ (one_lt_two (α := ℚ))] at *
  refine (one_div_le_one_div_of_le (by positivity) h).trans_eq ?_
  simp only [M]
  push_cast
  ring

/-- PAPER. P04 Section 6.2: `θ_l ≤ 1/2` is a power of 2 and `ε ≤ θ_l² M^(-14)`, as Algorithm 5.5 and (5.2) require, for
all `l ≥ 1`; the inequality is printed for `l = 1`. -/
theorem Fine.threshold (h : P.Fine) {l : ℕ} (h₁ : 1 ≤ l) : P.Threshold (P.θf l) := by
  rw [θf, M, Nat.cast_pow, ← pow_mul]
  refine Par.threshold (h ▸ ?_)
  have : P.k - l + 1 ≤ P.k := by have := P.one_le_k; omega
  nlinarith [@le_lgM P]

theorem Coarse.eps_eq (h : P.Coarse) : P.eps = 1 / (P.M ^ 20 * P.W ^ (2 * P.k)) := by
  rw [eps, h, M, W]
  push_cast
  ring

/-- PAPER. P04 Section 7.3, after (7.5): `θ_l ≤ 1/2` is a power of 2, `ε ≤ θ_l² M^(-14)` and `ε ≤ η_l² M^(-20)`. -/
theorem Coarse.threshold (h : P.Coarse) {l : ℕ} (_ : 1 ≤ l) :
    P.Threshold (P.θc l) ∧ P.eps ≤ P.η l ^ 2 / P.M ^ 20 := by
  constructor
  · rw [θc, W, Nat.cast_pow, ← pow_mul]
    refine Par.threshold (h ▸ ?_)
    nlinarith [@le_lgM P, Nat.sub_le P.k l]
  · have hW : (1 : ℚ) ≤ P.W := by exact_mod_cast W_pos
    grw [h.eps_eq, η, θc, ← pow_le_pow_right₀ hW (show 2 * (P.k - (l - 1)) ≤ 2 * P.k by omega)]
    refine le_of_eq ?_
    field

end Par

end QL.P04

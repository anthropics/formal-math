/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Slack
import QL.P01.Numbers.Near
import QL.P01.Shape.Basic
import QL.Num.Logs.Basic

/-! The parameters of the bootstrap argument (Section 16.2): the error terms, m_c, M, D, A_*, c_Q.
Only N ≥ 1 is used of the power of two N, and η may be real. -/

public section

open Real

namespace QL.Boot

attribute [sign] Consts.Good

/-- A condition on C_c that suffices for (16.2), as c(2l) / 2 = 2 ϑ₀ + C_c δ² (1 + log 2 + log l) / 2. -/
theorem cRoot {Cz Cc : ℝ} (hz : 0 < Cz) (h : 91 / 20 * Cz + 49 / 5 ≤ Cc) : CRoot Cz Cc := by
  intro N δ l hN hδ hl
  have half : cErr Cc N δ (2 * l) / 2 = 2 * theta0 N + Cc * δ ^ 2 * (1 + log 2 + log l) / 2 := by logs [cErr]
  have four_le : (4 : ℝ) ≤ δ ^ 2 := by logs
  have Cc_pos : 0 < Cc := by linarith
  have log_nonneg : 0 ≤ log l := log_natCast_nonneg l
  have log_succ : log (1 + l) ≤ log 2 + log l := by logs
  have log_two : log 2 ≤ 0.6932 := by linarith [log_two_lt_d9]
  constructor
  · have per_square : 3 / 2 + Cz * log (1 + l) ≤ Cc * (1 - log 2 + log l) / 2 :=
      calc _ ≤ 3 / 2 + Cz * (0.6932 + log l) := by gcongr; linarith
        _ ≤ (91 / 20 * Cz + 49 / 5) * (1 - 0.6932 + log l) / 2 := by nlinarith
        _ ≤ _ := by gcongr
    rw [half, cErr, cphi, zErr]
    linarith [mul_le_mul_of_nonneg_left per_square (sq_nonneg (δ : ℝ))]
  · have per_square : log (1 + l) / 2 ≤ Cc * (1 + log l) := by nlinarith
    have log_four : log 4 ≤ 4 * theta0 N := by logs [two_le_theta0 hN]
    rw [cErr]
    linarith [mul_le_mul_of_nonneg_left per_square (sq_nonneg (δ : ℝ))]

/-- PAPER. (16.2): the constant C_c can be chosen. -/
theorem exists_cRoot {Cz : ℝ} (hz : 0 < Cz) : ∃ Cc, 0 < Cc ∧ CRoot Cz Cc :=
  ⟨5 * Cz + 10, by positivity, cRoot hz (by linarith)⟩

/-- Text before (16.3): log m_c ≤ log(4 C_m) + 3 log(2 δ N / η). -/
private theorem log_mc_le {Cm η : ℝ} {N δ mc : ℕ} (hm : 0 < Cm) (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hmc : Near mc (mcBound Cm N δ η)) : log mc ≤ log (4 * Cm) + 3 * log (2 * δ * N / η) := by
  have mc_le : mc ≤ 4 * Cm * (δ * (δ / η) * log (2 * δ * N / η)) := hmc.le_four.trans_eq (by unfold mcBound; ring)
  obtain ⟨δ_le, div_le⟩ : δ ≤ 2 * δ * N / η ∧ δ / η ≤ 2 * δ * N / η := by logs
  generalize 2 * δ * N / η = y at *
  have two_le : 2 ≤ y := le_trans (mod_cast hδ) δ_le
  have log_le : log y ≤ y := log_le_self (by linarith)
  have log_pos : 0 < log y := log_pos (by linarith)
  calc log mc ≤ log (4 * Cm * (y * y * y)) := log_le_log hmc.pos (mc_le.trans (by gcongr))
    _ = _ := by logs

private theorem le_log_div {η : ℝ} {N δ : ℕ} (hN : 1 ≤ N) (hδ : 2 ≤ δ) (hη : 0 < η) (hη1 : η ≤ 1) :
    4 / 3 ≤ log (2 * δ * N / η) ∧ theta0 N ≤ 5 * log (2 * δ * N / η) := by logs [theta0_le hN]

/-- A condition on C_m that suffices for (16.3), by the bound for log m_c and log(2 δ N / η) ≥ log 4 ≥ 4/3. -/
theorem cExponent {Cc Cm : ℝ} (hc : 0 < Cc) (hm : 1 ≤ Cm) (h : 5 + Cc * (3 + 3 / 4 * (1 + log (4 * Cm))) ≤ Cm / 8) :
    CExponent Cc Cm := by
  intro N δ η mc hN hδ hη hη1 hmc
  obtain ⟨le_log, theta_le⟩ := le_log_div hN hδ hη hη1
  have upper := log_mc_le (by linarith) hN hδ hη hη1 hmc
  have lower : Cm * δ ^ 2 * log (2 * δ * N / η) ≤ mc * η := (div_le_iff₀ hη).1 hmc.le
  have log_Cm : 0 ≤ log (4 * Cm) := log_nonneg (by linarith)
  generalize log (2 * δ * N / η) = Λ at *
  refine ⟨?_, by logs⟩
  have log_mc : 1 + log mc ≤ (3 + 3 / 4 * (1 + log (4 * Cm))) * Λ := by nlinarith
  have four_le : 4 * Λ ≤ δ ^ 2 * Λ := by gcongr; exact_mod_cast Nat.pow_le_pow_left hδ 2
  calc cErr Cc N δ mc ≤ 5 * (δ ^ 2 * Λ) + Cc * δ ^ 2 * ((3 + 3 / 4 * (1 + log (4 * Cm))) * Λ) :=
        add_le_add (by linarith) (by gcongr)
    _ = (5 + Cc * (3 + 3 / 4 * (1 + log (4 * Cm)))) * (δ ^ 2 * Λ) := by ring
    _ ≤ Cm / 8 * (δ ^ 2 * Λ) := by gcongr
    _ ≤ _ := by linarith

/-- PAPER. (16.3): the constant C_m can be chosen. -/
theorem exists_cExponent {Cc : ℝ} (hc : 0 < Cc) : ∃ Cm : ℕ, 0 < Cm ∧ CExponent Cc Cm := by
  obtain ⟨k, hk⟩ := exists_nat_ge (64 * Cc + 40)
  have hlog : log (4 * k ^ 2) ≤ 4 * k := by logs
  refine ⟨k ^ 2, by logs, ?_⟩
  rw [Nat.cast_pow]
  exact cExponent hc (by logs) (by logs)

/-- A (1 + log t) ≤ t if t is sufficiently large. -/
private theorem mul_log_le {A t : ℝ} (hA : 0 < A) (h : 4 * A ^ 2 ≤ t) : A * (1 + log t) ≤ t := by
  logs [log_le_sub_one_of_pos (sqrt_pos.2 (lt_of_lt_of_le (by positivity) h))]

/-- Proof of Lemma 16.4, last sentence: η M^{1/4} ≥ δ³ (log M)⁴, from log(δ³ / η) ≤ (log M) / 8 and from
M^{1/8} ≥ (log M)⁴, which holds if log M ≥ 4096. -/
private theorem root_le {η M δ : ℝ} (hδ : 2 ≤ δ) (hη : 0 < η) (hM : 0 < M) (h1 : log (δ ^ 3 / η) ≤ log M / 8)
    (h : 4096 ≤ log M) : δ ^ 3 * log M ^ 4 ≤ η * M ^ (1 / 4 : ℝ) := by
  have cube_le : δ ^ 3 / η ≤ M ^ (1 / 8 : ℝ) := by logs
  have eighth_root : log M ^ 4 ≤ M ^ (1 / 8 : ℝ) := by logs
  calc δ ^ 3 * log M ^ 4 = η * (δ ^ 3 / η * log M ^ 4) := by field
    _ ≤ η * (M ^ (1 / 8 : ℝ) * M ^ (1 / 8 : ℝ)) := by gcongr
    _ = _ := by logs

namespace Setting

variable {K : Consts} {N δ : ℕ} {η : ℝ} (P : Setting K N δ η)
include P

theorem tau_pos : (0 : ℝ) < tau δ := by exact_mod_cast QL.tau_pos P.two_le_δ

theorem one_le_tau : (1 : ℝ) ≤ tau δ := by exact_mod_cast QL.tau_pos P.two_le_δ

@[sign] theorem Astar_pos : 0 < P.Astar := by
  unfold Astar
  positivity [P.tau_pos, P.η_pos]

theorem four_le_sq : (4 : ℝ) ≤ (δ : ℝ) ^ 2 := by logs [P.two_le_δ]

theorem log_two_mul_nonneg : 0 ≤ log (2 * N : ℝ) := by logs [P.one_le_N]

theorem log_inv_nonneg : 0 ≤ log (1 / η) := log_nonneg (one_le_one_div P.η_pos P.η_le_one)

theorem sq_le_bigL : (δ : ℝ) ^ 2 ≤ bigL N δ η := by
  unfold bigL; linarith [P.log_two_mul_nonneg, P.log_inv_nonneg]

theorem theta0_le_bigL : theta0 N ≤ 2 * bigL N δ η := by
  unfold bigL; linarith [theta0_le P.one_le_N, P.four_le_sq, P.log_inv_nonneg]

theorem M_pos : 0 < P.M := by exact_mod_cast P.M_near.pos

theorem M_le_D : 16 * P.M ≤ P.D := by logs [QL.tau_pos P.two_le_δ, D]

theorem even_D : Even P.D := ⟨8 * tau δ * P.M, by unfold D; ring⟩

/-- Proof of Lemma 16.4: C_M 𝖫 ≤ log M ≤ C_M 𝖫 + 2. -/
private theorem log_M_mem : K.CM * bigL N δ η ≤ log P.M ∧ log P.M ≤ K.CM * bigL N δ η + 2 := by
  logs [P.M_near.le_log, P.M_near.log_le]

private theorem log_D_eq : log P.D = log (16 * tau δ) + log P.M := by logs [P.tau_pos, P.M_pos, D]

/-- Proof of Lemma 16.4: log 16 τ = O(𝖫). -/
private theorem log_tau_le : log (16 * tau δ) ≤ bigL N δ η + 1 := by
  have hτ : 4 * tau δ ≤ δ ^ 2 := four_mul_tau_le
  logs [P.tau_pos, P.sq_le_bigL]

/-- Proof of Lemma 16.4: log m_c = O(𝖫). -/
private theorem log_mc_le_bigL (hm : 0 < K.Cm) : log P.mc ≤ (K.Cm + 3) * bigL N δ η := by
  have log_le : log (2 * δ * N / η) ≤ bigL N δ η := by logs [P.one_le_N, P.two_le_δ, P.η_pos, bigL]
  logs [log_mc_le hm P.one_le_N P.two_le_δ P.η_pos P.η_le_one P.mc_near, P.four_le_sq.trans P.sq_le_bigL,
    log (4 * K.Cm) ≤ 4 * K.Cm]

/-- Proof of Lemma 16.4: log(δ³ / η) ≤ 2 𝖫. -/
private theorem log_cube_div_le : log (δ ^ 3 / η) ≤ 2 * bigL N δ η := by
  logs [P.two_le_δ, P.η_pos, P.log_two_mul_nonneg, P.log_inv_nonneg, bigL]

/-- PAPER. (16.4), with the constant C = C_M + 3, which depends on C_M. -/
theorem log_D_le : log P.D ≤ (K.CM + 3) * (log (2 * N) + δ ^ 2 + log (1 / η)) := by
  rw [← bigL]
  calc log P.D ≤ log (16 * tau δ) + K.CM * bigL N δ η + 2 := by linarith [P.log_D_eq, P.log_M_mem.2]
    _ ≤ _ := by linarith [P.log_tau_le, P.four_le_sq.trans P.sq_le_bigL]

/-- Proof of Lemma 16.4: 𝖫 + c_Q ≤ C' (𝖫 + log log D) = O((1 + log C_M) 𝖫), as log D ≤ (C_M + 3) 𝖫 and 𝖫 ≥ 4 + log 2. -/
private theorem add_cQ_le (hQ : 0 ≤ K.CQ) (hM : 0 ≤ K.CM) :
    bigL N δ η + P.cQ ≤ (1 + K.CQ) * (bigL N δ η + log (log P.D)) ∧
      bigL N δ η + log (log P.D) ≤ (4 / 3 + 3 / 14 * log (K.CM + 3)) * bigL N δ η := by
  have cQ_le : P.cQ ≤ K.CQ * (log (2 * N) + δ ^ 2 + log (log P.D)) := P.cQ_le
  have part_le : log (2 * N) + δ ^ 2 ≤ bigL N δ η := by unfold bigL; linarith [P.log_inv_nonneg]
  have le_L : 14 / 3 ≤ bigL N δ η := by logs [P.four_le_sq, P.one_le_N]
  have log_D : log P.D ≤ (K.CM + 3) * bigL N δ η := P.log_D_le
  have one_le : 1 ≤ log P.D := by logs [P.M_pos, P.M_le_D]
  generalize bigL N δ η = L at *
  refine ⟨by logs, ?_⟩
  have loglog : log (log P.D) ≤ log (K.CM + 3) + log L := by logs
  logs [log_le_sub_one_of_pos (x := L / 4) (by positivity)]

/-- Proof of Lemma 16.4: c_φ = O(𝖫). -/
private theorem cphi_le_bigL : cphi N ≤ 7 * bigL N δ η := by
  unfold cphi
  linarith [P.theta0_le_bigL, P.four_le_sq.trans P.sq_le_bigL]

/-- Proof of Lemma 16.4: c(D) = O(𝖫 (1 + log D)). -/
private theorem c_D_le (hc : 0 < K.Cc) : P.c P.D ≤ (8 + K.Cc) * bigL N δ η * (1 + log P.D) := by
  have log_nonneg : 0 ≤ log P.D := log_natCast_nonneg _
  have sq_le := P.sq_le_bigL
  have first : bigL N δ η * 1 ≤ bigL N δ η * (1 + log P.D) := by gcongr <;> linarith [P.four_le_sq]
  have second : K.Cc * δ ^ 2 * (1 + log P.D) ≤ K.Cc * bigL N δ η * (1 + log P.D) := by gcongr
  unfold c cErr
  linarith [P.theta0_le_bigL]

end Setting

/-- Two conditions on C_M that suffice for Lemma 16.4. -/
theorem params_of_le {Cz Cc CQ Cm CM B C : ℝ} (hc : 0 < Cc) (hQ : 0 ≤ CQ) (hm : 0 < Cm) (hCB : C ≤ B) (hB : 1 ≤ B)
    (hA : B * (1 + CQ) * (4 / 3 + 3 / 14 * log (CM + 3)) ≤ CM) (hCM : 3 * Cc + Cm + 1024 ≤ CM) (N δ : ℕ) (η : ℝ)
    (P : Setting ⟨Cz, Cc, CQ, Cm, CM⟩ N δ η) : P.Large C := by
  have four_le := P.four_le_sq.trans P.sq_le_bigL
  have cQ_nonneg := P.cQ_nonneg
  have M_pos : (0 : ℝ) < P.M := P.M_near.pos
  have le_log_M : CM * bigL N δ η ≤ log P.M := P.log_M_mem.1
  have mul_le_log : B * (bigL N δ η + P.cQ) ≤ log P.M :=
    have ⟨cQ_le, loglog_le⟩ := P.add_cQ_le hQ (by linarith : 0 ≤ CM)
    calc _ ≤ B * ((1 + CQ) * ((4 / 3 + 3 / 14 * log (CM + 3)) * bigL N δ η)) := by gcongr; exact cQ_le.trans (by gcongr)
      _ = B * (1 + CQ) * (4 / 3 + 3 / 14 * log (CM + 3)) * bigL N δ η := by ring
      _ ≤ CM * bigL N δ η := by gcongr
      _ ≤ _ := le_log_M
  have add_le_log : bigL N δ η + P.cQ ≤ log P.M := (le_mul_of_one_le_left (by linarith) hB).trans mul_le_log
  have large : 3 * (Cc * bigL N δ η) + Cm * bigL N δ η + 1024 * bigL N δ η ≤ log P.M :=
    calc _ = (3 * Cc + Cm + 1024) * bigL N δ η := by ring
      _ ≤ CM * bigL N δ η := by gcongr
      _ ≤ _ := le_log_M
  have Cc_term : 0 ≤ Cc * bigL N δ η := by positivity
  have Cm_term : 0 ≤ Cm * bigL N δ η := by positivity
  have mc_le : log P.mc ≤ log P.M := by linarith [show _ ≤ (Cm + 3) * _ from P.log_mc_le_bigL hm]
  have log_D_le : log P.D ≤ log P.M + bigL N δ η + 1 := by linarith [P.log_D_eq, P.log_tau_le]
  have first_half : P.c P.D ≤ log P.M ^ 2 / 2 :=
    calc _ ≤ (8 + Cc) * bigL N δ η * (1 + log P.D) := P.c_D_le hc
      _ ≤ log P.M / 3 * (3 / 2 * log P.M) := by gcongr <;> linarith [log_natCast_nonneg P.D]
      _ = _ := by ring
  have second_half : cphi N + P.cQ ≤ log P.M ^ 2 / 2 :=
    calc _ ≤ 7 * (bigL N δ η + P.cQ) := by linarith [P.cphi_le_bigL]
      _ ≤ log P.M / 2 * log P.M := by gcongr; linarith
      _ = _ := by ring
  have cube_le : log (δ ^ 3 / η) ≤ log P.M / 8 :=
    calc _ ≤ 2 * bigL N δ η := P.log_cube_div_le
      _ ≤ _ := by linarith
  exact
    { log_M := le_trans (by gcongr) mul_le_log
      mc_le := mod_cast (log_le_log_iff P.mc_near.pos M_pos).1 mc_le
      log_D := by linarith
      sum_le := by linarith
      root := root_le (mod_cast P.two_le_δ) P.η_pos M_pos cube_le (by linarith) }

/-- PAPER. Lemma 16.4: for every C the assertions hold if C_M is sufficiently large. -/
theorem params {Cz Cc CQ Cm : ℝ} (hc : 0 < Cc) (hQ : 0 ≤ CQ) (hm : 0 < Cm) (C : ℝ) :
    ∃ C₀ : ℝ, ∀ CM, C₀ ≤ CM → ∀ (N δ : ℕ) (η : ℝ) (P : Setting ⟨Cz, Cc, CQ, Cm, CM⟩ N δ η), P.Large C := by
  have hB : 1 ≤ max C 1 := le_max_right _ _
  refine ⟨max (4 * (max C 1 * (1 + CQ) * 2) ^ 2) (3 * Cc + Cm + 1024), fun CM h => ?_⟩
  obtain ⟨hA, hCM⟩ := max_le_iff.1 h
  refine params_of_le hc hQ hm (le_max_left _ _) hB ?_ hCM
  have hlog : 4 / 3 + 3 / 14 * log (CM + 3) ≤ 2 * (1 + log CM) := by logs
  exact le_trans (by logs) (mul_log_le (by positivity) hA)

theorem Consts.Good.le_Cc {K : Consts} (hK : K.Good) : 9 ≤ K.Cc := by
  logs [hK.root 1 2 1 le_rfl le_rfl le_rfl, cErr, cphi, zErr]

/-- PAPER. Section 16.2: there are numbers m_c, M and c_Q for all N, δ and η. -/
theorem nonempty_setting {K : Consts} (hQ : 0 ≤ K.CQ) (hm : 1 ≤ K.Cm) (hM : 0 ≤ K.CM) {N δ : ℕ} {η : ℝ} (hN : 1 ≤ N)
    (hδ : 2 ≤ δ) (hη : 0 < η) (hη1 : η ≤ 1) : Nonempty (Setting K N δ η) := by
  have one_le_mc : 1 ≤ mcBound K.Cm N δ η := by logs [(le_log_div hN hδ hη hη1).1, mcBound]
  have L_nonneg : 0 ≤ bigL N δ η := by logs [bigL]
  obtain ⟨mc, hmc⟩ := exists_nat_near one_le_mc
  obtain ⟨M, near⟩ := exists_nat_near (one_le_exp (mul_nonneg hM L_nonneg))
  have log_N : 0 ≤ log (2 * N : ℝ) := by logs
  have loglog : 0 ≤ log (log (16 * tau δ * M : ℕ)) := log_nonneg (by logs [near.pos, QL.tau_pos hδ])
  exact ⟨⟨mc, M, 0, hN, hδ, hη, hη1, hmc, near, le_rfl, by positivity⟩⟩

/-- PAPER. Section 16.2, before Lemma 16.4; compare Remark 23.7: the constants can be chosen in the order C_z, C_c, the
constant for c_Q, C_m, C_M, so that (16.3) and the estimates of the lemma hold. -/
theorem exists_good {Cz : ℝ} (hz : 0 < Cz) : ∃ Cc : ℝ, ∀ CQ, 0 ≤ CQ → ∃ Cm C₀ : ℝ, 1 ≤ Cm ∧ 0 ≤ C₀ ∧
    ∀ CM, C₀ ≤ CM → Consts.Good ⟨Cz, Cc, CQ, Cm, CM⟩ := by
  obtain ⟨Cc, hc, root⟩ := exists_cRoot hz
  refine ⟨Cc, fun CQ hQ => ?_⟩
  obtain ⟨Cm, hm, exponent⟩ := exists_cExponent hc
  obtain ⟨C₀, large⟩ := params (Cz := Cz) (Cm := Cm) hc hQ (by positivity) (32 * Cc + 160)
  exact ⟨Cm, max C₀ 0, mod_cast hm, le_max_right _ _, fun CM le =>
    ⟨hz, hc, hQ, Nat.one_le_cast.2 hm, le_of_max_le_right le, root, exponent, large _ (le_of_max_le_left le)⟩⟩

namespace Setting

variable {K : Consts} {N δ : ℕ} {η : ℝ} (P : Setting K N δ η)

theorem c_one : P.c 1 = 4 * theta0 N + K.Cc * δ ^ 2 := by simp [c, cErr]

/-- The estimates of Lemma 16.4, for constants as in `exists_good`. -/
theorem large (hK : K.Good) : P.Large (32 * K.Cc + 160) := hK.large N δ η P

/-- The inequalities (16.3), for constants as in `exists_good`. -/
theorem mc_bound (hK : K.Good) : P.c P.mc ≤ η * P.mc / 8 ∧ δ ^ 2 ≤ P.mc :=
  hK.exponent N δ η P.mc P.one_le_N P.two_le_δ P.η_pos P.η_le_one P.mc_near

theorem two_le_M (hK : K.Good) : 2 ≤ P.M :=
  calc 2 ≤ 4 := by norm_num
    _ ≤ δ ^ 2 := Nat.pow_le_pow_left P.two_le_δ 2
    _ ≤ P.mc := (P.mc_bound hK).2
    _ ≤ P.M := (P.large hK).mc_le

/-- PAPER. Section 16.2, after Lemma 16.4: as M ≥ m_c ≥ δ² ≥ 4, the power of two M is even. -/
theorem even_M (hK : K.Good) : Even P.M := P.M_near.pow.even (P.two_le_M hK)

variable (hK : K.Good)
include hK

/-- c is increasing (before (16.7)). -/
theorem c_mono : Monotone P.c := fun a b h => by logs [c, cErr]

@[sign] theorem c_nonneg (l : ℕ) : 0 ≤ P.c l := by
  have := two_le_theta0 P.one_le_N
  unfold c cErr; positivity

theorem bigL_le_log_M : 400 * (bigL N δ η + P.cQ) ≤ log P.M := by logs [hK.le_Cc, (P.large hK).log_M]

theorem le_log_M : 1600 ≤ log P.M := by
  linarith [P.bigL_le_log_M hK, P.sq_le_bigL, P.four_le_sq, P.cQ_nonneg]

/-- M ≥ 2^{δ²} (after Proposition 17.9). -/
theorem two_pow_le_M : 2 ^ δ ^ 2 ≤ P.M := by logs [P.bigL_le_log_M hK, P.sq_le_bigL, P.cQ_nonneg, P.M_near.pos]

/-- N ≤ M (proof of Proposition D.4). -/
theorem N_le_M : N ≤ P.M := by logs [P.bigL_le_log_M hK, P.cQ_nonneg, P.log_inv_nonneg, bigL]

/-- (16.2) for the fixed constants, first inequality. -/
theorem c_root {l : ℕ} (hl : 1 ≤ l) : P.c (2 * l) / 2 + cphi N / 2 + theta0 N + P.z l ≤ P.c l :=
  (hK.root N δ l P.one_le_N P.two_le_δ hl).1

/-- (16.2) for the fixed constants, second inequality. -/
theorem log_four_le_c {l : ℕ} (hl : 1 ≤ l) : log 4 + δ ^ 2 / 2 * log (1 + l) ≤ P.c l :=
  (hK.root N δ l P.one_le_N P.two_le_δ hl).2

/-- η M / (8 τ) ≥ (log M)⁴ (proofs of Lemmas 16.7 and 16.9). -/
theorem log_pow_le : log P.M ^ 4 ≤ η * P.M / (8 * tau δ) := by
  have δ_pos : (2 : ℝ) ≤ δ := mod_cast P.two_le_δ
  have le_cube : (8 * tau δ : ℝ) ≤ δ ^ 3 := by logs [four_mul_tau_le (δ := δ)]
  have root_le : (P.M : ℝ) ^ (1 / 4 : ℝ) ≤ P.M := by logs [P.M_pos]
  rw [le_div_iff₀' (by positivity [P.tau_pos])]
  calc _ ≤ δ ^ 3 * log P.M ^ 4 := by gcongr
    _ ≤ η * (P.M : ℝ) ^ (1 / 4 : ℝ) := (P.large hK).root
    _ ≤ _ := by gcongr; exact P.η_pos.le

end Setting

end QL.Boot

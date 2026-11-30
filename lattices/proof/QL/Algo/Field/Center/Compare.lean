/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Party.Texts.Tape
import QL.Prob.Tail.Fractions
public import QLStatement.Cited.Text.LWE.OHCP
import QL.Num.Round.Log

/-! # The oracle comparison problem [PRS17, Lemma 4.2]; its confidence parameter `κ` is `K` here -/

public section

namespace QL.OHCP

open Real Cryptography Process

/-! ## The function `h` of the proof and its approximation on a grid -/

section

/-- Conditions 2 and 3 of [PRS17, Lemma 4.2] for the acceptance probability `p`. -/
structure Shape (K : ℕ) (p : ℝ → ℝ) (pInf : ℝ) : Prop where
  large : 200 ≤ K
  mem : ∀ t, p t ∈ Set.Icc 0 1
  inf_mem : pInf ∈ Set.Icc 0 1
  decay : ∀ t, |p t - pInf| ≤ 2 * exp (-t / K)
  lipschitz : ∀ t t', |p t - p t'| ≤ K * |t - t'|

/-- `q(t) = (1 + t) |p(s + t) - p_∞|` -/
@[expose] noncomputable def weighted (p : ℝ → ℝ) (pInf s t : ℝ) : ℝ := (1 + t) * |p (s + t) - pInf|

/-- `h(s)`, equation (4.1) -/
@[expose] noncomputable def top (p : ℝ → ℝ) (pInf s : ℝ) : ℝ := sSup (weighted p pInf s '' Set.Ici 0)

/-- `Δ` for the confidence parameter `K` -/
@[expose] noncomputable def mesh (K : ℕ) : ℝ := 1 / grid K

variable {K : ℕ} {p : ℝ → ℝ} {pInf s s₁ s₂ t : ℝ}

private theorem le_prec (K : ℕ) : 4 * K ^ 2 ≤ prec K := Nat.le_mul_of_pos_right _ (by omega)

@[sign] private theorem prec_pos (hK : 1 ≤ K) : 0 < prec K := lt_of_lt_of_le (by positivity) (le_prec K)

private theorem tmax_mem (hK : 1 ≤ K) : 100 * K ≤ tmax K ∧ tmax K ≤ 100 * K * (K * prec K) := by
  have large : 1 < K * prec K := by nlinarith [le_prec K]
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.clog_pos one_lt_two large),
    Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)⟩

theorem one_lt_grid (hK : 1 ≤ K) : 1 < grid K := by
  have tmax_pos : 0 < tmax K := lt_of_lt_of_le (by omega) (tmax_mem hK).1
  have product_pos : 0 < K * prec K * tmax K := by positivity
  rw [grid]
  linarith

/-- `T Δ = t_max` -/
private theorem last_mul_mesh (hK : 1 ≤ K) : last K * mesh K = tmax K := by
  have grid_pos : (0 : ℝ) < grid K := mod_cast one_pos.trans (one_lt_grid hK)
  rw [last, mesh, Nat.cast_mul, mul_one_div, mul_div_cancel_left₀ _ grid_pos.ne']

private theorem pow_le_exp_tmax (hK : 1 ≤ K) : (K * prec K : ℝ) ^ 100 ≤ exp (tmax K / K) := by
  have quotient : (tmax K / K : ℝ) = (100 : ℕ) * Nat.clog 2 (K * prec K) := by
    rw [tmax]
    push_cast
    field_simp
  rw [quotient, exp_nat_mul, ← Nat.cast_mul]
  gcongr
  exact (log_le_iff_le_exp (by positivity)).1 (log_natCast_le_clog _)

namespace Shape

private theorem top_le {b : ℝ} (h : ∀ t, 0 ≤ t → weighted p pInf s t ≤ b) : top p pInf s ≤ b :=
  csSup_le ⟨_, 0, le_rfl, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

variable (H : Shape K p pInf)
include H

@[sign] private theorem le_cast : (200 : ℝ) ≤ K := mod_cast H.large

private theorem pos : 1 ≤ K := le_trans (by norm_num) H.large

private theorem le_product : (1000 : ℝ) ≤ K * prec K := by
  nlinarith [H.le_cast, show 4 * (K : ℝ) ^ 2 ≤ prec K from mod_cast le_prec K]

private theorem abs_le_one (t : ℝ) : |p t - pInf| ≤ 1 :=
  abs_le.2 ⟨by linarith [(H.mem t).1, H.inf_mem.2], by linarith [(H.mem t).2, H.inf_mem.1]⟩

/-- Condition 2 for shifts `s ≥ -K`. -/
private theorem far (hs : -K ≤ s) (t : ℝ) : |p (s + t) - pInf| ≤ 2 * exp (1 - t / K) := by
  refine (H.decay _).trans ?_
  gcongr
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith

/-- By condition 2, `q` is small far out. -/
private theorem tail (hs : -K ≤ s) {x : ℝ} (hx : 1 ≤ x) (ht : 8 * K * log x ≤ t) :
    weighted p pInf s t ≤ 12 * K / x ^ 4 := by
  have large := H.le_cast
  have weight_le : 1 + t ≤ 2 * K * exp (t / (2 * K)) :=
    calc 1 + t ≤ 2 * K * (t / (2 * K) + 1) := by field_simp; linarith
      _ ≤ _ := by gcongr; exact add_one_le_exp _
  have pow_le : x ^ 4 ≤ exp (t / (2 * K)) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow, le_div_iff₀ (by positivity)]
    push_cast
    linarith
  calc _ ≤ 2 * K * exp (t / (2 * K)) * (2 * exp (1 - t / K)) := by unfold weighted; gcongr; exact H.far hs t
    _ = 4 * K * exp 1 / exp (t / (2 * K)) := by
      rw [mul_mul_mul_comm, ← exp_add, mul_div_assoc, ← exp_sub]
      ring_nf
    _ ≤ 4 * K * 3 / x ^ 4 := by gcongr; linarith [exp_one_lt_d9]
    _ = _ := by ring

private theorem le_top (hs : -K ≤ s) (ht : 0 ≤ t) : weighted p pInf s t ≤ top p pInf s := by
  refine le_csSup ⟨12 * K / 1 ^ 4, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact H.tail hs le_rfl (by simpa using ht)

/-- `h(s₂) ≥ (1 + t + s₁ - s₂) |p(s₁ + t) - p_∞|` -/
private theorem shift (hs : -K ≤ s₂) (h : s₂ ≤ s₁) (ht : 0 ≤ t) :
    (1 + t + (s₁ - s₂)) * |p (s₁ + t) - pInf| ≤ top p pInf s₂ := by
  have shifted := H.le_top hs (t := t + (s₁ - s₂)) (by linarith)
  rwa [weighted, show s₂ + (t + (s₁ - s₂)) = s₁ + t by ring, ← add_assoc] at shifted

/-- `h` does not increase. -/
private theorem top_anti (hs : -K ≤ s₁) (h : s₁ ≤ s₂) : top p pInf s₂ ≤ top p pInf s₁ :=
  top_le fun t ht => le_trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (H.shift hs h ht)

private theorem continuous_weighted (s : ℝ) : Continuous (weighted p pInf s) := by
  have continuous : Continuous p := (LipschitzWith.of_dist_le_mul (K := K) H.lipschitz).continuous
  unfold weighted
  fun_prop

/-- The maximum in (4.1) is attained, at a point `t < 100 K log K`. -/
private theorem exists_argmax (hs : -K ≤ s) (high : 1 / K ≤ top p pInf s) :
    ∃ t, 0 ≤ t ∧ t < 100 * K * log K ∧ weighted p pInf s t = top p pInf s := by
  have large := H.le_cast
  have log_pos : 0 < log K := log_pos (by linarith)
  have low {t} (ht : 100 * K * log K ≤ t) : weighted p pInf s t ≤ 1 / (2 * K) := by
    refine (H.tail hs (x := K) (by linarith) (by nlinarith)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (200 : ℝ) ^ 2 ≤ K ^ 2 by gcongr]
  have half_lt : 1 / (2 * K : ℝ) < 1 / K := by gcongr; linarith
  obtain ⟨t, mem, max⟩ := (isCompact_Icc (a := 0) (b := 100 * K * log K)).exists_isMaxOn
    ⟨0, le_rfl, by positivity⟩ (H.continuous_weighted s).continuousOn
  have top_le : top p pInf s ≤ Max.max (weighted p pInf s t) (1 / (2 * K)) := top_le fun t' ht' =>
    (le_total t' _).elim (fun le => le_max_of_le_left (max ⟨ht', le⟩)) fun le => le_max_of_le_right (low le)
  rw [le_max_iff, or_iff_left (by linarith)] at top_le
  exact ⟨t, mem.1, not_le.1 fun le => by linarith [low le], (H.le_top hs mem.1).antisymm top_le⟩

/-- The gap in the YES case. -/
private theorem top_gap {a : ℝ} (hs : -K ≤ s₂) (h : s₂ ≤ s₁ - 1 / K) (ha : s₁ ≤ a) (peak : 1 / K ≤ p a - pInf) :
    1 / K ^ 2 * (1 / (1 + 100 * K * log K)) < top p pInf s₂ - top p pInf s₁ := by
  have inv_pos : (0 : ℝ) < 1 / K := by positivity
  have high : 1 / K ≤ top p pInf s₁ := by
    refine le_trans ?_ (H.le_top (by linarith) (t := a - s₁) (by linarith))
    rw [weighted, add_sub_cancel]
    nlinarith [le_abs_self (p a - pInf)]
  obtain ⟨t, nonneg, lt, max⟩ := H.exists_argmax (by linarith) high
  have grows : (1 + (s₁ - s₂) / (1 + t)) * top p pInf s₁ ≤ top p pInf s₂ := by
    refine le_trans (le_of_eq ?_) (H.shift hs (s₁ := s₁) (by linarith) nonneg)
    rw [← max, weighted]
    field_simp
  calc _ < 1 / (K : ℝ) ^ 2 * (1 / (1 + t)) := by gcongr
    _ = 1 / K / (1 + t) * (1 / K) := by field_simp
    _ ≤ (s₁ - s₂) / (1 + t) * top p pInf s₁ := by
      gcongr
      exacts [div_nonneg (by linarith) (by linarith), by linarith]
    _ ≤ _ := by linarith

/-- `p(s + T Δ)` is a good approximation to `p_∞`. -/
private theorem last_close (hs : -K ≤ s) :
    |p (s + last K * mesh K) - pInf| ≤ 1 / (100 * prec K * tmax K) := by
  have prec_pos : (0 : ℝ) < prec K := mod_cast prec_pos H.pos
  have tmax_pos : (0 : ℝ) < tmax K := mod_cast lt_of_lt_of_le (by have := H.large; omega) (tmax_mem H.pos).1
  have tmax_le : (tmax K : ℝ) ≤ 100 * K * (K * prec K) := mod_cast (tmax_mem H.pos).2
  have product_ge := H.le_product
  rw [last_mul_mesh H.pos]
  calc _ ≤ 2 * exp (1 - tmax K / K) := H.far hs _
    _ ≤ 10 / exp (tmax K / K) := by
      rw [exp_sub, ← mul_div_assoc]
      gcongr
      linarith [exp_one_lt_d9]
    _ ≤ 10 / (K * prec K) ^ 4 := by
      gcongr
      exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans (pow_le_exp_tmax H.pos)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 10 * (100 * prec K * tmax K : ℝ) ≤ 10 * (100 * prec K * (100 * K * (K * prec K))) := by gcongr
        _ = 100000 * (K * prec K) ^ 2 := by ring
        _ ≤ (K * prec K) ^ 2 * (K * prec K) ^ 2 := by gcongr; nlinarith
        _ = _ := by ring

/-- Inequality (4.4). -/
private theorem grid_close (hs : -K ≤ s) {f : ℕ → ℝ}
    (hf : ∀ i ≤ last K, |f i - p (s + i * mesh K)| ≤ 1 / (100 * prec K * tmax K)) {i : ℕ} (hi : i ≤ last K)
    (h₁ : i * mesh K ≤ t) (h₂ : t ≤ (i + 1) * mesh K) :
    |(1 + i * mesh K) * |f i - f (last K)| - weighted p pInf s t| ≤ 1 / (10 * prec K) := by
  have large := H.le_cast
  have prec_pos : (0 : ℝ) < prec K := mod_cast prec_pos H.pos
  have tmax_ge : 100 * (K : ℝ) ≤ tmax K := mod_cast (tmax_mem H.pos).1
  have tmax_pos : (0 : ℝ) < tmax K := by linarith
  have mesh_eq : mesh K = 1 / (100 * K * prec K * tmax K) := by simp [mesh, grid]
  have weight_le : i * mesh K ≤ tmax K := by
    rw [← last_mul_mesh H.pos, mesh]
    gcongr
  have gap : |p (s + i * mesh K) - p (s + t)| ≤ 1 / (100 * prec K * tmax K) :=
    calc _ ≤ K * |s + i * mesh K - (s + t)| := H.lipschitz ..
      _ ≤ K * (1 / (100 * K * prec K * tmax K)) := by
        gcongr
        rw [abs_le]
        constructor <;> linarith
      _ = _ := by field_simp
  have combined : |(|f i - f (last K)| - |p (s + t) - pInf|)| ≤ 4 * (1 / (100 * prec K * tmax K)) := by
    have at_i := hf i hi
    have at_last := hf _ le_rfl
    have limit := H.last_close hs
    refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
    rw [abs_le] at *
    constructor <;> linarith
  have weight_close : |i * mesh K - t| ≤ 1 / (100 * K * prec K) := by
    have cell : 1 / (100 * K * prec K * tmax K : ℝ) ≤ 1 / (100 * K * prec K * 1) := by gcongr; linarith
    rw [mul_one] at cell
    rw [abs_le]
    constructor <;> linarith
  calc _ = |(1 + i * mesh K) * (|f i - f (last K)| - |p (s + t) - pInf|) +
      (i * mesh K - t) * (|p (s + t) - pInf|)| := by
        unfold weighted
        congr 1
        ring
    _ ≤ (1 + tmax K) * (4 * (1 / (100 * prec K * tmax K))) + 1 / (100 * K * prec K) * 1 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (by rw [mesh_eq]; positivity)]
      gcongr
      exact H.abs_le_one _
    _ ≤ (tmax K + tmax K) * (4 * (1 / (100 * prec K * tmax K))) + 1 / (100 * 1 * prec K) * 1 := by
      gcongr <;> linarith
    _ = 9 / 10 * (1 / (10 * prec K)) := by field_simp; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)

/-- Beyond the grid, `q` is small. -/
private theorem beyond (hs : -K ≤ s) (ht : last K * mesh K ≤ t) : weighted p pInf s t ≤ 1 / (10 * prec K) := by
  have prec_pos : (0 : ℝ) < prec K := mod_cast prec_pos H.pos
  have tmax_ge : 100 * (K : ℝ) ≤ tmax K := mod_cast (tmax_mem H.pos).1
  have product_ge := H.le_product
  have log_le : 100 * log (K * prec K) ≤ tmax K / K := by
    simpa using (log_le_iff_le_exp (by positivity)).2 (pow_le_exp_tmax H.pos)
  rw [le_div_iff₀ (by positivity)] at log_le
  refine (H.tail hs (x := K * prec K) (by linarith) (by linarith [last_mul_mesh H.pos])).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 12 * K * (10 * prec K : ℝ) = 120 * (K * prec K) := by ring
    _ ≤ (K * prec K) ^ 3 * (K * prec K) := by gcongr; nlinarith [show (1000 : ℝ) ^ 3 ≤ (K * prec K) ^ 3 by gcongr]
    _ = _ := by ring

/-- Inequality (4.2), from good estimates of the probabilities. -/
private theorem peak_close (hs : -K ≤ s) {l : List ℚ}
    (hl : ∀ i ≤ last K, |(l.getD i 0 : ℝ) - p (s + i * mesh K)| ≤ 1 / (100 * prec K * tmax K)) :
    |(peak K l : ℝ) - top p pInf s| ≤ 1 / prec K := by
  have prec_pos : (0 : ℝ) < prec K := mod_cast prec_pos H.pos
  have mesh_pos : 0 < mesh K := one_div_pos.2 (mod_cast one_pos.trans (one_lt_grid H.pos))
  have tenth : 1 / (10 * prec K : ℝ) ≤ 1 / prec K := by gcongr; linarith
  obtain ⟨nonneg, le_peak⟩ := Crypto.foldr_max_le_iff.1 (le_refl (peak K l))
  have attained : peak K l = 0 ∨ peak K l ∈ _ := List.foldr_max_eq_or_mem ..
  have top_nonneg : 0 ≤ top p pInf s := le_trans (by unfold weighted; positivity) (H.le_top hs le_rfl)
  rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  refine ⟨top_le fun t ht => ?_, ?_⟩
  · rcases le_total t (last K * mesh K) with inside | outside
    · have lo : ⌊t / mesh K⌋₊ * mesh K ≤ t := (le_div_iff₀ mesh_pos).1 (Nat.floor_le (by positivity))
      have hi : ⌊t / mesh K⌋₊ ≤ last K := by exact_mod_cast le_of_mul_le_mul_right (lo.trans inside) mesh_pos
      have close := abs_le.1 (H.grid_close hs hl hi lo ((div_le_iff₀ mesh_pos).1 (Nat.lt_floor_add_one _).le))
      have le := (Rat.cast_le (K := ℝ)).2 (le_peak _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))
      push_cast at le
      rw [div_eq_mul_one_div _ (grid K : ℝ), ← mesh] at le
      linarith
    · linarith [H.beyond hs outside, show (0 : ℝ) ≤ peak K l from mod_cast nonneg]
  · rcases attained with zero | mem
    · rw [zero]
      push_cast
      positivity
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 mem
      have close := abs_le.1 (H.grid_close hs hl (Nat.le_of_lt_succ (List.mem_range.1 hi)) le_rfl (by linarith))
      have le := H.le_top hs (t := i * mesh K) (by positivity)
      rw [← e]
      push_cast
      rw [div_eq_mul_one_div _ (grid K : ℝ), ← mesh]
      linarith

end Shape

end

/-! ## The comparison -/

variable {X : Type}

/-- The estimate of one probability, by Hoeffding's inequality. -/
private theorem pr_freq (O : X → PMF Bool) (N : ℕ) (q : X) {ε : ℝ} (hε : 0 ≤ ε) :
    ((freq N q).party.call O).prob {r | ε < |(r : ℝ) - (O q).prob {true}|} ≤ 2 * exp (-2 * ε ^ 2 * N) := by
  simp only [freq, bind_eq, party_bind, party_mapM, party_put (S := functionInterface X Bool), party_step, call_bind,
    call_mapM, call_query (S := functionInterface X Bool), call_ret, PMF.mapM_const, List.length_range]
  rw [PMF.bind_pure_fun, PMF.pr_map]
  exact (PMF.pr_mono _ fun l (far : _ < _) => by simpa using far.le).trans ((O q).pr_samples_fraction_far N hε)

variable {K : ℕ} {p : ℝ → ℝ} {pInf : ℝ} {O : X × ℕ → PMF Bool}

/-- The choice of `N` makes the sum of the failure probabilities less than `exp(-K)/2`. -/
private theorem failures_le (hK : 200 ≤ K) : 0 < reps K ∧
    (last K + 1) * (2 * exp (-2 * (1 / (100 * prec K * tmax K)) ^ 2 * reps K)) ≤ exp (-K) / 2 := by
  have pos : 1 ≤ K := by omega
  have tmax_ge := (tmax_mem pos).1
  have tmax_pos : 0 < tmax K := by omega
  have last_ge : 100 * K ≤ last K :=
    last.eq_1 K ▸ tmax_ge.trans (Nat.le_mul_of_pos_left _ (one_pos.trans (one_lt_grid pos)))
  have clog_pos : 0 < Nat.clog 2 (last K) := Nat.clog_pos one_lt_two (by omega)
  have le_exp : last K ≤ exp (Nat.clog 2 (last K)) :=
    (log_le_iff_le_exp (mod_cast (by omega))).1 (log_natCast_le_clog _)
  rw [reps]
  generalize Nat.clog 2 (last K) = c at clog_pos le_exp
  have exponent : -2 * (1 / (100 * prec K * tmax K) : ℝ) ^ 2 * (500 ^ 2 * tmax K ^ 2 * K * prec K ^ 2 * c : ℕ) =
      -(50 * K * c) := by
    push_cast
    field_simp
    ring
  have count_le : (4 * (last K + 1) : ℝ) ≤ exp c ^ 2 :=
    calc (4 * (last K + 1) : ℝ) ≤ last K ^ 2 := mod_cast (by nlinarith : 4 * (last K + 1) ≤ last K ^ 2)
      _ ≤ _ := by gcongr
  have small : exp (-(50 * K * c)) * exp c ^ 2 ≤ exp (-K) := by
    have large : 200 * (c : ℝ) ≤ K * c := by gcongr; exact_mod_cast hK
    have rounds : K * (1 : ℝ) ≤ K * c := by gcongr; exact_mod_cast clog_pos
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith [c.cast_nonneg (α := ℝ)]
  rw [exponent]
  exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left count_le (exp_pos (-(50 * K * c) : ℝ)).le]⟩

/-- The approximation (4.2) fails with probability at most `exp(-K)/2`. -/
private theorem pr_height (H : Shape K p pInf) {x : X} {s : ℝ} (hs : -K ≤ s)
    (hO : ∀ i : ℕ, (O (x, i)).prob {true} = p (s + i * mesh K)) :
    ((height K x).party.call O).prob {r | 1 / prec K < |(r : ℝ) - top p pInf s|} ≤ exp (-K) / 2 := by
  obtain ⟨hN, failures⟩ := failures_le H.large
  set E : ℝ := 100 * prec K * tmax K
  simp only [height, bind_eq, party_bind, party_mapM, party_step, call_bind, call_mapM, call_ret, PMF.mapM_range]
  rw [PMF.bind_pure_fun, PMF.pr_map, PMF.pr_map]
  refine (PMF.pr_le_sum_of_subset _ (E := fun i : Fin (last K + 1) =>
    {y | y i ∈ {r : ℚ | 1 / E < |(r : ℝ) - (O (x, i)).prob {true}|}}) fun y hy => ?_).trans ?_
  · by_contra! h
    refine (H.peak_close hs (l := List.ofFn y) fun i hi => ?_).not_gt hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le hi), Option.getD_some, ← hO]
    exact not_lt.1 (h ⟨i, Nat.lt_succ_of_le hi⟩)
  simp only [PMF.pr_pi_eval]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => pr_freq O _ _ (by positivity)).trans ?_
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] using failures

private theorem pr_compare (H : Shape K p pInf) {x₁ x₂ : X} {s₁ s₂ : ℝ} (h₁ : -K ≤ s₁) (h₂ : -K ≤ s₂)
    (hO₁ : ∀ i : ℕ, (O (x₁, i)).prob {true} = p (s₁ + i * mesh K))
    (hO₂ : ∀ i : ℕ, (O (x₂, i)).prob {true} = p (s₂ + i * mesh K)) {b : Bool}
    (h : ∀ r₁ r₂ : ℚ, |(r₁ : ℝ) - top p pInf s₁| ≤ 1 / prec K → |(r₂ : ℝ) - top p pInf s₂| ≤ 1 / prec K →
      decide (r₁ + 2 / prec K < r₂) ≠ b) : ((compare K x₁ x₂).party.call O).prob {b} ≤ exp (-K) := by
  simp only [compare, bind_eq, party_bind, party_step, call_bind, call_ret]
  refine (PMF.pr_bind_le _ _ (S := {r : ℚ | 1 / prec K < |(r : ℝ) - top p pInf s₁|}) (b := 1) (c := exp (-K) / 2)
    (fun a _ => (PMF.pr_le_one ..).trans (le_add_of_nonneg_left (by positivity))) fun a ha => ?_).trans
      (by linarith [pr_height H h₁ hO₁])
  refine le_trans ?_ (pr_height H h₂ hO₂)
  rw [PMF.bind_pure_fun, PMF.pr_map]
  exact PMF.pr_mono _ fun r hr => not_le.1 fun hr' => h a r (not_lt.1 ha) hr' hr

/-- [PRS17, Lemma 4.2], the case NO. The oracles `𝒪(x_j, ·)` are the shifts of `p` by `s_j`. -/
theorem compare_no (H : Shape K p pInf) {x₁ x₂ : X} {s₁ s₂ : ℝ} (h₁ : -K ≤ s₁) (h : s₁ ≤ s₂)
    (hO₁ : ∀ i : ℕ, (O (x₁, i)).prob {true} = p (s₁ + i * mesh K))
    (hO₂ : ∀ i : ℕ, (O (x₂, i)).prob {true} = p (s₂ + i * mesh K)) :
    ((compare K x₁ x₂).party.call O).prob {true} ≤ exp (-K) :=
  pr_compare H h₁ (h₁.trans h) hO₁ hO₂ fun r₁ r₂ e₁ e₂ e => by
    have yes : (r₁ + 2 / prec K : ℝ) < r₂ := by simpa using (Rat.cast_lt (K := ℝ)).2 (of_decide_eq_true e)
    rw [abs_le] at e₁ e₂
    linarith [H.top_anti h₁ h, show (2 : ℝ) / prec K = 2 * (1 / prec K) by ring]

/-- [PRS17, Lemma 4.2], the case YES. -/
theorem compare_yes (H : Shape K p pInf) {x₁ x₂ : X} {s₁ s₂ a : ℝ} (h₂ : -K ≤ s₂) (h : s₂ ≤ s₁ - 1 / K) (ha : s₁ ≤ a)
    (peak : 1 / K ≤ p a - pInf)
    (hO₁ : ∀ i : ℕ, (O (x₁, i)).prob {true} = p (s₁ + i * mesh K))
    (hO₂ : ∀ i : ℕ, (O (x₂, i)).prob {true} = p (s₂ + i * mesh K)) :
    ((compare K x₁ x₂).party.call O).prob {false} ≤ exp (-K) := by
  refine pr_compare H (by linarith [show (0 : ℝ) < 1 / K by positivity]) h₂ hO₁ hO₂ fun r₁ r₂ e₁ e₂ e => ?_
  have no : (r₂ : ℝ) ≤ r₁ + 2 / prec K := by
    simpa using (Rat.cast_le (K := ℝ)).2 (not_lt.1 (of_decide_eq_false e))
  rw [abs_le] at e₁ e₂
  have quarter : 4 * (1 / prec K : ℝ) ≤ 1 / K ^ 2 * (1 / (1 + 100 * K * log K)) :=
    calc 4 * (1 / prec K : ℝ) = 1 / K ^ 2 * (1 / (1 + 100 * K * Nat.clog 2 K)) := by
          simp only [prec]
          push_cast
          field_simp
      _ ≤ _ := by
          gcongr
          exact log_natCast_le_clog K
  linarith [H.top_gap h₂ h ha peak, show (2 : ℝ) / prec K = 2 * (1 / prec K) by ring]

/-! ## The calls -/

private theorem calls_freq (N : ℕ) (q : X) : (freq N q).party.Calls N := by
  simpa [freq, party_put (S := functionInterface X Bool)] using (costs_mapM (p := fun _ => 1) (l := .range N)
    fun _ _ => Costs.query (S := functionInterface X Bool) (q := q) le_rfl).bind fun _ _ => Costs.ret (n := 0)

private theorem calls_height (x : X) : (height K x).party.Calls ((last K + 1) * reps K) := by
  simp only [height, bind_eq, party_bind, party_mapM, party_step]
  simpa only [List.length_range, add_zero] using
    (costs_mapM (l := .range (last K + 1)) fun i _ => calls_freq (reps K) (x, i)).bind fun _ _ => Costs.ret (n := 0)

/-- [PRS17, Lemma 4.2], the number of calls. -/
theorem compare_calls (x₁ x₂ : X) : (compare K x₁ x₂).party.Calls (2 * ((last K + 1) * reps K)) := by
  simpa [compare, two_mul] using (calls_height x₁).bind fun _ _ => (calls_height x₂).bind fun _ _ =>
    Costs.ret (n := 0)

private theorem asked_height {x : X} {q} (h : (height K x).party.Asked ⊤ q) : q.1 = x ∧ q.2 ≤ last K := by
  simp only [height, freq, bind_eq, party_bind, party_mapM, party_put (S := functionInterface (X × ℕ) Bool), party_step,
    asked_bind, not_asked_ret, and_false, exists_false, or_false] at h
  obtain ⟨i, hi, h⟩ := asked_mapM h
  simp only [asked_bind, not_asked_ret, and_false, exists_false, or_false] at h
  obtain ⟨_, -, h⟩ := asked_mapM h
  rw [asked_query.1 h]
  exact ⟨rfl, Nat.le_of_lt_succ (List.mem_range.1 hi)⟩

/-- [PRS17, Lemma 4.2]: each call has the form `𝒪_(s_j)(i Δ)` with `0 ≤ i ≤ T`. -/
theorem compare_asked {x₁ x₂ : X} {q} (h : (compare K x₁ x₂).party.Asked ⊤ q) :
    (q.1 = x₁ ∨ q.1 = x₂) ∧ q.2 ≤ last K := by
  simp only [compare, bind_eq, party_bind, party_step, asked_bind,
    not_asked_ret, and_false, exists_false, or_false] at h
  obtain h | ⟨_, -, h⟩ := h
  exacts [(asked_height h).imp_left .inl, (asked_height h).imp_left .inr]

/-! ## The sign of the advantage does not matter

For use in Lemma 5.4; (4.3) reads only `|p_i - p_T|`. -/

private theorem count_not (l : List Bool) : ((l.map not).count true : ℚ) = l.length - l.count true := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih, sub_add_eq_add_sub, add_sub_add_right_eq_sub]

/-- The fraction `p` becomes `1 - p`, written `N/N - p` so that `N = 0` is covered. -/
private theorem call_freq_not (O : X → PMF Bool) (N : ℕ) (q : X) :
    ((freq N q).party.call fun x => (O x).map not) = ((freq N q).party.call O).map ((N : ℚ) / N - ·) := by
  same_draws [freq, bind_eq, party_bind, party_mapM, party_put (S := functionInterface X Bool), party_step, call_bind,
    call_mapM, call_query (S := functionInterface X Bool), call_ret, ← PMF.map_mapM] with l
  have length : l.length = N := by simpa using PMF.length_of_mem_support_mapM hl
  rw [count_not, length, sub_div]

private theorem peak_reflect (c : ℚ) {l : List ℚ} (length : l.length = last K + 1) :
    peak K (l.map (c - ·)) = peak K l := by
  have entry {i} (hi : i < last K + 1) : (l.map (c - ·)).getD i 0 = c - l.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (length ▸ hi)]
  refine congrArg (List.foldr max 0) (List.map_congr_left fun i hi => ?_)
  rw [entry (List.mem_range.1 hi), entry (Nat.lt_succ_self _), sub_sub_sub_cancel_left, abs_sub_comm]

private theorem call_height_not (O : X × ℕ → PMF Bool) (x : X) :
    ((height K x).party.call fun y => (O y).map not) = (height K x).party.call O := by
  simp only [height, bind_eq, party_bind, party_mapM, party_step, call_bind, call_mapM, call_ret, call_freq_not O,
    ← PMF.map_mapM, PMF.bind_map]
  refine PMF.bind_congr_support fun l hl => congrArg PMF.pure (peak_reflect _ ?_)
  simpa using PMF.length_of_mem_support_mapM hl

theorem call_compare_not (O : X × ℕ → PMF Bool) (x₁ x₂ : X) :
    ((compare K x₁ x₂).party.call fun y => (O y).map not) = (compare K x₁ x₂).party.call O := by
  simp only [compare, bind_eq, party_bind, party_step, call_bind, call_ret, call_height_not]

end QL.OHCP

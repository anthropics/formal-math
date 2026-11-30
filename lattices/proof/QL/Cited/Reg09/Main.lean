/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Ladder
public import QL.Cited.Reg09.States.Step
public import QL.Cited.Reg09.Classical.Boot
import QL.Cited.Reg09.Classical.Routines
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Smooth

/-! # Reg09, Theorem 3.1 with Lemma 3.3: the algorithm and the distribution of its output -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real
open Euclid (successiveMinimum smoothingParameter)

variable {n m q p k κ : ℕ} {B : RatMatrix n n} {w α : ℚ} {ε : ℝ}

/-- The decoder of Lemma 3.4 with the samples `ξ`. -/
noncomputable abbrev decoder (m q p k κ : ℕ) (α : ℚ) (B : RatMatrix n n) (ξ : List (Coef n)) (y : RatVector n) :
    Process (lweSig n m q p) (Coef n) := (decoderText m q p k κ α B ξ y).party

/-- The iterative step, from the samples `ξ`: a sample of width `√w`. -/
@[expose] def iterStep (κ : ℕ) (B : RatMatrix n n) (w : ℚ) (ξ : List (Coef n)) :
    Process (stepSig n (List (Coef n))) (Coef n) :=
  query (S := stepSig n (List (Coef n))) ⟨B, w, κ, ξ⟩

/-- The algorithm of Theorem 3.1, as a party. -/
noncomputable abbrev dgs (m q k κ : ℕ) (α : ℚ) (B : RatMatrix n n) (w : ℚ) :
    Process (stepSig n (List (Coef n))) (Coef n) :=
  (dgsText m q k κ α B w).party

theorem dgs_eq : dgs m q k κ α B w = (do
    let ξ ← (bootText B fun draw => times (supply n m k κ) (draw (width n q α w (3 * n)))).party
    let ξ ← down (3 * n) (fun i ξ => times (supply n m k κ) (iterStep κ B (width n q α w i) ξ)) ξ
    pure (ξ.headD 0)) := by
  simp only [dgs, dgsText, bind_eq, party_bind, party_times, party_iter, party_step, ret_bind]
  rfl

/-- The expected distance in Lemma 3.3. -/
@[expose] noncomputable def stepErr (n m k κ : ℕ) (ε : ℝ) : ℝ := √(2 * cvpErr n m k κ ε) + 11 / 2 ^ n + 1 / 2 ^ κ

/-- The distance in Theorem 3.1. -/
@[expose] noncomputable def dgsErr (n m k κ : ℕ) (ε : ℝ) : ℝ :=
  supply n m k κ * bootErr n + 3 * n * supply n m k κ * stepErr n m k κ ε

/-- The errors of all steps; the constants are ours, the print says «negligible». -/
theorem dgsErr_le (hε : 0 ≤ ε) (hk : k ≤ 20000 * κ) : dgsErr n m k κ ε ≤
    2 ^ 29 * (n + m + κ + 12) ^ 9 * (√ε + 1 / 2 ^ n + 1 / √2 ^ κ + exp (-k / 40000)) := by
  have calls : rateCalls m κ ≤ (n + m + κ + 12) ^ 3 := by
    calc _ ≤ ((m + 12) ^ 2 + 1) * (κ + 1) := by rw [rateCalls, grid]; nlinarith
      _ ≤ (m + κ + 12) ^ 2 * (m + κ + 12) := by
          nlinarith [Nat.zero_le (m * κ), Nat.zero_le (m * m * κ), Nat.zero_le (m * κ * κ)]
      _ ≤ _ := by rw [pow_succ _ 2]; gcongr <;> omega
  have draws : rateSamples m k κ ≤ (n + m + κ + 12) ^ 3 * (20000 * (n + m + κ + 12)) :=
    Nat.mul_le_mul calls (by omega)
  rw [dgsErr, bootErr, stepErr, cvpErr, rateErr, show supply n m k κ = n * rateSamples m k κ + 1 from rfl]
  generalize rateCalls m κ = c at *
  generalize rateSamples m k κ = s at *
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = n + m + κ + 12 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = √ε + 1 / 2 ^ n + 1 / √2 ^ κ + exp (-k / 40000) := ⟨_, rfl⟩
  have parts : √ε ≤ S ∧ 1 / 2 ^ n ≤ S ∧ 1 / √2 ^ κ ≤ S ∧ exp (-k / 40000) ≤ S := by
    have nonneg : 0 ≤ √ε ∧ (0 : ℝ) ≤ 1 / 2 ^ n ∧ 0 ≤ 1 / √2 ^ κ ∧ 0 ≤ exp (-k / 40000) :=
      ⟨by positivity, by positivity, by positivity, by positivity⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hS, nonneg.1, nonneg.2.1, nonneg.2.2.1, nonneg.2.2.2]
  obtain ⟨large, rank⟩ : 12 ≤ X ∧ n ≤ X := by num
  rify at calls draws
  rw [← hX] at calls draws ⊢
  rw [← hS]
  clear hX hS
  have samples : ((n * s + 1 : ℕ) : ℝ) ≤ 40000 * X ^ 5 := by logs
  have start : 25 * n ^ 2 / 2 ^ n ≤ 25 * X ^ 2 * S := by logs
  have failure : c * exp (-k / 20000) + 1 / 2 ^ κ + s * (4 * ε) ≤ 80000 * X ^ 5 * S ^ 2 := by logs [ε ≤ S ^ 2]
  have decoding : √(2 * (n * (c * exp (-k / 20000) + 1 / 2 ^ κ + s * (4 * ε)))) ≤ 400 * X ^ 3 * S := by logs
  have circuit : 11 / 2 ^ n + 1 / 2 ^ κ ≤ 22 * S := by logs
  calc _ ≤ 40000 * X ^ 5 * (25 * X ^ 2 * S) + 3 * X * (40000 * X ^ 5) * (400 * X ^ 3 * S + 22 * S) := by
        rw [add_assoc √_]
        gcongr
    _ ≤ 2 ^ 29 * X ^ 9 * S := by logs

theorem call_iterStep (ξ K) : (iterStep κ B w ξ).call K = K ⟨B, w, κ, ξ⟩ := call_query (S := stepSig n _) K _

theorem sqrt_width (h : 0 ≤ α) (w : ℚ) (i : ℕ) : √(width n q α w i) = √w * (α * q / √n) ^ i := by
  rw [← sqrt_sq (x := (α * q / √n) ^ i) (by positivity), pow_right_comm, div_pow, sq_sqrt (by positivity),
    ← sqrt_mul' _ (by positivity), width]
  push_cast; rfl

theorem width_pos [NeZero q] (hn : 1 ≤ n) (h0 : 0 < α) (hw : 0 < w) (i) : 0 < width n q α w i := by
  unfold width
  positivity

theorem width_succ (i : ℕ) : width n q α w (i + 1) = width n q α (width n q α w i) 1 := by
  simp only [width, pow_succ, pow_zero]
  ring

section Widths

variable (h0 : 0 < α) (hn : 1 ≤ n)
include h0 hn

/-- The samples of width `r = √w α q/√n` let the decoder reach the distance `α q/(√2 r)`. -/
theorem radius_width_one [NeZero q] (hw : 0 < √w) : α * q / (√2 * √(width n q α w 1)) = √n / (√2 * √w) := by
  rw [sqrt_width h0.le, pow_one]
  field_simp

/-- The bound on `r` in the iterative step, in terms of the bound on `√w`. -/
theorem sqrt_two_mul_eq (η : ℝ) : √2 * q * η = √(2 * n) * η / α * (α * q / √n) := by
  rw [sqrt_mul zero_le_two]
  field_simp

variable (hq : 2 * √n ≤ α * q)
include hq

theorem sqrt_le_sqrt_width (i : ℕ) : √w ≤ √(width n q α w i) := by
  have ratio : 2 ≤ α * q / √n := (le_div_iff₀ (by positivity)).2 hq
  rw [sqrt_width h0.le]
  exact le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ (one_le_two.trans ratio))

/-- `r_(3n) ≥ 2^(3n) r > 2^(2n) λ_n(L)`, so Lemma 3.2 applies. -/
theorem lt_sqrt_width (h1 : α ≤ 1) (h : HasIndependentColumns B)
    (last : successiveMinimum (latticeOf B) n / n ≤ smoothingParameter ε (latticeOf B))
    (hr : √(2 * n) * smoothingParameter ε (latticeOf B) / α ≤ √w) :
    2 ^ (2 * n) * successiveMinimum (latticeOf B) n < √(width n q α w (3 * n)) := by
  have ratio : 2 ≤ α * q / √n := (le_div_iff₀ (by positivity)).2 hq
  have eta_pos : 0 < smoothingParameter ε (latticeOf B) :=
    (div_pos (h.lam_pos hn le_rfl) (by positivity)).trans_le last
  have eta_le : smoothingParameter ε (latticeOf B) ≤ √w :=
    calc smoothingParameter ε (latticeOf B) ≤ √(2 * n) * smoothingParameter ε (latticeOf B) / α := by logs
      _ ≤ √w := hr
  have lam_lt : successiveMinimum (latticeOf B) n < 2 ^ n * √w :=
    calc successiveMinimum (latticeOf B) n ≤ n * smoothingParameter ε (latticeOf B) :=
      (div_le_iff₀' (by positivity)).1 last
      _ < 2 ^ n * smoothingParameter ε (latticeOf B) := by
          gcongr
          exact_mod_cast n.lt_two_pow_self
      _ ≤ 2 ^ n * √w := by gcongr
  calc 2 ^ (2 * n) * successiveMinimum (latticeOf B) n < 2 ^ (2 * n) * (2 ^ n * √w) := by gcongr
    _ = √w * 2 ^ (3 * n) := by ring
    _ ≤ √w * (α * q / √n) ^ (3 * n) := by gcongr
    _ = √(width n q α w (3 * n)) := (sqrt_width h0.le ..).symm

end Widths

/-- The queries. -/
theorem dgs_asked {ans x} (h : (dgs m q k κ α B w).Asked ans x) :
    x.B = B ∧ x.k = κ ∧ x.ξ.length = supply n m k κ ∧ ∃ i < 3 * n, x.w = width n q α w i := by
  simp only [dgs_eq, bind_eq, pure_eq, asked_bind, not_asked_ret, and_false, exists_false, or_false] at h
  rcases h with h | ⟨ξ, hξ, h⟩
  · exact (not_asked_bootSamples h).elim
  obtain ⟨_, hξ⟩ := out_bootText hξ
  rw [party_times] at hξ
  obtain ⟨i, hi, ξ, full, h⟩ := asked_down (P := (·.length = _)) (out_times hξ).1 (fun _ _ _ o => (out_times o).1) h
  obtain rfl := asked_query.1 (asked_times h)
  exact ⟨rfl, rfl, full, i, hi, rfl⟩

/-- The bound says nothing unless `ε` is small. -/
theorem one_le_stepErr (hn : 1 ≤ n) (h : exp (-π) < ε) : 1 ≤ stepErr n m k κ ε := by
  refine le_trans ?_ (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  logs [cvpErr, one_le_rateErr_add (m := m) (k := k) (κ := κ) h.le]

variable [NeZero q] {W} {ok} {K : Query n (List (Coef n)) → PMF (Coef n)}

/-- Reg09 Lemma 3.3, on average over the given samples of width `r = √w α q/√n`. -/
theorem iterStep_spec (hq : 2 ≤ q) (h0 : 0 < α) (h1 : α ≤ 1) (hW : Solves (m := m) (p := p) α W)
    (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε)
    (hr : √2 * q * smoothingParameter ε (latticeOf B) < √(width n q α w 1))
    (hK : IsStep ok (fun ξ y => (decoder m q p k κ α B ξ y).call W) K)
    (hok : ∀ ξ : List (Coef n), ξ.length = supply n m k κ → ok ⟨B, w, κ, ξ⟩) :
    (((gauss B √(width n q α w 1)).samples (supply n m k κ)).expectation fun ξ =>
      ((iterStep κ B w ξ).call K).totalVariation (gauss B √w)) ≤
      stepErr n m k κ ε := by
  have old_width : √(width n q α w 1) = √w * (α * q / √n) := by rw [sqrt_width h0.le, pow_one]
  have new_width_pos : 0 < √w := pos_of_mul_pos_left (old_width ▸ hr.trans_le' (by positivity)) (by positivity)
  have radius := radius_width_one (q := q) h0 hn new_width_pos
  by_cases big : exp (-π) < ε
  · exact (PMF.ex_le fun _ _ => PMF.tv_le_one ..).trans (one_le_stepErr hn big)
  simp only [call_iterStep]
  refine hK.ex_tv_le (δ := cvpErr n m k κ ε) (fun ξ hξ => hok ξ (PMF.length_of_mem_support_samples hξ)) ?_
    (d := √n / (√2 * √w)) (by gcongr; exact sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩) ?_
  · exact radius ▸ radius_lt h hn (le_eta_of_le_exp h hn hε (not_lt.1 big)).1 (mod_cast h0)
      ((mul_le_of_le_one_left (by positivity) (mod_cast h1)).trans_lt hr)
  · have first_part := cvp_spec (k := k) (κ := κ) hq h0 h1 hW h hε hr
    rw [radius] at first_part
    intro x c hx
    convert first_part x c hx using 2
    refine Eq.trans ?_ (call_feed (S := lweSig n m q p) (cvp_samples h α x) W _)
    same_draws [PMF.pi_unique, decoder, decoderText, party_bind, party_step, ret_bind, party_fed]

/-- Reg09 Theorem 3.1, the distribution of the output. -/
theorem dgs_spec (h0 : 0 < α) (h1 : α ≤ 1) (hq : 2 * √n < α * q) (hW : Solves (m := m) (p := p) α W)
    (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε)
    (hr : √(2 * n) * smoothingParameter ε (latticeOf B) / α < √w)
    (hK : IsStep ok (fun ξ y => (decoder m q p k κ α B ξ y).call W) K)
    (hok : ∀ i < 3 * n, ∀ ξ : List (Coef n), ξ.length = supply n m k κ → ok ⟨B, width n q α w i, κ, ξ⟩) :
    ((dgs m q k κ α B w).call K).totalVariation (gauss B √w) ≤ dgsErr n m k κ ε := by
  by_cases big : exp (-π) < ε
  · refine (PMF.tv_le_one ..).trans (le_add_of_nonneg_of_le (by unfold bootErr; positivity)
      (one_le_mul_of_one_le_of_one_le ?_ (one_le_stepErr hn big)))
    exact_mod_cast Nat.mul_pos (by omega : 0 < 3 * n) (Nat.succ_pos _)
  have start := tv_boot_le h hn (lt_sqrt_width h0 hn hq.le h1 h (le_eta_of_le_exp h hn hε (not_lt.1 big)).2 hr.le)
  have modulus : 2 ≤ q := by logs
  have wide (i) : √2 * q * smoothingParameter ε (latticeOf B) < √(width n q α (width n q α w i) 1) :=
    calc √2 * q * smoothingParameter ε (latticeOf B) = √(2 * n) * smoothingParameter ε (latticeOf B) / α *
      (α * q / √n) := sqrt_two_mul_eq h0 hn _
      _ < √w * (α * q / √n) := by gcongr
      _ ≤ √(width n q α w i) * (α * q / √n) := by grw [← sqrt_le_sqrt_width h0 hn hq.le i]
      _ = √(width n q α (width n q α w i) 1) := by rw [sqrt_width h0.le _ 1, pow_one]
  have rounds := tv_down_le (K := K) (h := 3 * n) (ν := fun i => (gauss B √(width n q α w i)).samples (supply n m k κ))
    (f := fun i ξ => times (supply n m k κ) (iterStep κ B (width n q α w i) ξ))
    ((boot B (width n q α w (3 * n))).samples (supply n m k κ)) fun i hi => by
      simp only [call_times, width_succ (w := w) i]
      exact (PMF.tv_bind_le_ex ..).trans ((PMF.ex_tv_samples_le ..).trans (mul_le_mul_of_nonneg_left
        (iterStep_spec modulus h0 h1 hW h hn hε (wide i) hK (hok i hi)) (Nat.cast_nonneg _)))
  rw [show width n q α w 0 = w by simp [width], Nat.cast_mul, Nat.cast_ofNat] at rounds
  rw [← PMF.samples_map_headD (gauss B √w) (n * (rateCalls m κ * (m + k))) 0]
  simp only [dgs_eq, bind_eq, pure_eq, call_bind, call_bootSamples h, call_ret, ← PMF.bind_bind]
  exact (PMF.tv_map_le ..).trans (rounds.trans (add_le_add (PMF.tv_samples_le start _) (mul_assoc ..).ge))

end QL.Reg09

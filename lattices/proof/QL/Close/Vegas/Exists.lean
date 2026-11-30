/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Vegas.Composition
public import QL.Run.Texts.Sampling
import QL.Data.Matrix.Basic
import QL.Gauss.Form.SamplingInstance

/-! # Outputs and Gaussian sampling oracles exist: the proof of P01 Corollary 24.8 -/

public section

namespace QL

/-- Second paragraph of the proof: an algorithm with a finite expected number of events terminates with probability
one; hence some execution returns an output. -/
theorem Alg.exists_out {S : Interface} {α : Type} {L : Laws S} {t : Alg S α} (ne : ∀ q, (L q).Nonempty)
    (h : t.events L ≠ ⊤) :
    ∃ a, t.Out L.ans a :=
  (Counting.LasVegas.of_wp (p := 1) (fun _ => id) (le_of_eq (by congr 2; ext; simp)) h).exists_good
    (fun _ μ hμ _ ha => ⟨μ, hμ, ha⟩) ne

/-- There is a Gaussian sampling oracle, the bound on bit lengths left aside. -/
theorem nonempty_gauss : ∀ q, (gauss q).Nonempty
  | .inl I => ⟨I.law, fun _ => (PMF.tv_self _).trans_le (le_trans (by norm_num) I.le_eps), fun _ _ => trivial⟩
  | .inr _ => ⟨_, rfl⟩

section
variable (I : SamplingInstance)

private theorem leafCount_eq : leafCount I = leafCount I.b + (leafCount I.S + (leafCount I.c + leafCount I.eighth)) :=
  rfl

private theorem parts_pos : 0 < leafCount I.b ∧ 0 < leafCount I.S ∧ 0 < leafCount I.eighth :=
  ⟨BinaryTree.size_pos _, BinaryTree.size_pos _, BinaryTree.size_pos _⟩

private theorem dim_lt : I.D < leafCount I.c := (Enumeration.card_fin _).ge.trans_lt (card_lt_leafCount I.c)

/-- The bit length of an answer whose coordinates have at most `b` bits. -/
private theorem leafCount_answer_le {y : Fin I.D → ℤ} {b : ℕ} (h : ∀ i, leafCount (y i) ≤ b) :
    leafCount y ≤ leafCount I * (b + 1) := by
  have entries := leafCount_fun_le y h
  have indices := leafCount_enum_le I.c
  have parts := leafCount_eq I
  have dim := dim_lt I
  rw [Enumeration.card_fin] at entries
  nlinarith [Nat.mul_le_mul_right b (show I.D ≤ leafCount I by omega)]

variable {I}

/-- The coordinates of a typical answer. -/
private theorem abs_le_of_typical (h : I.Valid) {y : Fin I.D → ℤ} {i}
    (typical : (y i - I.c i : ℝ) ^ 2 ≤ Real.log (16 * I.D) * I.S i i) : |y i| ≤ 2 ^ (leafCount I + 3) := by
  have parts := leafCount_eq I
  have big {q : ℚ} (hq : leafCount q ≤ leafCount I) : |(q : ℝ)| ≤ 2 ^ leafCount I := mod_cast rat_abs_le_of_leafCount hq
  have center := big ((leafCount_apply_le I.c i).trans (by omega))
  have width := big ((leafCount_entry_le I.S i i).trans (by omega))
  have dim : (I.D : ℝ) ≤ 2 ^ leafCount I := mod_cast ((dim_lt I).le.trans (by omega)).trans Nat.lt_two_pow_self.le
  have pos : (0 : ℝ) < 2 ^ leafCount I := by positivity
  have square : (y i - I.c i : ℝ) ^ 2 ≤ (4 * 2 ^ leafCount I) ^ 2 :=
    calc _ ≤ Real.log (16 * I.D) * I.S i i := typical
      _ ≤ 16 * I.D * 2 ^ leafCount I := mul_le_mul (Real.log_le_self (by positivity)) ((le_abs_self _).trans width)
          h.posDef_S.diag_pos.le (by positivity)
      _ ≤ _ := by nlinarith
  have distance := abs_le_of_sq_le_sq' square (by positivity)
  rw [← Int.cast_le (R := ℝ), pow_add]
  push_cast
  rw [abs_le] at center ⊢
  constructor <;> nlinarith

end

/-- First paragraph of the proof: the discrete Gaussian conditioned on the typical answers. -/
theorem nonempty_gaussBits_of_valid {I : SamplingInstance} (h : I.Valid) : (gaussBits 4 (.inl I)).Nonempty := by
  obtain ⟨μ, close, typical⟩ := h.exists_close_typical
  refine ⟨μ, fun _ => close, fun y hy => ?_⟩
  have short := leafCount_answer_le I fun i => leafCount_int_le_of_le (abs_le_of_typical h (typical hy i))
  have four : 4 ≤ leafCount I := by
    have := leafCount_eq I
    have := parts_pos I
    have := dim_lt I
    omega
  change leafCount y ≤ leafCount I ^ 4
  nlinarith [Nat.pow_le_pow_left four 2, Nat.mul_le_mul_left (leafCount I ^ 2) (Nat.pow_le_pow_left four 2)]

/-- For `c_s ≥ 4` there is a Gaussian sampling oracle. -/
theorem nonempty_gaussBits {cs : ℕ} (h : 4 ≤ cs) : ∀ q, (gaussBits cs q).Nonempty
  | .inr _ => ⟨_, rfl⟩
  | .inl I => by
    have le : leafCount I ^ 4 ≤ leafCount I ^ cs := Nat.pow_le_pow_right (BinaryTree.size_pos _) h
    by_cases valid : I.Valid
    · exact (nonempty_gaussBits_of_valid valid).imp fun μ hμ => ⟨hμ.1, fun y hy => (hμ.2 y hy).trans le⟩
    refine ⟨.pure (0 : Fin I.D → ℤ), fun h => (valid h).elim, fun y hy => le_trans ?_ le⟩
    obtain rfl : y = (0 : Fin I.D → ℤ) := by simpa using hy
    have three : 3 ≤ leafCount I := by
      have := leafCount_eq I
      have := parts_pos I
      omega
    calc _ ≤ leafCount I * (2 + 1) := leafCount_answer_le I fun _ => le_rfl
      _ ≤ leafCount I ^ 2 := sq (leafCount I) ▸ Nat.mul_le_mul_left _ three
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end QL

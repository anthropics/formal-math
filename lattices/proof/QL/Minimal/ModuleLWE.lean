/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Secret
import QL.Minimal.Rows

/-! # The minimal statement on Module-LWE follows from `exists_returnsSecrets`

The algorithm is that of the key finder of `QL.ModuleLWETheorem` for `C = 5^d`; it is told `n` and the shape of the
matrix, and it is run twice. -/

public section

namespace QL.Minimal

open Crypto

variable {n d q η : ℕ}

private theorem normSq_le (s : BoundedVector n d η) : ∑ j, normSq (fun t => (s j t : ℤ)) ≤ d * (n * η ^ 2) := by
  have entry (j t) : (s j t : ℤ) ^ 2 ≤ η ^ 2 := sq_le_sq' (Finset.mem_Icc.1 (s j t).2).1 (Finset.mem_Icc.1 (s j t).2).2
  calc ∑ j, normSq (fun t => (s j t : ℤ))
      ≤ ∑ _ : Fin d, ∑ _ : Fin n, (η : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => entry j t
    _ = d * (n * η ^ 2) := by simp

/-- Bounded pairs are short enough for `C = 5^d`. -/
private theorem short (hd : 1 ≤ d) (hq : 10 * d * η ^ 2 * n < q) (s e : BoundedVector n d η) :
    ((5 ^ d : ℕ) : ℤ) ^ 2 * keyNormSq (.of (s · ·)) (.of (e · ·)) ^ (d + d) < q ^ (2 * d) := by
  have norm : keyNormSq (.of (s · ·)) (.of (e · ·)) ≤ d * (n * η ^ 2) + d * (n * η ^ 2) :=
    add_le_add (normSq_le s) (normSq_le e)
  have nonneg : 0 ≤ keyNormSq (.of (s · ·)) (.of (e · ·)) := by
    unfold keyNormSq
    positivity
  calc ((5 ^ d : ℕ) : ℤ) ^ 2 * keyNormSq (.of (s · ·)) (.of (e · ·)) ^ (d + d)
      ≤ ((5 ^ d : ℕ) : ℤ) ^ 2 * (d * (n * η ^ 2) + d * (n * η ^ 2) : ℤ) ^ (d + d) := by gcongr
    _ = (5 * (d * (n * η ^ 2) + d * (n * η ^ 2)) : ℤ) ^ (2 * d) := by
        rw [mul_pow, ← two_mul d, Nat.cast_pow, ← pow_mul, mul_comm d 2, Nat.cast_ofNat]
    _ < (q : ℤ) ^ (2 * d) := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
        have cast : (10 * d * η ^ 2 * n : ℤ) < q := by exact_mod_cast hq
        linarith

variable {P : Prog Empty Empty} {T : ℕ}

private theorem successProb_eq (A : Fin d → Fin d → Fin n → Fin q) (s e : BoundedVector n d η) :
    (moduleLWE A η).successProb P.withCoin [n, d, d] T (s, e) =
      outputWeight P [n, d, d] T ((moduleLWE A η).input (s, e)) fun y => ∀ j t, read n y j t = s j t :=
  successProb_winScore P _ T (s, e) (Inst := (moduleLWE A η).Inst) (win := fun x y => ∀ j t, read n y j t = x.1 j t)

/-- A program that returns the secrets of all keys at `A` finds every small secret. -/
private theorem le_successProb [NeZero n] {A : Fin d → Fin d → Fin n → Fin q} (hd : 1 ≤ d)
    (hq : 10 * d * η ^ 2 * n < q) (high : q ≤ 2 ^ n) (h : ReturnsSecrets P T (5 ^ d) (rows A))
    (s e : BoundedVector n d η) : 3 / 4 ≤ (moduleLWE A η).successProb P.withCoin [n, d, d] T (s, e) := by
  have q_pos : (0 : ℤ) < q := by omega
  let b (i t) : ℤ := (negacyclicMulVec A (s · ·) i t + e i t) % q
  let w : InstanceWord n d d n := (modulusWord n q, matrixWord n A, spell n b)
  have fits := fits_of_le NeZero.one_le high
  have residues : w.2.2.mat = .of b :=
    fits.mat_spell fun _ _ => ⟨Int.emod_nonneg _ q_pos.ne', (Int.emod_lt_of_pos _ q_pos).le⟩
  have key : IsKey (5 ^ d) q w.2.1.mat w.2.2.mat (.of (s · ·)) (.of (e · ·)) := by
    refine ⟨fun i => mem_span_iff.2 fun t => ?_, short hd hq s e⟩
    have product := fits.coef_mulVec A (s · ·) i t
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, residues,
      Negacyclic.coefficients_ofCoefficients,
      Negacyclic.coefficients_ofCoefficients]
    exact product ▸ Int.dvd_emod_sub_self
  have found := h w _ _ fits.mat_modulusWord (fits.mat_matrixWord A) key
  refine (found.trans (outputWeight_mono fun y spells j t => ?_)).trans_eq (successProb_eq A s e).symm
  rw [read_eq, spells, Matrix.of_apply]

/-- For `C = 5^d` the number `η` is at least `1 / (24 d)`, so `k = ⌈10 / η⌉ ≤ 240 d`. -/
private theorem probK_le (hd : 1 ≤ d) : MLWE.probK (MLWE.etaOf (5 ^ d : ℕ) (d + d)) ≤ 240 * d := by
  have ratio : (5 / 4 : ℚ) ≤ (5 / 4) ^ d := le_self_pow₀ (by norm_num) (by omega)
  have square : (2 : ℚ) ^ (d + d) = 4 ^ d := by rw [pow_add, ← mul_pow]; norm_num
  have large : (4 : ℚ) ^ d < 5 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have quarter : (1 / 4 : ℚ) ≤ min 1 ((5 / 4) ^ d - 1) := le_min (by norm_num) (by linarith)
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  rw [MLWE.probK, MLWE.etaOf, MLWE.baseOf, Nat.ceil_le]
  push_cast
  rw [ite_eq_left (square ▸ large), square, ← div_pow, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- `(7 a + 20)^M ≤ 2^a` for `a ≥ 2 M (⌊lg M⌋ + 7)`: with `u = ⌊a / M⌋`, `7 a + 20 ≤ 27 M (u + 1) ≤ 2^u`. -/
private theorem pow_le_two_pow {M a : ℕ} (hM : 1 ≤ M) (ha : M * (2 * (M.log2 + 7)) ≤ a) : (7 * a + 20) ^ M ≤ 2 ^ a := by
  have large : 2 * (M.log2 + 7) ≤ a / M := (Nat.le_div_iff_mul_le hM).2 (mul_comm M _ ▸ ha)
  obtain ⟨v, quotient⟩ : ∃ v, a / M = M.log2 + 6 + (v + 1) := ⟨a / M - (M.log2 + 7), by omega⟩
  have next : a / M + 1 ≤ 2 ^ (v + 1) := by
    have := Nat.lt_two_pow_self (n := v)
    omega
  have rank : 27 * M ≤ 2 ^ (M.log2 + 6) := by
    have := Nat.lt_log2_self (n := M)
    rw [pow_add] at this ⊢
    omega
  have below : a < M * (a / M + 1) := Nat.lt_mul_div_succ a hM
  have base : 7 * a + 20 ≤ 2 ^ (a / M) :=
    calc 7 * a + 20 ≤ 27 * M * (a / M + 1) := by rw [mul_assoc]; omega
      _ ≤ 2 ^ (M.log2 + 6) * 2 ^ (v + 1) := Nat.mul_le_mul rank next
      _ = 2 ^ (a / M) := by rw [quotient, ← pow_add]
  calc (7 * a + 20) ^ M ≤ (2 ^ (a / M)) ^ M := Nat.pow_le_pow_left base M
    _ ≤ 2 ^ a := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self a M)

/-- The degree from which on the secrets of rank `d` are found. -/
@[expose] def secretThreshold (d : ℕ) : ℕ :=
  max (2 ^ (3 * (d + d) * (2 * ((3 * (d + d)).log2 + 7)))) (MLWE.fromN (d + d) (MLWE.etaOf (5 ^ d : ℕ) (d + d)))

/-- Module-LWE in quantum time `2^(c d⁸ lg² n)` for large `n` and all `A` but `2^(-n / (240 d))`, by ONE program, which
executes `MLWE.keyText`. Nothing is assumed. -/
theorem exists_secretFinder : ∃ᵈ (P : Machine.Source) (c : ℕ), ExecutesSecretText P.long.withCoin ∧
    ∀ d ≥ (1 : ℕ), ∀ a, secretThreshold d ≤ 2 ^ a → ∀ η ≥ 1, ∀ q ∈ Set.Icc (11 * d * η ^ 2 * 2 ^ a) (2 ^ 2 ^ a),
      ForAllButFraction (2 ^ (-((2 ^ a : ℕ) : ℝ) / (240 * d))) fun A : Fin d → Fin d → Fin (2 ^ a) → Fin q =>
        QuantumProgram.SolvesEveryInstance P.long.withCoin (moduleLWE A η) [2 ^ a, d, d]
          (2 ^ (c * d ^ 8 * a ^ 2)) := by
  obtain ⟨P, c, text, h⟩ := exists_returnsSecrets
  refine ⟨P, c, text, fun d hd a start η hη q ⟨hq, high⟩ => ?_⟩
  let M := 3 * (d + d)
  simp only [secretThreshold, max_le_iff, Nat.pow_le_pow_iff_right one_lt_two] at start
  obtain ⟨late, large⟩ := start
  have low : (7 * a + 20) ^ M ≤ 2 ^ a := pow_le_two_pow (by omega) late
  have ha : 1 ≤ a := le_trans (Nat.mul_pos (by omega) (by omega)) late
  have size : 2 ^ a ≤ d * η ^ 2 * 2 ^ a := Nat.le_mul_of_pos_left _ (by positivity)
  have two_le : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
  have n_le : 2 ^ a ≤ q := by linarith
  have room : 10 * d * η ^ 2 * 2 ^ a < q := by linarith
  have : NeZero q := ⟨by omega⟩
  have few := h d a q hd ha large (two_le.trans n_le) (low.trans n_le) (log2_le high)
  have missed : Nat.card {A : Fin d → Fin d → Fin (2 ^ a) → Fin q //
        ¬QuantumProgram.SolvesEveryInstance P.long.withCoin (moduleLWE A η) [2 ^ a, d, d] (2 ^ (c * d ^ 8 * a ^ 2))} ≤
      Nat.card {A : Fin (d * d) → Fin (2 ^ a) → Fin q //
        ¬ReturnsSecrets P.long (2 ^ (c * d ^ 8 * a ^ 2)) (5 ^ d) A} :=
    Nat.card_le_card_of_injective
      (Subtype.map rows fun _ => mt fun all ⟨s, e⟩ => le_trans (by norm_num) (le_successProb hd room high all s e))
      (Subtype.map_injective _ rows_injective)
  have total : Nat.card (Fin d → Fin d → Fin (2 ^ a) → Fin q) = q ^ (d * d * 2 ^ a) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    ring
  refine forAllButFraction_of_pow_le (by exact_mod_cast probK_le hd) (le_trans ?_ (total ▸ few))
  gcongr

end QL.Minimal

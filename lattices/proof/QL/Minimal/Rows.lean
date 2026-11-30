/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.Lift
public import QLStatement.Base.Math.Ring
public import QL.Algebra.Negacyclic.Mod
import QL.Algebra.Negacyclic.Product

/-! # Matrices over `R_q` in memory, in the words of `MatrixInMemory` and `Negacyclic` -/

public section

namespace QL.Minimal

open Crypto

variable {n d k q κ : ℕ}

/-- Numbers up to `q` fit in `κ` words. -/
structure Fits (κ q : ℕ) : Prop where
  pos : 1 ≤ κ
  lt : q < 2 ^ (64 * κ - 1)

theorem fits_of_le (hn : 1 ≤ n) (hq : q ≤ 2 ^ n) : Fits n q :=
  ⟨hn, hq.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))⟩

/-- Integers in `[0, q]` are read back. -/
theorem Fits.mat_spell (fits : Fits κ q) {r c : ℕ} {M : Fin r → Fin c → ℤ} (h : ∀ i j, 0 ≤ M i j ∧ M i j ≤ q) :
    (spell κ M).mat = Matrix.of M :=
  mat_spell_of_nonneg fits.pos fun i j => ⟨(h i j).1, (h i j).2.trans_lt (by exact_mod_cast fits.lt)⟩

/-- The rows in which `A` is written. -/
@[expose] def rows (A : Fin d → Fin k → Fin n → Fin q) (row : Fin (d * k)) : Fin n → Fin q := A row.divNat row.modNat

theorem rows_apply (A : Fin d → Fin k → Fin n → Fin q) (i j) : rows A (finProdFinEquiv (i, j)) = A i j := by
  have position := finProdFinEquiv.symm_apply_apply (i, j)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at position
  simp only [rows, position]

theorem rows_injective : Function.Injective (rows : (Fin d → Fin k → Fin n → Fin q) → _) := fun A A' h => by
  funext i j
  rw [← rows_apply A, h, rows_apply]

/-- The bit word of `q`. -/
abbrev modulusWord (κ q : ℕ) : MatrixInMemory κ 1 1 := spell _ fun _ _ => q

/-- The bit word of `A`. -/
abbrev matrixWord (κ : ℕ) (A : Fin d → Fin k → Fin n → Fin q) : MatrixInMemory κ (d * k) n :=
  spell _ fun row t => (rows A row t : ℕ)

theorem Fits.mat_modulusWord (fits : Fits κ q) : (modulusWord κ q).mat 0 0 = q := by
  rw [fits.mat_spell fun _ _ => ⟨by positivity, le_rfl⟩, Matrix.of_apply]

theorem Fits.mat_matrixWord (fits : Fits κ q) (A : Fin d → Fin k → Fin n → Fin q) (row t) :
    (matrixWord κ A).mat row t = (rows A row t : ℕ) := by
  rw [fits.mat_spell fun _ _ => ⟨by positivity, Int.ofNat_le.2 (Fin.is_lt _).le⟩, Matrix.of_apply]

variable [NeZero n]

theorem Fits.coef_mulVec (fits : Fits κ q) (A : Fin d → Fin k → Fin n → Fin q) (v : Fin k → Fin n → ℤ) (i t) :
    (∑ j, ofCoefficients ((matrixWord κ A).mat (finProdFinEquiv (i, j))) * ofCoefficients (v j)).coefficients t =
      negacyclicMulVec A v i t := by
  simp only [map_sum, Finset.sum_apply, Negacyclic.coefficients_mul,
    Negacyclic.coefficients_ofCoefficients, fits.mat_matrixWord,
    rows_apply, negacyclicMulVec, negacyclic]

theorem mem_span_iff {a : Negacyclic ℤ n} :
    a ∈ Ideal.span {(q : Negacyclic ℤ n)} ↔ ∀ t, (q : ℤ) ∣ a.coefficients t := by
  rw [← Negacyclic.ker_reduce, RingHom.mem_ker, Negacyclic.reduce_eq_zero_iff]

theorem log2_le {b : ℕ} (hq : q ≤ 2 ^ b) : q.log2 ≤ b := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right hq).trans_eq (Nat.log_pow one_lt_two b)

omit [NeZero n] in
/-- What holds at every power of two from `n₀` on holds at all large powers of two. -/
theorem eventually_of_threshold {p : ℕ → Prop} {n₀ : ℕ} (h : ∀ a, n₀ ≤ 2 ^ a → p (2 ^ a)) :
    ∀ᶠ n in largePowersOfTwo, p n :=
  Filter.eventually_map.2 ((Filter.eventually_ge_atTop n₀).mono fun a ha => h a (ha.trans Nat.lt_two_pow_self.le))

/-- A fraction whose `k`-th power is at most `2⁻ⁿ` is at most `2^(-n/K)` for `K ≥ k`. -/
theorem forAllButFraction_of_pow_le {α : Type} [Fintype α] [Nonempty α] {p : α → Prop} {K : ℝ} (hK : k ≤ K)
    (few : 2 ^ n * Nat.card {x // ¬p x} ^ k ≤ Nat.card α ^ k) : ForAllButFraction (2 ^ (-(n : ℝ) / K)) p := by
  have k_ne : k ≠ 0 := by
    rintro rfl
    simp [NeZero.ne n] at few
  have k_pos : (0 : ℝ) < k := by positivity
  have root : ((2 : ℝ) ^ (-(n : ℝ) / k)) ^ k = (2 ^ n)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ k_pos.ne', Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
  have exact : (Nat.card {x // ¬p x} : ℝ) ≤ 2 ^ (-(n : ℝ) / k) * Fintype.card α := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) k_ne, mul_pow, root, le_inv_mul_iff₀ (by positivity),
      ← Nat.card_eq_fintype_card]
    exact_mod_cast few
  refine exact.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity))
  rw [neg_div, neg_div]
  gcongr

end QL.Minimal

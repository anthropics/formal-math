/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Cases
public import QL.Minimal.Tables
public import QL.Minimal.Lift
import QL.P01.Sieve.Group.Params
import QL.P01.Pair.Unimodular
import QL.Machine.Runs.Halting

/-! # The minimal statements of Theorem 5.2 hold of the program that runs its circuit on tables of words -/

public section

namespace QL.Minimal.IntegralLattice

open Crypto Matrix IntLat
open LinearMap.BilinForm (isSummand_iff_exists)

variable {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {P Q : Submodule ℤ (Fin r → ℤ)}

/-! ## The notions agree -/

theorem isSummand_iff : IsSummand G Q P ↔ G.bilin.IsSummand Q P := (isSummand_iff_exists (B := G.bilin)).symm

theorem isIndecomposable_iff : IsIndecomposable G P ↔ G.bilin.IsIndecomposable P := by
  simp only [IsIndecomposable, LinearMap.BilinForm.IsIndecomposable, isSummand_iff]

/-! ## Inputs and time -/

/-- The statements are not empty: `ℤ^r` with its standard basis is an input. -/
theorem nonempty_input {R κ : ℕ} (hR : 2 ≤ R) (fitsR : R < 2 ^ (64 * κ - 1)) : Nonempty (Input r R κ) := by
  have cast_one : IntegerMatrix.overRationals (1 : IntegerMatrix r) = 1 := Matrix.map_one _ (by simp) (by simp)
  have fits (i j : Fin r) : |(1 : IntegerMatrix r) i j| < 2 ^ (64 * κ - 1) := by
    refine lt_of_le_of_lt ?_ (mod_cast (one_le_two.trans hR).trans_lt fitsR : (1 : ℤ) < _)
    rw [one_apply]
    split <;> simp
  exact ⟨1, 1, cast_one ▸ .one, by simp, fun i => by simpa [cast_one] using one_le_two.trans hR, fitsR,
    fun i j => ⟨fits i j, fits i j⟩⟩

/-- Lemma 5.1 (b), with `λ ≤ ⌊lg (r R)⌋ + 3 ≤ 4 ⌊lg (r R)⌋`. -/
private theorem parN_le {R : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) : Sieve.parN r R ≤ 2 ^ (112 * (r * R).log2 ^ 2) := by
  have two_le : 2 ≤ r * R := by nlinarith
  have log_pos : 1 ≤ (r * R).log2 := (Nat.le_log2 (by omega)).2 two_le
  have lam_le : Sieve.parLam r R ≤ 4 * (r * R).log2 := by
    have ceil : ⌈(4 * r * R : ℚ)⌉₊ = 4 * (r * R) := by rw [← mul_assoc]; exact_mod_cast Nat.ceil_natCast (4 * r * R)
    rw [Sieve.parLam, ceil]
    refine (Nat.clog_le_of_le_pow (?_ : _ ≤ 2 ^ ((r * R).log2 + 1 + 2))).trans (by omega)
    rw [pow_add]
    linarith [Nat.lt_log2_self (n := r * R)]
  calc Sieve.parN r R ≤ 2 ^ (7 * Sieve.parLam r R ^ 2) := Sieve.parN_le hr (mod_cast hR)
    _ ≤ 2 ^ (7 * (4 * (r * R).log2) ^ 2) := by gcongr
    _ = _ := by ring_nf

private theorem le_time {R κ C : ℕ} (hr : 1 ≤ r) (hR : 2 ≤ R) (hκ : 1 ≤ κ) : Sieve.parN r R * inputBits r κ ^ C ≤
    2 ^ ((C + 112) * (r * R).log2 ^ 2) * inputBits r κ ^ (C + 112) := by
  have bits_pos : 1 ≤ inputBits r κ := Nat.pos_of_ne_zero (by unfold inputBits; positivity)
  grw [parN_le hr hR]
  gcongr <;> omega

/-! ## The statements -/

private theorem successProb_search (A : Prog Empty Empty) {R κ e : ℕ} (goal : IntegerMatrix r → Rows r → Prop)
    (ps : List ℕ) (T : ℕ) (x : Input r R κ) : (search r R κ e goal).successProb A.withCoin ps T x =
      outputWeight A ps T ((search r R κ e goal).input x)
        fun y : MatrixInMemory (inputBits r κ ^ e) (r * r) r => goal x.G y.mat := by
  classical
  exact successProb_winScore (Inst := Input r R κ) (win := fun x y => goal x.G (read _ y)) A ps T x

/-- A goal that the program meets on the words of every valid input is met in the problem `search`. -/
private theorem solves_search {A : Prog Empty Empty} {C e bound κ : ℕ} {goal : IntegerMatrix r → Rows r → Prop}
    (hr : 1 ≤ r) (two_le : 2 ≤ bound)
    (meets : 1 ≤ κ → ∀ (G X : MatrixInMemory κ r r) (R : RatWord κ 1 1), Matrix.PosDef G.mat →
      2 ≤ R.mat 0 0 → IsShortDual G.mat X.mat (R.mat 0 0) →
      let input := toWords G ++ toWords X ++ R.words
      ∃ T : ℕ, (T : ℝ) ≤ Sieve.parN r (R.mat 0 0) * bits input ^ C ∧
        3 / 4 ≤ outputWeight A [r, κ] T input fun y : MatrixInMemory (bits input ^ e) (r * r) r => goal G.mat y.mat) :
    QuantumProgram.SolvesEveryInstance A.withCoin (search r bound κ e goal) [r, κ]
      (2 ^ ((C + 112) * (r * bound).log2 ^ 2) * inputBits r κ ^ (C + 112)) := by
  intro (x : Input r bound κ)
  obtain ⟨fitsR, fits⟩ := x.fits
  have hκ : 1 ≤ κ := by
    by_contra! zero
    obtain rfl : κ = 0 := by omega
    simp only [wordBits] at fitsR
    omega
  have readG : (spell κ x.G).mat = x.G := mat_spell hκ fun i j => (abs_lt.1 (fits i j).1).imp_left le_of_lt
  have readX : (spell κ x.X).mat = x.X := mat_spell hκ fun i j => (abs_lt.1 (fits i j).2).imp_left le_of_lt
  let R : RatWord κ 1 1 := (spell κ !![(bound : ℤ)], spell κ !![1])
  have readR : R.mat 0 0 = bound := by
    have entry {a : ℤ} (pos : 0 ≤ a) (le : a ≤ bound) : (spell κ !![a]).mat = !![a] :=
      mat_spell_of_nonneg hκ fun _ _ => by simpa using ⟨pos, le.trans_lt (mod_cast fitsR)⟩
    have num : R.1.mat = !![(bound : ℤ)] := entry (by omega) le_rfl
    have den : R.2.mat = !![1] := entry (by omega) (by omega)
    simp [RatWord.mat, num, den]
  have short : IsShortDual x.G x.X bound := ⟨x.independent, fun i => by
    rw [dualSq, quad_apply, dotProduct_mulVec]
    exact x.short i⟩
  have length : bits (toWords (spell κ x.G) ++ toWords (spell κ x.X) ++ R.words) = inputBits r κ := by
    simp only [QL.bits, RatWord.words, List.length_append, Machine.length_toWords_mat, inputBits]
    ring
  obtain ⟨T, steps, success⟩ := meets hκ (spell κ x.G) (spell κ x.X) R
    (by rw [readG]; exact posDef_map_intCast_iff.1 x.posDef) (by rw [readR]; exact_mod_cast two_le)
    (by rw [readG, readX, readR]; exact short)
  rw [length, readR] at steps
  rw [length, readG, RatWord.words, ← List.append_assoc] at success
  rw [successProb_search A goal _ _ x]
  have in_time : T ≤ _ := le_trans (mod_cast steps) (le_time (C := C) hr two_le hκ)
  exact le_trans (by norm_num) (success.trans (outputWeight_mono_time in_time _))

/-- The program that runs the circuit of Theorem 5.2 writes the vectors of norm one. -/
theorem solves_unitVectors {A : Prog Empty Empty} {C e : ℕ} (h : UnitsOnTables A C e) : ∀ r ≥ 1, ∀ R ≥ 2, ∀ κ,
    QuantumProgram.SolvesEveryInstance A.withCoin (unitVectorsFromDualVectors r R κ e) [r, κ]
      (2 ^ ((C + 112) * (r * R).log2 ^ 2) * inputBits r κ ^ (C + 112)) := by
  refine fun r hr _ two_le κ => solves_search hr two_le fun hκ G X R hG hR hX => ?_
  obtain ⟨-, T, steps, -, success⟩ := h.vectors hr hκ G X R hG hR hX
  refine ⟨T, steps, success.trans (outputWeight_mono fun y all v unit => all v ?_)⟩
  exact (bilin_map _ _ v v).trans (congrArg _ unit)

/-- The program that runs the circuit of Theorem 5.2 writes the summands. -/
theorem solves_summands {A : Prog Empty Empty} {C e : ℕ} (h : UnitsOnTables A C e) : ∀ r ≥ 1, ∀ R ≥ 2, ∀ κ,
    QuantumProgram.SolvesEveryInstance A.withCoin (summandsFromDualVectors r R κ e) [r, κ]
      (2 ^ ((C + 112) * (r * R).log2 ^ 2) * inputBits r κ ^ (C + 112)) := by
  refine fun r hr _ two_le κ => solves_search hr two_le fun hκ G X R hG hR hX => ?_
  obtain ⟨-, -, T, steps, -, -, success⟩ := h.choose_spec _ _ hr hκ G X R hG hR hX
  refine ⟨T, steps, le_trans (by norm_num) (success.trans (outputWeight_mono fun y all P => ?_))⟩
  rw [← and_assoc, isSummand_iff, ← isUnimodularSummand_iff hG, isIndecomposable_iff]
  exact all P

end QL.Minimal.IntegralLattice

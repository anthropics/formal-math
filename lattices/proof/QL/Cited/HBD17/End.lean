/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Main
public import QL.Close.Long.Hosted
import QL.Num.Logs.Basic
import QL.Data.Basic.Prefix
public import QLStatement.Cited.HBD17
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Rat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic

/-! # String isomorphism on `I × I` under `Sym(I)`, on the trusted machine -/

public section

namespace QL.Bab16

open Real

/-- The powers of `quasi (k * k)` have the form of Babai's bound. -/
private theorem quasi_pow_le {k : ℕ} (two : 2 ≤ k) (b : ℕ) :
    ((quasi (k * k) ^ b : ℕ) : ℝ) ≤ 2 ^ logb 2 k ^ (1458 * b + 6) * (k : ℝ) ^ (1458 * b + 6) := by
  have one_le : 1 ≤ logb 2 k := one_le_logb_natCast two
  have digits : (Crypto.bitLen (k * k) : ℝ) ≤ 3 * logb 2 k := by logs [Crypto.bitLen]
  have cases : logb 2 k = 1 ∨ 3 / 2 ≤ logb 2 k := by
    obtain rfl | three := two.eq_or_lt
    · simp
    · exact .inr (by logs)
  have k_eq : (k : ℝ) = 2 ^ logb 2 k := by logs
  generalize logb 2 k = x at *
  have absorb : (729 * b * x ^ 6 : ℝ) ≤ x ^ (1458 * b + 6) + 729 * b * x := by
    obtain rfl | large := cases
    · simp
    · exact le_add_of_le_of_nonneg (by logs [(729 * b).lt_two_pow_self]) (by positivity)
  have exponent : (Crypto.bitLen (k * k) ^ 6 * b : ℝ) ≤ (3 * x) ^ 6 * b := by gcongr
  rw [k_eq]
  logs [quasi]

private theorem time_le {k s β : ℕ} (two : 2 ≤ k) (side : k ≤ β) (short : s ≤ β) (e : ℕ) :
    (((quasi (k * k) * (s + 2)) ^ e : ℕ) : ℝ) ≤ 2 ^ logb 2 k ^ (1460 * e + 6) * β ^ (1460 * e + 6) := by
  have one_le : 1 ≤ logb 2 k := one_le_logb_natCast two
  have reading : s + 2 ≤ β ^ 2 := by nlinarith
  calc _ ≤ 2 ^ logb 2 k ^ (1458 * e + 6) * (k : ℝ) ^ (1458 * e + 6) * ((β ^ 2) ^ e : ℕ) := by
        rw [mul_pow, Nat.cast_mul]
        gcongr
        exact quasi_pow_le two e
    _ ≤ 2 ^ logb 2 k ^ (1460 * e + 6) * (β : ℝ) ^ (1458 * e + 6) * ((β ^ 2) ^ e : ℕ) := by
        gcongr
        exacts [one_le_two, by omega]
    _ = _ := by push_cast; ring

/-- [Bab16, Theorem 1.1.1], [HBD17, Theorem 1.1], for `I × I` under `Sym(I)`. -/
theorem exists_solvesStrings : ∃ᵈ (s : Tape.Source) (c : ℕ), Iso.SolvesStrings s.det c := by
  let ι := Σ k, Matrix (Fin k) (Fin k) ℕ × Matrix (Fin k) (Fin k) ℕ
  have input := Common.poly_untold (u := fun q : ι => quasi (q.1 * q.1)) (x := fun q => q.2)
  have course := briskCosts_graphIso (X := fun _ => noInterface) (ans := fun _ => ⊤) (ok := ⊤) (w := 0) (n := 0)
    input.fst.enum_of_matrix input.fst.rows input.snd.rows
    ((Common.pbd_untold.pow 4096).of_le fun q => by simpa using effort_le_quasi)
  obtain ⟨s, e, runs⟩ := Common.exists_untoldTime course.brisk
  refine ⟨s, 1460 * e + 6, fun k two c c' β short => ?_⟩
  obtain ⟨executes, halts⟩ := runs ⟨k, c, c'⟩
  have cells : k * k ≤ leafCount c := by simpa [Enumeration.card_fin] using card_mul_card_le c
  have long : leafCount c ≤ bitSize (c, c') := (Nat.le_add_right ..).trans (leafCount_le_length_bitsOf (c, c'))
  have time := time_le two (by nlinarith) short e
  obtain ⟨yields, answer⟩ := yields_graphIso (A := ℕ) c c'
  refine ⟨executes, (halts _ Nat.one_le_two_pow yields.sure).mono time time ?_⟩
  rintro _ rfl
  obtain ⟨nothing, apart⟩ | ⟨τ, iso, found⟩ := answer
  · exact ⟨by simp [nothing], fun _ τ iso => apart (.ofBijective τ iso.1) iso.2⟩
  · exact found ▸ ⟨fun _ same => Option.some.inj same ▸ ⟨τ.bijective, iso⟩, nofun⟩

end QL.Bab16

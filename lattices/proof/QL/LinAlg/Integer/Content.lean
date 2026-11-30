/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Vectors

/-! # The greatest common divisor of the entries of an integer vector -/

public section

namespace QL

variable {m d : ℕ} {z : Fin m → ℤ}

theorem dvd_content : d ∣ content z ↔ ∀ j, (d : ℤ) ∣ z j := by simp [content, Finset.dvd_gcd_iff, Int.natCast_dvd]

theorem content_dvd (z : Fin m → ℤ) (j) : (content z : ℤ) ∣ z j := dvd_content.1 dvd_rfl j

theorem content_eq_foldr (z : Fin m → ℤ) : content z = (List.ofFn fun j => (z j).natAbs).foldr Nat.gcd 0 := by
  have divisors (d) (l : List ℕ) : d ∣ l.foldr Nat.gcd 0 ↔ ∀ x ∈ l, d ∣ x := by
    induction l <;> simp_all [Nat.dvd_gcd_iff]
  exact Nat.dvd_left_iff_eq.1 fun d => by simp [divisors, dvd_content, Int.natCast_dvd]

theorem content_eq (z : Fin m → ℤ) : (content z : ℤ) = Finset.univ.gcd z := by
  have nonneg : 0 ≤ Finset.univ.gcd z := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  refine Int.dvd_antisymm (Int.natCast_nonneg _) nonneg (Finset.dvd_gcd fun j _ => content_dvd z j) ?_
  lift Finset.univ.gcd z to ℕ using nonneg with g hg
  exact_mod_cast dvd_content.2 fun j => hg ▸ Finset.gcd_dvd (Finset.mem_univ j)

theorem content_ne_zero (h : z ≠ 0) : content z ≠ 0 := fun e => h (funext fun j => by simpa [e] using content_dvd z j)

theorem content_mul (z : Fin m → ℤ) (c : ℕ) : content (fun j => z j * c) = content z * c := by
  simp [content, Int.natAbs_mul, Finset.gcd_mul_right]

theorem content_smul_primPart (z : Fin m → ℤ) : content z • primPart z = z :=
  funext fun i => Int.mul_ediv_cancel' (content_dvd z i)

theorem content_primPart (h : z ≠ 0) : content (primPart z) = 1 := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (content_ne_zero h)) ?_
  rw [← content_mul, one_mul]
  simp only [primPart, Int.ediv_mul_cancel (content_dvd z _)]

end QL

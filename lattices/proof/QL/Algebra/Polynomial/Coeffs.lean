/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.List.GetD

/-! # Lists of coefficients -/

public section

namespace Polynomial

variable {R : Type} [Semiring R] {n : ℕ}

theorem getD_coeffs (p : R[X]) (k : ℕ) :
    ((List.range (p.natDegree + 1)).map p.coeff).getD k 0 = p.coeff k := by
  rcases lt_or_ge p.natDegree k with h | h
  · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt h]
  · rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le h)]; simp

open Classical in
/-- The degree is read off a list of coefficients that is too long by counting the zeros at its end. -/
theorem findIdx_reverse {p : R[X]} (h : p.natDegree < n) :
    n - 1 - ((List.range n).map p.coeff).reverse.findIdx (· ≠ 0) = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | ne
  · rw [List.findIdx_eq_length.2 (by simp +contextual [eq_comm])]; simp
  rw [(List.findIdx_eq (i := n - 1 - p.natDegree) (by simp; omega)).2 ⟨?_, fun j hj => ?_⟩]
  · omega
  · simpa [show n - 1 - (n - 1 - p.natDegree) = p.natDegree by omega] using ne
  · simpa using coeff_eq_zero_of_natDegree_lt (by omega)

end Polynomial

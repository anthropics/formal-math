/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import QL.Tactic.Small
import Mathlib.Tactic.Positivity
import QL.Comb.Sequence

/-! # Grids of guesses

A geometric or arithmetic sequence that starts on one side of a number `x` and ends on the other side has a term
within one step of `x`: the lemma behind every guess of an unknown length, rate or probability. -/

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {c h x y R : K} {N : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The relations `r` and `s` are `≤` or `<`, not both `<`. -/
private theorem exists_div_pow {r s : K → K → Prop} (scale : ∀ y, s (y / c) x → s y (c * x))
    (total : ∀ y, ¬s y x → r x y) (first : r x R) (last : s (R / c ^ (N + 1)) x) :
    ∃ j ≤ N, r x (R / c ^ j) ∧ s (R / c ^ j) (c * x) := by
  obtain ⟨j, le, above, below⟩ := Nat.exists_le_and_of_step (p := fun j => s (R / c ^ (j + 1)) x)
    (q := fun j => r x (R / c ^ j)) last (by simpa) fun _ _ => total _
  exact ⟨j, le, below, scale _ (by rwa [div_div, ← pow_succ])⟩

/-- One of the numbers `R / c^j` lies in `[x, c x)`. -/
theorem exists_div_pow_mem_Ico (hc : 0 < c) (first : x ≤ R) (last : R < c ^ (N + 1) * x) :
    ∃ j ≤ N, x ≤ R / c ^ j ∧ R / c ^ j < c * x :=
  exists_div_pow (fun _ => (div_lt_iff₀' hc).1) (fun _ => not_lt.1) first ((div_lt_iff₀' (by positivity)).2 last)

/-- One of the numbers `R / c^j` lies in `(x, c x]`. -/
theorem exists_div_pow_mem_Ioc (hc : 0 < c) (first : x < R) (last : R ≤ c ^ (N + 1) * x) :
    ∃ j ≤ N, x < R / c ^ j ∧ R / c ^ j ≤ c * x :=
  exists_div_pow (fun _ => (div_le_iff₀' hc).1) (fun _ => not_le.1) first ((div_le_iff₀' (by positivity)).2 last)

/-- One of the numbers `R / c^j` lies in `[x, c x]`. -/
theorem exists_div_pow_mem_Icc (hc : 0 < c) (first : x ≤ R) (last : R ≤ c ^ (N + 1) * x) :
    ∃ j ≤ N, x ≤ R / c ^ j ∧ R / c ^ j ≤ c * x :=
  exists_div_pow (fun _ => (div_le_iff₀' hc).1) (fun _ => le_of_not_ge) first ((div_le_iff₀' (by positivity)).2 last)

/-- One of the numbers `j h` lies in `(y - h, y]`. -/
theorem exists_mul_le_lt [FloorSemiring K] (hh : 0 < h) (first : 0 ≤ y) (last : y < (N + 1) * h) :
    ∃ j ≤ N, j * h ≤ y ∧ y < (j + 1) * h := by
  have nonneg : 0 ≤ y / h := by positivity
  refine ⟨⌊y / h⌋₊, Nat.le_of_lt_succ ((Nat.floor_lt nonneg).2 ?_), (le_div_iff₀ hh).1 (Nat.floor_le nonneg),
    (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)⟩
  exact_mod_cast (div_lt_iff₀ hh).2 last

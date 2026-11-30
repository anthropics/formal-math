/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import QL.Tactic.Small

/-! # Initial segments of `Fin k` and their images -/

public section

namespace Fin

open Set

variable {α : Type*} {k r : ℕ}

theorem setOfPred_val_lt_succ (i : Fin k) : {j : Fin k | j.1 < i + 1} = Iic i := Set.ext fun _ => Nat.lt_succ_iff

theorem setOfPred_val_lt_of_le (h : k ≤ r) : {j : Fin k | j.1 < r} = univ := eq_univ_of_forall fun j => j.2.trans_le h

theorem filter_val_lt (i : Fin k) : ({j | j.1 < i} : Finset (Fin k)) = Finset.Iio i := by
  ext
  simp

theorem filter_val_lt_succ (i : Fin k) : ({j | j.1 < i + 1} : Finset (Fin k)) = Finset.Iic i := by
  ext
  simp [Nat.lt_succ_iff]

theorem range_comp_castLE (b : Fin k → α) (h : r ≤ k) : range (b ∘ castLE h) = b '' {j | j.1 < r} := by
  rw [range_comp, range_castLE]

theorem image_Iio_last (b : Fin (k + 1) → α) : b '' Iio (last k) = range (b ∘ castLE k.le_succ) :=
  (range_comp_castLE b _).symm

theorem range_eq_insert_last (b : Fin (k + 1) → α) : range b = insert (b (last k)) (b '' Iio (last k)) := by
  rw [← image_insert_eq, Iio_insert, ← top_eq_last, Iic_top, image_univ]

end Fin

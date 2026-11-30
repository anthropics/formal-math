/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Compare.Alike
import QL.Text.Alg.Loops.Intervals

/-! # Loops with a counter, as loops over lists -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {σ ρ : Type} {ans : AllowedAnswers S} {n : ℕ} {s : σ}

namespace Same

theorem times {f : ℕ → σ → Alg S σ} : Same ans (times n s f) (forEach (List.range n) s f) := by
  refine (loop_id (s := (0, s)) (fun p : ℕ × σ => ((List.range n).drop p.1, p.2)) fun p _ => ?_).symm
  split_ifs with h
  · rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_range]
    exact fun _ _ _ _ _ _ _ => rfl
  · rw [List.drop_eq_nil_of_le (by simpa using h)]
    exact fun _ _ _ _ _ _ _ => rfl

theorem timesUntil {f : ℕ → σ → Alg S (σ ⊕ ρ)} : Same ans (timesUntil n s f) (forEachUntil (List.range n) s f) := by
  refine (loop_id (s := (0, s)) (fun p : ℕ × σ => ((List.range n).drop p.1, p.2)) fun p _ => ?_).symm
  split_ifs with h
  · rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_range]
    exact (refl.bind (by rintro (_ | _) _ <;> exact pure_bind.symm)).trans assoc.symm
  · rw [List.drop_eq_nil_of_le (by simpa using h)]
    exact fun _ _ _ _ _ _ _ => rfl

end Same

end QL.Alg

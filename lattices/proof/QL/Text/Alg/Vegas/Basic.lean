/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Runs.History
public import QLStatement.Base.Tie.Run.Composition

/-! # Las Vegas algorithms -/

public section

open scoped ENNReal

open Filter

namespace QL.Counting

open Alg

variable {S S' : Interface} {α ι : Type}

theorem cost_mono {p : S.Query → ℕ} {h k : History S} : h <:+ k → cost p h ≤ cost p k := by
  rintro ⟨l, rfl⟩; simp [cost]

theorem calls_mono [DecidableEq ι] {kind : S'.Query → ι} {i} {h k : History (S ⊞ S')} :
    h <:+ k → calls kind i h ≤ calls kind i k := by
  rintro ⟨l, rfl⟩
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨_ | _, _⟩ := e; exacts [ih, ih.trans (Nat.le_add_right ..)]

/-- PAPER. P01 Section 23.2, second sentence: a correct answer exists if a Las Vegas algorithm solves the problem and an
oracle with laws in `L` (in the paper, a Gaussian sampling oracle) exists. -/
theorem LasVegas.exists_good {ans : AllowedAnswers S} {L : Laws S} {p} {t : Alg S α} {good T}
    (h : LasVegas ans L p t good T) (hL : ∀ q, L q ⊆ Laws.on ans q) (ne : ∀ q, (L q).Nonempty) : ∃ a, good a := by
  obtain ⟨n, hn⟩ := ((h.stop (fun _ q => (ne q).some) (fun _ q => (ne q).some_mem) [] 0).eventually
    (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨x, hx, e⟩ := Set.not_subset.1 (mt (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 hn.ne)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 e
  exact ⟨a, h.out _ (fun _ q => hL q (ne q).some_mem) n _ _ x a hx ha⟩

theorem cast_cost (p : S.Query → ℕ) (k : History S) : (cost p k : ℝ≥0∞) = (k.map fun e => (p e.1 : ℝ≥0∞)).sum := by
  simp [cost, Function.comp_def]

theorem cast_steps (p : S.Query → ℕ) (x : Run S α) : (steps p x : ℝ≥0∞) = x.cost (p ·) 1 0 := by
  obtain ⟨_ | _, _, _⟩ := x <;> simp [steps, cast_cost, Run.cost]

/-- Markov's inequality: finitely many steps in expectation give termination with probability one. -/
theorem tendsto_stopped {t : Alg S α} {O : S.Oracle} {p h r} {T : ℝ≥0∞} (hT : T ≠ ⊤)
    (le : ∀ n, ∑' x, t.run O n h r x * steps p x ≤ T) :
    Tendsto (fun n => (t.run O n h r).toOuterMeasure {x | x.out = none}) atTop (nhds 0) :=
  Alg.tendsto_stopped hT fun n =>
    le_trans (by simpa only [mul_one, cast_steps] using stopped_mul_le_cost (p ·) 1) (le n)

/-- P01 Definition 9.7, Convention 17.8: `Sure` and a finite bound `wp` make a Las Vegas algorithm, for oracles with
history; the answers of a rank-two oracle belong to the history. -/
theorem LasVegas.of_wp {ans : AllowedAnswers S} {L : Laws S} {p : S.Query → ℕ} {t : Alg S α} {good T}
    (h : t.Sure ans good) (hT : t.wp (L.fn (p ·)) 1 0 ≤ T) (fin : T ≠ ⊤) : LasVegas ans L p t good T :=
  have bound O hO n k r : ∑' x, t.run O n k r x * Counting.steps p x ≤ cost p k + r + T := by
    simpa [cast_steps, cast_cost] using (expectation_le_wp (n := n) (h := k) (r := r) hO _ 1 0).trans
      (add_le_add_right hT _)
  ⟨fun _ hO _ _ _ _ a hx e => h a ((out_of_run hO hx e).mono fun _ _ ⟨_, hμ, ha⟩ => hμ _ ha),
    fun O hO k r => tendsto_stopped (by finiteness) fun n => bound O hO n k r, bound⟩

end QL.Counting

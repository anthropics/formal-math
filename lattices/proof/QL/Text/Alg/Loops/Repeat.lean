/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Repeating
public import QL.Text.Alg.Loops.Counter
public import QL.Text.Alg.Loops.Attempts
import QL.Text.Alg.Loops.Trials
import QL.Num.Special.Exp
import QL.Prob.Tail.Fractions
import QL.Prob.Pmf.Bits
import QL.Comb.List.Fold

/-! # Repetition: counts, majority, best of `k`

The bounds hold for all oracles with laws in `L`, whether they keep a state or not. -/

public section

open scoped ENNReal
open Real

namespace QL.Alg

variable {S : Interface} {α β : Type}
  {L : Laws S} {ans : AllowedAnswers S} {k : ℕ} {f : ℕ → Alg S α} {δ : ℝ} {ok : S.Query → Prop}

/-! ## Counts -/

/-- All runs fail. -/
theorem prob_collect_forall {P : α → Prop} {x : ℝ≥0∞} (h : ∀ c < k, (f c).prob L P ≤ x) :
    ((collect k f).prob L fun l => ∀ y ∈ l, P y) ≤ x ^ k := by
  refine (wp_collect (L.good 0) _).trans_le
    ((prob_forEach_le_pow (r := x) ⊤ (fun l => ∀ y ∈ l, P y) trivial ?_ ?_).trans_eq (by simp))
  · rintro _ _ _ l - - _ ⟨y, -, rfl⟩
    exact ⟨trivial, fun all y hy => all y (by simp [hy])⟩
  · rintro u c v l e - -
    exact (prob_mono (t := f c) fun y _ all => all y (by simp)).trans (h c (List.mem_range.1 (by simp [e])))

/-! ## Majority -/

/-- If each run fails a test with conditional probability at most `1/2 - δ`, more than half of the runs pass it
(Hoeffding's inequality). -/
theorem prob_minority {q : α → Bool} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (h : ∀ c < k, (f c).prob L (q · = false) ≤ .ofReal (1 / 2 - δ)) :
    ((collect k f).prob L fun l => 2 * l.countP q ≤ k) ≤ .ofReal (exp (-2 * δ ^ 2 * k)) := by
  have mem : 1 / 2 + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have lower : IsLowerSet {j : ℕ | 2 * j ≤ k} := fun _ _ le => le_trans (Nat.mul_le_mul_left 2 le)
  refine (wp_collect (L.good 0) _).trans_le (((upper_laws L).pr_forEach_le_successes (I := ⊤) (len := List.countP q)
    lower mem ?_ (fun c hc l _ _ => ?_) trivial).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro _ - l - _ ⟨y, -, rfl⟩
    exact ⟨trivial, by simp⟩
  · exact (prob_mono (t := f c) fun y _ => by simp).trans ((h c (List.mem_range.1 hc)).trans_eq (by ring_nf))
  · have fails : (PMF.bernoulliReal (1 / 2 + δ)).prob {b | ¬b} ≤ 1 / 2 - δ :=
      (PMF.pr_compl _ {true}).trans_le (by rw [PMF.pr_bernoulliReal mem]; linarith)
    simpa [PMF.successes_eq, PMF.pr_map, Set.preimage, Bool.toNat, Finset.sum_boole] using
      PMF.pr_pi_minority (fun _ : Fin k => PMF.bernoulliReal (1 / 2 + δ)) hδ fun _ => fails

section
variable {t : Alg S (Option Bool)} {v : Bool}

/-- Majority for a problem with answers yes and no. -/
theorem prob_majority_sol {sol : Bool → Prop} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (h : (t.prob L fun o => ¬∃ y ∈ o, sol y) ≤ .ofReal (1 / 2 - δ)) :
    ((majority k t).prob L fun o => ¬∃ y ∈ o, sol y) ≤ .ofReal (exp (-2 * δ ^ 2 * k)) := by
  classical
  refine le_trans (prob_mono (t := collect k fun _ => t.bind fun o => pure (o == some true)) fun l o e => ?_)
    (prob_minority (q := fun b => sol b) hδ hδ' fun _ _ =>
      le_trans (prob_mono (t := t) (by rintro (_ | _ | _) <;> simp)) h)
  have total : k = l.countP (· == true) + l.countP (¬· == true) := length_collect o ▸ List.length_eq_countP_add_countP _
  by_cases c : k < 2 * l.count true <;> simp only [c] at e <;> unfold List.count at c
  · have right : l.countP (sol ·) ≤ l.countP (¬· == true) := List.countP_mono_left (by simp_all)
    omega
  · have right : l.countP (sol ·) ≤ l.countP (· == true) := List.countP_mono_left (by simp_all)
    omega

theorem prob_majority_third (h : t.prob L (· ≠ some v) ≤ .ofReal (1 / 3)) :
    (majority k t).prob L (· ≠ some v) ≤ .ofReal (exp (-k / 18)) := by
  have third : (t.prob L fun o => ¬∃ y ∈ o, y = v) ≤ .ofReal (1 / 2 - 1 / 6) := by
    simpa [eq_comm] using h.trans_eq (by norm_num)
  have amplified := prob_majority_sol (k := k) (by norm_num) (by norm_num) third
  simpa [eq_comm] using amplified.trans_eq (by ring_nf)

end

section
variable {t : Alg S (Option α)} {test : α → Bool} {P : α → Prop} {x : ℝ≥0∞}

theorem out_of_mem_collect {t : Alg S α} {l y} (h : (collect k fun _ => t).Out ans l) (hy : y ∈ l) : t.Out ans y :=
  (mem_collect h hy).elim fun _ => And.right

/-! ## Search problems whose solutions are tested or compared -/

theorem out_firstGood {y} (h : (firstGood k test t).Out ans (some y)) : t.Out ans (some y) ∧ test y := by
  obtain ⟨_ | a, o, e⟩ := out_tries h
  · cases e
  · cases c : test a <;> simp_all

theorem prob_firstGood (h : (t.prob L fun o => ¬∃ y ∈ o, test y) ≤ x) :
    (firstGood k test t).prob L (· = none) ≤ x ^ k := by
  refine prob_tries (le_trans (prob_mono (t := t) ?_) h)
  rintro (_ | a) -
  · simp
  · cases c : test a <;> simp [c]

/-- If the outputs that pass the test are good. -/
theorem prob_firstGood_good (hP : ∀ y, t.Out L.ans (some y) → test y → P y)
    (h : (t.prob L fun o => ¬∃ y ∈ o, test y) ≤ x) : ((firstGood k test t).prob L fun o => ¬∃ y ∈ o, P y) ≤ x ^ k := by
  refine (prob_mono ?_).trans (prob_firstGood h)
  rintro (_ | y) o bad
  exacts [rfl, (bad ⟨y, rfl, hP y (out_firstGood o).1 (out_firstGood o).2⟩).elim]

variable [LinearOrder β] {cost : α → β}

theorem out_best {y} (h : (best k test cost t).Out ans (some y)) : t.Out ans (some y) ∧ test y := by
  obtain ⟨l, o, e⟩ := h
  have mem : some y ∈ l ∧ test y := by simpa using List.argmin_mem e.symm
  exact ⟨out_of_mem_collect o mem.1, mem.2⟩

/-- Good outputs pass the test, and what passes the test and costs no more than a good output is good. -/
theorem prob_best (hP : ∀ y, t.Out L.ans (some y) → P y → test y)
    (hc : ∀ y y', t.Out L.ans (some y) → t.Out L.ans (some y') → P y → test y' → cost y' ≤ cost y → P y')
    (h : (t.prob L fun o => ¬∃ y ∈ o, P y) ≤ x) : ((best k test cost t).prob L fun o => ¬∃ y ∈ o, P y) ≤ x ^ k := by
  refine le_trans (prob_mono (t := collect k fun _ => t) fun l o e => ?_) (prob_collect_forall fun _ _ => h)
  rintro _ hy ⟨y, rfl, g⟩
  have m : y ∈ (l.filterMap id).filter test := by simpa using ⟨hy, hP y (out_of_mem_collect o hy) g⟩
  obtain ⟨y', -, e', least⟩ := List.exists_argmin cost (List.ne_nil_of_mem m)
  obtain ⟨out, pass⟩ := out_best (show (best k test cost t).Out L.ans _ from ⟨l, o, e'.symm⟩)
  exact e ⟨y', e', hc y y' (out_of_mem_collect o hy) out g pass (least y m)⟩

theorem Asks.best (h : t.Asks ans ok) : (best k test cost t).Asks ans ok :=
  (Asks.collect fun _ _ => h).bind fun _ _ => .pure

end

end QL.Alg

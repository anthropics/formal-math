/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Average
public import QL.Machine.Value.Law

/-! # A program that terminates with probability one: the mean over all times bounds the value on any fuel -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree Filter
open Prog (Store Control)
open scoped ENNReal Topology

variable {Ω : Type} {ar : Arity Ω Empty} {P : Prog Ω Empty} {ps : List ℕ} {input : List Word} {N : ℝ≥0∞}

variable {g : ℕ → Transcript ar → ℝ≥0∞} (grows : ∀ ⦃k k' x y⦄, k ≤ k' → x <:+ y → g k x ≤ g k' y)
include grows

/-- More fuel, more steps and more exchanges. -/
private theorem val_fuel_mono {K : OracleLaw ar} {n j : ℕ} {c : Control Ω Empty Unit} {μ} :
    val (drawn K) (ptree ar.qsig 0 n c) (fun l ν => g l.2.steps ν.1) μ ≤
      val (drawn K) (ptree ar.qsig 0 (n + j) c) (fun l ν => g l.2.steps ν.1) μ := by
  simp only [ptree, Control.cut_add, val_map, val_bind]
  refine val_mono good_drawn (fun _ l _ μ => le_trans ?_ ((val_drawn_mono_along (t := ptree ar.qsig 0 j l.1)
    (f := fun _ _ => g l.2.steps μ.1 * 1) (g := fun b ν => g (l.2.steps + b.2.steps) ν.1)
    fun _ _ _ _ => (mul_one _).trans_le (grows le_self_add (List.suffix_append ..))).trans_eq (congrFun (val_map ..)
      μ))) μ
  rw [averages_drawn.val_mul, ptree, val_drawn_one (all_map.2 Control.total_cut), mul_one]
  exact le_rfl

/-- If the program terminates with probability one, a quantity that grows with the steps and the exchanges is bounded on
any fuel as on the runs that halt; the prices of the calls count as steps. -/
theorem val_le_of_cost [DecidableEq Ω] {K : OracleLaw ar} (hP : P.classical) (ends : K.Terminates P ps input)
    (h : ∀ T, (K.mean (m := 0) P ps T input fun r => g r.cost r.side) ≤ N) (n : ℕ) :
    val (logged K) (cutRun ar P ps 0 n input) (fun l x => g (l.2.steps + price x) x) [] ≤ N := by
  have dearer {x y : Transcript ar} (later : x <:+ y) : price x ≤ price y := by
    obtain ⟨z, rfl⟩ := later
    simp [price]
  have cut (z : ℕ) : val (drawn K) (cutRun ar P ps 0 n input)
      (fun l ν => min (z : ℝ≥0∞) (g (l.2.steps + price ν.1) ν.1)) (Seen.start ar 0) ≤ N := by
    have limit : Tendsto (fun T => N + z * (1 - K.prob (m := 0) P ps T input ⊤)) atTop (𝓝 (N + z * (1 - 1))) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.sub tendsto_const_nhds ends (.inl ENNReal.one_ne_top)) (.inr (by simp)))
    rw [tsub_self, mul_zero, add_zero] at limit
    refine ge_of_tendsto limit ((eventually_ge_atTop n).mono fun T hT => ?_)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hT
    let timely (f : ℕ → Transcript ar → ℝ≥0∞) (l : Option Store × Cost) (μ : Seen ar) : ℝ≥0∞ := l.1.elim 0 fun _ =>
      if startCost(P, ps) + l.2.steps + price μ.1 ≤ n + j then
        f (startCost(P, ps) + l.2.steps + price μ.1) μ.1 else 0
    let late (l : Option Store × Cost) (μ : Seen ar) : ℝ≥0∞ := 1 - timely 1 l μ
    have one (l μ) : timely 1 l μ ≤ 1 := by
      obtain ⟨_ | _, _⟩ := l <;> simp only [timely, Option.elim]
      exacts [zero_le, by split <;> simp]
    have halts : K.prob (m := 0) P ps (n + j) input ⊤ = val (drawn K) (cutRun ar P ps 0 (n + j) input) (timely 1)
        (Seen.start ar 0) :=
      Eq.trans (by simp [OracleLaw.prob, OracleLaw.mean_eq_avg hP]) (avg_eq_val_cutRun (m := 0) fun _ _ _ _ => 1)
    have rest : val (drawn K) (cutRun ar P ps 0 (n + j) input) late (Seen.start ar 0) ≤
        1 - K.prob (m := 0) P ps (n + j) input ⊤ := by
      refine ENNReal.le_sub_of_add_le_right (prob_le_one.trans_lt ENNReal.one_lt_top).ne ?_
      rw [halts, ← averages_drawn.val_add]
      exact averages_drawn.val_le_const fun _ l _ μ => (tsub_add_cancel_of_le (one l μ)).le
    calc _ ≤ val (drawn K) (cutRun ar P ps 0 (n + j) input)
          (fun l ν => min (z : ℝ≥0∞) (g (l.2.steps + price ν.1) ν.1)) (Seen.start ar 0) := by
          exact val_fuel_mono (g := fun k x => min (z : ℝ≥0∞) (g (k + price x) x))
            fun _ _ _ _ le later => min_le_min_left _ (grows (add_le_add le (dearer later)) later)
      _ ≤ val (drawn K) (cutRun ar P ps 0 (n + j) input) (fun l μ => timely g l μ + z * late l μ)
          (Seen.start ar 0) := by
          refine val_mono good_drawn (fun _ ⟨o, κ⟩ _ μ => ?_) _
          cases o <;> simp only [late, timely, Option.elim]
          · simp
          · split
            · exact le_add_right ((min_le_right ..).trans (grows (by omega) List.suffix_rfl))
            · simp
      _ ≤ _ := by
          rw [averages_drawn.val_add, averages_drawn.val_mul]
          exact add_le_add ((avg_eq_val_cutRun (m := 0) fun _ k _ x => g k x).ge.trans
            ((OracleLaw.mean_eq_avg hP).ge.trans (h _))) (mul_le_mul_right rest _)
  refine (worth_eq_val_logged (classical_cutRun hP) _ [] (Quantum.Ket.zero 0)).ge.trans
    (le_trans (le_of_eq ?_) (iSup_le cut))
  rw [← averages_drawn.val_iSup (f := fun z (l : Option Store × Cost) ν =>
    min (z : ℝ≥0∞) (g (l.2.steps + price ν.1) ν.1))
    fun _ _ le _ _ => min_le_min_right _ (Nat.cast_le.2 le)]
  refine congrArg (val _ _ · _) (funext₂ fun l ν => ?_)
  simp only [iSup_apply]
  rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]

theorem val_le_of_mean [DecidableEq Ω] {K : OracleLaw ar} (hP : P.classical) (ends : K.Terminates P ps input)
    (h : ∀ T, (K.mean (m := 0) P ps T input fun r => g r.cost r.side) ≤ N) (n : ℕ) :
    val (logged K) (cutRun ar P ps 0 n input) (fun l => g l.2.steps) [] ≤ N :=
  (val_mono (good_logged K) (fun _ _ _ _ => grows le_self_add List.suffix_rfl) _).trans
    (val_le_of_cost grows hP ends h n)

end QL.Tape

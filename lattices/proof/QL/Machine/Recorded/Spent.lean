/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Stopped
import QL.Machine.Runs.Markov
import QL.Machine.Recorded.StoppedLaw

/-! # A program that shares one count of steps with the answers to its calls: what is spent -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto ITree Prog Alg Tape

variable {Ω : Type} {ar : Arity Ω Empty}

/-- The steps that are spent of `N`, each at the price `σ`, and `f` at the output; «failure» spends `N + 1` steps. -/
@[expose] noncomputable def spent {α : Type} (σ : ℝ≥0∞) (N : ℕ) (f : α → ℝ≥0∞) (o : Option (α × ℕ)) : ℝ≥0∞ :=
  o.elim (σ * (N + 1)) fun r => σ * (N - r.2 : ℕ) + f r.1

/-- The steps that an answer has taken, each at the price `σ`, and `g` at the answer; an execution that is stopped
takes more than the steps that are `left`. -/
@[expose] noncomputable def taken {α : Type} (σ : ℝ≥0∞) (left : ℕ) (g : α → ℝ≥0∞) (o : Option (α × ℕ)) : ℝ≥0∞ :=
  o.elim (σ * (left + 1)) fun a => σ * a.2 + g a.1

variable [DecidableEq Ω] {P : Prog Ω Empty} {ps : List ℕ} {input : List Word}

/-- The text and what is told are among the steps of every run. -/
theorem told_le {K : OracleLaw ar} {n : ℕ} (vegas : K.LasVegas P ps input n) : startCost(P, ps) ≤ n := by
  by_contra! late
  obtain ⟨hP, one⟩ := vegas.one_le n 0
  rw [mean_eq_stopped hP fun _ _ => 1, stopped, ite_eq_left late, mute_abort] at one
  have never : (n : ℝ≥0∞) / (n + 1) < 1 :=
    ENNReal.div_lt_of_lt_mul (by simpa using ENNReal.lt_add_right (by simp) one_ne_zero)
  exact never.not_ge (by simpa [lawOf] using one)

end QL.Machine

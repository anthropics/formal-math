/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance

/-! TRUSTED; no machine here. Texts as Las Vegas algorithms whose steps are the calls and the rounds of loops. An
algorithm of any machine is such a text: a loop that makes one step in each round. Expectations are those of `Alg.run`,
which stops when a loop has made `n` rounds; the bounds hold for all `n`. Nothing is said if some query has no law. -/

public section

open scoped ENNReal
open Filter

namespace QL.Counting

variable {S S' : Interface} {α ι : Type}

/-- The steps that the calls of the history `h` count for: `p q` for the call `q` (`p = 1` in paper 1,
Definition 9.7). -/
@[expose] def cost (p : S.Query → ℕ) (h : History S) : ℕ := (h.map fun e => p e.1).sum

/-- The number of steps up to the end `x`: the calls and the rounds of loops. It is `Run.cost p 1 0`, as a
whole number, since Definition 9.7 counts steps. -/
@[expose] def steps (p : S.Query → ℕ) (x : Run S α) : ℕ := cost p x.history + x.rounds

/-- `t` solves the problem `good` in an expected number of at most `T` steps (paper 1, Definition 9.7). -/
structure LasVegas (ans : AllowedAnswers S) (L : Laws S) (p : S.Query → ℕ) (t : Alg S α) (good : α → Prop) (T : ℝ≥0∞) :
    Prop where
  /-- Every output is correct, for all oracles with answers in `ans`. -/
  out : ∀ O : S.Oracle, (∀ h q, O h q ∈ Laws.on ans q) → ∀ n h r x a, t.run O n h r x ≠ 0 → x.out = some a → good a
  /-- For the oracles with laws in `L`, after every history, `t` terminates with probability one … -/
  stop : ∀ O : S.Oracle, (∀ h q, O h q ∈ L q) → ∀ h r,
    Tendsto (fun n => (t.run O n h r).toOuterMeasure {x | x.out = none}) atTop (nhds 0)
  /-- … and the expected number of steps is at most `T`. -/
  steps : ∀ O : S.Oracle, (∀ h q, O h q ∈ L q) → ∀ n h r, ∑' x, t.run O n h r x * steps p x ≤ cost p h + r + T

/-- The number of calls to `S'` of the kind `i` in a history. -/
@[expose] def calls [DecidableEq ι] (kind : S'.Query → ι) (i : ι) : History (S ⊞ S') → ℕ
  | [] => 0
  | ⟨.inl _, _⟩ :: h => calls kind i h
  | ⟨.inr q, _⟩ :: h => calls kind i h + if kind q = i then 1 else 0

end QL.Counting

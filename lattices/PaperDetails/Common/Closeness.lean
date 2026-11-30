/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Parties
public import PaperDetails.Common.Laws

/-! A party that acts like another, up to an error. The full statements on reductions use this notion. -/

@[expose] public section

namespace QL.Cryptography.Process

variable {S : Interface} {α σ : Type}

/-- In the execution against `h` from the state `s` on, all answers lie in `ans`. -/
def Within (ans : AllowedAnswers S) (h : ∀ q, σ → PMF (S.Answer q × σ)) : Process S α → σ → Prop
  | ret _, _ => True
  | ask q k, s => ∀ r ∈ (h q s).support, ans q r.1 ∧ (k r.1).Within ans h r.2
  | draw μ k, s => ∀ b ∈ μ.support, (k b).Within ans h s

/-- After the exchanges `l` (the earliest first), with answers in `ans`, the party may put the query or return the
output `x`. -/
def Next (ans : AllowedAnswers S) : Process S α → History S → S.Query ⊕ α → Prop
  | ret a, l, x => l = [] ∧ x = .inr a
  | ask q k, l, x => l = [] ∧ x = .inl q ∨ ∃ a l', ans q a ∧ l = ⟨q, a⟩ :: l' ∧ (k a).Next ans l' x
  | draw μ k, l, x => ∃ b ∈ μ.support, (k b).Next ans l x

/-- As long as the answers lie in `ans`, the party `u` does only what `t` may do after the same exchanges, and its
executions are within `ε` of those of `t`. Only challengers whose answers to `t` all lie in `ans` count; there is
none if `t` may begin with a query that has no answer in `ans`, or if some query has no possible answer. -/
structure Near (ans : AllowedAnswers S) (ε : ℝ) (u t : Process S α) : Prop where
  next : ∀ l x, u.Next ans l x → t.Next ans l x
  tv_le : ∀ (σ : Type) (h : ∀ q, σ → PMF (S.Answer q × σ)) (s : σ),
    t.Within ans h s → (u.run h s).totalVariation (t.run h s) ≤ ε

end QL.Cryptography.Process

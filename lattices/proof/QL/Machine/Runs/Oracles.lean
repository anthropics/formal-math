/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Calls
public import PaperDefs.Common.Programs
public import Crypto.Machine.Exec

/-! # Branches of a computation when the oracle is changed -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree

variable {Ω α : Type} {ar : Arity Ω Empty} {t : Comp ar.qsig α}

private theorem branches_congr {O O' : Crypto.Oracle ar} (ht : t.Classical) {R B x}
    (same : ∀ o y q, x.length ≤ y.length → O o y q = O' o y q) : branches O R t B x = branches O' R t B x := by
  induction t, ht using Classical.effect_induction generalizing x with
  | done | abort => rfl
  | call o q k _ ih =>
    simp only [branches, same o x q le_rfl]
    exact ih _ fun o y q le => same o y q (Nat.le_of_succ_le le)

/-- A branch after the answer `a` is a branch for an oracle that gives this answer. -/
theorem exists_mem_branches_call {O : Crypto.Oracle ar} {o q a} {k : _ → Comp ar.qsig α}
    (ht : (k a).Classical) {R B x b} (hb : b ∈ branches O R (k a) B (⟨o, q, a⟩ :: x)) :
    ∃ O' : Crypto.Oracle ar, b ∈ branches O' R (.ask (.call o) q k) B x ∧ ∀ ans : AllowedAnswers (callSig ar.qsig),
      ans ⟨o, q⟩ a → ∀ o' y q', ans ⟨o', q'⟩ (O o' y q') → ans ⟨o', q'⟩ (O' o' y q') := by
  classical
  let answer := Function.update (fun q' : (callSig ar.qsig).Query => O q'.1 x q'.2) ⟨o, q⟩ a
  let O' : Crypto.Oracle ar := fun o' y q' => if y = x then answer ⟨o', q'⟩ else O o' y q'
  have here : O' o x q = a := by simp [O', answer]
  refine ⟨O', ?_, fun ans ha o' y q' old => ?_⟩
  · simp only [branches, here]
    rwa [branches_congr (O' := O) ht fun _ y _ le => ite_eq_right (by rintro rfl; simp at le)]
  by_cases now : y = x
  · subst now
    by_cases e : (⟨o', q'⟩ : (callSig ar.qsig).Query) = ⟨o, q⟩
    · cases e
      rwa [here]
    · simpa only [O', answer, Function.update_of_ne e, ite_self] using old
  · simpa only [O', ite_eq_right now] using old

end QL.Tape

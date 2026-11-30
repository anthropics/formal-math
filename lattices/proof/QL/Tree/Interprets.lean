/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Host

/-! # Programs that run a configuration of the machine step by step -/

public section

namespace QL

open QL.BinaryTree

/-- The program `I` runs a value `v` and a stack of the machine beside a state `x`, in at most `s` steps for each step;
`rest` and `hand` speak of the steps after the first. At an instruction `c` above the stack `l` with `trap c ≠ nil`, the
tree `go x v c` is a program and its argument, and `back x v c l r` is the next state, value and stack if the program
returns `r`. The output is `out x v`. -/
structure Interprets (trap : BinaryTree → BinaryTree) (go : (x v c : BinaryTree) → BinaryTree)
    (back : (x v c l r : BinaryTree) → BinaryTree) (out : (x v : BinaryTree) → BinaryTree) (I : BinaryTree) (s : ℕ) :
    Prop where
  plain : I.Own ∧ I.Quiet
  pos : 0 < s
  rest : ∀ x v c l k, c.Goes → trap c = nil → Steps (s - 1) (next (x ⫶ v ⫶ c ⫶ l) I k).1 (next (x ⫶ v ⫶ c ⫶ l) I k).2
    (x ⫶ (next v c l).1 ⫶ (next v c l).2) (I ⫶ k)
  halt : ∀ x v k, Steps s (x ⫶ v ⫶ nil) (I ⫶ k) (out x v) k
  stop : ∀ x v l k, Steps s (x ⫶ v ⫶ stopC ⫶ l) (I ⫶ k) (out x v) k
  hand : ∀ x v c l k, c.Goes → trap c ≠ nil → ∃ R,
    Steps (s - 1) (next (x ⫶ v ⫶ c ⫶ l) I k).1 (next (x ⫶ v ⫶ c ⫶ l) I k).2 (go x v c).tl ((go x v c).hd ⫶ R) ∧
      ∀ r, Steps s r R (back x v c l r) (I ⫶ k)

namespace Interprets

variable {trap go back out} {I : BinaryTree} {s s' : ℕ} (H : Interprets trap go back out I s)
include H

theorem mono (e : s ≤ s') : Interprets trap go back out I s' :=
  ⟨H.plain, H.pos.trans_le e, fun x v c l k hc h => (H.rest x v c l k hc h).mono (by omega),
    fun x v k => (H.halt x v k).mono e, fun x v l k => (H.stop x v l k).mono e, fun x v c l k hc h =>
      (H.hand x v c l k hc h).imp fun _ h => ⟨h.1.mono (by omega), fun r => (h.2 r).mono e⟩⟩

theorem step (x v l k) {c : BinaryTree} (hc : c.Own) (own : trap c = nil) :
    Steps s (x ⫶ v ⫶ c ⫶ l) (I ⫶ k) (x ⫶ (next v c l).1 ⫶ (next v c l).2) (I ⫶ k) :=
  (StepsIf.step H.plain.1 H.plain.2 (H.rest x v c l k (by omega) own)).mono (Nat.sub_one_add_one H.pos.ne').le

omit H in
/-- A run up to an instruction of the host; nothing is recorded. -/
theorem steps (H : Interprets foreign go back out I s) (x k) {n v l v' l'} (h : Loose n v l v' l') :
    Steps (n * s) (x ⫶ v ⫶ l) (I ⫶ k) (x ⫶ v' ⫶ l') (I ⫶ k) := by
  induction h with
  | refl => exact .refl
  | step hc _ _ ih => exact ((H.step _ _ _ _ hc ((foreign_eq_nil _).2 hc)).trans ih).mono (by rw [add_one_mul])

theorem handed (x v l k) {c : BinaryTree} (hc : c.Goes) (other : trap c ≠ nil) : ∃ R,
    Steps s (x ⫶ v ⫶ c ⫶ l) (I ⫶ k) (go x v c).tl ((go x v c).hd ⫶ R) ∧ ∀ r, Steps s r R (back x v c l r) (I ⫶ k) :=
  (H.hand x v c l k hc other).imp fun _ =>
    .imp_left fun h => (StepsIf.step H.plain.1 H.plain.2 h).mono (Nat.sub_one_add_one H.pos.ne').le

omit H in
/-- A call of the host. -/
theorem call (H : Interprets foreign go back out I s) (x v l k) : ∃ R,
    Steps s (x ⫶ v ⫶ circ ⫶ l) (I ⫶ k) (go x v circ).tl ((go x v circ).hd ⫶ R) ∧
      ∀ r, Steps s r R (back x v circ l r) (I ⫶ k) := H.handed x v l k (by decide) (by decide)

end Interprets

end QL

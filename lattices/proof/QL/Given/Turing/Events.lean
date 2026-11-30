/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Turing.Strings
public import QL.Poly.Given.Arguments
public import QL.Tree.Host
import QL.Poly.Machine.Interpreter

/-! # The tree machine on stacks, from event to event -/

public section

namespace QL

open Function QL.BinaryTree

namespace Stacks

variable {ι : Type} [DecidableEq ι] [Logged ι]

/-- The tree machine runs until its stack is empty or begins with the host's instruction. -/
private theorem does_advance : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {n v k w l z m}, Loose n v k w l →
    (l = .nil ∨ ∃ l', l = circ ⫶ l') → Does c ⟨z, m, v ⫶ k⟩ ⟨z, m, w ⫶ l⟩ (C * (n + 1)) := by
  let foreign := TreeEx.self.tl.hd.hd.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl
  let more : TreeEx := .ifNil TreeEx.self.tl .nil (.ifNil foreign (.cons .nil .nil) .nil)
  obtain ⟨e, E, step⟩ := does_assign (ι := ι) stepEx
  obtain ⟨d, D, loop⟩ := does_while more e
  have steps {z m n v k w l} (loose : Loose n v k w l) (last : l = .nil ∨ ∃ l', l = circ ⫶ l') :
      Rounds more e ⟨z, m, v ⫶ k⟩ ⟨z, m, w ⫶ l⟩ ((E + 1) * n) := by
    induction loose with
    | refl => obtain rfl | ⟨_, rfl⟩ := last <;> exact .done rfl
    | @step n v a k _ _ own _ _ ih =>
      exact .again (by simp [more, foreign, TreeEx.eval, (foreign_eq_nil a).2 own]) (eval_stepEx .. ▸ step) (ih last)
        (by simp [mul_add]; omega)
  exact ⟨d, D * (E + 1), fun loose last => (loop (steps loose last)).mono (by nlinarith)⟩

/-- The program runs the tree machine to its next event. At the end it writes the output and leaves no present tree; it
takes a bit if it is asked for one; it writes a query and leaves a pair on the stack of trees; it prints a record. -/
structure Events (out coins query : ι) (c : Cmd (Stack ι)) (C : ℕ) : Prop where
  output {n v k z f} {y : List Bool} : Loose n v k (enc y) .nil →
    Does c ⟨z, [f], v ⫶ k⟩ ⟨update z out (y ++ z out), [.nil], .nil⟩ (C * (n + y.length + 1))
  coin {n v k z f l} : Loose n v k (.nil ⫶ .nil) (circ ⫶ l) →
    Does c ⟨z, [f], v ⫶ k⟩ ⟨update z coins (z coins).tail, [.nil], enc ((z coins).headD false) ⫶ l⟩ (C * (n + 1))
  query {n v k z f l} {q : List Bool} : Loose n v k ((.nil ⫶ .nil) ⫶ .nil ⫶ enc q) (circ ⫶ l) →
    Does c ⟨z, [f], v ⫶ k⟩ ⟨update z query (q ++ z query), [.nil ⫶ .nil], .nil ⫶ l⟩ (C * (n + q.length + 1))
  record {n v k z f l w} : Loose n v k ((.nil ⫶ .nil) ⫶ (.nil ⫶ .nil) ⫶ w) (circ ⫶ l) →
    Does c ⟨z, [f], v ⫶ k⟩ ⟨update z log (w.prefixCode.reverse ++ z log), [.nil], .nil ⫶ l⟩ (C * (n + w.size + 1))

/-- The cells for an event with a string of at most `K` bits. -/
theorem Events.cells_le (C n : ℕ) {j K : ℕ} (short : j ≤ K) : C * (n + j + 1) ≤ C * ((K + 1) * (n + 1)) := by
  gcongr
  nlinarith [Nat.zero_le (K * n)]

theorem exists_events (out query : ι) {coins : ι} (free : coins ≠ log) :
    ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), Events out coins query c C := by
  obtain ⟨c₁, C₁, advance⟩ := does_advance (ι := ι)
  obtain ⟨c₂, C₂, stack⟩ := does_eval (ι := ι) TreeEx.self.tl
  obtain ⟨c₃, C₃, kind⟩ := does_eval (ι := ι) TreeEx.self.hd.hd
  obtain ⟨c₄, C₄, side⟩ := does_eval (ι := ι) (.ifNil TreeEx.self.hd.tl.hd (.cons .nil .nil) .nil)
  obtain ⟨c₅, C₅, result⟩ := does_give out
  obtain ⟨c₆, C₆, clear⟩ := does_assign (ι := ι) .nil
  obtain ⟨c₇, C₇, flip⟩ := does_flip free
  obtain ⟨c₈, C₈, asked⟩ := does_assign (ι := ι) (.cons TreeEx.self.hd.tl.tl TreeEx.self.tl.tl)
  obtain ⟨c₉, C₉, ask⟩ := does_give query
  obtain ⟨d₁, D₁, noted⟩ := does_assign (ι := ι) (.cons (.cons TreeEx.self.hd.tl.tl .nil) TreeEx.self.tl.tl)
  obtain ⟨d₂, D₂, print⟩ := does_print (log : ι)
  let message := Cmd.ite .val isOne (c₈.seq c₉) (d₁.seq d₂)
  let call := Cmd.ite .val isOne ((Cmd.discard.seq c₄).seq message) c₇
  let finish := Cmd.ite .val isOne ((Cmd.discard.seq c₃).seq call) (c₅.seq c₆)
  have run {n v k z f w l} (loose : Loose n v k w l) (last : l = .nil ∨ ∃ l', l = circ ⫶ l') :
      Does (.seq .discard (c₁.seq c₂)) ⟨z, [f], v ⫶ k⟩ ⟨z, [l], w ⫶ l⟩ _ :=
    does_discard.seq ((advance loose last).seq stack)
  refine ⟨(Cmd.discard.seq (c₁.seq c₂)).seq finish, C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉ + D₁ + D₂ + 9,
    fun loose => ?_, fun loose => ?_, fun loose => ?_, fun {_ _ _ _ _ _ w} loose => ?_⟩
  · exact ((run loose (.inl rfl)).seq (.neg top_val rfl ((result _).seq clear))).mono (by nlinarith)
  · exact ((run loose (.inr ⟨_, rfl⟩)).seq (.pos top_val rfl ((does_discard.seq kind).seq
      (.neg top_val rfl flip)))).mono (by nlinarith)
  · exact ((run loose (.inr ⟨_, rfl⟩)).seq (.pos top_val rfl ((does_discard.seq kind).seq
      (.pos top_val rfl ((does_discard.seq side).seq (.pos top_val rfl (asked.seq (ask _)))))))).mono (by nlinarith)
  · exact ((run loose (.inr ⟨_, rfl⟩)).seq (.pos top_val rfl ((does_discard.seq kind).seq
      (.pos top_val rfl ((does_discard.seq side).seq (.neg top_val rfl (noted.seq (print (w := w))))))))).mono
      (by nlinarith)

/-- The tree machine is set up: the program `code` is to run on the string `j`. -/
theorem does_load (code : BinaryTree) {j : ι} (free : j ≠ log) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z},
    Does c ⟨z, [], .nil⟩ ⟨update z j [], [.nil], enc (z j) ⫶ code ⫶ .nil⟩ (C * ((z j).length + 1)) := by
  obtain ⟨c₁, C₁, load⟩ := does_assign (ι := ι) (.quote (.nil ⫶ code ⫶ .nil))
  obtain ⟨c₂, C₂, fetch⟩ := does_fetch free
  obtain ⟨c₃, C₃, mark⟩ := does_eval (ι := ι) .nil
  simp only [TreeEx.eval_quote] at load
  exact ⟨c₁.seq (c₂.seq c₃), C₁ + C₂ + C₃, (load.seq (fetch.seq mark)).mono (by nlinarith)⟩

end Stacks

/-- A polynomial bound, in the length of the string that is given. -/
theorem PBd.exists_le_pow_length {ι : Type} {x : ι → List Bool} {n t : ι → ℕ} (h : PBd ((Ctx.given x).allow n) t) :
    ∃ᵈ d : ℕ, ∀ i, t i ≤ ((x i).length + n i + 2) ^ d :=
  have ⟨d, le⟩ := h.exists_le
  ⟨2 * d, fun i =>
    have square : leafCount (x i) + n i + 2 ≤ ((x i).length + n i + 2) ^ 2 := by nlinarith [leafCount_bits_le (x i)]
    (le i).trans ((Nat.pow_le_pow_left square d).trans_eq (pow_mul ..).symm)⟩

end QL

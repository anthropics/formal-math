/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Turing.Heap
public import QL.Tree.Prefix
public import QL.Data.Basic.Enc

/-! # Strings pass between the stacks and the present tree -/

public section

namespace QL.Stacks

open Function

variable {ι : Type} [DecidableEq ι] [Logged ι] {j : ι}

/-- A bit is written on the string `j`: is the topmost tree a pair? -/
private def Cmd.emit (j : ι) : Cmd (Stack ι) := .ite .val isOne (.push (.tape j) true) (.push (.tape j) false)

private theorem does_emit (j : ι) {z w l v} :
    Does (.emit j) ⟨z, w :: l, v⟩ ⟨update z j (decide (w ≠ .nil) :: z j), w :: l, v⟩ 3 := by
  cases w
  exacts [.neg top_val rfl .push, .pos top_val rfl .push]

/-- The present tree becomes `f b`, where `b` is the first bit of the string `j`, which is taken off. -/
private theorem does_take (free : j ≠ log) (f : Bool → TreeEx) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ),
    ∀ {z b r l v}, z j = b :: r → Does c ⟨z, l, v⟩ ⟨update z j r, l, (f b).eval v⟩ C := by
  obtain ⟨c, C, one⟩ := does_assign (ι := ι) (f true)
  obtain ⟨d, D, zero⟩ := does_assign (ι := ι) (f false)
  refine ⟨.seq (.ite (.tape j) isOne c d) (.pop (.tape j)), C + D + 1 + 1, fun {z b r l v} first =>
    .seq (a' := ⟨z, l, _⟩) ?_ (by simpa only [first, List.tail_cons] using Does.pop (z := z) free)⟩
  cases b
  · exact .neg top_tape (by simp [first, isOne]) (zero.mono le_add_self)
  · exact .pos top_tape (by simp [first, isOne]) (one.mono le_self_add)

/-- The bits of the string `j` are put in front of the present tree, one after the other. -/
private theorem does_read (free : j ≠ log) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l} (y : List Bool),
    Does c ⟨z, l, enc y⟩ ⟨update z j [], l, enc ((z j).reverse ++ y)⟩ (C * ((z j).length + 1)) := by
  obtain ⟨c, C, take⟩ := does_take free fun b => .cons (.quote (enc b)) .self
  refine ⟨.loop (.tape j) (·.isSome) c, C + 1, fun {z l} y => ?_⟩
  induction e : z j generalizing z y with
  | nil => exact (e ▸ update_eq_self j z).symm ▸ .mono (.done top_tape (by simp [e])) (by simp)
  | cons b x ih =>
    have rest := ih (z := update z j x) (b :: y) (update_self ..)
    rw [update_idem] at rest
    rw [List.reverse_cons, List.append_assoc]
    exact .mono (.again top_tape (by simp [e]) (by simpa [TreeEx.eval] using take (v := enc y) e) rest)
      (by simp [mul_add]; omega)

/-- The bits of the present tree are put on the string `j`. -/
private theorem does_write (j : ι) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l} (y : List Bool),
    Does c ⟨z, l, enc y⟩ ⟨update z j (y.reverse ++ z j), l, .nil⟩ (C * (y.length + 1)) := by
  obtain ⟨d, D, rest⟩ := does_assign (ι := ι) (.tl .self)
  obtain ⟨e, E, first⟩ := does_eval (ι := ι) (.hd .self)
  refine ⟨.loop .self isOne (.seq e (.seq (.emit j) (.seq .discard d))), D + E + 6, fun {z l} y => ?_⟩
  induction y generalizing z with
  | nil => exact (update_eq_self j z).symm ▸ .mono (.done top_self rfl) (by simp)
  | cons b y ih =>
    have bit : Does (.emit j) ⟨z, enc b :: l, enc (b :: y)⟩ ⟨update z j (b :: z j), enc b :: l, enc (b :: y)⟩ 3 := by
      cases b <;> exact does_emit j
    have round := (first (v := enc (b :: y))).seq (bit.seq (does_discard.seq rest))
    have more := ih (z := update z j (b :: z j))
    rw [update_idem, update_self] at more
    rw [List.reverse_cons, List.append_assoc]
    exact .mono (.again top_self (by simp [isOne]) round more) (by simp [mul_add]; omega)

/-- The bits of `y` are put in front of `y'`, one after the other. -/
private theorem does_turn : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l k} (y y' : List Bool),
    Does c ⟨z, l, (enc y ⫶ enc y') ⫶ k⟩ ⟨z, l, enc (y.reverse ++ y') ⫶ k⟩ (C * (y.length + 1)) := by
  obtain ⟨e, E, move⟩ := does_assign (ι := ι)
    (.cons (.cons TreeEx.self.hd.hd.tl (.cons TreeEx.self.hd.hd.hd TreeEx.self.hd.tl)) TreeEx.self.tl)
  obtain ⟨f, F, keep⟩ := does_assign (ι := ι) (.cons TreeEx.self.hd.tl TreeEx.self.tl)
  obtain ⟨d, D, loop⟩ := does_while TreeEx.self.hd.hd e
  have bits {z l k} (y y' : List Bool) : Rounds TreeEx.self.hd.hd e ⟨z, l, (enc y ⫶ enc y') ⫶ k⟩
      ⟨z, l, (.nil ⫶ enc (y.reverse ++ y')) ⫶ k⟩ ((E + 1) * y.length) := by
    induction y generalizing y' with
    | nil => exact .done rfl
    | cons b y ih =>
      rw [List.reverse_cons, List.append_assoc]
      exact .again nofun move (ih (b :: y')) (by simp [mul_add]; omega)
  exact ⟨d.seq f, D * (E + 1) + F, fun y y' => ((loop (bits y y')).seq keep).mono (by nlinarith)⟩

/-- The string `j` becomes the left part of the present tree. -/
theorem does_fetch (free : j ≠ log) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l k},
    Does c ⟨z, l, .nil ⫶ k⟩ ⟨update z j [], l, enc (z j) ⫶ k⟩ (C * ((z j).length + 1)) := by
  obtain ⟨c₁, C₁, save⟩ := does_eval (ι := ι) TreeEx.self.tl
  obtain ⟨c₂, C₂, clear⟩ := does_assign (ι := ι) .nil
  obtain ⟨c₃, C₃, read⟩ := does_read free
  obtain ⟨c₄, C₄, copy⟩ := does_eval (ι := ι) .self
  obtain ⟨c₇, C₇, swap⟩ := does_assign (ι := ι) (.cons (.cons TreeEx.self.tl .nil) TreeEx.self.hd)
  obtain ⟨c₈, C₈, turn⟩ := does_turn (ι := ι)
  refine ⟨(c₁.seq (c₂.seq (c₃.seq c₄))).seq (.seq (.seq .join (.seq .adopt c₇)) c₈), C₁ + C₂ + C₃ + C₄ + C₇ + C₈ + 60,
    fun {z l k} => ?_⟩
  have backward := (save (z := z) (l := l) (v := .nil ⫶ k)).seq (clear.seq ((read []).seq copy))
  have joined := (does_join (z := update z j []) (x := k) (y := enc ((z j).reverse ++ [])) (l := l)
    (v := enc ((z j).reverse ++ []))).seq (does_adopt.seq swap)
  have forward := turn (z := update z j []) (l := l) (k := k) ((z j).reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at backward joined forward
  exact .mono (backward.seq (joined.seq forward)) (by nlinarith)

/-- The left part of the present tree is put in front of the string `j`. -/
theorem does_give (j : ι) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l k} (y : List Bool),
    Does c ⟨z, l, enc y ⫶ k⟩ ⟨update z j (y ++ z j), l, .nil ⫶ k⟩ (C * (y.length + 1)) := by
  obtain ⟨c₁, C₁, split⟩ := does_assign (ι := ι) (.cons (.cons TreeEx.self.hd .nil) TreeEx.self.tl)
  obtain ⟨c₂, C₂, turn⟩ := does_turn (ι := ι)
  obtain ⟨c₃, C₃, save⟩ := does_eval (ι := ι) TreeEx.self.tl
  obtain ⟨c₄, C₄, take⟩ := does_assign (ι := ι) TreeEx.self.hd
  obtain ⟨c₅, C₅, write⟩ := does_write j
  obtain ⟨c₇, C₇, empty⟩ := does_assign (ι := ι) (.cons .nil .self)
  refine ⟨(c₁.seq (c₂.seq (c₃.seq c₄))).seq (c₅.seq (.seq .adopt c₇)), C₁ + C₂ + C₃ + C₄ + C₅ + C₇ + 20,
    fun {z l k} y => ?_⟩
  have backward := (split (z := z) (l := l) (v := enc y ⫶ k)).seq ((turn y []).seq (save.seq take))
  have written := (write (z := z) (l := k :: l) (y.reverse ++ [])).seq (does_adopt.seq empty)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at backward written
  exact .mono (backward.seq written) (by nlinarith)

/-- A bit is taken from the string `j`, zero if it is empty; it takes the place of the first two entries of the present
tree. -/
theorem does_flip (free : j ≠ log) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l v w k},
    Does c ⟨z, l, v ⫶ w ⫶ k⟩ ⟨update z j (z j).tail, l, enc ((z j).headD false) ⫶ k⟩ C := by
  obtain ⟨c, C, take⟩ := does_take free fun b => .cons (.quote (enc b)) TreeEx.self.tl.tl
  obtain ⟨d, D, zero⟩ := does_assign (ι := ι) (.cons (.quote (enc false)) TreeEx.self.tl.tl)
  refine ⟨.ite (.tape j) (·.isSome) c d, C + D + 1, fun {z l v w k} => ?_⟩
  cases e : z j with
  | nil =>
    exact (e ▸ update_eq_self j z).symm ▸ .neg top_tape (by simp [e])
      (.mono (by simpa [TreeEx.eval] using zero (v := v ⫶ w ⫶ k)) le_add_self)
  | cons b r =>
    exact .pos top_tape (by simp [e]) (.mono (by simpa [TreeEx.eval] using take (v := v ⫶ w ⫶ k) e) le_self_add)

/-- The string of the tree `w` is written on `j`, the first bit first. The present tree begins with the list of the
subtrees that are still to be written. -/
theorem does_print (j : ι) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l w k},
    Does c ⟨z, l, (w ⫶ .nil) ⫶ k⟩ ⟨update z j (w.prefixCode.reverse ++ z j), l, .nil ⫶ k⟩ (C * (w.size + 1)) := by
  let first := TreeEx.hd (.hd .self)
  let others := TreeEx.tl (.hd .self)
  obtain ⟨d, D, look⟩ := does_eval (ι := ι) first
  obtain ⟨e, E, split⟩ :=
    does_assign (ι := ι) (.cons (.ifNil first others (.cons (.hd first) (.cons (.tl first) others))) (.tl .self))
  let body := d.seq ((Cmd.emit j).seq (.seq .discard e))
  obtain ⟨f, F, loop⟩ := does_while (.hd .self) body
  have round {z l a r k} := (look (z := z) (l := l) (v := (a ⫶ r) ⫶ k)).seq ((does_emit j).seq (does_discard.seq split))
  have tree {l k b} (a : BinaryTree) : ∀ z r g,
      Rounds (.hd .self) body ⟨update z j (a.prefixCode.reverse ++ z j), l, r ⫶ k⟩ b g →
      Rounds (.hd .self) body ⟨z, l, (a ⫶ r) ⫶ k⟩ b ((D + E + 6) * a.prefixCode.length + g) := by
    induction a with
    | nil => exact fun z r g rest => .again nofun round rest (by simp [BinaryTree.prefixCode]; omega)
    | cons a a' ih ih' =>
      refine fun z r g rest => .again nofun round (ih _ _ _ (ih' _ r g ?_)) ?_
      · simpa [BinaryTree.prefixCode, first, TreeEx.eval] using rest
      · simp [BinaryTree.prefixCode, mul_add]; omega
  refine ⟨f, F * (2 * (D + E + 6) + 1), fun {z l w k} => (loop (tree w z .nil 0 (.done rfl))).mono ?_⟩
  rw [mul_assoc]
  gcongr
  nlinarith [Nat.mul_le_mul_left (D + E + 6) ((Nat.le_succ _).trans_eq w.length_prefixCode)]

end QL.Stacks

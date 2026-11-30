/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Value

/-! # Texts on a tape -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α : Type}

theorem upTo_snd (t : Text S α) (l : History S) : (t.upTo l).2 = t.party.after l := by
  induction t using text_induction generalizing l with
  | ret => rfl
  | put q k ih =>
    cases l <;> simp only [upTo, party, after]
    split
    exacts [ih .., rfl]
  | record v k ih => exact ih () l
  | draw μ k ih => exact ih _ l

theorem certain_tape (t : Process S α) (r : List Bool) : (t.tape r).Certain := by
  induction t generalizing r with
  | ret => trivial
  | ask q k ih => exact fun a => ih a r
  | draw μ k ih => rw [tape]; split <;> exact ih ..

theorem party_tape (t : Text S α) (r : List Bool) : party (t.tape r) = t.party.tape r := by
  induction t using text_induction generalizing r with
  | ret => rfl
  | put q k ih => exact congrArg _ (funext fun a => ih a r)
  | record v k ih => exact ih () r
  | draw μ k ih => rw [party_draw, tape, tape]; split <;> exact ih ..

protected theorem Certain.party {t : Text S α} (h : t.Certain) : t.party.Certain := by
  induction t using text_induction with
  | ret => trivial
  | put q k ih => exact fun a => ih a (h a)
  | record v k ih => exact ih () (h ())
  | draw => exact h

protected theorem Certain.tape {t : Process S α} (h : t.Certain) (r : List Bool) : t.tape r = t := by
  induction t with
  | ret => rfl
  | ask q k ih => exact congrArg _ (funext fun a => ih a (h a))
  | draw => exact h.elim

/-- A party that draws nothing follows its own messages. -/
theorem Certain.follows {t : Text S α} (h : t.Certain) : t.party.Follows (fun l => (t.upTo l.reverse).2) [] := by
  have msg_eq : t.party.msg [] = fun l => (t.upTo l.reverse).2 := funext fun l => by rw [msg, h.party.tape, upTo_snd]
  simpa only [msg_eq, h.party.tape] using follows_msg t.party []

theorem next_upTo {ans : AllowedAnswers S} {t : Text S α} {r l}
    (h : Consistent (fun l => (upTo (t.tape r) l.reverse).2) l ∧ ∀ e ∈ l, ans e.1 e.2) :
    (Process.party (t.tape r)).Next ans l.reverse (upTo (t.tape r) l.reverse).2 := by
  refine next_iff_top.2 ⟨?_, by simpa using h.2⟩
  simpa using (certain_tape t r).follows.next (l := l.reverse) (by simpa using h.1)

/-- The run on a tape is a possible run. -/
theorem Fair.mem_traced_tape {t : Text silent α} {n} (h : t.Fair (AllowedAnswers.add (S := silent) ⊤ ⊤) n) (r) :
    ((upTo (t.tape r) []).1, value (t.tape r)) ∈ t.traced.support := by
  have top : t.Fair ⊤ n := h.anti (by rintro (⟨⟨⟩⟩ | _) _ _; trivial)
  refine mem_support_traced.2 (top.next_tape (r := r) (mem_support_traced.1 ?_))
  rw [(certain_tape t r).traced, PMF.mem_support_pure_iff]

end QL.Cryptography.Process

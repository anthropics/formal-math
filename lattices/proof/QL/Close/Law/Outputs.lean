/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Tie.Party.Marks
public import PaperDetails.Common.Wiring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Close.Law.Executes
import QL.Machine.Recorded.TraceSide
import QL.Host.Stacks.Given
import QL.Close.Short.ToPoly

/-! # What a program writes is an output of the text that it executes -/

public section

namespace QL

open Crypto Machine Tape

variable {Ω α β : Type} {ar : Arity Ω Empty} [DecidableEq Ω] {P : Prog Ω Empty} {ps : List ℕ}
  {input : List Word} {m : ℕ}

private theorem out_eq_zero {O : Crypto.Oracle ar} {N r} (run : r ∈ runsWith P ps N input O m)
    (late : r.halted = false) :
    r.out = 0 := by
  rw [runsWith, Prog.run] at run
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 run
  exact ite_eq_right (by simpa using late)

private theorem exists_run [Enc β] {O : Crypto.Oracle ar} {N} {y : β} (classical : P.classical)
    (written : Says (P.result ar O ps input m N) y) : ∃ r ∈ runsWith P ps N input O m, r.weight ≠ 0 ∧ Says r.out y := by
  obtain ⟨r, only, -⟩ := runsWith_classical classical ps N input O m
  have result : P.result ar O ps input m N = r.out :=
    congrArg (fun l : List (RunOutcome ar m) => (l.head?.map Prog.Outcome.out).getD 0) only
  have run : r ∈ runsWith P ps N input O m := only ▸ List.mem_singleton_self r
  have halted : r.halted := Bool.of_not_eq_false fun late => written.ne_zero (result.trans (out_eq_zero run late))
  exact ⟨r, run, weight_ne_zero classical run halted, result ▸ written⟩

/-- CONSISTENCY of `MapsBy`: what the program writes is an output of the text. -/
theorem MapsBy.out [Enc α] [Enc β] [Enc.Injective β] {V C} {x : α} {y : β} {t : Alg noInterface β} (h : MapsBy V C x t)
    (maps : Maps V C x y) : t.Out ⊤ y := by
  obtain ⟨classical, written⟩ := maps _ _ (gives_wordsOf x)
  obtain ⟨r, run, occurs, spelt⟩ := exists_run classical written
  obtain ⟨_, z, shown, same, -⟩ := (h _ _ (gives_wordsOf x)).side run occurs fun _ _ => trivial
  exact same.unique spelt ▸ shown.out fun _ _ _ _ => trivial

/-- CONSISTENCY of `FPByText`: the function is that of the texts. -/
theorem FPByText.out {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {V C}
    {x : ∀ i, α i} {t : ∀ i, Alg noInterface (β i)} {f : ∀ i, β i} (h : FPByText V C x t f) (i : ι) :
    (t i).Out ⊤ (f i) :=
  (h.2 i).out (h.1.2 i)

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Control
public import QLStatement.P04.Text.Machine
public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.Base.Tie.Text.OnTape
public import QLStatement.Base.Tie.Text.Queries
public import QLStatement.Base.Tie.Text.Recall
import QL.Text.Alg.Law.Basic
import QL.Text.Alg.Records.Shown
import QL.Text.Alg.Cost.Unpaid
import QL.Text.Alg.Value.Output
public import QL.Text.Alg.Memory.Structures

/-! # Calls use up the budget of a stopped text; what a text stores, it finds again -/

public section

namespace QL.Alg

variable {S : Interface} {ans : AllowedAnswers S} {q : S.Query} {n : ℕ}

/-- A call that is answered lowers the budget by one. -/
theorem out_callsLeft {r} (h : (callsLeft q n).Out ans (some r)) : r.2 + 1 = n := by
  obtain ⟨_, -, call⟩ := h
  split at call
  · cases call
  · obtain ⟨_, -, ⟨⟩⟩ := call
    omega

/-- `T` calls that are all answered lower it by `T`. -/
theorem out_collect_callsLeft {T r} (h : ((collect T fun _ => ask q).hosted callsLeft n).Out ans (some r)) :
    r.2 + T = n := by
  obtain ⟨p, reach, last⟩ := h
  have spent : p.1.1 ≤ T ∧ p.2 + p.1.1 = n := by
    clear last
    induction reach with
    | refl => exact ⟨T.zero_le, rfl⟩
    | tail _ round ih =>
      obtain ⟨o, body, next⟩ := round
      dsimp only at body
      split at body
      · obtain ⟨_ | a, call, rest⟩ := body <;> cases rest <;> cases next
        have first := out_callsLeft call
        constructor <;> dsimp only <;> omega
      · cases body
        cases next
  obtain ⟨o, body, next⟩ := last
  dsimp only at body
  split at body
  · obtain ⟨_ | a, -, rest⟩ := body <;> cases rest <;> cases next
  · cases body
    cases next
    dsimp only
    omega

/-- A text that makes a call and then `T` more does not go on under the budget `T`. -/
theorem budget_spent {α : Type} {q' : S.Query} {T} {k : List (S.Answer q') → Alg S α} {o}
    (h : (((ask q).bind fun _ => (collect T fun _ => ask q').bind k).budget T).Out ans o) : o = none := by
  obtain ⟨_, ⟨_ | a, call, rest⟩, rfl⟩ := h
  · cases rest
    rfl
  obtain ⟨_ | b, calls, rest⟩ := rest
  · cases rest
    rfl
  have first := out_callsLeft call
  have rest := out_collect_callsLeft calls
  omega

/-- The prices add up: two calls that together cost more than `N` are not both made. -/
theorem paying_spent {α : Type} {price : S.Query → ℕ} {N} {q' : S.Query} {k : S.Answer q' → Alg S (Option α)} {o}
    (over : N < price q + price q') (h : (((ask q).bind fun _ => (ask q').bind k).paying price N).Out ans o) :
    o = none := by
  obtain ⟨_, ⟨_, ⟨_, -, _, -, first⟩, rest⟩, rfl⟩ := h
  split at first
  · cases first
    cases rest
    rfl
  obtain ⟨_, -, rfl⟩ := first
  obtain ⟨_, ⟨_, -, _, -, second⟩, rest⟩ := rest
  rw [ite_eq_left (by dsimp only; omega)] at second
  cases second
  cases rest
  rfl

/-- Rounds are counted: a loop that never ends and makes no call exceeds every bound. -/
theorem not_counted_loop {S' : Interface} {h : ∀ q, Alg S' (S.Answer q)} :
    ¬P04.Counted (loop (α := Unit) (fun _ => pure (.inl ())) ()) h n := fun counted => by
  have step {T : Interface} {a : AllowedAnswers T} : (tick : Alg T Unit).Out a () := ⟨(), .refl, rfl⟩
  refine counted ⟨none, ⟨((), 0), ?_, none, ⟨none, ⟨(), step, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  clear counted
  induction n with
  | zero => exact .refl
  | succ n ih => exact .head ⟨_, ⟨some ((), n), ⟨(), step, (), rfl, rfl⟩, rfl⟩, rfl⟩ ih

/-- CONSISTENCY of `CallsAtMost`: a text that makes two calls does not make at most one, if every call has an answer. -/
theorem not_callsAtMost_twice (answered : ∀ q, ∃ a, ans q a) {q' : S.Query} {ok} :
    ¬((ask q).bind fun _ => ask q').CallsAtMost ans 1 ok := fun few => by
  choose f allowed using answered
  have both := few (fun _ q => .pure (f q)) (fun _ q a drawn => PMF.eq_of_mem_support_pure drawn ▸ allowed q) 0
    ⟨some (f q'), [⟨q', f q'⟩, ⟨q, f q⟩], 0⟩ (by simp [run, PMF.pure_map])
  exact absurd both.1 (by simp)

/-- CONSISTENCY of `Expects`: the rounds of a loop that does not end exceed every bound, if every call has an answer. -/
theorem not_expects_stuck {L : Laws S} (total : ∀ q, (L q).Nonempty) {p f} :
    ¬(stuck : Alg S Unit).Expects L p 1 f n := fun bounded => by
  have rounds O m r : (runLoop (fun _ : Unit => (pure (.inl ()) : Alg S (Unit ⊕ Unit)).run O (n + 1)) m () [] r) =
      .pure ⟨none, [], r + m⟩ := by
    induction m generalizing r with
    | zero => rfl
    | succ m ih => exact (PMF.pure_bind ..).trans ((ih _).trans (by rw [add_assoc, add_comm 1]))
  have late := bounded (fun _ q => (total q).some) (fun _ q => (total q).some_mem) (n + 1) [] 0
  rw [stuck, run, rounds, PMF.tsum_pure_mul] at late
  exact n.not_succ_le_self (Nat.cast_le (α := ENNReal).1 (by simpa [Run.cost] using late))

/-- CONSISTENCY of `onTape`: a tape that is too short gives «failure». -/
theorem onTape_short {ω : List Bool} (short : ω.length < n) : (ask (S := coinSig) n).onTape ω = none := by
  have fails : (tape n ω).Out ⊤ none := ⟨(), ⟨(), .refl, rfl⟩, (ite_eq_right short.not_ge).symm⟩
  rw [onTape, hosted, fails.val_eq]
  rfl

/-! ## Arrays, dictionaries, the memory -/

variable {α : Type}

/-- A cell holds what was written last; the other cells are not touched. -/
theorem out_get_set {i j : ℕ} {a a' : α} {o} :
    (((set i a).bind fun _ => (set i a').bind fun _ => get j : Alg (S ⊞ arrSig α) _).withArray).Out ans o ↔
      o = if j = i then some a' else none := by
  by_cases same : j = i <;>
    simp [withArray, keeping, set, get, withState, Keeper.call, Out, array, tick, Relation.ReflTransGen.refl, same]

/-- A key has one entry, with the value that was written last. -/
theorem out_find_put {κ ν : Type} [DecidableEq κ] {k : κ} {v v' : ν} {o} :
    (((op (D := dictSig κ ν) (.put k v)).bind fun _ => (op (D := dictSig κ ν) (.put k v')).bind fun _ =>
      (op (D := dictSig κ ν) .size).bind fun n => (op (D := dictSig κ ν) (.find k)).bind fun found =>
        pure (n, found) : Alg (S ⊞ dictSig κ ν) (ℕ × Option ν)).withDict).Out ans o ↔ o = (1, some v') := by
  simp [keeping, withState, Keeper.call, Out, dictionary, tick, Relation.ReflTransGen.refl]

/-- CONSISTENCY of `memoized`: the second time the value is recalled, and the call is not made again. -/
theorem shown_memoized_twice {K : Type} {k : K} {l r}
    (run : (((memoized (V := fun _ => S.Answer q) k (ask q)).bind fun _ =>
    memoized (V := fun _ => S.Answer q) k (ask q)).hosted memHost []).Shown (.queries ans) l (some r)) : l = [q] := by
  have tick {β} {u : Alg S β} {l b} : (tick.bind fun _ => u).Shown (.queries ans) l (some b) →
      u.Shown (.queries ans) l (some b) := fun run => by
    obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 run
    exact shown_tick first ▸ rest
  obtain ⟨_, _, _, first, second, rfl⟩ := shown_bind.1 run
  obtain ⟨_, _, _, missed, computed, rfl⟩ := shown_bind.1 first
  obtain ⟨rfl, rfl⟩ := shown_pure.1 (tick missed)
  obtain ⟨_, _, _, asked, stored, rfl⟩ := shown_bind.1 computed
  obtain ⟨a, ⟨rfl, -⟩, rfl⟩ := shown_map.1 asked
  obtain ⟨_, _, _, put, returned, rfl⟩ := shown_bind.1 stored
  obtain ⟨rfl, rfl⟩ := shown_pure.1 (tick put)
  obtain ⟨rfl, rfl⟩ := shown_pure.1 returned
  obtain ⟨_, _, _, found, recalled, rfl⟩ := shown_bind.1 second
  obtain ⟨rfl, rfl⟩ := shown_pure.1 (tick found)
  simp only [List.dlookup_cons_eq, Option.elim] at recalled
  obtain ⟨rfl, -⟩ := shown_pure.1 recalled
  rfl

end QL.Alg

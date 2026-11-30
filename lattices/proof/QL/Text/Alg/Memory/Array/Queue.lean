/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Basic

/-! # A priority queue in an array: a tournament tree

For indices below `2 ^ k`, the cell `2 ^ k + j` holds the entry with the index `j`, and each cell `p` with
`0 < p < 2 ^ k` the better of the entries in the cells `2 p` and `2 p + 1`. So the cell 1 holds the best entry. -/

public section

namespace QL

/-- The index `j` gets the key `k`, in the place of its old key; an index with the least key is taken out. -/
inductive QueueQ (κ : Type) : Type
  | push (j : ℕ) (k : κ)
  | pop

/-- The operations on a priority queue of indices. -/
@[expose, reducible] def queueSig (κ : Type) : Interface := ⟨QueueQ κ, fun | .push .. => Unit | .pop => Option ℕ⟩

/-- The queue: a set of pairs of a key and an index. Among equal keys the least index comes first. -/
@[expose] def queue {κ : Type} [LinearOrder κ] : Keeper (queueSig κ) (Finset (κ ×ₗ ℕ))
  | .push j k, s => ((), insert (toLex (k, j)) (s.filter fun e => (ofLex e).2 ≠ j))
  | .pop, s => if h : s.Nonempty then
      (some (ofLex (s.min' h)).2, s.filter fun e => (ofLex e).2 ≠ (ofLex (s.min' h)).2) else (none, s)

end QL

namespace QL.Queue

open Alg Keeper

variable {S : Interface} {κ : Type} [LinearOrder κ]

/-- An entry, or none. -/
abbrev Cell (κ : Type) : Type := Option (κ × ℕ)

/-- The entry that comes first. -/
@[expose] def best (a b : Cell κ) : Cell κ :=
  a.elim b fun x => b.elim a fun y => if x.1 < y.1 ∨ ¬y.1 < x.1 ∧ x.2 ≤ y.2 then a else b

/-- The entry in the cell `p`. -/
@[expose] def entry (p : ℕ) : Alg (S ⊞ arrSig (Cell κ)) (Cell κ) := (get p).bind fun o => .pure o.join

/-- The cell above `p` is brought up to date. -/
@[expose] def climb (p : ℕ) : Alg (S ⊞ arrSig (Cell κ)) ℕ :=
  (entry (2 * (p / 2))).bind fun a => (entry (2 * (p / 2) + 1)).bind fun b =>
    (set (p / 2) (best a b)).bind fun _ => .pure (p / 2)

/-- The entry with the index `j` becomes `o`. -/
@[expose] def update (k j : ℕ) (o : Cell κ) : Alg (S ⊞ arrSig (Cell κ)) Unit :=
  (set (2 ^ k + j) o).bind fun _ => (forEach (List.range k) (2 ^ k + j) fun _ => climb).bind fun _ => .pure ()

/-- The operations for indices below `2 ^ k`. -/
@[expose] def ops (k : ℕ) : ∀ q : QueueQ κ, Alg (S ⊞ arrSig (Cell κ)) ((queueSig κ).Answer q)
  | .push j key => update k j (some (key, j))
  | .pop => (entry 1).bind fun o => o.elim (.pure none) fun x => (update k x.2 none).bind fun _ => .pure (some x.2)

/-! ## The meaning -/

/-- The rank of an entry. -/
private def rank (a : Cell κ) : WithTop (κ ×ₗ ℕ) := a.elim ⊤ fun x => (toLex x : κ ×ₗ ℕ)

private theorem rank_best (a b : Cell κ) : rank (best a b) = min (rank a) (rank b) := by
  rcases a with _ | x <;> rcases b with _ | y
  case some.some =>
    have order : toLex x ≤ toLex y ↔ x.1 < y.1 ∨ ¬y.1 < x.1 ∧ x.2 ≤ y.2 := by
      rw [Prod.Lex.toLex_le_toLex]
      grind
    simp only [best, Option.elim, ← order]
    split
    exacts [(min_eq_left (WithTop.coe_le_coe.2 ‹_›)).symm,
      (min_eq_right (WithTop.coe_le_coe.2 (le_of_not_ge ‹_›))).symm]
  all_goals simp [best, rank]

variable {okK : κ → Prop} {k j p : ℕ} {m : Arr (Cell κ)} {s : Finset (κ ×ₗ ℕ)}

/-- The key has `okK` and the index is below `2 ^ k`. -/
@[expose] def Cell.Ok (okK : κ → Prop) (k : ℕ) (a : Cell κ) : Prop := ∀ x ∈ a, okK x.1 ∧ x.2 < 2 ^ k

omit [LinearOrder κ] in
private theorem Cell.ok_join {o : Option (Cell κ)} (h : ∀ a ∈ o, a.Ok okK k) : Cell.Ok okK k o.join := by
  cases o
  exacts [nofun, h _ rfl]

private theorem Cell.Ok.best {a b : Cell κ} (ha : a.Ok okK k) (hb : b.Ok okK k) : (best a b).Ok okK k := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [Queue.best, Option.elim]
  any_goals assumption
  split <;> assumption

/-- The cells hold the set `s`; the cell `stale` may be out of date. -/
private structure Almost (okK : κ → Prop) (k stale : ℕ) (m : Arr (Cell κ)) (s : Finset (κ ×ₗ ℕ)) : Prop where
  ok : m.All (·.Ok okK k)
  index : ∀ e ∈ s, (ofLex e).2 < 2 ^ k
  leaf : ∀ j < 2 ^ k, rank (m (2 ^ k + j)).join = (s.filter fun e => (ofLex e).2 = j).min
  inner : ∀ p, 0 < p → p < 2 ^ k → p ≠ stale → rank (m p).join = min (rank (m (2 * p)).join) (rank (m (2 * p + 1)).join)

/-- The cells hold the set `s`. -/
def Stores (okK : κ → Prop) (k : ℕ) (m : Arr (Cell κ)) (s : Finset (κ ×ₗ ℕ)) : Prop := Almost okK k 0 m s

theorem stores_empty : Stores okK k (fun _ => none) ∅ :=
  ⟨fun _ => by simp, by simp, fun _ _ => rfl, fun _ _ _ _ => (min_self _).symm⟩

/-- A cell at the height `d` holds the best of the entries below it. -/
private theorem Almost.below (h : Almost okK k 0 m s) {d : ℕ} (hd : d ≤ k) (lo : 2 ^ (k - d) ≤ p)
    (hi : p < 2 * 2 ^ (k - d)) :
    rank (m p).join = (s.filter fun e => (2 ^ k + (ofLex e).2) / 2 ^ d = p).min := by
  induction d generalizing p with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lo
    simpa using h.leaf j (by simp at hi; omega)
  | succ d ih =>
    have step : 2 ^ (k - d) = 2 * 2 ^ (k - (d + 1)) := by rw [← pow_succ', show k - (d + 1) + 1 = k - d by omega]
    have inside : 2 ^ (k - d) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
    rw [h.inner p (by omega) (by omega) (by omega), ih (by omega) (by omega) (by omega),
      ih (by omega) (by omega) (by omega), ← Finset.min_union, ← Finset.filter_or]
    refine congrArg _ (Finset.filter_congr fun e _ => ?_)
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private theorem Almost.root (h : Almost okK k 0 m s) : rank (m 1).join = s.min := by
  rw [h.below le_rfl (by simp) (by simp), Finset.filter_true_of_mem fun e he => ?_]
  exact Nat.div_eq_of_lt_le (by omega) (by have := h.index e he; omega)

omit [LinearOrder κ] in
private theorem runs_entry (lt : p < 2 ^ (k + 1)) :
    array.Runs (within (Cell.Ok okK k) (2 ^ (k + 1))) (entry p : Alg (S ⊞ _) _) m (m p).join m 1 :=
  (Runs.get (n := 0) lt).map

private theorem Almost.runs_climb (h : Almost okK k (p / 2) m s) (lo : 2 ≤ p) (hi : p < 2 ^ (k + 1)) :
    ∃ m', array.Runs (within (Cell.Ok okK k) (2 ^ (k + 1))) (climb p : Alg (S ⊞ _) _) m (p / 2) m' 3 ∧
      Almost okK k (p / 2 / 2) m' s := by
  have ok := (Cell.ok_join (h.ok (2 * (p / 2)))).best (Cell.ok_join (h.ok (2 * (p / 2) + 1)))
  refine ⟨_, .bind (n := 1) (m := 1 + (0 + 1)) (runs_entry (by omega))
      (.bind (runs_entry (by omega)) (.map (.set ⟨by omega, ok⟩))),
    h.ok.update ok _, h.index, fun j hj => ?_, fun q pos lt ne => ?_⟩
  · rw [Function.update_of_ne (by omega), h.leaf j hj]
  · rw [Function.update_of_ne (a := 2 * q) (by omega), Function.update_of_ne (a := 2 * q + 1) (by omega)]
    obtain rfl | other := eq_or_ne q (p / 2)
    · simp [rank_best]
    · rw [Function.update_of_ne other, h.inner q pos lt other]

private theorem Almost.runs_update (h : Almost okK k 0 m s) (lt : j < 2 ^ k) {o : Cell κ} (ok : o.Ok okK k)
    {s' : Finset (κ ×ₗ ℕ)} (index : ∀ e ∈ s', (ofLex e).2 < 2 ^ k)
    (here : rank o = (s'.filter fun e => (ofLex e).2 = j).min)
    (rest : ∀ i ≠ j, (s'.filter fun e => (ofLex e).2 = i) = s.filter fun e => (ofLex e).2 = i) :
    ∃ m', array.Runs (within (Cell.Ok okK k) (2 ^ (k + 1))) (update k j o : Alg (S ⊞ _) _) m () m' (4 * k + 2) ∧
      Almost okK k 0 m' s' := by
  have first : Almost okK k ((2 ^ k + j) / 2) (Function.update m (2 ^ k + j) (some o)) s' := by
    refine ⟨h.ok.update ok _, index, fun i hi => ?_, fun q pos lt' ne => ?_⟩
    · obtain rfl | other := eq_or_ne i j
      · simpa using here
      · rw [Function.update_of_ne (by omega), rest i other, h.leaf i hi]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        h.inner q pos lt' pos.ne']
  suffices round : ∀ u (z : ℕ) v p m, List.range k = u ++ z :: v →
      p = (2 ^ k + j) / 2 ^ u.length ∧ Almost okK k (p / 2) m s' → ∃ p' m',
        array.Runs (within (Cell.Ok okK k) (2 ^ (k + 1))) (climb p : Alg (S ⊞ _) _) m p' m' 3 ∧
          p' = (2 ^ k + j) / 2 ^ (u ++ [z]).length ∧ Almost okK k (p' / 2) m' s' by
    obtain ⟨_, m', run, rfl, last⟩ := Runs.forEach (f := fun _ => climb)
      (fun u p m => p = (2 ^ k + j) / 2 ^ u.length ∧ Almost okK k (p / 2) m s') round (y := 2 ^ k + j) ⟨by simp, first⟩
    refine ⟨m', ((Runs.set (n := 0) ⟨by omega, ok⟩).bind run.map).le (by simp; omega), ?_⟩
    rwa [List.length_range, show (2 ^ k + j) / 2 ^ k = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)] at last
  rintro u _ v _ m e ⟨rfl, almost⟩
  have short : u.length + 1 ≤ k := by
    have := congrArg List.length e
    simp at this
    omega
  have lo : 2 ≤ (2 ^ k + j) / 2 ^ u.length := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
    (le_add_right (pow_succ' 2 _ ▸ Nat.pow_le_pow_right two_pos short))
  obtain ⟨m', run, next⟩ := almost.runs_climb (S := S) lo ((Nat.div_le_self ..).trans_lt (by omega))
  exact ⟨_, m', run, by simp [pow_succ, Nat.div_div_eq_div_mul], next⟩

/-- Indices are below `2 ^ k`, and keys have `okK`. -/
@[expose] def Allowed (okK : κ → Prop) (k : ℕ) : QueueQ κ → Prop
  | .push j key => j < 2 ^ k ∧ okK key
  | .pop => True

private theorem Almost.runs_remove (h : Almost okK k 0 m s) (lt : j < 2 ^ k) :
    ∃ m', array.Runs (within (Cell.Ok okK k) (2 ^ (k + 1))) (update k j none : Alg (S ⊞ _) _) m () m' (4 * k + 2) ∧
      Almost okK k 0 m' (s.filter fun e => (ofLex e).2 ≠ j) :=
  h.runs_update lt (by simp [Cell.Ok]) (fun e he => h.index e (Finset.mem_of_mem_filter e he))
    (by simp [rank, Finset.filter_filter]) fun i ne => by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun e _ => by omega

/-- An operation takes at most `4 k + 3` accesses and rounds. -/
theorem carried :
    queue.Carried (fun q _ => Allowed okK k q) array (within (Cell.Ok okK k) (2 ^ (k + 1))) (ops (S := S) k)
    (Stores okK k) (4 * k + 3) := by
  rintro (⟨j, key⟩ | _) m s h allowed
  · refine (Almost.runs_update (S := S) h allowed.1 (o := some (key, j)) (by rintro _ ⟨⟩; exact allowed.symm) ?_
      ?_ ?_).imp
      fun _ r => ⟨r.1.le, r.2⟩
    · exact Finset.forall_mem_insert .. |>.2 ⟨allowed.1, fun e he => h.index e (Finset.mem_of_mem_filter e he)⟩
    · simp [queue, rank, Finset.filter_insert, Finset.filter_filter]
    · intro i ne
      rw [queue, Finset.filter_insert, ofLex_toLex, ite_eq_right ne.symm, Finset.filter_filter]
      exact Finset.filter_congr fun e _ => by omega
  · have root := Almost.root h
    have read := runs_entry (S := S) (okK := okK) (m := m) (Nat.one_lt_two_pow k.succ_ne_zero)
    have ok := Cell.ok_join (h.ok 1)
    rcases e : (m 1).join with _ | x <;> rw [e] at root read ok
    · obtain rfl : s = ∅ := Finset.min_eq_top.1 root.symm
      simp only [queue, Finset.not_nonempty_empty, dite_false, Finset.filter_empty]
      exact ⟨m, Runs.le (n := 1 + 0) (.bind read .pure), h⟩
    · have some : s.Nonempty := ⟨_, Finset.mem_of_min root.symm⟩
      have least : s.min' some = toLex x := WithTop.coe_injective ((Finset.coe_min' some).trans root.symm)
      obtain ⟨m', run, rest⟩ := Almost.runs_remove (S := S) h (ok x rfl).2
      simp only [queue, some, least, dite_true, ofLex_toLex]
      exact ⟨m', (read.bind run.map).le, rest⟩

/-! ## Whatever the cells hold -/

/-- An index that is returned is below `2 ^ k`. -/
@[expose] def answers (k : ℕ) : AllowedAnswers (queueSig κ)
  | .pop, o => ∀ j ∈ o, j < 2 ^ k
  | .push .., _ => True

variable {ans : AllowedAnswers S}

local notation "cells" => AllowedAnswers.add ans (arrAns (Cell.Ok okK k))
local notation "inside" => WithinCells (Cell.Ok okK k) (2 ^ (k + 1))

omit [LinearOrder κ] in
private theorem abides_entry (lt : p < 2 ^ (k + 1)) : (entry p : Alg (S ⊞ _) _).Abides cells inside (Cell.Ok okK k) :=
  .ask lt fun _ h => .pure (Cell.ok_join h)

theorem sure_climb : (climb p : Alg (S ⊞ arrSig (Cell κ)) _).Sure cells (· = p / 2) := by
  rintro _ ⟨_, -, _, -, _, -, rfl⟩
  rfl

private theorem abides_update {o : Cell κ} (lt : j < 2 ^ k) (ok : o.Ok okK k) :
    (update k j o : Alg (S ⊞ _) _).Abides cells inside ⊤ := by
  refine .ask ⟨by omega, ok⟩ fun _ _ => .map (.forEach (fun _ p => p < 2 ^ (k + 1)) (by omega) fun _ _ _ p _ lt => ?_)
    fun _ _ => trivial
  exact (abides_entry (by omega)).bind fun a ha => (abides_entry (by omega)).bind fun b hb =>
    .ask ⟨by omega, ha.best hb⟩ fun _ _ => .pure (by omega)

/-- The operations keep to the first `2 ^ (k + 1)` cells. -/
theorem abides_ops {q : QueueQ κ} (h : Allowed okK k q) :
    (ops k q : Alg (S ⊞ _) _).Abides cells inside (answers k q) := by
  rcases q with ⟨j, key⟩ | _
  · exact abides_update h.1 (by rintro _ ⟨⟩; exact h.symm)
  · refine (abides_entry (Nat.one_lt_two_pow k.succ_ne_zero)).bind ?_
    rintro (_ | x) ok
    · exact .pure nofun
    · exact (abides_update (ok x rfl).2 (by simp [Cell.Ok])).map fun _ _ => by rintro _ ⟨⟩; exact (ok x rfl).2

theorem unmarked_ops (q : QueueQ κ) : (ops k q : Alg (S ⊞ _) _).Unmarked := by
  cases q <;> simp [ops, update, climb, entry, Option.forall]

/-! ## Encodings -/

variable [Enc κ]

/-- The index and the key that are put in. -/
@[expose] def view : QueueQ κ → Option (ℕ × κ)
  | .push j key => some (j, key)
  | .pop => none

instance : Enc (QueueQ κ) := ⟨fun q => enc (view q)⟩

@[instance_reducible] instance : InterfaceCode (queueSig κ) := ⟨enc, fun
  | .push .. => inferInstanceAs (Enc Unit)
  | .pop => inferInstanceAs (Enc (Option ℕ))⟩

@[instance_reducible] instance (q : QueueQ κ) : Enc ((queueSig κ).Answer q) := InterfaceCode.a (S := queueSig κ) q

end QL.Queue

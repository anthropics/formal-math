/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Consistency.Runs.Weights
public import QLStatement.Base.Tie.Circuit.Clocked
import QL.Quantum.Built.OneCircuit.Branch

/-! # Consistency, Corollary 9.9 of paper 1: the execution of a given program cannot choose or omit an outcome -/

public section

open scoped ENNReal ComplexOrder

namespace QL.Consistency

open Crypto Deferred Matrix QAct Banks

variable {base W N : ℕ} {ops : List (Operation × Bool)} {parts parts' : List (List QAct)}

/-- The qubits from the number `top` on are zero. -/
private def Clean (top : ℕ) (σ : Crypto.QState W) : Prop :=
  ∀ x y, σ x y ≠ 0 → ∀ i ≥ top, ¬x.getLsbD i ∧ ¬y.getLsbD i

/-- The gates act on cells below `N`. -/
@[expose] def OnCells (N : ℕ) (ops : List (Operation × Bool)) : Prop :=
  ∀ U cs b, (.inl (U, cs), b) ∈ ops → ∀ j : Fin U.1, cs.getD j 0 < N

/-- The gates of a branch that is stopped after `T` steps act on the first `3 T` cells. -/
theorem onCells_of_timed {A : Prog Empty Empty} {ps β T m past} {x : BitVec β} {y : Option (BitVec m)}
    (h : Timed A ps (toWords x) T ops past y) : OnCells (3 * T) ops := fun U cs b mem j => by
  have performs := (h.performs (write := fun _ _ => false) (z := 0#0) nofun).1
  obtain inside | outside := lt_or_ge j.1 cs.length
  · exact performs.cells _ mem _ (by simp [inside])
  · have short := performs.length
    have pos := List.length_pos_of_mem mem
    simp only [List.getD_eq_default _ _ outside]
    omega

/-- The operations with their outcomes determine the answer. -/
theorem answer_eq_of_timed {A : Prog Empty Empty} {ps β T m past past'} {x : BitVec β} {y y' : Option (BitVec m)}
    (h : Timed A ps (toWords x) T ops past y) (h' : Timed A ps (toWords x) T ops past' y') : y = y' := by
  let word (y : Option (BitVec m)) : BitVec (m + 1) := y.elim 0 (·.concat true)
  have out {past y} (h : Timed A ps (toWords x) T ops past y) :=
    (h.performs (write := fun y k => (word y).getLsbD k) (z := word y) fun _ _ => rfl).1.out
  have same : word y = word y' := BitVec.eq_of_getLsbD_eq fun k lt => congrFun ((out h).symm.trans (out h')) ⟨k, lt⟩
  obtain _ | y := y <;> obtain _ | y' := y'
  · rfl
  · simpa [word] using congrArg (·.getLsbD 0) same
  · simpa [word] using congrArg (·.getLsbD 0) same
  · exact congrArg some (BitVec.eq_of_getLsbD_eq fun k _ => by simpa [word] using congrArg (·.getLsbD (k + 1)) same)

/-- The acts of the parts carry out the operations. -/
private abbrev Parts (W base N : ℕ) (parts : List (List QAct)) (ops : List (Operation × Bool)) : Prop :=
  List.Forall₂ (fun l o => QAct.Do W (base + N) l (Operation.apply base ⟨_, ·⟩ o) ∧ QAct.Find l o.2) parts ops

private theorem exists_clean {σ : Crypto.QState W} (clean : Clean (base + N) σ) {o} (cells : OnCells N [o]) :
    ∃ τ, Clean (base + N) τ ∧ Operation.apply base ⟨W, σ⟩ o = ⟨W, τ⟩ := by
  obtain ⟨⟨U, cs⟩ | c, b⟩ := o
  · simp only [Operation.apply]
    cases found : qubits id W W U.1 fun j => base + cs.getD j 0 with
    | none => exact ⟨σ, clean, rfl⟩
    | some q =>
      have place j : (q.1 j).1 = base + cs.getD j 0 := by
        simp only [qubits] at found
        split at found
        · split at found <;> cases found
          rfl
        · cases found
      have same {x y} (ne : onQubits U.2 q.1 x y ≠ 0) (i) (high : i ≥ base + N) : x.getLsbD i = y.getLsbD i := by
        obtain low | out := lt_or_ge i W
        · simpa [← BitVec.getLsbD_eq_getElem] using (ite_ne_right_iff.1 ne).1 ⟨i, low⟩ fun j e => by
            have low := cells U cs b (by simp) j
            have same : base + cs.getD j 0 = i := (place j).symm.trans (congrArg Fin.val e)
            omega
        · rw [BitVec.getLsbD_of_ge _ _ out, BitVec.getLsbD_of_ge _ _ out]
      refine ⟨_, fun x y ne i high => ?_, rfl⟩
      simp only [QState.conj, mul_apply, conjTranspose_apply] at ne
      obtain ⟨y', -, right⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨x', -, left⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul right)
      rw [same (left_ne_zero_of_mul left) i high, same (star_ne_zero.1 (right_ne_zero_of_mul right)) i high]
      exact clean _ _ (right_ne_zero_of_mul left) i high
  · simp only [Operation.apply, QAct.apply]
    split
    · exact ⟨_, fun x y ne => clean x y (ite_ne_right_iff.1 ne).2, rfl⟩
    · exact ⟨σ, clean, rfl⟩

private theorem Parts.after (h : Parts W base N parts ops) (cells : OnCells N ops) {σ : Crypto.QState W}
    (clean : Clean (base + N) σ) : after ⟨W, σ⟩ parts.flatten = ops.foldl (Operation.apply base) ⟨W, σ⟩ := by
  induction h generalizing σ with
  | nil => rfl
  | @cons _ o _ _ first _ ih =>
    obtain ⟨τ, clean', e⟩ := exists_clean clean (o := o) fun U cs b mem => cells U cs b (by simp_all)
    rw [List.flatten_cons, QAct.after, List.foldl_append, (first.1 σ clean).trans e, List.foldl_cons, e]
    exact ih (fun U cs b mem => cells U cs b (.tail _ mem)) clean'

/-- The number of measurements that find a one. -/
private def ones (l : List QAct) : ℕ := (l.filterMap outcome).count true

private theorem ones_append (l l' : List QAct) : ones (l ++ l') = ones l + ones l' := by simp [ones]

private theorem ones_of_find {l b} (h : QAct.Find l b) : ones l = b.toNat := by
  unfold ones QAct.Find at *
  generalize l.filterMap outcome = found at h ⊢
  obtain _ | ⟨a, found⟩ := found
  · simpa using congrArg Bool.toNat (h 0)
  have later : found.count true = 0 := List.count_eq_zero.2 fun mem => by
    obtain ⟨i, inside, one⟩ := List.getElem_of_mem mem
    simpa [inside, one] using h (i + 1)
  obtain rfl : a = b := by simpa using h 0
  cases a <;> simp [later]

private theorem Parts.ones_eq (h : Parts W base N parts ops) (h' : Parts W base N parts' ops) :
    ones parts.flatten = ones parts'.flatten := by
  induction h generalizing parts' with
  | nil => cases h'; rfl
  | cons first _ ih =>
    obtain _ | ⟨first', h'⟩ := h'
    rw [List.flatten_cons, List.flatten_cons, ones_append, ones_append, ones_of_find first.2, ones_of_find first'.2,
      ih h']

/-- Two lists of parts for the same operations part at a measurement. Before the first one finds a one there, it has
carried out some of the operations and measured nothing since; the second one carries these out only later. -/
private theorem Parts.fork (h : Parts W base N parts ops) (h' : Parts W base N parts' ops) {x q r r'}
    (one : parts.flatten = x ++ read q true :: r) (zero : parts'.flatten = x ++ read q false :: r') :
    ∃ ps ps' os os' y y', ops = os ++ os' ∧ Parts W base N ps os ∧ Parts W base N ps' os ∧ x = ps.flatten ++ y ∧
      y.filterMap outcome = [] ∧ ps'.flatten = x ++ read q false :: y' := by
  obtain ⟨ps, y, y₁, qs, rfl, rfl⟩ : ∃ ps y y₁ qs, parts = ps ++ (y ++ read q true :: y₁) :: qs ∧
      x = ps.flatten ++ y := by
    obtain ⟨as, _, rfl, rfl, rest⟩ | ⟨as, y, _, y₁, qs, rfl, rfl, ⟨⟩⟩ := List.flatten_eq_append_iff.1 one
    · obtain ⟨empty, y₁, qs, rfl, nil, -⟩ := List.flatten_eq_cons_iff.1 rest.symm
      exact ⟨as ++ empty, [], y₁, qs, by simp, by simpa using nil⟩
    · exact ⟨as, y, y₁, qs, rfl, rfl⟩
  obtain ⟨os, o, os', rfl, done, here⟩ : ∃ os o os', ops = os ++ o :: os' ∧ Parts W base N ps os ∧
      QAct.Find (y ++ read q true :: y₁) o.2 := by
    have rest := List.forall₂_drop_append _ _ _ h.flip
    generalize e : ops.drop ps.length = later at rest
    obtain _ | ⟨here, -⟩ := rest
    exact ⟨_, _, _, by rw [← e, List.take_append_drop], (List.forall₂_take_append _ _ _ h.flip).flip, here.2⟩
  have first : y.filterMap outcome = [] ∧ o.2 = true := by
    simpa [List.getD_eq_getElem?_getD, outcome] using here (y.filterMap outcome).length
  obtain ⟨ps', l, qs', rfl, done', here'⟩ : ∃ ps' l qs', parts' = ps' ++ l :: qs' ∧ Parts W base N ps' os ∧
      QAct.Find l o.2 := by
    have rest := List.forall₂_drop_append _ _ _ h'
    generalize e : parts'.drop os.length = later at rest
    obtain _ | ⟨here, -⟩ := rest
    exact ⟨_, _, _, by rw [← e, List.take_append_drop], List.forall₂_take_append _ _ _ h', here.2⟩
  rw [List.flatten_append, List.flatten_cons] at zero
  obtain ⟨z, early, rest⟩ | ⟨_ | ⟨_, y'⟩, late, rest⟩ := List.append_eq_append_iff.1 zero
  case inr.cons => exact ⟨ps, ps', os, _, y, y', rfl, done, done', rfl, first.1, (List.cons.inj rest).1 ▸ late⟩
  case' inr.nil => obtain ⟨z, early, rest⟩ : ∃ z, ps.flatten ++ y = ps'.flatten ++ z ∧
    l ++ qs'.flatten = z ++ read q false :: r' := ⟨[], by simpa using late.symm, by simpa using rest.symm⟩
  all_goals
    have silent : ones z = 0 := by
      have counted := congrArg ones early
      rw [ones_append, ones_append, done.ones_eq done'] at counted
      simpa [ones, first.1, eq_comm] using counted
    have head := here' 0
    have found := congrArg (·.filterMap outcome) rest
    simp only [List.filterMap_append, List.filterMap_cons, outcome] at found
    unfold ones at silent
    generalize l.filterMap outcome = a, z.filterMap outcome = c at head found silent
    rw [first.2] at head
    obtain _ | ⟨_, a⟩ := a <;> cases head
    obtain _ | ⟨_ | _, c⟩ := c <;> simp at found silent

/-! ## The branches of a program -/

variable {T : Set Events} {v : Events}

private theorem bankAt_acts (v : Events) (l : List QAct) : bankAt (v ++ l.map .act) = after (bankAt v) l := by
  rw [bankAt, List.foldl_append, foldl_acts]

private theorem trace_acts_le (v : Events) (l : List QAct) :
    (bankAt (v ++ l.map .act)).qs.trace ≤ (bankAt v).qs.trace := by
  induction l generalizing v with
  | nil => exact (congrArg (fun v => (bankAt v).qs.trace) (List.append_nil v)).le
  | cons a l ih =>
    rw [List.map_cons, List.append_cons]
    refine (ih _).trans ?_
    have next (a) : bankAt (v ++ [.act a]) = apply (bankAt v) a := bankAt_acts v [a]
    by_cases measured : ∃ q b, a = read q b ∧ q < (bankAt v).W
    · obtain ⟨q, b, rfl, inside⟩ := measured
      have nonneg (b) := trace_nonneg (v ++ [.act (read q b)])
      rw [← trace_read _ inside, ← next, ← next]
      cases b
      exacts [le_add_of_nonneg_right (nonneg _), le_add_of_nonneg_left (nonneg _)]
    · rw [next, trace_apply _ fun q b e => not_lt.1 fun inside => measured ⟨q, b, e, inside⟩]

private theorem trace_unread (K : QBank) {l : List QAct} (unread : l.filterMap outcome = []) :
    (after K l).qs.trace = K.qs.trace := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    cases a
    case read => cases unread
    all_goals exact (ih _ unread).trans (trace_apply K nofun)

/-- Branches that carry out the same operations do not part before one of them has finished. -/
private theorem Parts.comparable (tree : Branching T) {σ : Crypto.QState W} (bank : bankAt v = ⟨W, σ⟩)
    (clean : Clean (base + N) σ) (cells : OnCells N ops) (h : Parts W base N parts ops) (h' : Parts W base N parts' ops)
    (seen : Begins T (v ++ parts.flatten.map .act)) (seen' : Begins T (v ++ parts'.flatten.map .act)) :
    parts.flatten <+: parts'.flatten ∨ parts'.flatten <+: parts.flatten := by
  have apart {parts parts' x q r r'} (h : Parts W base N parts ops) (h' : Parts W base N parts' ops)
      (seen : Begins T (v ++ parts.flatten.map .act))
      (one : parts.flatten = x ++ read q true :: r) (zero : parts'.flatten = x ++ read q false :: r')
      (inside : q < (bankAt (v ++ x.map .act)).W) : False := by
    obtain ⟨ps, ps', os, os', y, y', rfl, done, done', before, unread, later⟩ := h.fork h' one zero
    have early : OnCells N os := fun U cs b mem => cells U cs b (List.mem_append_left _ mem)
    have next (b) : bankAt (v ++ (x ++ [read q b]).map .act) = apply (bankAt (v ++ x.map .act)) (read q b) := by
      simp [afterEvent]
    have weight : (bankAt (v ++ x.map .act)).qs.trace = (bankAt (v ++ ps'.flatten.map .act)).qs.trace := by
      rw [bankAt_acts, bankAt_acts, before, QAct.after, List.foldl_append, ← QAct.after, trace_unread _ unread,
        ← QAct.after, bank, done.after early clean, done'.after early clean]
    have lost : (bankAt (v ++ (x ++ [read q true]).map .act)).qs.trace = 0 := by
      have le := trace_acts_le (v ++ (x ++ [read q false]).map .act) y'
      rw [List.append_assoc, ← List.map_append, List.append_assoc, List.singleton_append, ← later, ← weight,
        ← trace_read _ inside, ← next, ← next] at le
      exact le_antisymm (by simpa using le) (trace_nonneg _)
    have occurs : Begins T (v ++ (x ++ [read q true]).map .act) :=
      Begins.left (l := r.map .act) (by simpa [one] using seen)
    exact tree.through_ne_zero occurs (le_zero_iff.1 (tree.through_le.trans_eq (by simp only [weightAt, lost]; simp)))
  obtain ⟨x, fork⟩ : ∃ x, parts.flatten <+: parts'.flatten ∨ parts'.flatten <+: parts.flatten ∨ ∃ a a' r r', a ≠ a' ∧
      parts.flatten = x ++ a :: r ∧ parts'.flatten = x ++ a' :: r' := by
    generalize parts.flatten = l, parts'.flatten = l'
    induction l generalizing l' with
    | nil => exact ⟨[], .inl List.nil_prefix⟩
    | cons a l ih =>
      obtain _ | ⟨a', l'⟩ := l'
      · exact ⟨[], .inr (.inl List.nil_prefix)⟩
      obtain rfl | ne := eq_or_ne a a'
      · obtain ⟨x, fork⟩ := ih l'
        exact ⟨a :: x, by simpa using fork⟩
      · exact ⟨[], .inr (.inr ⟨a, a', l, l', ne, rfl, rfl⟩)⟩
  obtain le | le | ⟨a, a', r, r', ne, e, e'⟩ := fork
  · exact .inl le
  · exact .inr le
  obtain same | ⟨q, b, b', inside, ⟨⟩, ⟨⟩⟩ := tree.parts (v ++ x.map .act) (.act a) (.act a')
    (.left (l := r.map .act) (by simpa [e] using seen)) (.left (l := r'.map .act) (by simpa [e'] using seen'))
  · exact (ne (Event.act.inj same)).elim
  · cases b <;> cases b'
    exacts [(ne rfl).elim, (apart h' h seen' e' e inside).elim, (apart h h' seen e e' inside).elim,
      (ne rfl).elim]

/-- CONSISTENCY of `CarriedOut`. The branches of a program that carry out `ops` on new qubits after the events `v` weigh
at most what the operations themselves leave of the weight: an outcome cannot be chosen. -/
theorem total_carriedOut_le (tree : Branching T) (cells : OnCells N ops) (n : ℕ) :
    let new := fresh (bankAt v).W n
    total weightAt (fun r (_ : Unit) => r ∈ T ∧ ∃ l, CarriedOut N ops (new :: l) ∧ v ++ (new :: l).map .act <+: r) 1 ≤
      .ofReal (ops.foldl (Operation.apply (bankAt v).W) (apply (bankAt v) new)).qs.trace.re := by
  intro new
  let start := v ++ [.act new]
  have bank : bankAt start = ⟨_, (bankAt v).qs.extend n⟩ := bankAt_acts v [new]
  have clean : Clean ((bankAt v).W + N) ((bankAt v).qs.extend n) := fun x y ne i high => by
    have zero {x : BitVec ((bankAt v).W + n)} (h : x.extractLsb' (bankAt v).W n = 0) : ¬x.getLsbD i := by
      obtain ⟨j, rfl⟩ : ∃ j, i = (bankAt v).W + j := ⟨i - (bankAt v).W, by omega⟩
      obtain low | out := lt_or_ge j n
      · simpa [low] using congrArg (·.getLsbD j) h
      · simp [BitVec.getLsbD_of_ge _ _ (Nat.add_le_add_left out _)]
    exact (ite_ne_right_iff.1 ne).1.imp zero zero
  let Cut (parts) := Parts ((bankAt v).W + n) (bankAt v).W N parts ops ∧ Begins T (start ++ parts.flatten.map .act)
  have cut r (h : r ∈ T ∧ ∃ l, CarriedOut N ops (new :: l) ∧ v ++ (new :: l).map .act <+: r) :
      ∃ parts, Cut parts ∧ start ++ parts.flatten.map .act <+: r := by
    obtain ⟨mem, l, ⟨_, _, parts, idle, last, -, carried, -, -, e⟩, begins⟩ := h
    obtain ⟨⟨⟩, rfl⟩ : fresh _ _ = fresh _ _ ∧ _ := List.cons.inj e
    have first : start ++ parts.flatten.map .act <+: r :=
      (List.prefix_append _ ((idle ++ last ++ [free n]).map .act)).trans (by simpa [start] using begins)
    exact ⟨parts, ⟨carried, r, mem, first⟩, first⟩
  by_cases started : ∃ parts, Cut parts
  · obtain ⟨parts, ⟨carried, seen⟩, least⟩ := (InvImage.wf (·.flatten.length) Nat.lt_wfRel.wf).has_min _ started
    refine (total_mono fun r _ h => ?_).trans ((tree.through_le (v := start ++ parts.flatten.map .act)).trans_eq ?_)
    · obtain ⟨parts', ⟨carried', seen'⟩, begins⟩ := cut r h
      refine ⟨h.1, .trans ((List.prefix_append_right_inj _).2 (.map _ ?_)) begins⟩
      obtain le | le := carried.comparable tree bank clean cells carried' seen seen'
      · exact le
      · rw [le.eq_of_length_le (not_lt.1 (least _ ⟨carried', seen'⟩))]
    · rw [weightAt, bankAt_acts, bank, carried.after cells clean]
      rfl
  · exact (total_mono (R' := ⊥) fun r _ h => (started ((cut r h).imp fun _ => (·.1))).elim).trans (by simp [total])

/-- CONSISTENCY of `QAct.Do`: a measurement cannot be left out, nor can it have the other outcome. -/
theorem not_do_read (cell : 0 < N) (room : base + N ≤ W) (b : Bool) :
    ¬QAct.Do W (base + N) [] (Operation.apply base ⟨W, ·⟩ (.inr 0, b)) ∧
    ¬QAct.Do W (base + N) [.read base (!b)] (Operation.apply base ⟨W, ·⟩ (.inr 0, b)) := by
  have lt : base < W := by omega
  let word (c : Bool) : BitVec W := if c then .twoPow W base else 0
  have bit (c) : (word c)[base] = c := by cases c <;> simp [word]
  have clean (c) : ∀ x y, QState.basis (word c) x y ≠ 0 → ∀ i ≥ base + N, ¬x.getLsbD i ∧ ¬y.getLsbD i := by
    have high i (hi : i ≥ base + N) : ¬(word c).getLsbD i := by cases c <;> simp [word]; omega
    simpa +contextual [QState.basis] using high
  have read (c σ) : QAct.apply ⟨W, σ⟩ (.read base c) = ⟨W, σ.measured ⟨base, lt⟩ c⟩ := dite_eq_left lt
  constructor <;> intro h <;> have same := h _ (clean (!b)) <;>
    simp only [Operation.apply, List.foldl, Nat.add_zero, read] at same <;>
    simpa [QState.measured, QState.basis, bit] using congrFun₂ (eq_of_heq (QBank.mk.inj same).2) (word !b) (word !b)

/-- The cut into parts cannot hide an outcome: a one that is found and flipped does not count as a zero. -/
example (q : ℕ) : ¬QAct.Find [gate .x fun _ => q, read q true, gate .x fun _ => q] false := fun h => nomatch h 0

end QL.Consistency

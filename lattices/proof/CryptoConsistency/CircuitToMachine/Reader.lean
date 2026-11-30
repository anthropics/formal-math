/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Models.Circuits
public import Crypto.Lang.Proc
public import Crypto.Lang.Program.Poly

/-! # Reading the description of a circuit

A description is read word by word. `k` counts the numbers still to be read before the next opcode (4: the description
has ended), `g` holds the opcode, `a` and `b` the last two numbers read and `c` the number being read. The width is read
like the wire of a gate with opcode 0, which is no gate. `readEntry` finds the gate whose words end at a given
position; these gates, position after position, are those of the circuit (`filterMap_entry`). -/

namespace Crypto.Complexity.CircuitToMachine

open Crypto.Lang ITree QCirc

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {w B : ℕ}

/-! ## The procedures -/

/-- Read the word `x`. Opcodes 1 to 4 announce one number, 5 two, 6 three. A nonzero word adds 1 to `c`, but not beyond
`w`: on natural numbers, `c + 1 - (c + 1 - w)` is the minimum of `c + 1` and `w`. -/
proc feed {w : ℕ} (size w) (in x : word) (var k g : word) (var a b c : idx (w + 1)) :=
  if k = 0 then
    g := x
    if x = 0 then k := 4 else if x < 5 then k := 1 else k := x - 3
  else
    if x ≠ 0 then c := c + 1 - (c + 1 - w) else
      if k < 4 then
        a := b; b := c; c := 0
        k := k - 1

/-- Read the first `t` words of `d`. -/
proc feedTo {w B : ℕ} (size w B) (in d : vec B) (in t : idx B) (var k g : word) (var a b c : idx (w + 1)) :=
  for x in d, j in range B do
    if j < t then (feed (w := w)) x k g a b c

/-- The opcode (0 if none) and the last three numbers of the gate of `d` whose words end at `t`. -/
public proc readEntry {w B : ℕ} (size w B) (in d : vec B) (in t : idx B) (var g : word) (var a b c : idx (w + 1)) :=
  g := 0; a := 0; b := 0; c := 0
  var k : word := 1
  (feedTo (w := w)) d t k g a b c
  if k ≠ 1 then g := 0
  if d[t] ≠ 0 then g := 0

/-- Reading an entry takes polynomial time. -/
public theorem poly_readEntry {Θ : ℕ → QSig Ω Ξ} {w B : ℕ → ℕ} (hw : PolyBd w) (hB : PolyBd B) :
    Stmt.Poly fun n => readEntry (Θ := Θ n) (w := w n) (B := B n) := by
  poly_stmt

/-! ## Their meaning -/

/-- The values of `g`, `a`, `b`, `c`. -/
public abbrev Entry (w : ℕ) : Type := Word × Fin (w + 1) × Fin (w + 1) × Fin (w + 1) × Unit

/-- The values of `k`, `g`, `a`, `b`, `c`. -/
abbrev State (w : ℕ) : Type := Word × Entry w

/-- The gate with the opcode `g`, if any. -/
@[expose] public def gateOfCode (g : Word) : Option Gate := [Gate.x, .h, .s, .t, .cnot, .ccx].find? (gateCode · = g)

/-- `gateOfCode` inverts `gateCode`. -/
public theorem gateOfCode_eq_some {g : Word} {G : Gate} : gateOfCode g = some G ↔ g = gateCode G :=
  ⟨fun h => (of_decide_eq_true (List.find?_some (p := (gateCode · = g)) h)).symm, by rintro rfl; cases G <;> rfl⟩

/-- The gate that an entry names, if any: its wires are the last of the three numbers. -/
@[expose] public def Entry.raw : Entry w → Option RawGate
  | (g, a, b, c, ()) => (gateOfCode g).map fun G => (G, [a.1, b.1, c.1].drop (3 - G.numQubits))

namespace State

/-- The state before the first word. -/
abbrev start (w : ℕ) : State w := (1, 0, 0, 0, 0, ())

/-- The state after the word `x`. -/
def feed : State w → Word → State w
  | (k, g, a, b, c, ()), x =>
    if k = 0 then (if x = 0 then 4 else if x < 5 then 1 else x - 3, x, a, b, c, ())
    else if x ≠ 0 then (k, g, a, b, ⟨c + 1 - (c + 1 - w), by omega⟩, ())
    else if k < 4 then (k - 1, g, b, c, 0, ()) else (k, g, a, b, c, ())

/-- The entry at the word `x`: the opcode is kept if `x` closes the last number of a gate. -/
def entry : State w → Word → Entry w
  | (k, g, abc), x => (if k = 1 ∧ x = 0 then g else 0, abc)

end State

/-- The entry at position `t` of `d`. -/
public def entry (w : ℕ) (d : Fin B → Word) (t : Fin B) : Entry w :=
  (((List.ofFn d).take t).foldl State.feed (State.start w)).entry (d t)

theorem den_feed (x : Word) (s : State w) : ⟦feed (Θ := Θ)⟧ { x } s = .done (s.feed x) := by
  obtain ⟨k, g, a, b, c, ⟨⟩⟩ := s
  run_proc [feed, State.feed]
  split_ifs <;> first | rfl | contradiction

theorem den_feedTo (d : Fin B → Word) (t : Fin B) (s : State w) :
    ⟦feedTo (Θ := Θ)⟧ { d, t } s = .done (((List.ofFn d).take t).foldl State.feed s) := by
  run_proc [feedTo, den_feed]
  refine congrArg done ((foldl_inv (fun i u => u = ((List.ofFn d).take (min i t)).foldl State.feed s) (by simp)
    fun i u e => ?_).trans (by simp))
  by_cases h : i.1 < t.1
  · simp [h, e, Nat.min_eq_left h.le, List.take_add_one]; rfl
  · simp [h, e, Nat.min_eq_right (Nat.le_of_not_lt h), Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt h))]

/-- `readEntry` computes `entry`. -/
public theorem den_readEntry (d : Fin B → Word) (t : Fin B) (e : Entry w) :
    ⟦readEntry (Θ := Θ)⟧ { d, t } e = .done (entry w d t) := by
  obtain ⟨g, a, b, c, ⟨⟩⟩ := e
  have read := den_feedTo (Θ := Θ) d t (State.start w)
  rw [entry]
  generalize List.foldl .. = s at read
  run_proc [readEntry, show ⟦feedTo⟧ _ { k := 1, g := 0, a := ⟨0, _⟩, b := ⟨0, _⟩, c := ⟨0, _⟩ } = _ from read,
    State.entry, BitVec.xor_eq_zero_iff]
  split_ifs <;> simp_all <;> rfl

/-! ## The entries of a description are its gates -/

namespace State

/-- The gates named on reading a list of words. -/
def named (s : State w) : List Word → List RawGate
  | [] => []
  | x :: l => (s.entry x).raw.toList ++ (s.feed x).named l

theorem named_ofFn (s : State w) (d : Fin B → Word) : s.named (List.ofFn d) =
    (List.ofFn fun t : Fin B => (((List.ofFn d).take t).foldl feed s).entry (d t)).filterMap Entry.raw := by
  induction B generalizing s with
  | zero => rfl
  | succ B ih =>
    rw [List.ofFn_succ, named, ih, List.ofFn_succ, List.filterMap_cons]
    cases h : (s.entry (d 0)).raw <;> simp [h]

theorem named_of_ended (e : Entry w) (l : List Word) : named (4, e) l = [] := by
  induction l generalizing e with
  | nil => rfl
  | cons x _ ih => rw [named, feed]; split_ifs <;> first | contradiction | exact ih _

/-- From `s`, the words `l` name the gates `gs` and lead to `s'`. -/
abbrev Reads (s : State w) (l : List Word) (s' : State w) (gs : List RawGate) : Prop :=
  ∀ rest, s.named (l ++ rest) = gs ++ s'.named rest

theorem Reads.append {s s' s'' : State w} {l l' gs gs'} (h : Reads s l s' gs) (h' : Reads s' l' s'' gs') :
    Reads s (l ++ l') s'' (gs ++ gs') :=
  fun _ => by rw [List.append_assoc, h, h', List.append_assoc]

theorem reads_unary {k : Word} (hk : k ≠ 0) (hk' : k < 4) (g : Word) (a b c : Fin (w + 1)) {i : ℕ} (v : Fin (w + 1))
    (hv : v = c + i) : Reads (k, g, a, b, c, ()) (unary i) (k - 1, g, b, v, 0, ())
      (Entry.raw (if k = 1 then g else 0, a, b, v, ())).toList := by
  induction i generalizing c with
  | zero =>
    obtain rfl : v = c := Fin.ext hv
    simp [Reads, unary, feed, named, entry, show k < 4#_ from hk', show ¬k = 0#_ from hk]
  | succ i ih =>
    refine Reads.append (l := [1]) (gs := []) ?_ (ih ⟨c + 1 - (c + 1 - w), by omega⟩ (by simp only; omega))
    simp [Reads, feed, named, entry, show ¬k = 0#_ from hk]; rfl

theorem reads_gate {m : ℕ} (h : m ≤ w) (p : Placed m) (g : Word) (a b : Fin (w + 1)) :
    ∃ g' a' b', Reads (0, g, a, b, 0, ()) (gateWords p.raw.1 p.raw.2) (0, g', a', b', 0, ()) [p.raw] := by
  obtain ⟨G, q, inj⟩ := p
  have wire {k : Word} (hk : k ≠ 0) (hk' : k < 4) (a b : Fin (w + 1)) (j) :=
    reads_unary hk hk' (gateCode G) a b 0 (i := q j) ⟨q j, by omega⟩ (by simp)
  have opcode : Reads (0, g, a, b, 0, ()) [gateCode G] (.ofNat _ G.numQubits, gateCode G, a, b, 0, ()) [] := by
    cases G <;> exact fun _ => rfl
  have stop {s : State w} : Reads s [] s [] := fun _ => rfl
  cases G
  case cnot =>
    exact ⟨_, _, _, opcode.append ((wire (by decide) (by decide) _ _ 0).append
      ((wire (by decide) (by decide) _ _ 1).append stop))⟩
  case ccx =>
    exact ⟨_, _, _, opcode.append ((wire (by decide) (by decide) _ _ 0).append
      ((wire (by decide) (by decide) _ _ 1).append ((wire (by decide) (by decide) _ _ 2).append stop)))⟩
  all_goals exact ⟨_, _, _, opcode.append ((wire (by decide) (by decide) _ _ 0).append stop)⟩

theorem reads_gates {m : ℕ} (h : m ≤ w) (ps : List (Placed m)) (g : Word) (a b : Fin (w + 1)) : ∃ g' a' b',
    Reads (0, g, a, b, 0, ()) (rawWords (ps.map Placed.raw)) (0, g', a', b', 0, ()) (ps.map Placed.raw) := by
  induction ps generalizing g a b with
  | nil => exact ⟨_, _, _, fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨_, _, _, first⟩ := reads_gate h p g a b
    obtain ⟨_, _, _, others⟩ := ih ..
    exact ⟨_, _, _, first.append others⟩

theorem named_words (C : QCirc) (h : C.width ≤ w) (rest : List Word) :
    (start w).named (C.words ++ rest) = C.gates.map Placed.raw := by
  obtain ⟨g, a, b, gates⟩ := reads_gates h C.gates 0 0 ⟨C.width, by omega⟩
  rw [words_eq, ← List.append_assoc, List.append_assoc _ [0],
    (reads_unary (k := 1) (by decide) (by decide) 0 0 0 0 (i := C.width) _ (by simp)).append gates]
  exact List.append_right_eq_self.2 (named_of_ended (0, a, b, 0, ()) rest)

end State

variable {d : Fin B → Word} {C : QCirc} {rest : List Word}

/-- The entries of a description, followed by any words, name the gates of the circuit in order. -/
public theorem filterMap_entry (hd : List.ofFn d = C.words ++ rest) (h : C.width ≤ w) :
    (List.ofFn (entry w d)).filterMap Entry.raw = C.gates.map Placed.raw :=
  (State.named_ofFn ..).symm.trans (hd ▸ State.named_words C h rest)

/-- A buffer that holds the description has more words than the circuit has wires. -/
public theorem width_le_of_words (hd : List.ofFn d = C.words ++ rest) : C.width ≤ B := by
  have := congrArg List.length hd
  have := C.size_lt_length_words
  simp only [size, List.length_ofFn, List.length_append] at *
  omega

end Crypto.Complexity.CircuitToMachine

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Player
public import QL.Quantum.Expand.Laws

/-! # The host that applies listed circuits to its qubits: the text

The guest asks for a circuit, listed in records. For each record the rows of a table are scanned; a row `[kind, number,
code, p₁, p₂, p₃]` that begins like the record gives the order `code` on the qubits that stand at the places `2 + pᵢ` of
the record. Orders that do not fit the qubits are dropped. The table is computed once, by a program of the tree
machine. -/

public section

namespace QL.Play

open Crypto Crypto.Lang Machine Expand

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-! ## Orders from records -/

/-- `z :=` the number at the place `2 + p`, if there is one. -/
@[expose] proc pick {x ω : ℕ} (pos : 0 < ω) (size x ω) (in p : vec ω) (in a : record x ω) (var z : vec ω) :=
  var one : vec ω
  var j : vec ω
  var c : word := 0
  one[0] := 1
  place : for q in a[2 ..+ 3 + x] do
    equal j p c
    if c ≠ 0 then copy q z
    addInto one j c

/-- An order that is not valid for `lim` qubits is cleared; if `full` is set, there are qubits for all numbers. -/
@[expose] proc check {ω : ℕ} (pos : 0 < ω) (size ω) (in lim : vec ω) (in full : word) (var o : order ω) :=
  var a : word := 0
  var b : word := 0
  var c : word := 0
  var ab : word := 0
  var ac : word := 0
  var bc : word := 0
  let kind := o[0][0]
  less o[1] lim a
  less o[2] lim b
  less o[3] lim c
  equal o[1] o[2] ab
  equal o[1] o[3] ac
  equal o[2] o[3] bc
  if (a &&& b &&& c ||| full) &&& ~~~(ab &&& weq kind 5 ||| (ab ||| ac ||| bc) &&& weq kind 6) = 0 then o := 0

/-- The order that the row gives for the record `a`. -/
@[expose] proc emit {x ω : ℕ} (pos : 0 < ω) (size x ω) (in lim : vec ω) (in full : word) (in a : record x ω)
    (in row : record 1 ω) (var o : order ω) :=
  var c : word := 0
  var e : word := 0
  o := 0
  equal a[0] row[0] c
  equal a[1] row[1] e
  if c &&& e ≠ 0 then
    o[0][0] := row[2][0]
    pick pos row[3] a o[1]
    pick pos row[4] a o[2]
    pick pos row[5] a o[3]
  check pos lim full o

/-- The orders that the table gives for the record `a`. -/
@[expose] proc scan {S x ω : ℕ} (pos : 0 < ω) (size S x ω) (in lim : vec ω) (in full : word) (in a : record x ω)
    (in table : vec S (record 1 ω)) (var os : vec S (order ω)) :=
  for row in table, o in os do emit pos lim full a row o

/-- The order to measure, for a record that names a qubit to be measured at the end. -/
@[expose] proc watch {x ω : ℕ} (pos : 0 < ω) (size x ω) (in lim : vec ω) (in full : word) (in a : record x ω)
    (var o : order ω) :=
  o := 0
  if a[0][0] = 5 then
    o[0][0] := 7
    copy a[2] o[1]
    copy a[2] o[2]
    copy a[2] o[3]
  check pos lim full o

/-- The orders `kind` on the qubits `0, …, 63`. -/
@[expose] proc sweep (kind : Word) {ω : ℕ} (pos : 0 < ω) (size ω) (var os : vec 64 (order ω)) :=
  one : for o in os, i in range 64 do
    o := 0
    o[0][0] := kind
    o[1][0] := ↑i

end

/-! ## Sizes and variables -/

/-- The sizes of the host. -/
structure Dims : Type where
  /-- the words that the guest reads -/
  ℓ : ℕ
  /-- the words that it returns -/
  V : ℕ
  /-- the words for the outcomes of a circuit -/
  U : ℕ
  /-- records have `5 + x` numbers -/
  x : ℕ
  /-- the words of a number -/
  ω : ℕ
  /-- the records of a query -/
  N : ℕ
  /-- the qubits for a circuit -/
  q : ℕ
  /-- the number that the program for the table is given -/
  π : ℕ
  /-- the rows of the table -/
  S : ℕ
  /-- the steps of the tree machine -/
  J : ℕ
  pos : 0 < ω ∧ 0 < N ∧ 0 < q
  small : 3 + x ≤ 2 ^ (64 * ω)
  seen : U ≤ N * ((5 + x) * (ω * 1))
  room : S * ((5 + 1) * (64 * ω)) + (π + ω) * 4 ≤ J

namespace Dims

variable (D : Dims)

/-- The number of bits of a row. -/
abbrev n : ℕ := D.π + D.ω
/-- The number of rows of the heap. -/
abbrev M : ℕ := 256 * D.J
/-- The number of words of a query. -/
abbrev total : ℕ := D.N * ((5 + D.x) * (D.ω * 1))
/-- The number of orders for a query. -/
abbrev P : ℕ := D.N * D.S + D.N
/-- The room for the outcomes. -/
abbrev B : ℕ := D.P + 64 * D.U + 128

@[index_bound] theorem facts : 0 < D.ω ∧ 0 < D.total ∧ D.U ≤ D.total ∧ D.S * ((5 + 1) * (64 * D.ω)) ≤ D.J ∧
    D.n * 4 ≤ D.J :=
  have ⟨_, _, _⟩ := D.pos
  ⟨D.pos.1, by positivity, D.seen, le_of_add_le_left D.room, le_of_add_le_right D.room⟩

theorem number_pos : 0 < D.ω := D.pos.1

theorem total_pos : 0 < D.total := have ⟨_, pos, _⟩ := D.facts; pos

/-- The tree machine has room for four rows. -/
theorem rows_le : D.n * 4 ≤ D.J := le_of_add_le_right D.room

/-- A query as records. -/
@[expose] def records : (Shape.vec D.total .one).Iso (.vec D.N (record D.x D.ω)) :=
  (Shape.flatten (.vec D.N (record D.x D.ω)) nofun).symm

end Dims

/-- The recorder alone. -/
abbrev sig : QSig (Adjoin Empty) Empty := Rec .empty

/-- The sizes and the input. -/
context Input (D : Dims) where
  size D.ℓ D.V D.U D.x D.ω D.N D.q D.π D.S D.J D.n D.M D.total (64 * D.total) (D.P * (4 * D.ω)) ((64 + 64) * (4 * D.ω))
  inp : vec D.ℓ

/-- The areas of the guest, the answers, the tapes, the outcomes and the table. -/
context State (D : Dims) where
  gin : vec D.ℓ
  gout : vec D.V
  qa : vec D.total
  ans : vec D.total
  toss : vec 1
  tape : vec D.P (order D.ω)
  coins : vec (64 + 64) (order D.ω)
  outs : vec D.B
  table : vec D.S (record 1 D.ω)

variable (D : Dims)

/-- The program `e` is loaded and writes the table. -/
@[expose] proc tabulate (e : Code sig D.M) (size D.ω D.π D.S D.J D.n D.M) (var table : vec D.S (record 1 D.ω))
    using sig :=
  var codes : vec 2 (vec D.M)
  var top : vec D.M
  var A : vec D.M (vec D.M)
  var B : vec D.M (vec D.M)
  var ones : vec D.n
  var zero : vec D.n
  var m : vec D.n
  var y : vec D.J
  libOf 2 D.M e codes top A B
  Lang.fill 1 ones[0 ..+ D.π]
  Lang.fill 1 m[0 ..+ D.ω]
  smallW D.M D.J D.n D.rows_le ones zero zero m codes[0] top A B y
  packRecords y[0 ..+ D.S * ((5 + 1) * (64 * D.ω))] table

/-- Before the guest runs. -/
@[expose] proc preP (e : Code sig D.M) (in .. Input D) (var .. State D) (wire idle : vec 0) using sig :=
  tabulate D e table
  copy inp gin

/-- `lim :=` the number of qubits; `full` is set if it does not fit. -/
@[expose] proc limit (size D.ω D.q) (var lim : vec D.ω) (var full : word) using sig :=
  var one : vec D.ω
  var carry : word := 0
  one[0] := 1
  round : for _ in range D.q do
    addInto one lim carry
    full := full ||| carry

/-- The gates for the records. -/
@[expose] proc scanAll (size D.x D.ω D.N D.S) (in lim : vec D.ω) (in full : word) (in asked : vec D.N (record D.x D.ω))
    (in table : vec D.S (record 1 D.ω)) (var tape : vec D.N (vec D.S (order D.ω))) using sig :=
  for a in asked, os in tape do scan D.number_pos lim full a table os

/-- The measurements for the records. -/
@[expose] proc watchAll (size D.x D.ω D.N) (in lim : vec D.ω) (in full : word) (in asked : vec D.N (record D.x D.ω))
    (var tape : vec D.N (order D.ω)) using sig :=
  for a in asked, o in tape do watch D.number_pos lim full a o

/-- The tape for the query: the gates, then the measurements. -/
@[expose] proc compile (in .. Input D) (var .. State D) (wire idle : vec 0) using sig :=
  var lim : vec D.ω
  var full : word := 0
  limit D lim full
  scanAll D lim full (view D.records qa) table (chunk D.N D.S (split (D.N * D.S) D.N tape).1)
  watchAll D lim full (view D.records qa) (split (D.N * D.S) D.N tape).2
  Lang.fill 0 outs[0 ..+ 64 * D.U]

/-- The outcomes become the answer. -/
@[expose] proc reply (in .. Input D) (var .. State D) (wire idle : vec 0) using sig :=
  ans := 0
  packBits (by omega) outs[0 ..+ 64 * D.U] ans[0 ..+ D.U]

/-- The tape for a coin. -/
@[expose] proc prepare (in .. Input D) (var .. State D) (wire idle : vec 0) using sig :=
  sweep 2 D.number_pos (split 64 64 coins).1
  sweep 7 D.number_pos (split 64 64 coins).2
  Lang.fill 0 outs[0 ..+ 64]

/-- The outcomes become the coin. -/
@[expose] proc land (in .. Input D) (var .. State D) (wire idle : vec 0) using sig :=
  packBits (by omega) outs[0 ..+ 64] toss

end QL.Play

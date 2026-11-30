/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Univ
public import QL.Host.Oblivious.Library
public import QL.Host.Oblivious.Fits
public import QL.Machine.Events.Traces
public import Crypto.Lang.Lib.Nat
public import Crypto.Lang.Program.Surface
public import Crypto.Lang.Program.Forward

/-! # The text of the host that writes templates out, and its steps

Papers 2 and 3 (Sections 19.1, 2.1): a circuit with copies of a given circuit is written gate by gate.
Short lists of lines are computed by a program of the tree machine; the long pieces are written record by record.

A long piece is described by seven records. The first holds its kind (`1`, `2`: the steps of the given circuit, forward
or inverted; `3`, `4`: a pattern of three gates for each qubit of a register, upward or downward; `0`: nothing), then
for a copy the number of qubits of the port and the two amounts by which qubits inside and outside the port are moved,
and for a pattern, last, the number of qubits. Three records hold the first pattern, three the increments from one
pattern to the next; in a copy the pattern stands for a measurement. The programs read four rows of bits: `q` the query
of the guest, `h` the first records of the given circuit, `s` the number of the round or the outcomes, `m` the length of
a number in unary. Program `0` writes the short list and the seven records of a round, program `1` the answer for the
guest. The rounds are sent in parts, a query for each; a part that begins with the line `6` is continued. -/

public section

namespace QL.Expand

open Crypto Crypto.Lang Machine

/-- `5 + x` numbers of `ω` words. -/
abbrev record (x ω : ℕ) : Shape := .vec (5 + x) (.vec ω .one)

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-! ## Records -/

/-- `y := z` -/
@[expose] proc copyRecords {n x ω : ℕ} (size n x ω) (in z : vec n (record x ω)) (var y : vec n (record x ω)) :=
  one : for a in z, b in y do
    for c in a, d in b do copy c d

/-- `y := y + z`, number by number. -/
@[expose] proc addRecords {n x ω : ℕ} (size n x ω) (in z : vec n (record x ω)) (var y : vec n (record x ω)) :=
  one : for a in z, b in y do
    number : for c in a, d in b do
      var carry : word := 0
      addInto c d carry

/-- The records whose numbers have the binary digits `y`, one digit a word. -/
@[expose]
proc packRecords {n x ω : ℕ} (size n x ω) (in y : vec (n * ((5 + x) * (64 * ω)))) (var u : vec n (record x ω)) :=
  one : for b in chunk n ((5 + x) * (64 * ω)) y, z in u do
    for e in chunk (5 + x) (64 * ω) b, c in z do packBits (by omega) e c

/-- The binary digits of the numbers of the records, one digit a word. -/
@[expose]
proc unpackRecords {n x ω : ℕ} (size n x ω) (in u : vec n (record x ω)) (var y : vec (n * ((5 + x) * (64 * ω)))) :=
  one : for z in u, b in chunk n ((5 + x) * (64 * ω)) y do
    for c in z, e in chunk (5 + x) (64 * ω) b do unpackBits (by omega) c e

/-- `z := q + lo` if `q < c`, else `q + hi`. -/
@[expose] proc move {ω : ℕ} (size ω) (in c lo hi q : vec ω) (var z : vec ω) :=
  var below : word := 0
  var carry : word := 0
  less q c below
  copy q z
  if below ≠ 0 then addInto lo z carry
  else addInto hi z carry

/-- A gate `g` is written on the qubits that the numbers in `d` assign, inverted if `flip = 3`; for a measurement the
records `p` are written, with the measured qubit as the first qubit. Then `p` is advanced. -/
@[expose] proc moveStep (flip : Word) {x ω : ℕ} (pos : 0 < ω) (size x ω) (in d g : record x ω)
    (in step : vec 3 (record x ω)) (var p o : vec 3 (record x ω)) :=
  if ult (g[0][0] - 1) 2 ≠ 0 then
    o[0][0][0] := g[0][0] ^^^ flip
    copy g[1] o[0][1]
    for q in g[2 ..+ 3 + x], z in o[0][2 ..+ 3 + x] do move d[1] d[2] d[3] q z
  if g[0][0] = 3 then
    copyRecords p o
    copy g[2] o[0][2]
  addRecords step p

/-- As long as `j < w`, the three records `p` are written; then `j` and `p` are advanced. -/
@[expose] proc stamp {x ω : ℕ} (size x ω) (in w one : vec ω) (in step : vec 3 (record x ω)) (var j : vec ω)
    (var p o : vec 3 (record x ω)) :=
  var below : word := 0
  var carry : word := 0
  less j w below
  if below ≠ 0 then copyRecords p o
  addRecords step p
  addInto one j carry

/-- The long piece that `d` describes, from the records `g` of the given circuit or from the pattern `p`. -/
@[expose]
proc longPiece {G x ω : ℕ} (pos : 0 < ω) (size G x ω) (in one : vec ω) (in g : vec G (record x ω)) (in d : record x ω)
    (in step : vec 3 (record x ω)) (var p : vec 3 (record x ω)) (var out : vec G (vec 3 (record x ω))) :=
  var j : vec ω
  if d[0][0] = 1 then
    there : for a in g, o in out do moveStep 0 pos d a step p o
  if d[0][0] = 2 then
    back : for a in g, o in rev out do moveStep 3 pos d a step p o
  if d[0][0] = 3 then
    up : for o in out do stamp d[4] one step j p o
  if d[0][0] = 4 then
    down : for o in rev out do stamp d[4] one step j p o

/-! ## A step of the tree machine on four rows -/

/-- `y :=` what the program `c` writes in `W` steps, given the rows `q`, `h`, `s`, `m`. -/
@[expose] proc smallW (M W n : ℕ) (fits : n * 4 ≤ W) (in q h s m : vec n) (in c top : vec M) (in A B : vec M (vec M))
    (size M n W) (var y : vec W) using Θ :=
  var x : vec W
  var ones : vec W
  var len : vec W
  Lang.fill 1 ones
  Lang.fill 1 len[0 ..+ n * 4]
  copy q x[0 ..+ n]
  copy h x[n ..+ n]
  copy s x[n + n ..+ n]
  copy m x[n + n + n ..+ n]
  (univ M W) x c ones len top A B y

end

/-! ## Sizes and variables -/

/-- The sizes of the host; the short lists are as long as three rows. -/
structure Dims : Type where
  /-- the words that the guest reads -/
  κ : ℕ
  /-- the words that the guest asks and returns -/
  V : ℕ
  /-- those of the `V` words that the programs see -/
  U : ℕ
  /-- the bits by which rows are longer than what they hold -/
  P : ℕ
  /-- records have `5 + x` numbers -/
  x : ℕ
  /-- the words of a number -/
  ω : ℕ
  /-- the steps of the tree machine -/
  J : ℕ
  /-- a bound for the records of the given circuit -/
  G : ℕ
  /-- the rounds for a part -/
  N : ℕ
  /-- a listing has at most `2 ^ K` parts -/
  K : ℕ
  count : 2 ^ K * N ≤ 2 ^ (64 * ω) ∧ G ≤ 2 ^ (64 * ω)
  pos : 0 < U ∧ 0 < ω ∧ κ < G ∧ 0 < N
  seen : U ≤ V ∧ 64 * V ≤ J
  room : let n := 64 * U + P + (κ + 1) * ((5 + x) * (64 * ω)); (3 * n + 8) * ((5 + x) * (64 * ω)) + n * 4 ≤ J

namespace Dims

variable (D : Dims)

/-- The number of bits of a row. -/
abbrev n : ℕ := 64 * D.U + D.P + (D.κ + 1) * ((5 + D.x) * (64 * D.ω))
/-- The number of rows of the heap. -/
abbrev M : ℕ := 256 * D.J
/-- The number of records for a short list of lines. -/
abbrev L : ℕ := 3 * D.n + 1
/-- What a round writes. -/
abbrev part : Shape := .prod (.vec D.L (record D.x D.ω)) (.vec D.G (.vec 3 (record D.x D.ω)))
/-- The number of words of a query of the host. -/
abbrev total : ℕ := D.N * (D.L * ((5 + D.x) * (D.ω * 1)) + D.G * (3 * ((5 + D.x) * (D.ω * 1))))
/-- The names of the host: the recorder, the coin and the oracle. -/
abbrev sig : QSig (Adjoin (Adjoin (Adjoin Empty))) Empty := Rec (oracleAndCoin (64 * D.total))

@[index_bound] theorem facts : 0 < D.U ∧ 0 < D.ω ∧ D.κ < D.G ∧ (D.L + 7) * ((5 + D.x) * (64 * D.ω)) ≤ D.J ∧
    D.n * 4 ≤ D.J ∧ D.U ≤ D.total ∧ 64 * D.U + 64 * D.ω ≤ D.n ∧ D.U ≤ D.V ∧ 64 * D.V ≤ D.J := by
  have ⟨hU, hω, hG, rounds⟩ := D.pos
  have room := D.room
  refine ⟨hU, hω, hG, le_of_add_le_left room, le_of_add_le_right room, ?_, Nat.add_le_add (Nat.le_add_right ..) ?_,
    D.seen⟩
  · exact le_trans (le_add_right (le_trans (by unfold L n; omega) (Nat.le_mul_of_pos_right _ (by positivity))))
      (Nat.le_mul_of_pos_left _ rounds)
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ D.κ.succ_pos)

theorem number_pos : 0 < D.ω := D.pos.2.1

theorem rounds_pos : 0 < D.N := D.pos.2.2.2

theorem rows_le : D.n * 4 ≤ D.J := le_of_add_le_right D.room

theorem cap : D.K ≤ 64 * D.ω :=
  (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ D.rounds_pos).trans D.count.1)

/-- The number of a round fits into a number. -/
theorem lt_count {r i : ℕ} (parts : r ≤ 2 ^ D.K) (hi : i < r * D.N) : i < 2 ^ (64 * D.ω) :=
  hi.trans_le ((Nat.mul_le_mul_right _ parts).trans D.count.1)

@[index_bound] theorem inW_ask : D.sig.inW (some (some none)) = 64 * D.total := rfl
@[index_bound] theorem outW_ask : D.sig.outW (some (some none)) = 64 * D.total := rfl

/-- A query as the parts that the rounds write. -/
@[expose] def parts : (Shape.vec D.total .one).Iso (.vec D.N D.part) := (Shape.flatten (.vec D.N D.part) nofun).symm

end Dims

/-- The pointers to the two programs and the heap that holds them. -/
context Lib (D : Dims) where
  codes : vec 2 (vec D.M)
  top : vec D.M
  A B : vec D.M (vec D.M)

/-- The sizes, the given circuit and the programs. -/
context Tools (D : Dims) where
  size D.κ D.V D.U D.x D.ω D.J D.G D.N D.n D.M D.L
  given : vec D.G (record D.x D.ω)
  .. Lib D

variable (D : Dims)

/-- For each of the two programs, a statement that runs it. -/
abbrev SmallCode : Type 1 :=
  Fin 2 → Stmt D.sig (.vec D.n :: .vec D.n :: .vec D.n :: .vec D.n :: Tools D) [.vec D.J] []

/-- The program number `k`. -/
@[expose] proc smallAt (k : Fin 2) (in q h s m : vec D.n) (in .. Tools D) (var y : vec D.J) using D.sig :=
  smallW D.M D.J D.n D.rows_le q h s m codes[k.1] top A B y

variable (P : SmallCode D)

/-- The round number `count`. -/
@[expose] proc roundP (in q h m : vec D.n) (in one : vec D.ω) (in .. Tools D) (var count : vec D.ω) (var out : D.part)
    using D.sig :=
  var s : vec D.n
  var y : vec D.J
  var u : vec (D.L + 7) (record D.x D.ω)
  var p : vec 3 (record D.x D.ω)
  var carry : word := 0
  unpackBits (by omega) count s[0 ..+ 64 * D.ω]
  (P 0) q h s m y
  packRecords y[0 ..+ (D.L + 7) * ((5 + D.x) * (64 * D.ω))] u
  copyRecords u[0 ..+ D.L] out.1
  copyRecords u[D.L + 1 ..+ 3] p
  longPiece D.number_pos one given u[D.L] u[D.L + 4 ..+ 3] p out.2
  addInto one count carry

/-- The rounds of a part. -/
@[expose]
proc writeP (in q h m : vec D.n) (in .. Tools D) (var count : vec D.ω) (var out : vec D.N D.part) using D.sig :=
  var one : vec D.ω
  one[0] := 1
  round : for o in out do roundP D P q h m one count o

/-- The rows for the query `x`, the first records of the given circuit, and the length of a number. -/
@[expose] proc rowsP (in x : vec D.V) (in .. Tools D) (var q h m : vec D.n) using D.sig :=
  unpackBits (by omega) x[0 ..+ D.U] q[0 ..+ 64 * D.U]
  unpackRecords given[0 ..+ D.κ + 1] h[0 ..+ (D.κ + 1) * ((5 + D.x) * (64 * D.ω))]
  Lang.fill 1 m[0 ..+ D.ω]

/-- The next part for the query `x` is written and sent. `more` tells whether it is continued; if it is not, `ans` is
the answer for the guest. -/
@[expose] proc partP (in x : vec D.V) (in .. Tools D) (var ans : vec D.V) (var count : vec D.ω) (var more : word)
    using D.sig :=
  var q : vec D.n
  var h : vec D.n
  var m : vec D.n
  var s : vec D.n
  var y : vec D.J
  var b : vec D.total × vec D.total
  rowsP D x q h m
  writeP D P q h m count (view D.parts b.1)
  more := weq b.1[0] 6
  ask (some (some none)) b
  unpackBits (by omega) b.2[0 ..+ D.U] s[0 ..+ 64 * D.U]
  (P 1) q h s m y
  packBits (by omega) y[0 ..+ 64 * D.V] ans

/-- The sizes, the input of the guest and the given circuit. -/
context Input (D : Dims) where
  size D.κ D.V D.U (D.V + 1) (64 * D.V) D.x D.ω D.J D.G D.N D.K D.n D.M D.L
  inp : vec D.κ
  given : vec D.G (record D.x D.ω)

/-- The areas of the guest, the answer, the programs; the number of the round, the binary digits of the number of parts
that were sent, and two words: the listing goes on, and `2 ^ K` parts were sent. -/
context State (D : Dims) where
  gin : vec D.κ
  gout : vec D.V
  qa : vec (D.V + 1)
  ans : vec D.V
  count : vec D.ω
  sent : vec D.K
  more : vec 2
  .. Lib D

/-- Before the guest runs. -/
@[expose] proc preP (e : Code D.sig D.M) (in .. Input D) (var .. State D) using D.sig :=
  libOf 2 D.M e codes top A B
  copy inp gin

/-- Before the first part. -/
@[expose] proc openP (in .. Input D) (var .. State D) using D.sig :=
  count := 0
  sent := 0
  more[0] := 1
  more[1] := 0

variable {D} in
/-- A value of `Input` is given by its variables: `unpack` in one step, with a smaller proof term. -/
@[elab_as_elim] private theorem Input.Val.fields {p : Input.Val D → Prop} (h : ∀ inp given, p { inp, given })
    (r) : p r :=
  h r.inp r.given

variable {D} in
/-- A value of `State` is given by its variables: `unpack` in one step, with a smaller proof term. -/
@[elab_as_elim] private theorem State.Val.fields {p : State.Val D → Prop}
    (h : ∀ gin gout qa ans count sent more codes top A B, p { gin, gout, qa, ans, count, sent, more, codes, top, A, B })
    (s) : p s :=
  h s.gin s.gout s.qa s.ans s.count s.sent s.more s.codes s.top s.A s.B

variable {D} in
theorem den_openP (r : Input.Val D) (s : State.Val D) :
    ⟦openP D⟧ r s = .done { s with count := fun _ => 0, sent := fun _ => 0, more := ![1, 0] } := by
  cases r using Input.Val.fields with | _ inp given => ?_
  cases s using State.Val.fields with | _ gin gout qa ans count sent more codes top A B => ?_
  have both (u v h h') : Function.update (Function.update more ⟨0, h⟩ u) ⟨1, h'⟩ v = ![u, v] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  run_proc [openP, both]

/-- A part is sent and counted. -/
@[expose] proc sendP (in .. Input D) (var .. State D) using D.sig :=
  partP D P qa[0 ..+ D.V] ans count more[0]
  increment sent more[1]
  if more[1] ≠ 0 then more[0] := 0

variable {D P} in
/-- The number of parts that were sent rises by one; `d` is the carry. -/
theorem den_sendP (r : Input.Val D) (s : State.Val D) : ∃ y, ∃ d : Bool,
    Lang.natOfBits y + 2 ^ D.K * d.toNat = Lang.natOfBits s.sent + 1 ∧ ⟦sendP D P⟧ r s =
      (⟦partP D P⟧ (slice 0 D.V (by omega) s.qa,
        ({ given := r.given, codes := s.codes, top := s.top, A := s.A, B := s.B } : Tools.Val D))
        (s.ans, s.count, s.more 0, ())).map fun a =>
        { s with ans := a.1, count := a.2.1, sent := y, more := ![bif d then 0 else a.2.2.1, bitW d] } := by
  cases r using Input.Val.fields with | _ inp given => ?_
  cases s using State.Val.fields with | _ gin gout qa ans count sent more codes top A B => ?_
  obtain ⟨y, d, step, counted⟩ := den_increment (Θ := D.sig) sent (more 1)
  refine ⟨y, d, counted, ?_⟩
  have carry (v h h') : Function.update more ⟨0, h⟩ v ⟨1, h'⟩ = more 1 := rfl
  have both (u v h h') : Function.update (Function.update more ⟨0, h⟩ u) ⟨1, h'⟩ v = ![u, v] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have first (u v u' : Word) (h) : Function.update ![u, v] ⟨0, h⟩ u' = ![u', v] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  run_proc [sendP, carry, step, both, first]
  cases d <;> rfl

variable {D} in
/-- The number of parts that were sent. -/
@[expose] def State.Val.parts (s : State.Val D) : ℕ := Lang.natOfBits s.sent + 2 ^ D.K * (s.more 1).toNat

variable {D P} in
theorem all_sendP (r : Input.Val D) (s : State.Val D) : (⟦sendP D P⟧ r s).All fun _ (s' : State.Val D) =>
    s'.parts = Lang.natOfBits s.sent + 1 ∧ (s'.more 0 ≠ 0 → s'.more 1 = 0) := by
  obtain ⟨y, d, counted, run⟩ := den_sendP (P := P) r s
  refine run ▸ ITree.all_map.2 ((Stmt.total ..).mono fun _ a _ => ?_)
  cases d
  exacts [⟨counted, fun _ => rfl⟩, ⟨counted, fun on => absurd rfl on⟩]

/-- The listing goes on. -/
@[expose] def going : Cond (Input D) (State D) :=
  .not (.zero (.get (place% (in .. Input D) (var .. State D) => more[0])))

variable {D} in
theorem eval_going (r : Input.Val D) (s : State.Val D) : (going D).eval r s ↔ s.more 0 ≠ 0 := by
  unpack s
  exact (Bool.not_eq_true' _).to_iff.trans decide_eq_false_iff_not

theorem ends_sendP (r : Input.Val D) (s : State.Val D) : EndsWithin ((going D).eval r) (⟦sendP D P⟧ r) (2 ^ D.K) s := by
  refine .of_variant (fun s : State.Val D => if s.more 0 = 0 then 0 else 2 ^ D.K - Lang.natOfBits s.sent)
    (fun (s : State.Val D) on => (all_sendP r s).mono fun _ (s' : State.Val D) ⟨counted, stop⟩ => ?_)
    (by split; exacts [Nat.zero_le _, Nat.sub_le ..])
  have below := Lang.natOfBits_lt s.sent
  rw [ite_eq_right ((eval_going r s).1 on)]
  split
  · omega
  · rw [State.Val.parts, stop ‹_›] at counted
    change _ + _ * 0 = _ at counted
    omega

/-- The parts are sent, until one is not continued. -/
@[expose] def answerP : Stmt D.sig (Input D) (State D) [] :=
  (openP D).seq (.while (going D) (sendP D P) (2 ^ D.K) (ends_sendP D P))

/-- The answers to the calls of the guest; records are passed on, the coin is handed on. -/
@[expose] def serve : Lang.Host (recording (oracleAndCoin (64 * D.V))) D.sig (Input D) (State D) D.κ D.V where
  input := var% gin
  output := var% gout
  query := var% qa
  fits := by rintro (_ | _ | _ | _ | _) <;> index_bound
  call
    | none => .forward (var% qa) none
    | some none => .same (some none)
    | some (some none) => .code (answerP D P) (.w (.var (var% ans))) (by index_bound)
    | some (some (some o)) => o.elim
  qcall o := o.elim

/-! ## The steps of the procedures on records are linear in the words that they handle -/

theorem max_le_add (a b : ℕ) : max a b ≤ a + b := by omega

/-- A side condition on records: first evaluate by unfolding alone, then rewrite what is left. -/
scoped macro "side_records" : tactic => `(tactic| (
  try dsimp only [static, Stmt.calls, Stmt.peak, Stmt.stack, Stmt.ancillas, and, cond, not, Nat.reduceAdd,
    Nat.reduceMul]
  try simp only [static, Asm.Work.Within, Nat.cast_le, QSig.callSteps, Pi.one_apply, Nat.mul_one, Nat.mul_assoc,
    Asm.addendOps_def, words, wordBits]
  repeat' apply And.intro
  all_goals (repeat grw [max_le_add]); try omega))

/-- `fits` for statements on records, with `v` operations for each piece of glue, of which `k` copy an address. -/
scoped syntax "fits_records " term ", " term (", " term)? : tactic

open Stmt in
macro_rules
  | `(tactic| fits_records $hx, $v $[, $k]?) => do
    let k := k.getD v
    `(tactic| (
      first | with_reducible apply Fits.mono (ht := le_rfl) | apply Takes.mono (ht := le_rfl)
      on_goal 1 => repeat' first
        | (guard_target =~ _ ∧ _; side_records)
        | with_reducible first
          | apply_assumption -exfalso -symm
          | (first | apply Machine.fits_copy $hx | apply fits_packBits $hx | apply fits_unpackBits $hx) <;> omega
        | apply Takes.seq | exact Takes.skip
        | apply Takes.invoke (v := $v) (v' := $k) | apply Takes.letW (v := $v) (v' := $k)
        | apply Takes.letR (v := $v) (v' := $k) | apply Takes.each (v := $v) (v' := $k)
        | apply Takes.ite (v := $v) (v' := $k) | apply Takes.leaf (v := $v) (v' := $k)
      all_goals try (ring_nf at *; omega)))

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n x ω G t : ℕ}

theorem fits_copy (h : n + 64 ≤ t) : (copy (Θ := Θ) (n := n)).Fits t (2 ^ 12 * (n + 1)) := by
  fits trivial, 1000
  omega

theorem fits_fill (h : n + 64 ≤ t) : (Lang.fill (Θ := Θ) (n := n)).Fits t (2 ^ 12 * (n + 1)) := by
  fits trivial, 1000
  omega

private theorem fits_less (h : n + 64 ≤ t) : (less (Θ := Θ) (n := n)).Fits t (2 ^ 13 * (n + 1)) := by
  fits trivial, 1000
  omega

theorem fits_addInto (h : n + 64 ≤ t) : (addInto (Θ := Θ) (n := n)).Fits t (2 ^ 13 * (n + 1)) := by
  fits trivial, 1000
  omega

private theorem fits_move (h : ω + 64 ≤ t) : (move (Θ := Θ) (ω := ω)).Fits t (2 ^ 16 * (ω + 1)) := by
  have := fits_copy (Θ := Θ) h
  have := fits_less (Θ := Θ) h
  have := fits_addInto (Θ := Θ) h
  fits trivial, 1000
  omega

/-- The work for one record. -/
@[expose] def recordWork (x ω : ℕ) : ℕ := (x + 6) ^ 2 * (ω + 1)

private theorem record_le (x ω : ℕ) : (5 + x) * ω + x + ω + 6 ≤ (ω + 1) * (5 + x + 1) ∧ ω ≤ (5 + x) * ω ∧
    (ω + 1) * (5 + x + 1) ≤ recordWork x ω ∧ ((5 + x) * ω + ω + 1) * (3 + x + 1) ≤ recordWork x ω ∧
    (5 + x) * ω + x + ω ≤ ((5 + x) * ω + ω + 1) * (3 + x + 1) ∧ (3 + x) * ω ≤ (5 + x) * ω := by
  unfold recordWork
  ring_nf
  omega

private theorem records_le (n x ω : ℕ) : n * ((5 + x) * ω) + n ≤ recordWork x ω * (n + 1) ∧
    recordWork x ω ≤ recordWork x ω * (n + 1) := by
  have := record_le x ω
  constructor <;> nlinarith

variable (h : 64 * recordWork x ω ≤ t)
include h

private theorem fits_copyRecords (hn : recordWork x ω * (n + 1) ≤ t) :
    (copyRecords (Θ := Θ) (n := n) (x := x) (ω := ω)).Fits t (2 ^ 15 * (recordWork x ω * (n + 1))) := by
  have := record_le x ω
  have := records_le n x ω
  have := fits_copy (Θ := Θ) (show ω + 64 ≤ t by omega)
  have one : (copyRecords.one (Θ := Θ) (x := x) (ω := ω)).Fits t (2 ^ 13 * recordWork x ω) := by
    fits_records trivial, 1000 * (ω + 1)
  fits_records trivial, 1000 * recordWork x ω

private theorem fits_addRecords (hn : recordWork x ω * (n + 1) ≤ t) :
    (addRecords (Θ := Θ) (n := n) (x := x) (ω := ω)).Fits t (2 ^ 16 * (recordWork x ω * (n + 1))) := by
  have := record_le x ω
  have := records_le n x ω
  have := fits_addInto (Θ := Θ) (show ω + 64 ≤ t by omega)
  have one : (addRecords.one (Θ := Θ) (x := x) (ω := ω)).Fits t (2 ^ 15 * recordWork x ω) := by
    fits_records trivial, 1000 * (ω + 1)
  fits_records trivial, 1000 * recordWork x ω

private theorem fits_moveStep (flip pos) :
    (moveStep (Θ := Θ) (x := x) (ω := ω) flip pos).Fits t (2 ^ 20 * recordWork x ω) := by
  have := record_le x ω
  have := fits_copyRecords (Θ := Θ) (n := 3) h (by omega)
  have := fits_addRecords (Θ := Θ) (n := 3) h (by omega)
  have := fits_copy (Θ := Θ) (show ω + 64 ≤ t by omega)
  have := fits_move (Θ := Θ) (show ω + 64 ≤ t by omega)
  have := Nat.le_mul_of_pos_right (5 + x) pos
  fits_records trivial, 1000 * ((5 + x) * ω + ω + 1)

private theorem fits_stamp : (stamp (Θ := Θ) (x := x) (ω := ω)).Fits t (2 ^ 19 * recordWork x ω) := by
  have := record_le x ω
  have := fits_less (Θ := Θ) (show ω + 64 ≤ t by omega)
  have := fits_addInto (Θ := Θ) (show ω + 64 ≤ t by omega)
  have := fits_copyRecords (Θ := Θ) (n := 3) h (by omega)
  have := fits_addRecords (Θ := Θ) (n := 3) h (by omega)
  fits_records trivial, 1000

private theorem fits_longPiece (hG : 3 * (recordWork x ω * (G + 1)) ≤ t) (pos) :
    (longPiece (Θ := Θ) (G := G) (x := x) (ω := ω) pos).Fits t (2 ^ 22 * (recordWork x ω * (G + 1))) := by
  have := record_le x ω
  have := records_le G x ω
  have := Nat.mul_left_comm G 3 ((5 + x) * ω)
  have := fits_moveStep (Θ := Θ) h
  have := fits_stamp (Θ := Θ) h
  fits_records trivial, 4000 * recordWork x ω

end

/-! ## The host -/

variable {D : Dims} {u t : ℕ}

/-- The work for a long piece. -/
@[expose] def Dims.long (D : Dims) : ℕ := recordWork D.x D.ω * (D.G + 1)

/-- The work for a part: `u` pays for what does not depend on the given circuit. -/
@[expose] def Dims.work (D : Dims) (u : ℕ) : ℕ := (u + D.long) * (D.N + 1)

/-- The operations for a long piece that pay for the length of an address. -/
@[expose] def Dims.few (D : Dims) : ℕ := (D.x + 6) ^ 2 * (D.G + 1)

/-- The operations for a part that pay for the length of an address. -/
@[expose] def Dims.paid (D : Dims) (u : ℕ) : ℕ := (u + D.few) * (D.N + 1)

private theorem Dims.small (D : Dims) : D.L + 7 ≤ D.J ∧ 5 + D.x ≤ D.J ∧ D.n * 4 ≤ D.J ∧
    (D.L + 7) * ((5 + D.x) * (64 * D.ω)) ≤ D.J ∧ 0 < D.U ∧ 0 < D.ω ∧ D.M = 256 * D.J ∧
    64 * D.U + 64 * D.ω ≤ D.n ∧ D.L = 3 * D.n + 1 ∧ 64 * D.V ≤ D.J ∧ D.κ + 1 ≤ D.n := by
  obtain ⟨hU, hω, -, sheet, rows, -, row, -, wide⟩ := D.facts
  exact ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans sheet,
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans sheet,
    rows, sheet, hU, hω, rfl, row, rfl, wide, le_add_left (Nat.le_mul_of_pos_right _ (by positivity))⟩

theorem Dims.part_le (D : Dims) : D.L * ((5 + D.x) * D.ω) + 7 * ((5 + D.x) * D.ω) ≤ D.J ∧
    D.G * (3 * ((5 + D.x) * D.ω)) + D.G ≤ 3 * D.long ∧ recordWork D.x D.ω ≤ D.long := by
  have := D.small
  have := records_le D.G D.x D.ω
  have := Nat.mul_left_comm D.G 3 ((5 + D.x) * D.ω)
  exact ⟨by nlinarith, by unfold Dims.long; omega, by unfold Dims.long; omega⟩

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {y M W n x ω : ℕ} (hy : Suffice y u t)
include hy

theorem fits_smallW (hM : M ≤ y) (hW : W ≤ y) (hn : n ≤ y) (h) : (smallW (Θ := Θ) M W n h).Fits t u :=
  .of_growth hy ⟨[0, 0, 0, 0, 0, 0, 0, 0, .X, .X, .X], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_packRecords (hn : n ≤ y) (hx : x ≤ y) (hω : ω ≤ y) :
    (packRecords (Θ := Θ) (n := n) (x := x) (ω := ω)).Fits t u :=
  .of_growth hy ⟨[.X, .X, .X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

private theorem fits_unpackRecords (hn : n ≤ y) (hx : x ≤ y) (hω : ω ≤ y) :
    (unpackRecords (Θ := Θ) (n := n) (x := x) (ω := ω)).Fits t u :=
  .of_growth hy ⟨[.X, .X, .X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

private theorem fits_increment (hn : n ≤ y) : (increment (Θ := Θ) (n := n)).Fits t u :=
  .of_growth hy ⟨[.X], [0, 0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

private theorem fits_smallCopy (hn : n ≤ y) (hx : x ≤ y) (hω : ω ≤ y) :
    (copyRecords (Θ := Θ) (n := n) (x := x) (ω := ω)).Fits t u :=
  .of_growth hy ⟨[.X, .X, .X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

end

variable (hy : Suffice D.M u t) (ht : 64 * D.work u ≤ t)
include hy

theorem fits_smallAt (k) : (smallAt D k).Fits t (2 * u) := by
  have := D.small
  have := hy.facts
  have := Nat.mul_le_mul_right D.M k.2.le
  have := fits_smallW (Θ := D.sig) (M := D.M) (W := D.J) (n := D.n) hy le_rfl (by omega) (by omega) D.rows_le
  fits hy, u
  omega

theorem fits_preP {e} (he : e.Fits t u) (hκ : D.κ ≤ D.M) : (preP D e).Fits t (64 * u) := by
  have := hy.facts
  fits hy, u
  omega

theorem fits_openP : (openP D).Fits t (64 * u) := by
  have := D.small
  have := hy.facts
  have := D.cap
  fits hy, u
  omega

private theorem fits_rowsP : (rowsP D).Fits t (64 * u) := by
  have := D.small
  have := hy.facts
  have := D.part_le
  have := fits_fill (Θ := D.sig) (n := D.ω) (t := t) (by omega)
  have := fits_unpackRecords (Θ := D.sig) (n := D.κ + 1) (x := D.x) (ω := D.ω) hy (by omega) (by omega) (by omega)
  fits_records hy, u

/-! ## An address is copied a bounded number of times for each number -/

omit hy in
private theorem copies_longPiece {Ω Ξ : Type} {Θ : QSig Ω Ξ} {x ω G : ℕ} (pos) :
    (longPiece (Θ := Θ) (G := G) (x := x) (ω := ω) pos).copies ≤ (2 ^ 17 * ((x + 6) * (G + 1)) : ℕ) := by
  simp only [↓Stmt.evalCopies]
  dsimp only [static, and, cond, not, Nat.reduceAdd, Nat.reduceMul]
  simp only [static, Nat.cast_zero, add_zero, mul_zero, zero_add, max_eq_left (zero_le (α := ℕ∞))]
  norm_cast
  ring_nf
  omega

variable {P : SmallCode D} (hP : ∀ k, (P k).Fits t (2 * u))
include ht hP

private theorem fits_roundP : (roundP D P).Takes t (2 ^ 23 * (u + D.long)) (2 ^ 18 * (u + D.few)) := by
  have := D.small
  have := hy.facts
  have := D.part_le
  have rounds : u + D.long ≤ D.work u := Nat.le_mul_of_pos_right _ D.N.succ_pos
  have piece pos :
      (longPiece (Θ := D.sig) (x := D.x) (ω := D.ω) (G := D.G) pos).Takes t (2 ^ 22 * D.long) (2 ^ 17 * D.few) :=
    ⟨(fits_longPiece (by omega) (show 3 * D.long ≤ t by omega) pos).toMeasured, (copies_longPiece pos).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _))))⟩
  have pack := fits_packRecords (Θ := D.sig) (n := D.L + 7) (x := D.x) (ω := D.ω) hy (by omega) (by omega) (by omega)
  have copy (n) (hn : n ≤ D.M) := fits_smallCopy (Θ := D.sig) (n := n) (x := D.x) (ω := D.ω) hy hn (by omega) (by omega)
  have short := copy D.L (by omega)
  have pattern := copy 3 (by omega)
  have add := (fits_addInto (Θ := D.sig) (n := D.ω) (t := t) (by omega)).mono (show _ ≤ u by omega)
  clear copy
  fits_records hy, u

private theorem fits_partP : (partP D P).Takes t (2 ^ 26 * D.work u) (2 ^ 20 * D.paid u) := by
  have := D.small
  have := hy.facts
  have := D.part_le
  have rounds : u + D.long ≤ D.work u := Nat.le_mul_of_pos_right _ D.N.succ_pos
  have work : (u + D.long) * (D.N + 1) = D.work u := rfl
  have once : u + D.few ≤ D.paid u := Nat.le_mul_of_pos_right _ D.N.succ_pos
  have paid : (u + D.few) * (D.N + 1) = D.paid u := rfl
  have total : D.N * (D.L * ((5 + D.x) * D.ω) + D.G * (3 * ((5 + D.x) * D.ω))) + D.N ≤ 3 * D.work u := by
    calc _ = D.N * (_ + 1) := (Nat.mul_succ ..).symm
      _ ≤ (D.N + 1) * (3 * (u + D.long)) := Nat.mul_le_mul D.N.le_succ (by omega)
      _ = _ := by rw [← work]; ring
  have round := fits_roundP hy ht hP
  have write : (writeP D P).Takes t (2 ^ 24 * D.work u) (2 ^ 19 * D.paid u) := by
    fits_records hy, 1000 * (u + D.long), u
  have rows := fits_rowsP hy
  have wide := And.intro D.inW_ask D.outW_ask
  have : D.total ≤ 3 * D.work u := by simp only [Dims.total, Nat.mul_one]; omega
  fits_records hy, 512 * D.work u, u

/-- The operations for a part, and those among them that pay for the length of an address. -/
theorem fits_sendP : (sendP D P).Takes t (2 ^ 27 * D.work u) (2 ^ 21 * D.paid u) := by
  have := D.small
  have := hy.facts
  have := D.cap
  have : u ≤ D.work u := le_of_add_le_left (Nat.le_mul_of_pos_right _ D.N.succ_pos)
  have : u ≤ D.paid u := le_of_add_le_left (Nat.le_mul_of_pos_right _ D.N.succ_pos)
  have part := fits_partP hy ht hP
  have count := fits_increment (Θ := D.sig) (n := D.K) hy (by omega)
  fits_records hy, u

end QL.Expand

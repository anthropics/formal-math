/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Walk
public import QL.Host.Oblivious.Decode
public import QL.Host.Oblivious.Round
public import QL.Host.Oblivious.Univ

/-! # The player: the program that carries out the orders of a stream -/

public section

namespace QL.Long

open Crypto Crypto.Lang Machine

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The program `c` is run on the state; the next state is read off the result, and `u` points to the order. -/
@[expose] proc order (M n : ℕ) (e : Code Θ M) (size M n) (in c : vec M) (in ones : vec n) (var st mask : vec n)
    (var u : vec M) (var .. Mem M) using Θ :=
  var s : vec M
  var t : vec M
  var v : vec M
  Machine.alloc M c s v
  pushBits M n mask st t
  Machine.alloc M t v s
  repeatOf M n e ones s
  Machine.get A s t
  Machine.get B t u
  Machine.readBits M n u A B st
  toMask M n u B mask
  Machine.get A t u

/-- The next binary digit of `k` is read. -/
@[expose] proc digit (M : ℕ) (size M) (in A B : vec M (vec M)) (var u : vec M) (var k : word) :=
  var t : vec M
  var c : word := 0
  Machine.get A u t
  test t c
  k := k + k + (c &&& 1)
  advance M B u

/-- The next wire is read: whether it lies on the ring, and the digits of its number. -/
@[expose] proc wireAt (M n : ℕ) (size M n) (in A B : vec M (vec M)) (var u : vec M) (var f : word) (var z : vec n) :=
  var t : vec M
  var s : vec M
  Machine.get A u t
  Machine.get A t s
  test s f
  advance M B t
  Machine.readBits M n t A B z
  advance M B u

/-- The next order is computed in a copy of the heap: its kind and three wires. -/
@[expose] proc prepare (M n : ℕ) (e : Code Θ M) (size M n) (in c top₀ : vec M) (in A₀ B₀ : vec M (vec M))
    (in ones : vec n) (var k f g h : word) (var st mask x y z : vec n) using Θ :=
  var top : vec M
  var A : vec M (vec M)
  var B : vec M (vec M)
  var u : vec M
  copyMem M top₀ A₀ B₀
  order M n e c ones st mask u
  k := 0
  digit M A B u k
  digit M A B u k
  digit M A B u k
  digit M A B u k
  wireAt M n A B u f x
  wireAt M n A B u g y
  wireAt M n A B u h z

/-- `lim := min cap (lim + len)`. -/
@[expose] proc addUp (n : ℕ) (size n) (in len cap : vec n) (var lim : vec n) :=
  var c : word := 0
  addInto len lim c
  less cap lim c
  if c ≠ 0 then copy cap lim

/-- The same, `K` times. -/
@[expose] proc sumUp (n K : ℕ) (size n K) (in len cap : vec n) (var lim : vec n) :=
  for _ in range K do addUp n len cap lim

/-- `one := 1`, `lim :=` the smaller of `K m` and `4 * 2 ^ n`, and `neg := -lim`. -/
@[expose] proc sizes (n m K : ℕ) (pos : 0 < n) (size n m K) (var one lim neg : vec n) :=
  var len : vec n
  var cap : vec n
  var t : vec n
  var c : word := 0
  one := 0
  one[0] := 1
  lim := 0
  cap[0] := 4
  for _ in range m do addInto one len c
  double : for _ in range n do
    copy cap t
    addInto t cap c
  sumUp n K len cap lim
  for a in lim, b in neg do b := ~~~a
  addInto one neg c

/-- `a := a + x` modulo `lim`. -/
@[expose] proc addMod (n : ℕ) (size n) (in x lim neg : vec n) (var a : vec n) :=
  var c : word := 0
  addInto x a c
  less a lim c
  if c = 0 then addInto neg a c

/-- `a :=` the number with the digits `z` modulo `lim`, plus `lim` if `f` is set. -/
@[expose] proc placeOf (n : ℕ) (size n) (in f : word) (in z one lim neg : vec n) (var a : vec n) :=
  var t : vec n
  var u : vec n
  var c : word := 0
  copy one t
  a := 0
  round : for b in z do
    if b ≠ 0 then addMod n t lim neg a
    copy t u
    addMod n u lim neg t
  if f ≠ 0 then addInto lim a c

/-- Whether `a` is one of `x` and `y`. -/
@[expose] proc clash (n : ℕ) (size n) (in x y a : vec n) (var c : word) :=
  var d : word := 0
  equal a x c
  equal a y d
  c := c ||| d

/-- If `a` is one of `x` and `y` it is replaced by the least number that is not. -/
@[expose] proc dodge (n : ℕ) (size n) (in x y one : vec n) (var a : vec n) :=
  var c : word := 0
  clash n x y a c
  if c ≠ 0 then
    a := 0
    clash n x y a c
    if c ≠ 0 then addInto one a c
    clash n x y a c
    if c ≠ 0 then addInto one a c

/-- The wires are measured. -/
@[expose] proc skim (m : ℕ) (size m) (wire x : vec m) :=
  var y : vec m
  measureBits y x

/-- All cells are measured. -/
@[expose] proc skimTape (K m : ℕ) (size K m) (wire X : vec K (vec m)) :=
  for x in X do skim m x

/-- Before the orders. -/
@[expose] proc opening (M n m T K : ℕ) (pos : 0 < n) (size M n m T K) (in c top : vec M) (in A B : vec M (vec M))
    (in ones : vec n)
    (var p q r : vec n) (var k : word) (var one lim neg st mask : vec n) (var y : vec m) (wire X Y : vec K (vec m)) :=
  sizes n m K pos one lim neg

/-- The next order and the addresses of its wires. -/
@[expose] proc locate (M n m T K : ℕ) (e : Code Θ M) (size M n m T K) (in c top : vec M) (in A B : vec M (vec M))
    (in ones : vec n)
    (var p q r : vec n) (var k : word) (var one lim neg st mask : vec n) (var y : vec m) (wire X Y : vec K (vec m))
    using Θ :=
  var f : word := 0
  var g : word := 0
  var h : word := 0
  var u : vec n
  var v : vec n
  var w : vec n
  prepare M n e c top A B ones k f g h st mask u v w
  placeOf n f u one lim neg p
  placeOf n g v one lim neg q
  placeOf n h w one lim neg r
  dodge n p p one q
  dodge n p q one r

/-- A gate on some of the three wires, or a measurement of the first, which may be set to zero. -/
@[expose] proc strike (in k : word) (var z : word) (wire a b d : qubit) :=
  z := 0
  if k = 1 then X a else
  if k = 2 then H a else
  if k = 3 then S a else
  if k = 4 then T a else
  if k = 5 then CNOT a b else
  if k = 6 then CCX a b d else
  if k = 7 then z ← measure a else
  if k = 8 then
    z ← measure a
    if z ≠ 0 then X a

/-- The order is carried out. -/
@[expose] proc obey (M n m T K : ℕ) (pos : 0 < n) (size M n m T K) (in c top : vec M) (in A B : vec M (vec M))
    (in ones : vec n)
    (var p q r : vec n) (var k : word) (var one lim neg st mask : vec n) (var y : vec m) (wire a b d : qubit) :=
  var z : word := 0
  strike k z a b d
  if k = 7 then st[0] := z

/-- After the orders the first cell is measured, and then all. -/
@[expose] proc closing (M n m T K : ℕ) (cells : 0 < K) (size M n m T K) (in c top : vec M) (in A B : vec M (vec M))
    (in ones : vec n)
    (var p q r : vec n) (var k : word) (var one lim neg st mask : vec n) (var y : vec m) (wire X Y : vec K (vec m)) :=
  measureBits y X[0]
  skimTape K m X
  skimTape K m Y

/-- The kind of a column of the heap. -/
abbrev Column (M : ℕ) : Kind := .data (.vec M (.vec M .one))

/-- Statements of the shape of the loop over the orders. -/
abbrev WalkStmt (Θ : QSig Ω Ξ) (M n m T K : ℕ) :=
  Stmt Θ [.nat M, .nat n, .nat m, .nat T, .nat K, .vec M, .vec M, Column M, Column M, .vec n]
    [.vec n, .vec n, .vec n, .word, .vec n, .vec n, .vec n, .vec n, .vec n, .vec m] [.vec 0 .one]

/-- The loop with its own variables. -/
@[expose] proc sample (M n T K : ℕ) (P : WalkStmt Θ M n (n * 3) T K) (size M n T K) (in c top : vec M)
    (in A B : vec M (vec M)) (in ones : vec n) (var st mask : vec n) (var y : vec (n * 3)) (wire e : vec 0) using Θ :=
  var p : vec n
  var q : vec n
  var r : vec n
  var k : word := 0
  var one : vec n
  var lim : vec n
  var neg : vec n
  P c top A B ones p q r k one lim neg st mask y e

/-- The words at the positions `3 i`. -/
@[expose] proc thirds (n : ℕ) (size n) (in y : vec (n * 3)) (var x : vec n) :=
  for t in chunk n 3 y, a in x do a := t[0]

/-- `out :=` the answer to the stream that `s` points to: the last state of its program, or what is read off the
wires. -/
@[expose]
proc hostWith (M n T K : ℕ) (P : WalkStmt Θ M n (n * 3) T K) (size M n T K) (in s : vec M) (var out : vec M)
    (var .. Mem M) (wire e : vec 0) using Θ :=
  var t : vec M
  var c : vec M
  var ones : vec n
  var st : vec n
  var mask : vec n
  var y : vec (n * 3)
  var u : vec M
  var r : word := 0
  Machine.get B s t
  Machine.get A t c
  Machine.get A c u
  test u r
  advance M B c
  advance M B t
  Machine.readBits M n t A B st
  toMask M n t B mask
  fill 1 ones
  sample M n T K P c top A B ones st mask y e
  if r = 0 then thirds n y st
  Machine.get A s t
  toMask M n t B mask
  pushBits M n mask st out

/-- The host for streams with the bound `R`, of `T` orders on `K + 1` cells; `P` is the loop over the orders. -/
@[expose]
proc hostOf (L M R T K : ℕ) (P : WalkStmt Θ M (R + 1) ((R + 1) * 3) T (K + 1)) (size M L R T K) (var .. Slots M)
    (wire e : vec 0) using Θ :=
  hostWith M (R + 1) T (K + 1) P query out e

end QL.Long

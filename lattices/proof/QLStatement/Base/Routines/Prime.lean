/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Totient
public import QLStatement.Base.Tie.Text.Loops
public import QLStatement.Base.Data.Polynomial
public import Mathlib.Algebra.Polynomial.Div

/-! TRUSTED; no machine here. The primality test of [AKS04, Section 4]. The real number `log n` (base 2) cannot be
compared exactly with integers; it is read as a rational number `logUp n` so close to it that `log² n` in step 2 and
`√φ(r) log n` in step 5 grow by less than 1 (`logUp_close`). Readings in textbook form: `QL/Algo/Readings`. The mark
`[2004, 4, j]` is step `j` (`0`: the number `log n`); `[2004, 5, ·]` are the values that the proof of Theorem 5.1
forms. -/

public section

namespace QL.AKS

open Polynomial Classical

/-- With `m = (size n)³`, the number of binary digits of `n ^ m` divided by `m`; it lies in `(log n, log n + 1 / m]`
(`logUp_mem`). -/
@[expose] def logUp (n : ℕ) : ℚ := (n ^ n.size ^ 3).size / n.size ^ 3

/-- The test of step 1: `n = a ^ b` with `b > 1`. -/
@[expose] def IsPower (n : ℕ) : Prop := ∃ a b, 1 < b ∧ n = a ^ b

/-- The numbers `n ^ k` modulo `r` for `k = 1, …, K`, each by one multiplication modulo `r`. -/
@[expose] def residues (n r K : ℕ) : List ℕ := List.iterate (· * n % r) (n % r) K

/-- The test of step 5 for the left side `y`: `y = X ^ n + a` modulo `(X ^ r - 1, n)`. -/
@[expose] def Congr (n r a : ℕ) (y : (ZMod n)[X]) : Prop := X ^ r - 1 ∣ y - (X ^ n + C (a : ZMod n))

/-- `⌊√φ(r) log n⌋`, for `L = log n` -/
@[expose] def trials (L : ℚ) (r : ℕ) : ℕ := ⌊r.totient * L ^ 2⌋₊.sqrt

variable {S : Interface}

/-- The value `r` is tried: `o_r(n)` is defined, and `n ^ k ≠ 1` modulo `r` for every `k ≤ K`. -/
@[expose] def tryModulus (n K r : ℕ) : Alg S (ℕ ⊕ ℕ) := do
  let l ← .step [2004, 5, 2] (residues n r K)
  let x ← .step [2004, 4, 2] (r, decide (n.Coprime r ∧ 1 % r ∉ l))
  pure (if x.2 then .inr r else .inl (r + 1))

/-- Step 2 (proof of Theorem 5.1), for `L = log n`: successive values of `r` are tried until `o_r(n) > log² n`. -/
@[expose] def search (n : ℕ) (L : ℚ) : Alg S ℕ := do
  let K ← .step [2004, 5, 0] ⌊L ^ 2⌋₊
  .loop (tryModulus n K) 1

/-- Step 3 (proof of Theorem 5.1): the numbers `(a, n)`, `a ≤ r`, are computed until one lies between `1` and `n`. -/
@[expose] def divisors (n r : ℕ) : Alg S (Unit ⊕ Unit) :=
  .forEachUntil (List.range' 1 r) () fun a _ => do
    let g ← .step [2004, 4, 3] (a.gcd n)
    pure (if 1 < g ∧ g < n then .inr () else .inl ())

/-- `(X + a) ^ n` modulo `(X ^ r - 1, n)` by `O(log n)` multiplications (proof of Theorem 5.1): a squaring for each
binary digit of `n`, from the highest, and a multiplication by `X + a` if the digit is 1. -/
@[expose] noncomputable def power (n r a : ℕ) : Alg S (ZMod n)[X] :=
  .forEach (List.range n.size).reverse 1 fun j y =>
    .step [2004, 5, 1] ((y * y * if n.testBit j then X + C (a : ZMod n) else 1) %ₘ (X ^ r - 1))

/-- One round of step 5; it ends the loop if the congruence fails. -/
@[expose] noncomputable def trial (n r a : ℕ) : Alg S (Unit ⊕ Unit) := do
  let y ← power n r a
  let x ← .step [2004, 4, 5] (a, decide (Congr n r a y))
  pure (if x.2 then .inl () else .inr ())

/-- Steps 3 to 6, for `L = log n`. -/
@[expose] noncomputable def tests (n : ℕ) (L : ℚ) (r : ℕ) : Alg S Bool := do
  let factor ← divisors n r
  if factor.isRight then pure false else do
    let small ← .step [2004, 4, 4] (decide (n ≤ r))
    if small then pure true else do
      let o ← .forEachUntil (List.range' 1 (trials L r)) () fun a _ => trial n r a
      .step [2004, 4, 6] o.isLeft

/-- The algorithm of [AKS04, Section 4]; `true` is PRIME. -/
@[expose] noncomputable def text (n : ℕ) : Alg S Bool := do
  let power ← .step [2004, 4, 1] (decide (IsPower n))
  if power then pure false else do
    let L ← .step [2004, 4, 0] (logUp n)
    let r ← search n L
    tests n L r

/-- The number `lo + w`, for the output `w` of `draw`, is tested; the printed line `line` keeps it if it is prime. -/
@[expose] noncomputable def primeTry (line : List ℕ) (draw : Alg S ℕ) (lo : ℕ) : Alg S (Option ℕ) := do
  let w ← draw
  let prime ← text (lo + w)
  .step line (if prime then some (lo + w) else none)

end QL.AKS

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Quaternion
public import QLStatement.Base.Tie.Guest.Clocked

/-! TRUSTED. The unconditional algorithm of [PT18] (Pollack, Treviño, Finding the four squares in
Lagrange's theorem), Section 4, which the proof of Proposition 39.3 of paper 1 executes. Its steps are marked
`[39, 3, 2, k, …]`, in the order of that section. -/

public section

open Quaternion

namespace QL

local notation "ℤ[i]" => GaussianInt

instance encQuaternion {R : Type} [Enc R] {a b c : R} : Enc ℍ[R,a,b,c] := ⟨fun x => enc (x.re, x.imI, x.imJ, x.imK)⟩

namespace Lagrange

/-! ## Euclid's algorithm ([PT18], Section 2) -/

open Classical in
/-- Euclid's algorithm, where `rem α β` is the remainder of `α` on division by `β`. -/
@[expose] noncomputable def euclid {S : Interface} {R : Type} [Zero R] [Enc R] (line : List ℕ) (rem : R → R → R)
    (α β : R) :
    Alg S R :=
  .loop (s := (α, β)) fun p => do
    let p ← Alg.step line p
    pure (if p.2 = 0 then .inr p.1 else .inl (p.2, rem p.1 p.2))

/-- A quaternion with integer components, as a rational one. -/
@[expose] def ratQ (x : ℍ[ℤ]) : ℍ[ℚ] := ⟨x.re, x.imI, x.imJ, x.imK⟩

/-- An integral quaternion nearest to `x`. -/
@[expose] def nearest (x : ℍ[ℚ]) : ℍ[ℚ] :=
  let a : ℍ[ℚ] := ⟨round x.re, round x.imI, round x.imJ, round x.imK⟩
  let b : ℍ[ℚ] := ⟨⌊x.re⌋ + 1 / 2, ⌊x.imI⌋ + 1 / 2, ⌊x.imJ⌋ + 1 / 2, ⌊x.imK⌋ + 1 / 2⟩
  if normSq (x - a) ≤ normSq (x - b) then a else b

/-- The remainder `δ` in `α = γ β + δ`. -/
@[expose] def rem (α β : ℍ[ℚ]) : ℍ[ℚ] := α - nearest (α * β⁻¹) * β

/-- The number `± 1 / 2`, with `± 1 ≡ 2 t mod 4` if `2 t` is an odd integer. -/
@[expose] def halfSign (t : ℚ) : ℚ := if (2 * t).num % 4 = 1 then 1 / 2 else -1 / 2

/-- `x`, multiplied by a unit on the left so as to have integer components. -/
@[expose] def integral (x : ℍ[ℚ]) : ℍ[ℤ] :=
  let y := if x.re.den = 1 then x else ⟨halfSign x.re, halfSign (-x.imI), halfSign (-x.imJ), halfSign (-x.imK)⟩ * x
  ⟨y.re.num, y.imI.num, y.imJ.num, y.imK.num⟩

/-! ## Small primes -/

/-- The primes up to `L`. -/
@[expose] def primesUpTo (L : ℕ) : List ℕ := (List.range (L + 1)).filter Nat.Prime

/-- The numbers `X² + Y²` for all pairs `0 ≤ X, Y ≤ √L`, each with `X + Y i`. -/
@[expose] def sums (L : ℕ) : List (ℕ × ℤ[i]) :=
  (List.range (L.sqrt + 1) ×ˢ List.range (L.sqrt + 1)).map fun p => (p.1 ^ 2 + p.2 ^ 2, ⟨p.1, p.2⟩)

/-- The pairs `(l, X_l + Y_l i)` for `l = 2` and the `l ≡ 1 mod 4` in a list of primes, from the list `T` of these
numbers. -/
@[expose] def recorded (T : List (ℕ × ℤ[i])) (primes : List ℕ) : List (ℕ × ℤ[i]) :=
  (primes.filter (· % 4 ≠ 3)).map fun l => (T.find? (·.1 = l)).getD (l, 0)

/-- A pair `(l, X_l + Y_l i)` with an exponent `v`. -/
abbrev Power : Type := (ℕ × ℤ[i]) × UnaryNumber

/-- The pairs of `W`, each with the exponent `v` for which `l ^ v` exactly divides `r`. -/
@[expose] def factored (W : List (ℕ × ℤ[i])) (r : ℕ) : List Power := W.map fun w => (w, ⟨padicValNat w.1 r⟩)

/-- The product of the powers `l ^ v`. -/
@[expose] def part (F : List Power) : ℕ := (F.map fun f => f.1.1 ^ f.2.n).prod

/-- The product of the powers `(X_l + Y_l i) ^ v`. -/
@[expose] def gaussPart (F : List Power) : ℤ[i] := (F.map fun f => f.1.2 ^ f.2.n).prod

/-! ## The algorithm -/

/-- A uniform random number in `[1, m]`: random bits, drawn until they are the digits of such a number. -/
@[expose] def pick (m : ℕ) : Alg coinSig ℕ := Alg.retry do
  let b ← Alg.ask (S := coinSig) m.size
  let x := (List.ofFn b).foldr Nat.bit 0
  return if 1 ≤ x ∧ x ≤ m then some x else none

/-- The number `r = -(x² + y²) mod N`. -/
@[expose] def residue (N x y : ℕ) : ℕ := (-(x ^ 2 + y ^ 2 : ℤ) % N).toNat

/-- What a successful trial knows: `x`, `y`, `r = r₁ p`, a square root `s` of `-1` modulo `p`, and the factorization of
`r₁`. -/
structure Victory where
  (x y r p s : ℕ)
  factors : List Power

/-- The trial (T), for the modulus `N` and the pairs `W` of the primes `l ≤ log n` with `l ≡ 1 mod 4`. -/
@[expose] def trial (N : ℕ) (W : List (ℕ × ℤ[i])) : Alg coinSig (Option Victory) := do
  let x ← pick N
  let y ← pick N
  let r ← Alg.step [39, 3, 2, 7] (residue N x y)
  if r % 4 = 1 ∧ r.Coprime N then
    let F ← Alg.step [39, 3, 2, 8, 1] (factored W r)
    let p ← Alg.step [39, 3, 2, 8, 2] (r / part F)
    if p = 1 then return some ⟨x, y, r, p, 0, F⟩ else
      let u ← pick (p - 1)
      let s ← Alg.step [39, 3, 2, 9] (u ^ ((p - 1) / 4) % p)
      return if p ∣ s ^ 2 + 1 then some ⟨x, y, r, p, s, F⟩ else none
  else return none

/-- Four squares for `n ≤ 20`, a case that [PT18] leaves aside. -/
@[expose] def search (n : ℕ) : ℍ[ℤ] :=
  let l : List ℤ := [0, 1, 2, 3, 4]
  let p := ((l ×ˢ l ×ˢ l ×ˢ l).find? fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = (n : ℤ)).getD 0
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- The number `U + V i`: 1 for `p = 1`, else a greatest common divisor of `p` and `s + i`. -/
@[expose] noncomputable def gaussRoot (p s : ℕ) : Alg coinSig ℤ[i] :=
  if p = 1 then .pure 1 else euclid [39, 3, 2, 11] (· % ·) ⟨s, 1⟩ p

/-- The concluding steps, after the trial has succeeded with `v`. -/
@[expose] noncomputable def conclude (n : ℕ) (v : Victory) : Alg coinSig ℍ[ℤ] := do
  let uv ← Alg.step [39, 3, 2, 10] (gaussPart v.factors)
  let UV ← gaussRoot v.p v.s
  let zw ← Alg.step [39, 3, 2, 12] (uv * UV)
  let g ← euclid [39, 3, 2, 13] rem (ratQ ⟨v.x, v.y, zw.re, zw.im⟩) n
  Alg.step [39, 3, 2, 14] (integral g)

/-- The algorithm for `n` that is odd and has no prime factor `l ≤ log n` with `l ≡ 1 mod 4`. The list `primes` has all
primes up to `log n`, and `W` the pairs `(l, X_l + Y_l i)`. -/
@[expose] noncomputable def afterReduction (primes : List ℕ) (W : List (ℕ × ℤ[i])) (n : ℕ) : Alg coinSig ℍ[ℤ] :=
  if n ≤ 20 then .step [39, 3, 2, 4, 0] (search n) else do
    let L ← Alg.step [39, 3, 2, 4, 1] (UnaryNumber.mk ⌊Real.log n⌋₊)
    let P ← Alg.step [39, 3, 2, 4, 2] (primes.filter fun l => l ≤ L.n ∧ l % 4 = 3).prod
    let N ← Alg.step [39, 3, 2, 5] (n * P / P.gcd n)
    let W₁ ← Alg.step [39, 3, 2, 6] (W.filter fun w => w.1 ≤ L.n ∧ w.1 % 4 = 1)
    let v ← (trial N W₁).retry
    conclude n v

/-- The unconditional algorithm of [PT18], Section 4: a quaternion of norm `n`. -/
@[expose] noncomputable def fourSquares (n : ℕ) : Alg coinSig ℍ[ℤ] :=
  if n ≤ 20 then .step [39, 3, 2, 0] (search n) else do
    let L ← Alg.step [39, 3, 2, 1, 1] (UnaryNumber.mk ⌊Real.log n⌋₊)
    let primes ← Alg.step [39, 3, 2, 1, 2] (primesUpTo L.n)
    let T ← Alg.step [39, 3, 2, 2, 1] (sums L.n)
    let W ← Alg.step [39, 3, 2, 2, 2] (recorded T primes)
    let F ← Alg.step [39, 3, 2, 3, 1] (factored W n)
    let n' ← Alg.step [39, 3, 2, 3, 2] (n / part F)
    let x ← afterReduction primes W n'
    let z ← Alg.step [39, 3, 2, 15] (gaussPart F)
    Alg.step [39, 3, 2, 16] (x * ⟨z.re, z.im, 0, 0⟩)

/-- A program that executes this algorithm on `n`, told the number `κ` of words of `n`, in at most `(64 κ)^C` steps on
average. It has a coin, and an oracle on words of `128 (64 κ)^e` bits that it does not ask. -/
class Program : Type 1 where
  prog : Crypto.Prog (Crypto.Adjoin (Crypto.Adjoin Empty)) Empty
  (e C : ℕ)
  runs : ∀ (n : ℕ) κ input, Gives κ input n → let W := 128 * (64 * κ) ^ e
    Executes (oracleAndCoin W) ⊤ [κ] input prog ((fourSquares n).Shown .coin) (m := W) Says ∧
      ∀ K : AnswerLaw W, K.law.LasVegas prog [κ] input ((64 * κ) ^ C : ℕ)

variable [F : Program]

/-- The bound `t` for its expected number of steps. -/
@[expose] def expectedSteps (n : ℕ) : ℕ := (64 * (wordsOf n).length) ^ F.C

/-- How the calls of the program are answered: a call to the coin by 64 random bits, a call to the oracle, which is not
made, by `0`. -/
@[expose] def served (W : ℕ) :
    ∀ o, BitVec ((oracleAndCoin W).inLen o) → Alg coinSig (Option (BitVec ((oracleAndCoin W).outLen o)))
  | none, _ => (Alg.ask (S := coinSig) 64).bind fun ω => .pure (some (.ofFnLE ω))
  | some none, _ => .pure (some 0)

open Classical in
/-- One execution, for at most `2 t` steps. -/
@[expose] noncomputable def execution (n : ℕ) : Alg coinSig (Option ℍ[ℤ]) :=
  let W := 128 * (64 * (wordsOf n).length) ^ F.e
  (Alg.forSteps (served W) W F.prog [(wordsOf n).length] (wordsOf n) (2 * expectedSteps n)).andThen
    fun r => .pure (if h : ∃ x, Says r x then some h.choose else none)

/-- A call is one execution: the answer is "failure" or a quaternion. -/
@[expose, reducible] def squaresSig : Interface := ⟨ℕ, fun _ => Option ℍ[ℤ]⟩

end Lagrange

end QL

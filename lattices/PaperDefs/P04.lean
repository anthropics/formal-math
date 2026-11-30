/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Programs
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Paper 4: Public-key encryption from GapSVP within `Õ(n)`, classically: an adaptive reduction to decision LWE in
dimension `kn` with exponential modulus

**What the paper proves.** Let `k, 1/α ≤ n^O(1)`, and consider decision LWE in dimension `kn` with noise rate `α` and
modulus `q ≥ 2^(n/2)/α`.
* Theorem 1.2: GapSVP in rank `n` within `Õ(k n α^(-1/k))` reduces classically to this problem, in time
  `n^O(1) (ln n)^O(k)` times a polynomial in the length of the input.
* Theorem 1.3: so does, within `Õ(k √n α^(-1/k))` and in time `n^O(k)`, the gap problem for the minimum normalized
  determinant `nd_min` of a sublattice.
* Corollary 1.4: Regev's scheme with modulus `2^n` in dimension `kn` is IND-CPA secure against classical
  polynomial-time adversaries unless GapSVP is easy in infinitely many ranks, within `n^(1 + 1/k + o(1))` for fixed `k`,
  or within `n (ln n)^(3/2 + δ)` for suitable `k = Θ(ln n / ln ln n)`.
* Corollary 8.3 and the abstract: decision LWE in a suitable dimension `Θ(n² ln n / ln ln n)`, also with polynomial
  moduli, is at least as hard as GapSVP within `n (ln n)^(3/2 + δ)`.
* Further: `λ₁` against `nd_min` (Section 1.1, on the second reduction) and the smoothing parameter (Corollary 8.4).

**What is assumed.** Nothing.

**Conventions.** Programs toss coins, ask one stateless oracle (a test) and halt in time whatever it answers; the
adversary of Corollary 1.4 reads a random tape (`PPTInParameter`). The time `(n (ln n)^k)^C` is written as a power of
`n ⌈log₂ n⌉^k`; the algorithm is told this number, or `n^k`.

**Where things are.** Below: the numbers of the theorems, what an algorithm solves, Regev's scheme and its security,
then the theorems. `PaperDetails/P04` has the two reductions as algorithms (Theorems 6.3 and 7.15, Proposition A.1),
Remarks 1.5, 7.16 and 7.17, and the forms `X_detailed`. For the differences from the printed text see
`docs/departures.md`. -/

@[expose] public section

/-! ## Programs that solve a lattice problem with a test for decision LWE as their oracle

The programs are classical, toss coins and ask one oracle, a test (the paper's stateless oracle) that accepts or
rejects. The columns of the rational matrix that a program is given are the basis. -/

namespace QL.P04

open Common Real Filter
open Euclid (successiveMinimum)

/-- On every basis of rank `n` and every `d > 0`, with the test as its oracle, the algorithm decides between `yes` and
`no` with probability at least `2/3`, in time polynomial in `u` and the length of the input. It asks any well-formed
queries, in any number (`⊤ ⊤`). -/
def DecidesWith (algorithm : PolyOracleProgram) (u : ℕ) {n : ℕ} {Input Query : Type} [Enc Input] [Enc Query]
    (input : RatMatrix n n → ℚ → Input) (test : Query → PMF Bool)
    (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ → Prop) : Prop :=
  ∀ basis d, HasIndependentColumns basis → 0 < d → algorithm.Runs u (input basis d) (asOracle test) ⊤ ⊤ fun output =>
    (yes (latticeOf basis) d → 2 / 3 ≤ output.prob {some true}) ∧
      (no (latticeOf basis) d → 2 / 3 ≤ output.prob {some false})

/-! ### Reductions with a large modulus -/

/-- The numbers of Theorem 1.2: `n ≥ 3`, `q ≥ 2`, `k, m, p ≥ 1`, and `0 < α < 1` with rational `α²` and
`α q ≥ 2^(n/2)`. -/
structure Parameters : Type where
  (n q k m p : ℕ)
  αSquared : ℚ
  rank : 3 ≤ n
  modulus : 2 ≤ q
  positive : 1 ≤ k ∧ 1 ≤ m ∧ 1 ≤ p
  rate : 0 < √αSquared ∧ √αSquared < 1
  width : (2 : ℝ) ^ (n / 2 : ℝ) ≤ √αSquared * q

namespace Parameters

variable (x : Parameters)

instance : NeZero x.q := ⟨by have := x.modulus; omega⟩

/-- The noise rate. -/
noncomputable def α : ℝ := √x.αSquared

/-- `k, m, p, 1/α ≤ n^c` -/
def Bounded (c : ℝ) : Prop := x.k ≤ (x.n : ℝ) ^ c ∧ x.m ≤ (x.n : ℝ) ^ c ∧ x.p ≤ (x.n : ℝ) ^ c ∧ 1 / x.α ≤ (x.n : ℝ) ^ c

/-- The test has advantage at least `1/p` on `LWE_(kn, m, q, α)`. -/
def Distinguishes (test : LWETest (x.k * x.n) x.m x.q) : Prop := 1 / x.p ≤ test.advantage x.α

/-- The input: the numbers, a basis and a rational number. -/
def input (basis : RatMatrix x.n x.n) (d : ℚ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℚ) × RatMatrix x.n x.n × ℚ :=
  ((x.n, x.q, x.k, x.m, x.p, x.αSquared), basis, d)

/-- The algorithm decides between `yes` and `no` with every test of advantage at least `1/p`. -/
def Decides (algorithm : PolyOracleProgram) (u : ℕ) (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop) :
    Prop :=
  ∀ test, x.Distinguishes test → DecidesWith algorithm u x.input test yes no

/-- `√(kn) T₀ (T₀/α)^(1/k)` -/
noncomputable def factor (T₀ : ℝ) : ℝ := √(x.k * x.n) * T₀ * (T₀ / x.α) ^ (1 / x.k : ℝ)

end Parameters

/-! ### Polynomial-time algorithms for GapSVP -/

/-- The algorithm halts in polynomial time on all bases, of all ranks, and all `d > 0`, whatever the oracle answers. It
is told no further number (`0`). -/
def PolynomialOnBases (algorithm : PolyOracleProgram) : Prop :=
  ∀ n (basis : RatMatrix n n) (d : ℚ), HasIndependentColumns basis → 0 < d → algorithm.Halts 0 (basis, d)

/-- With the test as its oracle, the algorithm solves GapSVP in rank `n` within `γ`. -/
def SolvesGapSVP (algorithm : PolyOracleProgram) (n : ℕ) (γ : ℝ) {Query : Type} [Enc Query]
    (test : Query → PMF Bool) : Prop :=
  DecidesWith (n := n) algorithm 0 Prod.mk test (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => γ * d < successiveMinimum L 1

/-! ### Polynomial moduli -/

/-- The largest integer `k` with `⌈log₂ n⌉^k ≤ n^c₀`, for `n ≥ 4`. -/
def largestExponent (c₀ n : ℕ) : ℕ := Nat.log (Nat.clog 2 n) (n ^ c₀)

/-- Decision LWE in the given dimension is at least as hard as GapSVP within `γ`: for all moduli `q ≤ 2^n`, numbers of
samples `m ≤ n^c'` and rates `n^(-c) ≤ β < 1` with `β q ≥ 2 √(n · dimension)` that are computed from `1^n` in polynomial
time, one polynomial-time oracle algorithm solves GapSVP, for large `n`, with every test of advantage `n^(-c')`. The
numbers are given for all `n` and satisfy the conditions for large `n`. -/
def HardInDimension (c c' : ℝ) (dimension : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ (q m : ℕ → ℕ) [∀ n, NeZero (q n)] (βSquared : ℕ → ℚ), FP unary (fun n => (q n, m n, βSquared n)) →
    (∀ᶠ n in atTop, q n ≤ 2 ^ n ∧ 1 ≤ m n ∧ m n ≤ (n : ℝ) ^ c' ∧ (n : ℝ) ^ (-c) ≤ √(βSquared n) ∧ √(βSquared n) < 1 ∧
      2 * √(n * dimension n) ≤ √(βSquared n) * q n) →
    ∃ algorithm, PolynomialOnBases algorithm ∧ ∀ᶠ n in atTop, ∀ test : LWETest (dimension n) (m n) (q n),
      (n : ℝ) ^ (-c') ≤ test.advantage √(βSquared n) → SolvesGapSVP algorithm n (γ n) test

end QL.P04

/-! ## Regev's encryption scheme (Definition 8.1)

The scheme, its parameters in Corollary 1.4, and what it means that its security rests on GapSVP. -/

namespace QL.P04

open Common Real Filter

section
variable {dimension m q : ℕ}

/-- A public key is a list of `m` LWE samples `(a_i, b_i)`. -/
abbrev PublicKey (dimension m q : ℕ) : Type := Samples (ZMod q) (ZMod q) m dimension

/-- A ciphertext `(a, b)`. -/
abbrev Ciphertext (dimension q : ℕ) : Type := (Fin dimension → ZMod q) × ZMod q

/-- The public key and the uniform secret key `s`; the errors are rounded Gaussians of width `α q`. -/
noncomputable def keyPair (dimension m q : ℕ) [NeZero q] (α : ℝ) :
    PMF (PublicKey dimension m q × (Fin dimension → ZMod q)) :=
  (uniformLaw _).bind fun s => (lweSamplesAt (errors q m (floorLaw (α * q) (1 / 2))) s).map (·, s)

/-- The sum of the samples in a uniform subset, with `⌊q/2⌋` added to the last entry if the bit is one. -/
noncomputable def encryption (key : PublicKey dimension m q) (bit : Bool) : PMF (Ciphertext dimension q) :=
  (uniformLaw (Fin m → Bool)).map fun subset =>
    (∑ i with subset i, key.1 i, (if bit then ((q / 2 : ℕ) : ZMod q) else 0) + ∑ i with subset i, key.2 i)

/-- Zero if `b - ⟨a, s⟩` is closer to `0` than to `⌊q/2⌋` modulo `q`, else one. -/
def decryption (s : Fin dimension → ZMod q) (x : Ciphertext dimension q) : Bool :=
  ¬(x.2 - x.1 ⬝ᵥ s).valMinAbs.natAbs < (x.2 - x.1 ⬝ᵥ s - ((q / 2 : ℕ) : ZMod q)).valMinAbs.natAbs

variable [NeZero q]

/-- The probability that an encryption of the bit is decrypted to the other bit. -/
noncomputable def decryptionError (dimension m q : ℕ) [NeZero q] (α : ℝ) (bit : Bool) : ℝ :=
  ((keyPair dimension m q α).bind fun keys => (encryption keys.1 bit).map (decryption keys.2)).prob {bit}ᶜ

/-- IND-CPA: the absolute difference of the probabilities of accepting a public key with an encryption of zero and of
one. -/
noncomputable def cpaAdvantage (α : ℝ) (adversary : PublicKey dimension m q × Ciphertext dimension q → PMF Bool) : ℝ :=
  let view (bit : Bool) := ((keyPair dimension m q α).map Prod.fst).bind fun key => (encryption key bit).map (key, ·)
  Cryptography.testAdvantage adversary (view false) (view true)

end

/-- The number `m = (kn + 1) n + 2n` of samples in a public key. -/
def sampleCount (k n : ℕ) : ℕ := (k * n + 1) * n + 2 * n

/-- The noise rate `α = 1/(8 ⌈log₂ n⌉ √m)`. -/
noncomputable def noiseRate (k n : ℕ) : ℝ := 1 / (8 * Nat.clog 2 n * √(sampleCount k n))

/-- The scheme in dimension `k(n) n` with modulus `2^n`. It errs with probability at most `2 exp(-π ⌈log₂ n⌉²)` for
large `n`. There is `C` such that every probabilistic polynomial-time adversary gives a polynomial-time algorithm that
solves GapSVP within `C · factor n` for all large `n` at which the advantage is at least `n^(-c)`. As in the proof and
in Table 1.1, one polynomial-time reduction does this for large `n` with every adversary as its oracle. -/
def EncryptionFromGapSVP (c : ℝ) (k : ℕ → ℕ) (factor : ℕ → ℝ) : Prop :=
  let View (n : ℕ) := PublicKey (k n * n) (sampleCount (k n) n) (2 ^ n) × Ciphertext (k n * n) (2 ^ n)
  let Wins (n : ℕ) (adversary : View n → PMF Bool) := (n : ℝ) ^ (-c) ≤ cpaAdvantage (noiseRate (k n) n) adversary
  (∀ᶠ n in atTop, ∀ bit, decryptionError (k n * n) (sampleCount (k n) n) (2 ^ n) (noiseRate (k n) n) bit ≤
    2 * exp (-π * Nat.clog 2 n ^ 2)) ∧
  ∃ C : ℕ, (∀ adversary : ∀ n, View n → PMF Bool,
    Cryptography.PPTInParameter adversary → ∃ algorithm, PolynomialOnBases algorithm ∧
      ∀ᶠ n in atTop, Wins n (adversary n) → SolvesGapSVP algorithm n (C * factor n) (Query := Empty) nofun) ∧
    ∃ reduction, PolynomialOnBases reduction ∧ ∀ᶠ n in atTop, ∀ adversary : View n → PMF Bool,
      Wins n adversary → SolvesGapSVP reduction n (C * factor n) adversary

end QL.P04

namespace QL.P04

open Common Real Filter Asymptotics
open Euclid (successiveMinimum smoothingParameter minNormalizedDet)

/-! ## Main theorems -/

/-- Theorem 1.2: for `k, m, p, 1/α ≤ n^c` and `α q ≥ 2^(n/2)`, with a test of advantage `1/p` on `LWE_(kn, m, q, α)` as
oracle, `λ₁(L) ≤ d` or `λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` is decided in time polynomial in `n ⌈log₂ n⌉^k` and the length
of the input. -/
def Theorem_1_2 : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := log x.n + √(x.k * log (log x.n))
  x.Decides algorithm (x.n * Nat.clog 2 x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => C * √x.n * x.factor T₀ * d < successiveMinimum L 1

/-- Theorem 1.3, likewise: `nd_min(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided in time polynomial in
`n^k` and the length of the input. -/
def Theorem_1_3 : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := log x.n + √(x.k * log x.n)
  x.Decides algorithm (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d)
    fun L d => C * x.factor T₀ * d < minNormalizedDet L

/-- Corollary 1.4 (a), with the sentence on decryption errors after it: a polynomial-time adversary against Regev's
scheme with modulus `2^n` in dimension `kn`, for constant `k`, with advantage `n^(-c)` for infinitely many `n` gives a
polynomial-time algorithm for GapSVP within `C n^(1 + 1/k) (ln n)^(1 + 2/k)` in almost all of these ranks. -/
def Corollary_1_4a : Prop := ∀ c ≥ (1 : ℝ), ∀ k ≥ (1 : ℕ),
  EncryptionFromGapSVP c (fun _ => k) fun n => n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ)

/-- Corollary 1.4 (b), likewise: `k` is the largest integer with `⌈log₂ n⌉^k ≤ n^c₀`, so `k = Θ(ln n / ln ln n)`, and
the factor is `C n (ln n)^(3/2 + 1/c₀)`. -/
def Corollary_1_4b : Prop := ∀ c ≥ (1 : ℝ), ∀ c₀ ≥ (1 : ℕ),
  ((fun n => (largestExponent c₀ n : ℝ)) =Θ[atTop] fun n : ℕ => log n / log (log n)) ∧
    EncryptionFromGapSVP c (largestExponent c₀) fun n => n * log n ^ (3 / 2 + 1 / c₀ : ℝ)

/-- Corollary 8.3: let `k` be as in Corollary 1.4 (b), `n' = (kn + 3) n`, `n^(-c) ≤ β < 1`, `2 √(n n')/β ≤ q' ≤ 2^n` and
`m' ≤ n^c'`, computed from `n` in polynomial time. With a test of advantage `n^(-c')` on `LWE_(n', m', q', β)` as
oracle, a polynomial-time algorithm solves GapSVP within `C n (ln n)^(3/2 + (1 + c)/c₀)` for large `n`. -/
def Corollary_8_3 : Prop := ∀ c > (0 : ℝ), ∀ c' ≥ (0 : ℝ), ∀ c₀ ≥ (1 : ℕ), ∃ C : ℕ,
  HardInDimension c c' (fun n => (largestExponent c₀ n * n + 3) * n) fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ)

/-- The statement on polynomial moduli in the abstract and in Section 1.1: Corollary 8.3, with the same meaning of `c`
and `c'`, in a dimension `Θ(n² ln n / ln ln n)` and with the factor `n (ln n)^(3/2 + δ)`. The dimension is that of
Corollary 8.3 for any integer `c₀ > (1 + c)/δ`, as the sentence after its proof says. -/
def Abstract_polynomialModuli : Prop := ∀ (c δ : ℝ) (c₀ : ℕ), 0 < c → 0 < δ → (1 + c) / δ < c₀ →
  let dimension (n : ℕ) := (largestExponent c₀ n * n + 3) * n
  ((fun n => (dimension n : ℝ)) =Θ[atTop] fun n : ℕ => n ^ 2 * (log n / log (log n))) ∧
    ∀ c' ≥ (0 : ℝ), HardInDimension c c' dimension fun n => n * log n ^ (3 / 2 + δ : ℝ)

/-! ## Further theorems -/

/-- Section 1.1 on the second reduction, for the numbers, the time and the probability `2/3` of Theorem 1.2:
`λ₁(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided. -/
def Statement_secondReduction : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters,
  x.Bounded c →
  let T₀ := log x.n + √(x.k * log (log x.n))
  x.Decides algorithm (x.n * Nat.clog 2 x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => C * x.factor T₀ * d < minNormalizedDet L

/-- Corollary 8.4: for `0 < ε ≤ 1/2`, `η_ε(L') ≤ s` or `η_ε(L') > 2 γ (10 (ln n + 2) + √(ln(1/ε))) s` is decided. The
factor `γ` and the time have the form of Theorem 1.3; one algorithm serves all `ε`. -/
def Corollary_8_4 : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let γ := C * x.factor (log x.n + √(x.k * log x.n))
  ∀ ε, 0 < ε → ε ≤ 1 / 2 → x.Decides algorithm (x.n ^ x.k) (fun L s => smoothingParameter ε L ≤ s)
    fun L s => 2 * γ * (10 * (log x.n + 2) + √(log (1 / ε))) * s < smoothingParameter ε L

end QL.P04

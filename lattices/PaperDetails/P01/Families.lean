/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Probability.UniformOn

/-! # Paper 1, Section 12.5: the parameter families of ML-KEM and ML-DSA

The standards fix `n = 256`; in a family `n` grows. A sample is `v + χ(v)` for `v ≡ A s + e'`, where the rounding `χ`
is applied to each coefficient. -/

@[expose] public section

namespace QL.KEM

open MeasureTheory ProbabilityTheory

/-- The centered binomial distribution. -/
noncomputable def binomial (η : ℕ) : Measure ℤ :=
  (uniformOn Set.univ).map fun b : (Fin η → Bool) × (Fin η → Bool) => ∑ j, (b.1 j).toInt - ∑ j, (b.2 j).toInt

/-- The uniform distribution on `[-η, η]`. -/
noncomputable def flat (η : ℕ) : Measure ℤ := uniformOn (Set.Icc (-η : ℤ) η)

/-- What a parameter set of the standards fixes for its family: the ranks, the least ratio `q / n`, the laws of the
coefficients before rounding, the range `[lo, hi]` and the second moment of the rounding errors, the bounds `B_s` and
`B_e` for the coefficients of `s` and `e = e' + χ(v)`. -/
structure Family where
  (d m ratio : ℕ)
  (lawS lawE : Measure ℤ)
  (lo hi : ℤ)
  moment : ℚ
  (Bs Be : ℕ)

/-- A member of the family: `n = 2^a ≥ 256`, a prime `q`, and a rounding `χ`. -/
structure Family.Member (F : Family) (a : ℕ) {q : ℕ} (χ : ZMod q → ℤ) : Prop where
  degree : 8 ≤ a
  prime : q.Prime
  ratio : F.ratio * 2 ^ a ≤ q
  range : ∀ y, F.lo ≤ χ y ∧ χ y ≤ F.hi
  moment : ∑ y ∈ Finset.range q, χ y ^ 2 ≤ 1.005 * F.moment * q

/-- Keys of ML-KEM: no rounding, `χ = 0`. -/
noncomputable def kemKey (k η₁ : ℕ) : Family := ⟨k, k, 13, binomial η₁, binomial η₁, 0, 0, 0, η₁, η₁⟩

/-- Ciphertexts of ML-KEM, where `A` is the transpose of the matrix of the key: in the standard the rounding errors lie
in `[-R, R]` and have the second moment `M`. -/
noncomputable def kemCipher (k η₁ R : ℕ) (M : ℚ) : Family :=
  ⟨k, k, 13, binomial η₁, binomial 2, -R, R, M, η₁, 2 + R⟩

/-- Public keys of ML-DSA: `A` has `k` rows and `l` columns; in the standard `χ = -t_l` (see `lowPart`). Modulo `2^13`,
the integers in `[0, 8380417)` are `1023` full systems of residues and one more zero. -/
noncomputable def dsaKey (k l η : ℕ) : Family :=
  ⟨l, k, 32736, flat η, flat η, -2 ^ 12, 2 ^ 12 - 1, 1023 * (∑ r ∈ Finset.Ioc (-2 ^ 12 : ℤ) (2 ^ 12), r ^ 2) / 8380417,
    η, η + 2 ^ 12⟩

/-- The keys and the ciphertexts of ML-KEM-512, -768, -1024, the keys of ML-DSA-44, -65, -87. -/
noncomputable def families : List Family :=
  [kemKey 2 3, kemKey 3 2, kemKey 4 2, kemCipher 2 3 2 (3076 / 3329), kemCipher 3 2 2 (3076 / 3329),
    kemCipher 4 2 1 (1281 / 3329), dsaKey 4 4 2, dsaKey 6 5 4, dsaKey 8 7 2]

/-- Compress_d: `⌈(2^d / q) x⌋ mod 2^d`, halves rounded up. -/
def compress {q : ℕ} (d : ℕ) (x : ZMod q) : ℕ := (2 ^ (d + 1) * x.val + q) / (2 * q) % 2 ^ d

/-- Decompress_d: `⌈(q / 2^d) y⌋`. -/
def decompress (q d y : ℕ) : ZMod q := ((2 * q * y + 2 ^ d) / 2 ^ (d + 1) : ℕ)

/-- The rounding error of compression followed by decompression. -/
def roundErr {q : ℕ} (d : ℕ) (x : ZMod q) : ℤ := (x - decompress q d (compress d x)).valMinAbs

/-- `t_l`: the residue modulo `2^13` in `(-2^12, 2^12]` of the representative in `[0, q)`. -/
def lowPart {q : ℕ} (t : ZMod q) : ℤ := (t.val : ZMod (2 ^ 13)).valMinAbs

/-- The modulus `q` and the rounding `χ` of the standards, in the order of `families`; `d_u` is `10`, `10`, `11`. -/
def standards : List (Σ q, ZMod q → ℤ) :=
  [⟨3329, 0⟩, ⟨3329, 0⟩, ⟨3329, 0⟩, ⟨3329, (-roundErr 10 ·)⟩, ⟨3329, (-roundErr 10 ·)⟩, ⟨3329, (-roundErr 11 ·)⟩,
    ⟨8380417, (-lowPart ·)⟩, ⟨8380417, (-lowPart ·)⟩, ⟨8380417, (-lowPart ·)⟩]

end QL.KEM

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Families
public import QLStatement.P01.Keys.ModuleLWE
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! TRUSTED. ML-KEM (FIPS 203) for every ring degree `n = 2^a`, and recovery of the key and of the message in the
FAMILIES of Section 12.5 of paper 1. The section treats the samples; the byte formats and the thresholds `2^29`, `2^30`
are ours. No premise and no hardness assumption is used. The computed constants `K`, `d`, `c` are so large that
exhaustive search meets the time bound far beyond the degree from which success is proved. -/

public section

namespace QL.KEM

open Crypto

/-! ## The key

K-PKE.KeyGen of FIPS 203 for every ring degree `n = 2^a`, modulus `q` and root `ζ` (the standard: 256, 3329, 17), and
the statement that a program recovers `dk` from `ek` in the FAMILIES with `n ≥ 2^29`; no success is claimed for
smaller `n`. The outputs of G, XOF and PRF are replaced by uniform independent values, and `ek` holds `Â` in
the place of its seed `ρ`. Strings are lists of bits: byte `i` of the standard is bits `8 i` to `8 i + 7`, the lowest
first (BitsToBytes). `dk` is the decryption key of K-PKE, the first part of the decapsulation key of ML-KEM. The NTT
needs `q ≡ 1 mod n`. The degree `2^29` is where success is proved. -/

variable {n q k η η₁ η₂ : ℕ} [NeZero n]

/-- Arrays of `n` integers modulo `q`: the elements of `R_q` and of `T_q`. -/
abbrev Arr (n q : ℕ) : Type := Fin n → ZMod q

/-- `f[i]`. -/
@[expose] def Arr.at (f : Arr n q) (i : ℕ) : ZMod q := f (.ofNat n i)

/-- `ζ^(2 BitRev₇(i) + 1)`; `7 = lg n - 1`. -/
@[expose] def gamma (n : ℕ) (ζ : ZMod q) (i : ℕ) : ZMod q := ζ ^ (2 * (BitVec.ofNat (n.log2 - 1) i).reverse.toNat + 1)

/-- NTT (Algorithm 9, by its value): `f̂[2i] + f̂[2i+1] X = f mod (X² - γᵢ)`. -/
@[expose] def ntt (ζ : ZMod q) (f : Arr n q) : Arr n q :=
  fun i => ∑ j ∈ Finset.range (n / 2), f.at (2 * j + i % 2) * gamma n ζ (i / 2) ^ j

/-- BaseCaseMultiply (Algorithm 12). -/
@[expose] def baseCaseMultiply (a₀ a₁ b₀ b₁ γ : ZMod q) : ZMod q × ZMod q := (a₀ * b₀ + a₁ * b₁ * γ, a₀ * b₁ + a₁ * b₀)

/-- MultiplyNTTs (Algorithm 11). -/
@[expose] def multiplyNTTs (ζ : ZMod q) (f g : Arr n q) : Arr n q := fun i =>
  let j := i.1 / 2
  let h := baseCaseMultiply (f.at (2 * j)) (f.at (2 * j + 1)) (g.at (2 * j)) (g.at (2 * j + 1)) (gamma n ζ j)
  if i.1 % 2 = 0 then h.1 else h.2

/-- `Â ∘ ŝ`. -/
@[expose] def mulVecNTT (ζ : ZMod q) (A : Fin k → Fin k → Arr n q) (s : Fin k → Arr n q) : Fin k → Arr n q :=
  fun i => ∑ j, multiplyNTTs ζ (A i j) (s j)

/-- The NTT of a vector of polynomials with integer coefficients. -/
@[expose] def nttVec (ζ : ZMod q) (s : Fin k → Fin n → ℤ) : Fin k → Arr n q := fun i => ntt ζ fun j => s i j

/-- SamplePolyCBD_η (Algorithm 8) before the reduction modulo `q`:
`∑ b[2 i η + j] - ∑ b[2 i η + η + j]`, `j < η`. -/
@[expose] def samplePolyCBD (b : Fin (n * (2 * η)) → Bool) : Fin n → ℤ := fun i =>
  ∑ j, (b (finProdFinEquiv (i, finProdFinEquiv (0, j)))).toInt -
    ∑ j, (b (finProdFinEquiv (i, finProdFinEquiv (1, j)))).toInt

/-- ByteEncode_d (Algorithm 5): `d` bits a number, the lowest first. -/
@[expose]
def byteEncode (d : ℕ) (F : Fin n → ℕ) : List Bool := (List.ofFn F).flatMap fun x => (List.range d).map x.testBit

/-- ByteEncode₁₂ of a vector; `12` is the number of bits of `q`. -/
@[expose]
def encodeVec (t : Fin k → Arr n q) : List Bool := (List.ofFn t).flatMap fun f => byteEncode q.size fun i => (f i).val

/-- The randomness of key generation: `Â`, the bits for `s`, the bits for `e`. -/
abbrev Coins (n q k η : ℕ) : Type :=
  (Fin k → Fin k → Arr n q) × (Fin k → Fin (n * (2 * η)) → Bool) × (Fin k → Fin (n * (2 * η)) → Bool)

namespace Coins

variable (ζ : ZMod q) (c : Coins n q k η)

@[expose] def s : Fin k → Fin n → ℤ := fun i => samplePolyCBD (c.2.1 i)
@[expose] def e : Fin k → Fin n → ℤ := fun i => samplePolyCBD (c.2.2 i)

/-- K-PKE.KeyGen (Algorithm 13), the encryption key: `t̂ = Â ∘ ŝ + ê`, then the rows of `Â`. -/
@[expose]
def ek : List Bool := encodeVec (mulVecNTT ζ c.1 (nttVec ζ c.s) + nttVec ζ c.e) ++ (List.ofFn c.1).flatMap encodeVec

/-- K-PKE.KeyGen (Algorithm 13), the decryption key. -/
@[expose] def dk : List Bool := encodeVec (nttVec ζ c.s)

end Coins

/-! The input is ANY list of machine words, read as one string of bits: `q` in `κ` words, `ζ` in `κ` words, then
`ek`. -/

@[expose] def modulus (κ : ℕ) (x : List Word) : ℕ := wordsNum x % 2 ^ (64 * κ)
@[expose] def root (κ : ℕ) (x : List Word) : ℕ := wordsNum x / 2 ^ (64 * κ) % 2 ^ (64 * κ)
@[expose] def Holds (κ : ℕ) (x : List Word) (l : List Bool) : Prop :=
  ∀ i : Fin l.length, l[i] = (wordsNum x).testBit (128 * κ + i)

/-- The output is the string `l` and then a one; the zero word says «failed». -/
@[expose]
def Writes {m : ℕ} (y : BitVec m) (l : List Bool) : Prop := List.ofFn (fun i : Fin m => y.getLsbD i) = l ++ [true]

/-- Given `q`, `ζ` and the string `given`, the program finds the string `wanted` (`≥ 1/2`), and it alone. -/
@[expose] def Recovers (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ) (n : ℕ) (ζ : ZMod q) (given wanted : List Bool) : Prop :=
  ∀ (κ T : ℕ) (x : List Word), 1 ≤ κ → N n κ ≤ T → modulus κ x = q → root κ x = ζ → Holds κ x given →
    Finds P [n, κ] T x fun y : BitVec (wanted.length + 1) => Writes y wanted

/-- KEY RECOVERY IN A FAMILY, `n ≥ n₀`, FOR RANK `k` AND `η₁`, of THIS `P`, told `n` and `κ`;
`N` bounds steps and qubits. -/
structure KeyRecoveryInFamily (k η₁ : ℕ) (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ) (n₀ k' K d c : ℕ) : Prop where
  halts : ∀ a κ T : ℕ, 1 ≤ κ → N (2 ^ a) κ ≤ T → HaltsWithin P [2 ^ a, κ] (N (2 ^ a) κ) T
  /-- `K (n + κ + 2)^d 2^(c lg² n)` -/
  fast : ∀ n κ : ℕ, N n κ ≤ quasiTime K d c n (n + κ + 2)
  /-- NEVER WRONG, on EVERY input: each branch of positive weight says «failed» or writes a `dk` that KeyGen can make
  with this `ek` -/
  never_wrong : ∀ (a κ T : ℕ) (x : List Word), 1 ≤ κ → N (2 ^ a) κ ≤ T →
    ∀ r ∈ runs P [2 ^ a, κ] T x (k * 2 ^ a * (modulus κ x).size + 1), r.weight ≠ 0 → r.out = 0 ∨
      ∃ c : Coins (2 ^ a) (modulus κ x) k η₁, Holds κ x (c.ek (root κ x)) ∧ Writes r.out (c.dk (root κ x))
  /-- ALL KEYS BUT `2^(-n/k')`, if `n ≥ n₀`, `q ≥ 13 n` is prime and `lg q ≤ n`: `Pr[dk is missed]^k' ≤ 2⁻ⁿ` -/
  most_of_large_degree : ∀ (a q : ℕ) (ζ : ZMod q), n₀ ≤ 2 ^ a → q.Prime → 13 * 2 ^ a ≤ q → q.log2 ≤ 2 ^ a →
    IsPrimitiveRoot ζ (2 ^ a) →
    2 ^ 2 ^ a * Nat.card {c : Coins (2 ^ a) q k η₁ // ¬Recovers P N (2 ^ a) ζ (c.ek ζ) (c.dk ζ)} ^ k' ≤
      Nat.card (Coins (2 ^ a) q k η₁) ^ k'

/-- THE THEOREM, for the FAMILIES of ML-KEM-512, -768 and -1024, `n ≥ 2^29`; `P k` serves rank `k`. -/
@[expose] def KeyRecoveryInFamiliesFrom29 (P : ℕ → Prog Empty Empty) (N : ℕ → ℕ → ℕ → ℕ) (K d c : ℕ → ℕ) : Prop :=
  KeyRecoveryInFamily 2 3 (P 2) (N 2) (2 ^ 29) (2 ^ 15) (K 2) (d 2) (c 2) ∧
  KeyRecoveryInFamily 3 2 (P 3) (N 3) (2 ^ 29) (2 ^ 8) (K 3) (d 3) (c 3) ∧
  KeyRecoveryInFamily 4 2 (P 4) (N 4) (2 ^ 29) (2 ^ 17) (K 4) (d 4) (c 4)

/-! ## The message

K-PKE.Encrypt of FIPS 203 for every `n = 2^a`, `q`, `ζ` and `d_u`, and the statement that a program recovers the message
from `ek` and the ciphertext in the FAMILIES with `n ≥ 2^30`; no success is claimed for smaller `n`. The outputs of PRF
are replaced by uniform bits, independent of the message and the key (in ML-KEM their seed and the shared key are
`G(m ‖ H(ek))`). -/

/-- NTT⁻¹ (Algorithm 10, by its value). -/
@[expose] def nttInv (ζ : ZMod q) (f : Arr n q) : Arr n q := fun i =>
  ((n / 2 : ℕ) : ZMod q)⁻¹ * ∑ j ∈ Finset.range (n / 2), f.at (2 * j + i % 2) * (gamma n ζ j)⁻¹ ^ (i.1 / 2)

/-- ByteDecode_d (Algorithm 6) before the reduction modulo `q`. -/
@[expose]
def byteDecode (d : ℕ) (b : List Bool) (i : Fin n) : ℕ := ∑ j ∈ Finset.range d, (b.getD (i * d + j) false).toNat * 2 ^ j

/-- ByteDecode₁₂ of a vector. -/
@[expose] def decodeVec (b : List Bool) : Fin k → Arr n q := fun i j => byteDecode q.size (b.drop (i * (n * q.size))) j

/-- The randomness of encryption: the bits for `y`, `e₁`, `e₂`. -/
abbrev EncCoins (n k η₁ η₂ : ℕ) : Type :=
  (Fin k → Fin (n * (2 * η₁)) → Bool) × (Fin k → Fin (n * (2 * η₂)) → Bool) × (Fin (n * (2 * η₂)) → Bool)

/-- K-PKE.Encrypt (Algorithm 14). -/
@[expose]
def encrypt (du dv : ℕ) (ζ : ZMod q) (ek : List Bool) (m : Fin n → Bool) (r : EncCoins n k η₁ η₂) : List Bool :=
  let t : Fin k → Arr n q := decodeVec ek
  let A : Fin k → Fin k → Arr n q := fun i => decodeVec (ek.drop ((i + 1) * (k * (n * q.size))))
  let y := nttVec ζ fun i => samplePolyCBD (r.1 i)
  let u : Fin k → Arr n q := fun i j => nttInv ζ (mulVecNTT ζ (fun i j => A j i) y i) j + samplePolyCBD (r.2.1 i) j
  let v : Arr n q := fun j =>
    nttInv ζ (∑ i, multiplyNTTs ζ (t i) (y i)) j + samplePolyCBD r.2.2 j + decompress q 1 (m j).toNat
  ((List.ofFn u).flatMap fun f => byteEncode du fun j => compress du (f j)) ++ byteEncode dv fun j => compress dv (v j)

/-- What is given after `q` and `ζ`: `d_u` in as many bits as `q` has, `ek`, the ciphertext. -/
@[expose] def given (q du : ℕ) (ek c : List Bool) : List Bool := (List.range q.size).map du.testBit ++ ek ++ c

/-- MESSAGE RECOVERY IN A FAMILY, `n ≥ n₀`, FOR RANK `k`, `η₁`, `η₂`, `d_v`, of THIS `P`, told `n` and `κ`. The rounding
errors for `d_u` are at most `R` in absolute value and their second moment is at most `M`. -/
structure MessageRecoveryInFamily (k η₁ η₂ dv R : ℕ) (M : ℚ) (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ) (n₀ k' K d c : ℕ) :
    Prop where
  halts : ∀ a κ T : ℕ, 1 ≤ κ → N (2 ^ a) κ ≤ T → HaltsWithin P [2 ^ a, κ] (N (2 ^ a) κ) T
  fast : ∀ n κ : ℕ, N n κ ≤ quasiTime K d c n (n + κ + 2)
  /-- NEVER WRONG, on EVERY input: each branch of positive weight says «failed» or writes a message of which the input
  holds an encryption under the `ek` that it holds -/
  never_wrong : ∀ (a κ T : ℕ) (x : List Word), 1 ≤ κ → N (2 ^ a) κ ≤ T →
    ∀ r ∈ runs P [2 ^ a, κ] T x (2 ^ a + 1), r.weight ≠ 0 → r.out = 0 ∨
      ∃ (du : ℕ) (ek : List Bool) (m : Fin (2 ^ a) → Bool) (ρ : EncCoins (2 ^ a) k η₁ η₂),
        du ≤ (modulus κ x).size ∧ ek.length = (k + 1) * (k * (2 ^ a * (modulus κ x).size)) ∧
        Holds κ x (given (modulus κ x) du ek (encrypt du dv (root κ x : ZMod (modulus κ x)) ek m ρ)) ∧
        Writes r.out (List.ofFn m)
  /-- EVERY MESSAGE, ALL KEYS AND COINS BUT `2^(-n/k')`, if `n ≥ n₀` -/
  most_of_large_degree : ∀ (a q du : ℕ) (ζ : ZMod q) (m : Fin (2 ^ a) → Bool), n₀ ≤ 2 ^ a → q.Prime → 13 * 2 ^ a ≤ q →
    q.log2 ≤ 2 ^ a → IsPrimitiveRoot ζ (2 ^ a) → du ≤ q.size → (∀ x : ZMod q, |roundErr du x| ≤ R) →
    ∑ x ∈ Finset.range q, roundErr du (x : ZMod q) ^ 2 ≤ M * q →
    2 ^ 2 ^ a * Nat.card {c : Coins (2 ^ a) q k η₁ × EncCoins (2 ^ a) k η₁ η₂ // ¬Recovers P N (2 ^ a) ζ
        (given q du (c.1.ek ζ) (encrypt du dv ζ (c.1.ek ζ) m c.2)) (List.ofFn m)} ^ k' ≤
      Nat.card (Coins (2 ^ a) q k η₁ × EncCoins (2 ^ a) k η₁ η₂) ^ k'

/-- THE THEOREM, for the FAMILIES of ML-KEM-512, -768 and -1024, `n ≥ 2^30`. At `q = 3329` the second moments are
`3076 / 3329` for `d_u = 10` and `1281 / 3329` for `d_u = 11`. -/
@[expose] def MessageRecoveryInFamiliesFrom30 (P : ℕ → Prog Empty Empty) (N : ℕ → ℕ → ℕ → ℕ) (K d c : ℕ → ℕ) : Prop :=
  MessageRecoveryInFamily 2 3 2 4 2 (1.005 * (3076 / 3329)) (P 2) (N 2) (2 ^ 30) (2 ^ 18) (K 2) (d 2) (c 2) ∧
  MessageRecoveryInFamily 3 2 2 4 2 (1.005 * (3076 / 3329)) (P 3) (N 3) (2 ^ 30) (2 ^ 19) (K 3) (d 3) (c 3) ∧
  MessageRecoveryInFamily 4 2 2 5 1 (1.005 * (1281 / 3329)) (P 4) (N 4) (2 ^ 30) (2 ^ 19) (K 4) (d 4) (c 4)

end QL.KEM

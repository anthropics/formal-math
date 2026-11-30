/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Keys.MLKEM
public import QLStatement.Cited.Text.FIPS204

/-! TRUSTED. Key generation, one round of signing and verification of ML-DSA (FIPS 204) for every ring degree `n = 2^a`,
modulus `q` and root `ζ` of order `2 n` (the standard: 256, 8380417, 1753), and the statement that a program finds a
signing key from the public key in the FAMILIES of Section 12.5 of paper 1 with `n ≥ 2^30` (the byte formats and the
threshold are ours); no success is claimed for smaller `n`.
The degree `2^30` marks where success is proved; with the computed constants exhaustive search meets the bound for
the time for far larger `n`.
The outputs of ExpandA and ExpandS are replaced by uniform independent values, `pk` holds `Â` in the place
of `ρ`, and `sk` is the private key without `ρ`, `K` and `tr` (`ρ` and `tr` are public, `K` only seeds the masks).
Signatures are not encoded. No premise and no hardness assumption is used. -/

public section

namespace QL.DSA

open Crypto KEM

variable {n q k l η : ℕ} [NeZero n]

/-- NTT (Algorithm 41, by its value): `ŵ[i] = w(ζ^(2 BitRev₈(i) + 1))`. -/
@[expose] def ntt (ζ : ZMod q) (w : Arr n q) : Arr n q := fun i => ∑ j, w j * gamma (2 * n) ζ i ^ j.1

/-- NTT⁻¹ (Algorithm 42, by its value). -/
@[expose]
def nttInv (ζ : ZMod q) (w : Arr n q) : Arr n q := fun j => (n : ZMod q)⁻¹ * ∑ i, w i * (gamma (2 * n) ζ i)⁻¹ ^ j.1

/-- `NTT⁻¹(Â ∘ NTT(s))`. -/
@[expose] def mulVec (ζ : ZMod q) (A : Fin k → Fin l → Arr n q) (s : Fin l → Arr n q) : Fin k → Arr n q :=
  fun i => nttInv ζ (∑ j, A i j * ntt ζ (s j))

/-- `NTT⁻¹(ĉ ∘ ŝ)`. -/
@[expose] def scale (ζ : ZMod q) (c : Arr n q) (s : Fin k → Arr n q) : Fin k → Arr n q :=
  fun i => nttInv ζ (ntt ζ c * ntt ζ (s i))

/-- Integer coefficients modulo `q`. -/
@[expose] def red (q : ℕ) (s : Fin k → Fin n → ℤ) : Fin k → Arr n q := fun i j => s i j

/-- BitPack (Algorithm 17) of a vector; SimpleBitPack (Algorithm 16) is `byteEncode`. -/
@[expose] def bitPack (w : Fin k → Fin n → ℤ) (a b : ℕ) : List Bool :=
  (List.ofFn w).flatMap fun f => byteEncode (a + b).size fun j => ((b : ℤ) - f j).toNat

/-- The number of bits of the largest coefficient of `t₁`: `10` in the standard. -/
@[expose] def highLen (q : ℕ) : ℕ := ((q + 2 ^ 12 - 2) / 2 ^ 13).size

/-- The randomness of key generation: `Â`, and `η - s₁`, `η - s₂` with coefficients in `[0, 2 η]`. -/
abbrev Coins (n q k l η : ℕ) : Type :=
  (Fin k → Fin l → Arr n q) × (Fin l → Fin n → Fin (2 * η + 1)) × (Fin k → Fin n → Fin (2 * η + 1))

namespace Coins

variable (ζ : ZMod q) (c : Coins n q k l η)

@[expose] def s₁ : Fin l → Fin n → ℤ := fun i j => η - (c.2.1 i j : ℕ)
@[expose] def s₂ : Fin k → Fin n → ℤ := fun i j => η - (c.2.2 i j : ℕ)
@[expose] def t : Fin k → Arr n q := mulVec ζ c.1 (red q c.s₁) + red q c.s₂
@[expose] def t₁ : Fin k → Fin n → ℤ := fun i j => (power2Round 13 (c.t ζ i j)).1
@[expose] def t₀ : Fin k → Fin n → ℤ := fun i j => (power2Round 13 (c.t ζ i j)).2

/-- KeyGen_internal (Algorithm 6) with pkEncode (Algorithm 22): the rows of `Â`, then `t₁`. -/
@[expose] def pk : List Bool := (List.ofFn c.1).flatMap encodeVec ++
  (List.ofFn (c.t₁ ζ)).flatMap fun f => byteEncode (highLen q) fun j => (f j).toNat

/-- KeyGen_internal (Algorithm 6) with skEncode (Algorithm 24), lines 2 to 10. -/
@[expose] def sk : List Bool := bitPack c.s₁ η η ++ bitPack c.s₂ η η ++ bitPack (c.t₀ ζ) (2 ^ 12 - 1) (2 ^ 12)

end Coins

/-- `‖v‖∞ < b`. -/
@[expose] def Below (v : Fin k → Fin n → ℤ) (b : ℤ) : Prop := ∀ i j, |v i j| < b

/-- `v mod± q`. -/
@[expose] def centered (v : Fin k → Arr n q) : Fin k → Fin n → ℤ := fun i j => modPm (v i j).val q

/-- The number of ones in a hint. -/
@[expose] def ones (h : Fin k → Fin n → Bool) : ℕ := (Finset.univ.filter fun p : Fin k × Fin n => h p.1 p.2).card

/-- The parameters of signing and ANY two hash functions, for a fixed message: `hash w₁ = H(μ ‖ w1Encode(w₁))`, and
SampleInBall, whose values have at most `τ` coefficients `±1` while the others vanish. -/
structure Signing (n q k : ℕ) (C : Type) where
  (γ₁ γ₂ τ ω : ℕ)
  dvd : 2 * γ₂ ∣ q - 1
  hash : (Fin k → Fin n → ℤ) → C
  ball : C → Fin n → ℤ
  abs_le : ∀ c j, |ball c j| ≤ 1
  card_le : ∀ c, (Finset.univ.filter fun j => ball c j ≠ 0).card ≤ τ

variable {C : Type} (S : Signing n q k C) (ζ : ZMod q)

/-- Sign_internal (Algorithm 7), lines 12 to 29 and 33: with the key `(s₁, s₂, t₀)`, the round with the mask `y` returns
`σ = (c̃, z mod± q, h)`. -/
@[expose] def Signing.Returns (η : ℕ) (A : Fin k → Fin l → Arr n q) (s₁ : Fin l → Fin n → ℤ) (s₂ t₀ : Fin k → Fin n → ℤ)
    (y : Fin l → Arr n q) (σ : C × (Fin l → Fin n → ℤ) × (Fin k → Fin n → Bool)) : Prop :=
  let w := mulVec ζ A y
  let c' := S.hash fun i j => (decompose S.γ₂ (w i j)).1
  let cs₁ := scale ζ (fun j => S.ball c' j) (red q s₁)
  let cs₂ := scale ζ (fun j => S.ball c' j) (red q s₂)
  let ct₀ := scale ζ (fun j => S.ball c' j) (red q t₀)
  let h := fun i j => makeHint S.γ₂ (-ct₀ i j) ((w - cs₂ + ct₀) i j)
  Below (centered (y + cs₁)) (S.γ₁ - S.τ * η) ∧ Below (fun i j => (decompose S.γ₂ ((w - cs₂) i j)).2) (S.γ₂ - S.τ * η) ∧
    Below (centered ct₀) S.γ₂ ∧ ones h ≤ S.ω ∧ σ = (c', centered (y + cs₁), h)

/-- Verify_internal (Algorithm 8); a hint with more than `ω` ones has no encoding. -/
@[expose] def Signing.Accepts (η : ℕ) (A : Fin k → Fin l → Arr n q) (t₁ : Fin k → Fin n → ℤ)
    (σ : C × (Fin l → Fin n → ℤ) × (Fin k → Fin n → Bool)) : Prop :=
  let w := mulVec ζ A (red q σ.2.1) - scale ζ (fun j => S.ball σ.1 j) (red q fun i j => t₁ i j * 2 ^ 13)
  ones σ.2.2 ≤ S.ω ∧ Below σ.2.1 (S.γ₁ - S.τ * η) ∧ σ.1 = S.hash fun i j => useHint S.γ₂ (σ.2.2 i j) (w i j)

/-- Section 12.5, «Samples in ML-KEM and ML-DSA»: signing with `(s₁, s₂', t₀')` is correct, in the sense that every
signature that is returned passes verification, for every decomposition `s₂ - t₀ = s₂' - t₀'` within the ranges. -/
@[expose] def SigningIsCorrect : Prop :=
  ∀ (a q k l η : ℕ) (ζ : ZMod q) (c : Coins (2 ^ a) q k l η) (s₂' t₀' : Fin k → Fin (2 ^ a) → ℤ), q.Prime →
    IsPrimitiveRoot ζ (2 * 2 ^ a) → c.s₂ - c.t₀ ζ = s₂' - t₀' → (∀ i j, |s₂' i j| ≤ η) →
    (∀ i j, t₀' i j ∈ Set.Ioc (-2 ^ 12) (2 ^ 12)) → ∀ (C : Type) (S : Signing (2 ^ a) q k C) y σ,
      S.Returns ζ η c.1 c.s₁ s₂' t₀' y σ → S.Accepts ζ η c.1 (c.t₁ ζ) σ

/-- `c'` has the public key and the `s₁` of `c`, and the signatures that it returns are accepted under the key of `c`.
How often a round returns is not claimed, as in Section 12.5. -/
structure Replaces (c' c : Coins n q k l η) : Prop where
  pk : c'.pk ζ = c.pk ζ
  s₁ : c'.s₁ = c.s₁
  signs : ∀ (C : Type) (S : Signing n q k C) y σ,
    S.Returns ζ η c'.1 c'.s₁ c'.s₂ (c'.t₀ ζ) y σ → S.Accepts ζ η c.1 (c.t₁ ζ) σ

/-- Given `q`, `ζ` and `pk`, the program writes (`≥ 1/2`) a private key that replaces that of `c`, and nothing else. -/
@[expose] def Forges (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ) (c : Coins n q k l η) : Prop :=
  ∀ (κ T : ℕ) (x : List Word), 1 ≤ κ → N n κ ≤ T → modulus κ x = q → root κ x = ζ → Holds κ x (c.pk ζ) →
    Finds P [n, κ] T x fun y : BitVec ((c.sk ζ).length + 1) => ∃ c', Replaces ζ c' c ∧ Writes y (c'.sk ζ)

/-- SIGNING KEYS IN A FAMILY, `n ≥ n₀`, of THIS `P`, told `n` and `κ`; `N` bounds steps and qubits. -/
structure KeyRecoveryInFamily (k l η : ℕ) (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ) (n₀ k' K d c : ℕ) : Prop where
  halts : ∀ a κ T : ℕ, 1 ≤ κ → N (2 ^ a) κ ≤ T → HaltsWithin P [2 ^ a, κ] (N (2 ^ a) κ) T
  fast : ∀ n κ : ℕ, N n κ ≤ quasiTime K d c n (n + κ + 2)
  /-- NEVER WRONG, on EVERY input: on a branch of positive weight «failed», or an `sk` that KeyGen can make with this
  `pk` -/
  never_wrong : ∀ (a κ T : ℕ) (x : List Word), 1 ≤ κ → N (2 ^ a) κ ≤ T →
    ∀ r ∈ runs P [2 ^ a, κ] T x (((l + k) * (2 * η).size + 13 * k) * 2 ^ a + 1), r.weight ≠ 0 → r.out = 0 ∨
      ∃ c : Coins (2 ^ a) (modulus κ x) k l η, Holds κ x (c.pk (root κ x)) ∧ Writes r.out (c.sk (root κ x))
  /-- ALL KEYS BUT `2^(-n/k')`, if `n ≥ n₀`, `q ≥ 32736 n` is prime, `lg q ≤ n` and `q ≡ 1 mod 2 n` (for the NTT) -/
  most_of_large_degree : ∀ (a q : ℕ) (ζ : ZMod q), n₀ ≤ 2 ^ a → q.Prime → 32736 * 2 ^ a ≤ q → q.log2 ≤ 2 ^ a →
    IsPrimitiveRoot ζ (2 * 2 ^ a) →
    2 ^ 2 ^ a * Nat.card {c : Coins (2 ^ a) q k l η // ¬Forges ζ P N c} ^ k' ≤ Nat.card (Coins (2 ^ a) q k l η) ^ k'

/-- THE THEOREM, for the FAMILIES of ML-DSA-44, -65 and -87, `n ≥ 2^30`; `P k` serves `k` rows. -/
@[expose] def KeyRecoveryInFamiliesFrom30 (P : ℕ → Prog Empty Empty) (N : ℕ → ℕ → ℕ → ℕ) (K d c : ℕ → ℕ) : Prop :=
  KeyRecoveryInFamily 4 4 2 (P 4) (N 4) (2 ^ 30) (2 ^ 15) (K 4) (d 4) (c 4) ∧
  KeyRecoveryInFamily 6 5 4 (P 6) (N 6) (2 ^ 30) (2 ^ 14) (K 6) (d 6) (c 6) ∧
  KeyRecoveryInFamily 8 7 2 (P 8) (N 8) (2 ^ 30) (2 ^ 14) (K 8) (d 8) (c 8)

end QL.DSA

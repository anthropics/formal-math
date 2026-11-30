/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Program
public import QLStatement.Base.Math.Ring

/-! TRUSTED. Statements on Module-LWE BESIDE paper 1: one key, and the list of all keys. Nothing is assumed.
An element of `R = ℤ[X]/(Xⁿ + 1)` is its row of `n` integer coefficients: `s` has `D` rows, `e` and `b` have `m`,
and `Aᵢⱼ` is row `D i + j`. -/

public section

namespace QL

open Crypto

/-! ## One key

A consequence of Theorem C (a), for the moduli `q ≥ (7 lg n + 20)^M` (the paper's `t₀ = 10 (log n + 2)` is at most
`7 lg n + 20`). Fix `D`, `m ≥ 1`, `C > 2^(D + m)` and `n = 2^a ≥ n₀`.
From `A ∈ (R/q)^(m×D)` and `b ≡ A s + e mod q` one program returns
`(s, e)` whenever `q^m > C ‖(s, e)‖^(D + m)`: for all `A` but a fraction `2^(-n/k)`, for all such `(s, e)` at once;
never wrong, on any input; time `K S^d 2^(c lg² n)`. -/

variable {D m n : ℕ}

/-- Definition 12.1: `(s, e)` is a solution of the instance `(A, b)`, that is, `b ≡ A s + e` modulo `q`:
`bᵢ - (∑ⱼ Aᵢⱼ sⱼ + eᵢ) ∈ q R` for each of the `m` rows. -/
@[expose] def IsModuleSample (q : ℤ) (A : Matrix (Fin (m * D)) (Fin n) ℤ) (s : Matrix (Fin D) (Fin n) ℤ)
    (e b : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i, ofCoefficients (b i) - (∑ j, ofCoefficients (A (finProdFinEquiv (i, j))) * ofCoefficients (s j) +
    ofCoefficients (e i)) ∈
    Ideal.span {(q : Negacyclic ℤ n)}

/-- `‖(s, e)‖²`: the squares of ALL `n (D + m)` integer coefficients of `s` and `e` together. -/
@[expose] def keyNormSq (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  ∑ j, normSq (s j) + ∑ i, normSq (e i)

/-- `(s, e)` is a KEY of `(q, A, b)`: `b ≡ A s + e` and `q^m > C ‖(s, e)‖^(D + m)` (squared). -/
@[expose] def IsKey (C : ℕ) (q : ℤ) (A : Matrix (Fin (m * D)) (Fin n) ℤ) (b : Matrix (Fin m) (Fin n) ℤ)
    (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsModuleSample q A s e b ∧ (C : ℤ) ^ 2 * keyNormSq s e ^ (D + m) < q ^ (2 * m)

/-- The input `(q, A, b)`: three matrices one after the other. EVERY such word is an input. -/
abbrev InstanceWord (κ D m n : ℕ) : Type := MatrixInMemory κ 1 1 × MatrixInMemory κ (m * D) n × MatrixInMemory κ m n

/-- Its machine words; its bits, `S = 64 κ (1 + m D n + m n)`. -/
@[expose] def InstanceWord.words {κ : ℕ} (x : InstanceWord κ D m n) : List Word :=
  toWords x.1 ++ toWords x.2.1 ++ toWords x.2.2
@[expose, inherit_doc InstanceWord.words] def instanceBits (κ D m n : ℕ) : ℕ :=
  matrixBits κ 1 1 + matrixBits κ (m * D) n + matrixBits κ m n

/-- The output: a row of ones, the rows of `s`, the rows of `e`; the zero word says «failed». -/
@[expose] def IsKeyWord {κ : ℕ} (y : MatrixInMemory κ (1 + (D + m)) n) (s : Matrix (Fin D) (Fin n) ℤ)
    (e : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  y.mat = Matrix.of (Fin.append ![1] (Fin.append s e))

/-- `P` RETURNS EVERY KEY AT `A` mod `q`, whatever `b`, `s`, `e`, `κ`: found (`≥ 1/2`), it alone. -/
@[expose] def ReturnsAllKeys (P : Prog Empty Empty) (time : ℕ → ℕ → ℕ) (C : ℕ) {q : ℕ}
    (A : Fin (m * D) → Fin n → Fin q) : Prop :=
  ∀ (κ T : ℕ) (x : InstanceWord κ D m n) (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ),
    1 ≤ κ → time n κ ≤ T → x.1.mat 0 0 = q → (∀ i t, x.2.1.mat i t = (A i t : ℕ)) →
    IsKey C q x.2.1.mat x.2.2.mat s e →
      Finds P [n, κ] T x.words fun y : MatrixInMemory κ (1 + (D + m)) n => IsKeyWord y s e

/-- THE TIME, ITS CONSTANTS NAMED: `K · S^d · 2^(c lg² n)`; `S`: the input's bits; `lg = ⌊log₂⌋`. -/
@[expose] def quasiTime (K d c n S : ℕ) : ℕ := K * S ^ d * 2 ^ (c * n.log2 ^ 2)

/-- MODULE-LWE, RANK `D`, `m` SAMPLES, of THIS `P`, told `n`, `κ`; every constant is an argument. -/
structure ModuleLWE (D m : ℕ) (P : Prog Empty Empty) (qubits time : ℕ → ℕ → ℕ) (C n₀ L M k K d c : ℕ) :
    Prop where
  /-- every branch halts within `T ≥ time`, on every input, with at most `qubits` qubits -/
  halts : ∀ a n κ T : ℕ, n = 2 ^ a → 1 ≤ κ → time n κ ≤ T →
    HaltsWithin P [n, κ] (qubits n κ) T
  /-- TIME `K S^d 2^(c lg² n)`, qubits too, on every input; at `lg q < 64 κ ≤ n`: `2^(O(lg² n))` -/
  fast : ∀ n κ : ℕ, 1 ≤ n → 1 ≤ κ → max (qubits n κ) (time n κ) ≤ quasiTime K d c n (instanceBits κ D m n)
  /-- NEVER WRONG, on EVERY input word, no promise: each branch of positive weight says «failed» or a key -/
  never_wrong : ∀ a n κ T : ℕ, n = 2 ^ a → 1 ≤ κ → time n κ ≤ T →
    ∀ x : InstanceWord κ D m n, ∀ r ∈ runs P [n, κ] T x.words (matrixBits κ (1 + (D + m)) n), r.weight ≠ 0 → r.out = 0 ∨
      ∃ s e, IsKeyWord (κ := κ) r.out s e ∧ IsKey C (x.1.mat 0 0) x.2.1.mat x.2.2.mat s e
  /-- ALL `A` BUT `2^(-n/k)`, if `n ≥ n₀`, `(7 lg n + 20)^M ≤ q`, `lg q ≤ n^(1/L)`:
  `Pr[A mod q](a key is missed)^k ≤ 2⁻ⁿ` -/
  returns_most : ∀ a n q : ℕ, n = 2 ^ a → n₀ ≤ n → 2 ≤ q → (7 * a + 20) ^ M ≤ q → q.log2 ^ L ≤ n →
    2 ^ n * Nat.card {A : Fin (m * D) → Fin n → Fin q // ¬ReturnsAllKeys P time C A} ^ k ≤
      (q ^ (m * D * n)) ^ k

/-- THE THEOREM, of a family of programs: for all `D`, `m ≥ 1` and EVERY `C > 2^(D + m)`, for the moduli with
`(7 lg n + 20)^(3 (D + m)) ≤ q` and `lg q ≤ n`: the other constants. -/
@[expose] def ModuleLWETheorem (P : ℕ → ℕ → ℕ → Prog Empty Empty) (qubits time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ D m C : ℕ, 1 ≤ D → 1 ≤ m → 2 ^ (D + m) < C →
    ∃ n₀ k K d c : ℕ, ModuleLWE D m (P D m C) (qubits D m C) (time D m C) C n₀ 1 (3 * (D + m)) k K d c

/-! ## Lists

Theorem C (a), for all `(s, e)` at once. `C` is any rational number above 1. One program returns the list of ALL
`(s, e)` with `b ≡ A s + e mod q` and `q^m > C ‖(s, e)‖^(D + m)`, at most `ℓ` of them: for all `A` but a fraction
`2^(-n/k)`, for every `b`; a list that it returns is complete, on any input. -/

/-- A pair `(s, e)`. -/
abbrev Pair (D m n : ℕ) : Type := Matrix (Fin D) (Fin n) ℤ × Matrix (Fin m) (Fin n) ℤ

/-- The KEYS of `(q, A, b)`: `b ≡ A s + e` and `q^m > C ‖(s, e)‖^(D + m)` (squared). -/
@[expose] def keys (C : ℚ) (q : ℤ) (A : Matrix (Fin (m * D)) (Fin n) ℤ) (b : Matrix (Fin m) (Fin n) ℤ) :
    Set (Pair D m n) :=
  {p | IsModuleSample q A p.1 p.2 b ∧ C ^ 2 * (keyNormSq p.1 p.2 : ℚ) ^ (D + m) < (q : ℚ) ^ (2 * m)}

/-- The rows that spell a pair: a row of ones, the rows of `s`, the rows of `e`. -/
@[expose] def pairRows (p : Pair D m n) : Fin (1 + (D + m)) → Fin n → ℤ := Fin.append ![1] (Fin.append p.1 p.2)

/-- The output: a row of ones, then `ℓ` blocks of `1 + D + m` rows; the zero word says «failed». -/
abbrev ListWord (κ ℓ D m n : ℕ) : Type := MatrixInMemory κ (1 + ℓ * (1 + (D + m))) n

/-- Its `j`-th block. -/
@[expose] def ListWord.block {κ ℓ : ℕ} (y : ListWord κ ℓ D m n) (j : Fin ℓ) (i : Fin (1 + (D + m))) :
    Fin n → ℤ := y.mat (Fin.natAdd 1 (finProdFinEquiv (j, i)))

/-- `y` spells the set `S`: each block is zero or spells a member, and every member is spelled. -/
structure ListWord.Spells {κ ℓ : ℕ} (y : ListWord κ ℓ D m n) (S : Set (Pair D m n)) : Prop where
  head : y.mat (Fin.castAdd _ 0) = 1
  sound : ∀ j, y.block j = 0 ∨ ∃ p ∈ S, y.block j = pairRows p
  complete : ∀ p ∈ S, ∃ j, y.block j = pairRows p

/-- `P` LISTS THE KEYS AT `A` mod `q`, whatever `b`, `κ`: their set, empty or not, is found (`≥ 1/2`). -/
@[expose] def ListsAllKeys (P : Prog Empty Empty) (time : ℕ → ℕ → ℕ) (C : ℚ) (ℓ : ℕ) {q : ℕ}
    (A : Fin (m * D) → Fin n → Fin q) : Prop :=
  ∀ (κ T : ℕ) (x : InstanceWord κ D m n), 1 ≤ κ → time n κ ≤ T → x.1.mat 0 0 = q →
    (∀ i t, x.2.1.mat i t = (A i t : ℕ)) →
      Finds P [n, κ] T x.words fun y : ListWord κ ℓ D m n => y.Spells (keys C q x.2.1.mat x.2.2.mat)

/-- MODULE-LWE WITH LISTS, RANK `D`, `m` SAMPLES, of THIS `P`, told `n`, `κ`; every constant is an argument. -/
structure ModuleLWEList (D m : ℕ) (P : Prog Empty Empty) (qubits time : ℕ → ℕ → ℕ) (C : ℚ)
    (ℓ n₀ L M k K d c : ℕ) : Prop where
  /-- every branch halts within `T ≥ time`, on every input, with at most `qubits` qubits -/
  halts : ∀ a n κ T : ℕ, n = 2 ^ a → 1 ≤ κ → time n κ ≤ T →
    HaltsWithin P [n, κ] (qubits n κ) T
  /-- TIME `K S^d 2^(c lg² n)`, qubits too, on every input -/
  fast : ∀ n κ : ℕ, 1 ≤ n → 1 ≤ κ → max (qubits n κ) (time n κ) ≤ quasiTime K d c n (instanceBits κ D m n)
  /-- NEVER WRONG, on EVERY input word, no promise: each branch of positive weight says «failed» or spells the set of
  all keys -/
  never_wrong : ∀ a n κ T : ℕ, n = 2 ^ a → 1 ≤ κ → time n κ ≤ T →
    ∀ x : InstanceWord κ D m n, ∀ r ∈ runs P [n, κ] T x.words (matrixBits κ (1 + ℓ * (1 + (D + m))) n),
      r.weight ≠ 0 → r.out = 0 ∨
      ListWord.Spells (κ := κ) r.out (keys C (x.1.mat 0 0) x.2.1.mat x.2.2.mat)
  /-- ALL `A` BUT `2^(-n/k)`, if `n ≥ n₀`, `(7 lg n + 20)^M ≤ q`, `lg q ≤ n^(1/L)` -/
  lists_most : ∀ a n q : ℕ, n = 2 ^ a → n₀ ≤ n → 2 ≤ q → (7 * a + 20) ^ M ≤ q → q.log2 ^ L ≤ n →
    2 ^ n * Nat.card {A : Fin (m * D) → Fin n → Fin q // ¬ListsAllKeys P time C ℓ A} ^ k ≤
      (q ^ (m * D * n)) ^ k

/-- THE THEOREM WITH LISTS, of a family of programs: for all `D`, `m ≥ 1` and every rational `C > 1`, for the moduli
with `(7 lg n + 20)^(3 (D + m)) ≤ q` and `lg q ≤ n`: the other constants; lists of one pair if `C > 2^(D + m)`. -/
@[expose] def ModuleLWEListTheorem (P : ℕ → ℕ → ℚ → Prog Empty Empty)
    (qubits time : ℕ → ℕ → ℚ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (D m : ℕ) (C : ℚ), 1 ≤ D → 1 ≤ m → 1 < C → ∃ ℓ n₀ k K d c : ℕ, (2 ^ (D + m) < C → ℓ = 1) ∧
    ModuleLWEList D m (P D m C) (qubits D m C) (time D m C) C ℓ n₀ 1 (3 * (D + m)) k K d c

end QL

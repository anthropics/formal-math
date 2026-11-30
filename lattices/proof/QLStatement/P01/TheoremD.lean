/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Ring
public import QLStatement.P01.PartTwo
public import QLStatement.Base.Math.Cyclotomic

/-! TRUSTED. Theorem D of paper 1: Module-SIS, module lattices of rank two, NTRU lattices. On tables and
for NTRU an element of `R = ℤ[X]/(Xⁿ + 1)` is its row of `n` integer coefficients. Nothing is assumed, not even the
paper's (Sampler). -/

public section

namespace QL

open Crypto Real

variable {d k n : ℕ}

/-! ## Theorem D (a): Module-SIS -/

namespace SIS

open Matrix Negacyclic ModuleLattices

/-- The number `Φ_r^∞` of Theorem D. -/
@[expose] noncomputable def supFactor (r : ℕ) : ℝ := (√r + 7) * √(log (16 * r)) / π

/-- `y ≠ 0`, `A y = 0` modulo `q` and `‖y‖ ≤ B`. -/
structure IsSolution [NeZero n] {q : ℕ} (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) (B : ℝ)
    (y : Fin k → Negacyclic ℤ n) :
    Prop where
  ne_zero : y ≠ 0
  kernel : A *ᵥ reduceVector q y = 0
  two_le : vectorNorm y ≤ B

/-- … with `B = Φ_(kn) q^(d/k)`, and `‖y‖_∞ ≤ Φ^∞_(kn) q^(d/k)`. -/
structure IsShort [NeZero n] {q : ℕ} (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) (y : Fin k → Negacyclic ℤ n) :
    Prop
    extends IsSolution A (Phi (k * n) * (q : ℝ) ^ ((d : ℝ) / k)) y where
  sup_le : ∀ i j, |((y i).coefficients j : ℝ)| ≤ supFactor (k * n) * (q : ℝ) ^ ((d : ℝ) / k)

/-- Theorem D (a), of ONE program `P` for all `n = 2^a`, `d`, `k`, `q` and `A`; it is told the number `κ` of words of
the input `(q, A)`. -/
@[expose] def Solves (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (a d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)) κ, 1 ≤ d → d < k → 2 ≤ q → 1 ≤ κ →
    SolvesWithin P κ (q, A) (steps C (2 ^ a) k κ) (IsShort A)

end SIS

/-! ## Theorem D (a) on tables of words

Beside the paper's form above, because `PaperDefs/P01/Cases` and paper 2 read their inputs from tables: a second program
for the same algorithm, told `n`, `d`, `k` and the number `κ` of words of an entry; `Aᵢⱼ` is row `k i + j`. -/

/-- `SIS.IsSolution`, for rows of coefficients (`SIS.isKernelVector_iff`). -/
structure IsKernelVector (q : ℤ) (A : Matrix (Fin (d * k)) (Fin n) ℤ) (B : ℝ) (y : Matrix (Fin k) (Fin n) ℤ) :
    Prop where
  ne_zero : y ≠ 0
  kernel : ∀ i, ∑ j, ofCoefficients (A (finProdFinEquiv (i, j))) * ofCoefficients (y j) ∈
    Ideal.span {(q : Negacyclic ℤ n)}
  two_le : √(∑ j, normSq (y j) : ℤ) ≤ B

/-- `SIS.IsShort`, for rows of coefficients (`SIS.isShortSolution_iff`). -/
structure IsShortSolution (q : ℤ) (A : Matrix (Fin (d * k)) (Fin n) ℤ) (y : Matrix (Fin k) (Fin n) ℤ) : Prop
    extends IsKernelVector q A (ModuleLattices.Phi (k * n) * (q : ℝ) ^ ((d : ℝ) / k)) y where
  sup_le : ∀ j t, |(y j t : ℝ)| ≤ SIS.supFactor (k * n) * (q : ℝ) ^ ((d : ℝ) / k)

/-- The input `(q, A)`. -/
abbrev SISWord (κ d k n : ℕ) : Type := MatrixInMemory κ 1 1 × MatrixInMemory κ (d * k) n

/-- Its machine words. -/
@[expose] def SISWord.words {κ : ℕ} (x : SISWord κ d k n) : List Word := toWords x.1 ++ toWords x.2

/-- Theorem D (a) on tables, of THIS `P`, told `n`, `κ`, `d`, `k`; `N` bounds steps and qubits; an entry of the output
has `κ + k n` words; the zero word says «failure». -/
structure ModuleSIS (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ) : Prop where
  halts : ∀ a κ d k T : ℕ, 1 ≤ κ → 1 ≤ d → d < k → N (2 ^ a) κ d k ≤ T →
    HaltsWithin P [2 ^ a, κ, d, k] (N (2 ^ a) κ d k) T
  /-- `2^(C (k² lg 2n + k⁴)²) β^C` -/
  fast : ∀ a κ d k : ℕ, 1 ≤ κ → 1 ≤ d → d < k →
    N (2 ^ a) κ d k ≤ 2 ^ (C * (k ^ 2 * (a + 1) + k ^ 4) ^ 2) * (matrixBits κ 1 1 + matrixBits κ (d * k) (2 ^ a)) ^ C
  /-- the same in the printed form `2^(C' log² m_*) β^C'`, with `C' = 2 C` also in `m_*` -/
  printed : ∀ a κ d k : ℕ, 1 ≤ κ → 1 ≤ d → d < k → (N (2 ^ a) κ d k : ℝ) ≤
    2 ^ ((2 * C : ℕ) * log (ModuleLattices.samplingRank (2 * C) (2 ^ a) k) ^ 2) *
      (matrixBits κ 1 1 + matrixBits κ (d * k) (2 ^ a) : ℕ) ^ (2 * C)
  /-- zero error, on every input with `q ≥ 2` -/
  finds : ∀ a κ d k T : ℕ, 1 ≤ κ → 1 ≤ d → d < k → N (2 ^ a) κ d k ≤ T →
    ∀ x : SISWord κ d k (2 ^ a), 2 ≤ x.1.mat 0 0 → Finds P [2 ^ a, κ, d, k] T x.words
      fun y : MatrixInMemory (κ + k * 2 ^ a) k (2 ^ a) => IsShortSolution (x.1.mat 0 0) x.2.mat y.mat

/-! ## Theorem D (b): module lattices of rank two

The output is that of `Filtration`: a list of sublattices, each written as a list of generators in coordinates, and a
string. The theorem reads the length of the list, its middle entry and the string. -/

namespace ModuleLattices

open Matrix

/-- `L` is a line of `Λ`: a saturated submodule of rank one over `R` (Definition 9.3). -/
structure ModuleLattice.IsLine (Λ : ModuleLattice) (L : Submodule ℤ (EuclideanSpace ℝ (Fin Λ.r))) : Prop where
  le : L ≤ spannedLattice Λ.b
  saturated : ∀ x ∈ spannedLattice Λ.b, x ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin Λ.r))) → x ∈ L
  submodule : ∀ x, rationalPoint Λ.b x ∈ L ↔ rationalPoint Λ.b (Λ.Z *ᵥ x) ∈ L
  rank : Module.finrank ℤ L = Λ.n

/-- `nd L' ≥ nd Λ` for all lines `L'` of `Λ`. -/
@[expose] def ModuleLattice.NoDenseLine (Λ : ModuleLattice) : Prop :=
  ∀ L', Λ.IsLine L' → normalizedDet (spannedLattice Λ.b) ≤ normalizedDet L'

/-- Theorem D (b), of the quantum algorithm `P` and the deterministic classical algorithm `V` that checks
certificates. -/
structure RankTwo (P V : Prog Empty Empty) (C : ℕ) : Prop where
  /-- the middle one of three sublattices is the unique line `L` with `nd L < nd Λ`; or there is no such line, and `V`
  accepts the string, which has polynomially many bits, with a chain of two sublattices -/
  solves : ∀ (Λ : ModuleLattice) κ, Λ.k = 2 → 1 ≤ κ →
    SolvesWithin P κ Λ.data (steps C Λ.n 2 κ) fun o : List (List (Fin Λ.r → ℤ)) × List Bool =>
      (∃ B₀ B B₂, o.1 = [B₀, B, B₂] ∧
        ∀ L, L = sublattice Λ.b B ↔ Λ.IsLine L ∧ normalizedDet L < normalizedDet (spannedLattice Λ.b)) ∨
        Λ.NoDenseLine ∧ o.1.length = 2 ∧ Λ.IsCertificate V C o.1 o.2
  time : PolyTime V C
  /-- such a string is a certificate; `Λ` is then semistable -/
  sound : ∀ (Λ : ModuleLattice) (Y : List (List (Fin Λ.r → ℤ))) (w : List Bool), Λ.k = 2 → Y.length = 2 →
    ¬Λ.NoDenseLine → Maps V C (Λ.data, Y, w) false
  semistable : ∀ Λ : ModuleLattice, Λ.k = 2 → (Λ.NoDenseLine ↔ Semistable (spannedLattice Λ.b))

end ModuleLattices

/-! ## NTRU

Corollary 13.8 and the remark after Theorem D, with the algorithm of Theorem D (b): ONE program for all `n = 2^a`,
`q ≥ 2` and `h ∈ R/q` computes the line of `M_h` that contains a secret key `(f, g)`. -/

/-- Definition 13.7: `(u, v) ∈ M_h`, that is `v ≡ u h` modulo `q`. -/
@[expose] def InNTRU (q : ℤ) (h u v : Fin n → ℤ) : Prop :=
  ofCoefficients v - ofCoefficients u * ofCoefficients h ∈ Ideal.span {(q : Negacyclic ℤ n)}

/-- The image of `f` under the `j`-th embedding into `ℂ`, which maps `ζ` to `exp (π i (2j + 1) / n)`. -/
@[expose] noncomputable def valueAt (f : Fin n → ℤ) (j : Fin n) : ℂ := ∑ t, f t * cycRoot n j ^ (t : ℕ)

/-- The rows `2 i` and `2 i + 1` of `y` form the `i`-th of `n` pairs. -/
@[expose] def rowPair (y : Matrix (Fin (n * 2)) (Fin n) ℤ) (i : Fin n) : (Fin n → ℤ) × (Fin n → ℤ) :=
  (y (finProdFinEquiv (i, 0)), y (finProdFinEquiv (i, 1)))

/-- The pairs of `y` generate the line `L = M_h ∩ K (f, g)` of all `(u, v) ∈ M_h` with `u g = v f`, a group of rank
`n`. -/
@[expose] def SpansLine (q : ℤ) (h f g : Fin n → ℤ) (y : Matrix (Fin (n * 2)) (Fin n) ℤ) : Prop :=
  ∀ u v : Fin n → ℤ, (u, v) ∈ Submodule.span ℤ (Set.range (rowPair y)) ↔
    InNTRU q h u v ∧ ofCoefficients u * ofCoefficients g = ofCoefficients v * ofCoefficients f

/-- The Gram matrix of the pairs of `y`; its determinant is `nd(L)^(2n)` if they generate `L`. -/
@[expose] def pairGram (y : Matrix (Fin (n * 2)) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j => (rowPair y i).1 ⬝ᵥ (rowPair y j).1 + (rowPair y i).2 ⬝ᵥ (rowPair y j).2

/-- `0 ≠ (f, g) ∈ M_h`, and the geometric mean of the `n` images of `f f̄ + g ḡ` is less than `q`, or
`nd(L) < √q` for the line `L` that contains `(f, g)`. -/
structure IsSecretKey (q : ℤ) (h f g : Fin n → ℤ) : Prop where
  ne_zero : (f, g) ≠ 0
  mem : InNTRU q h f g
  lt : ∏ j, (‖valueAt f j‖ ^ 2 + ‖valueAt g j‖ ^ 2) < (q : ℝ) ^ n ∨ ∃ B, SpansLine q h f g B ∧ (pairGram B).det < q ^ n

/-- Corollary 13.8 with Theorem D (b), of THIS `P`; the input is `(n, q, h)`, the output a list of `2n` rows or «no
line». -/
structure NTRULine (P : Prog Empty Empty) (C : ℕ) : Prop where
  /-- zero error, on EVERY input with `q ≥ 2`, no promise: rows are returned only if there is a secret key, and if there
  is one, they generate its line -/
  solves : ∀ (a q κ : ℕ) (h : Fin (2 ^ a) → ℤ), 2 ≤ q → 1 ≤ κ →
    SolvesWithin P κ (2 ^ a, q, h) (ModuleLattices.steps C (2 ^ a) 2 κ) fun o : Option (List (Fin (2 ^ a) → ℤ)) =>
      (o ≠ none → ∃ f g, IsSecretKey q h f g) ∧
        ∀ f g, IsSecretKey q h f g → ∃ l ∈ o, l.length = 2 ^ a * 2 ∧ SpansLine q h f g (.of fun i => l.getD i 0)
  /-- Corollary 13.8: the line of a secret key has `nd(L) < √q = nd(M_h)` -/
  dense : ∀ (a : ℕ) (q : ℤ) (h f g : Fin (2 ^ a) → ℤ) B, 2 ≤ q → IsSecretKey q h f g → SpansLine q h f g B →
    (pairGram B).det < q ^ 2 ^ a
  /-- P01 abstract: a key of norm below `√q` is a secret key -/
  short : ∀ (a : ℕ) (q : ℤ) (h f g : Fin (2 ^ a) → ℤ), (f, g) ≠ 0 → InNTRU q h f g → normSq f + normSq g < q →
    IsSecretKey q h f g

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tasks.Quick
public import QLStatement.Base.Tie.Run.Trace
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! TRUSTED. Micciancio and Mol, «Pseudorandom knapsacks and the sample complexity of LWE
search-to-decision reductions» (Crypto 2011) [MM11], Proposition 4.10 (ii): the reductions of Lemmas 4.8 and 4.9, the
predictor of Proposition 3.9 (Algorithm 2) and the inverter of Lemma 3.4, for a prime `q` and the group `G = ℤ_q^k`.
Then `d* = q`. As in paper 3, Remark 12.3, the inverter runs the predictor once for each distinct query instead of
fixing its coins. Uniform choices are made from bits, each within `2^(-p)`. The marks `[1111, 2, l]` belong to line `l`
of Algorithm 2, `[1111, s, n, ..]` to the proof of the statement `s.n`. -/

public section

namespace QL.MM11

open Common Matrix
open Alg (tab tries mapA)
open scoped BigOperators

/-! ## Cited tasks -/

/-- The Fourier coefficient at `α` of the function `r ↦ ω_q^(h r)`. -/
@[expose] noncomputable def coeff {m q : ℕ} [NeZero q] (h : (Fin m → ZMod q) → ZMod q) (α : Fin m → ZMod q) : ℂ :=
  𝔼 r, ZMod.stdAddChar (h r - α ⬝ᵥ r)

/-- Theorem 2.6, the algorithm `SFT` for the group `ℤ_q^m`, as any method of this form: it draws members of the group,
computes its queries from them and its list from the answers. With probability `2/3` the list contains all `τ`-heavy
coefficients. The text gives no steps, and a time polynomial in `m`, `log q`, `1/τ`; here the length of the list is
polynomial in `m`, `q`, `1/τ`, which is enough for Proposition 4.10 (ii), where `q` is polynomial. -/
class SFT where
  /-- the number of members that are drawn -/
  draws (m q : ℕ) (τ : ℚ) : ℕ
  /-- the queries -/
  queries {m q : ℕ} (τ : ℚ) (R : Matrix (Fin (draws m q τ)) (Fin m) (ZMod q)) : List (Fin m → ZMod q)
  /-- the list -/
  list (m : ℕ) {q : ℕ} (τ : ℚ) (answers : List (ZMod q)) : List (Fin m → ZMod q)
  short {m q : ℕ} {τ : ℚ} (answers : List (ZMod q)) : q.Prime → 0 < τ → τ ≤ 1 →
    ((list m τ answers).length : ℚ) ≤ 17 * (m + 1) * q ^ 7 / τ ^ 2
  finds {m q : ℕ} [NeZero q] {τ : ℚ} (h : (Fin m → ZMod q) → ZMod q) : q.Prime → 0 < τ →
    2 / 3 ≤ (uniformLaw _).prob {R | ∀ α, τ ≤ ‖coeff h α‖ ^ 2 → α ∈ list m τ ((queries τ R).map h)}

/-- The arguments `m`, `q`, `τ` of `SFT`. -/
abbrev SFT.Arguments : Type := {x : ℕ × ℕ × ℚ // x.2.1.Prime ∧ 0 < x.2.2}

/-- The number that bounds the time. -/
@[expose] def SFT.Arguments.bound (x : SFT.Arguments) : ℕ := x.1.1 + x.1.2.1 + ⌈1 / x.1.2.2⌉₊

/-- The method takes time polynomial in `m`, `q`, `1/τ` and the length of what it is given. -/
structure SFT.Quick [SFT] : Prop where
  draws : FPIn SFT.Arguments.bound (·.1) fun x => unary (SFT.draws x.1.1 x.1.2.1 x.1.2.2)
  queries : FPIn (ι := Σ x : SFT.Arguments, Matrix (Fin (SFT.draws x.1.1 x.1.2.1 x.1.2.2)) (Fin x.1.1) (ZMod x.1.2.1))
    (·.1.bound) (fun x => (x.1.1, x.2)) fun x => SFT.queries x.1.1.2.2 x.2
  list : FPIn (fun x : Σ x : SFT.Arguments, List (ZMod x.1.2.1) => x.1.bound) (fun x => (x.1.1, x.2))
    fun x => SFT.list x.1.1.1 x.1.1.2.2 x.2

/-- For a nonsingular matrix `A`, find a matrix whose rows generate the vectors `g` with `g A = 0`. -/
@[expose]
def kernelTask (q k a b : ℕ) : Search (Matrix (Fin a) (Fin b) (ZMod q)) fun _ => Matrix (Fin k) (Fin a) (ZMod q) where
  IsInstance A := k + b = a ∧ LinearIndependent (ZMod q) A.col
  IsSolution A G := LinearIndependent (ZMod q) G.row ∧ G * A = 0

/-- Methods for all sizes. -/
abbrev Kernels (q : ℕ) : Type := ∀ k a b, (kernelTask q k a b).Method

/-- They take polynomial time; the modulus is given, and the dimensions count in unary. -/
@[expose] def Kernels.Quick (K : ∀ (q : ℕ) [Fact q.Prime], Kernels q) : Prop :=
  FPIn (fun x : Σ (q : Nat.Primes) (k a b : ℕ), Matrix (Fin a) (Fin b) (ZMod q) => x.2.1 + x.2.2.1 + x.2.2.2.1)
    (fun x => ((x.1.1, x.2.1, x.2.2.1, x.2.2.2.1), x.2.2.2.2)) fun x =>
      letI := @K x.1 ⟨x.1.2⟩; (kernelTask x.1 x.2.1 _ _).run x.2.2.2.2

/-! ## Uniform choices -/

variable {n m k a b : ℕ} (q p : ℕ)

/-- A vector. -/
@[expose] def vector (a : ℕ) : Alg coinSig (Fin a → ZMod q) := tab fun _ => Draw.unifMod q p

/-- A matrix. -/
@[expose] def matrix (a b : ℕ) : Alg coinSig (Matrix (Fin a) (Fin b) (ZMod q)) := of <$> tab fun _ => vector q p b

/-- A unimodular matrix: the first one among `3 p` matrices, or the identity if there is none. -/
@[expose] def unimodular (a : ℕ) : Alg coinSig (Matrix (Fin a) (Fin a) (ZMod q)) :=
  (·.getD 1) <$> tries (3 * p) ((fun U => if U.det = 0 then none else some U) <$> matrix q p a a)

/-! ## Lemmas 4.8 and 4.9 -/

variable {q} [Kernels q]

/-- An instance `(G, c)` of the knapsack problem; the columns of `G` are the members `g_1, …, g_m` of `ℤ_q^k`. -/
abbrev Knapsack (q k m : ℕ) : Type := Matrix (Fin k) (Fin m) (ZMod q) × (Fin k → ZMod q)

/-- Generators of the vectors `g` with `g A = 0`, multiplied by a random unimodular matrix: the first steps in the proof
of Lemma `4.l`, for `l = 8, 9`. -/
@[expose]
def dual (l k : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) : Alg coinSig (Matrix (Fin k) (Fin a) (ZMod q)) := do
  let G ← .step [1111, 4, l, 1] ((kernelTask q k a b).run A)
  let U ← .step [1111, 4, l, 2] (← unimodular q p k)
  .step [1111, 4, l, 3] (U * G)

/-- Lemma 4.8. -/
@[expose] def toKnapsack (k : ℕ) (x : Samples (ZMod q) (ZMod q) m n) : Alg coinSig (Knapsack q k m) := do
  let G ← dual p 8 k x.1
  let c ← .step [1111, 4, 8, 4] (G *ᵥ x.2)
  pure (G, c)

/-- Lemma 4.9; the matrices are found in transposed form. -/
@[expose] noncomputable def toLWE (n : ℕ) (y : Knapsack q k m) : Alg coinSig (Samples (ZMod q) (ZMod q) m n) := do
  let A ← dual p 9 n y.1ᵀ
  let s ← .step [1111, 4, 9, 4] (← vector q p n)
  let r ← .step [1111, 4, 9, 5] (solveMod y.1 y.2)
  let b ← .step [1111, 4, 9, 6] (Aᵀ *ᵥ s + r)
  pure (Aᵀ, b)

/-! ## Proposition 3.9 and Lemma 3.4 -/

/-- Coins and the distinguisher for LWE. -/
abbrev Sg (q m n : ℕ) : Interface := Ask (Samples (ZMod q) (ZMod q) m n) fun _ => Bool

/-- Algorithm 2, whose distinguisher is that of Lemma 4.9. The term `d* g₂` is zero. -/
@[expose] noncomputable def predict (n : ℕ) (y : Knapsack q k m) (r : Fin m → ZMod q) : Alg (Sg q m n) (ZMod q) := do
  let c ← .step [1111, 2, 1] (← (Draw.unifMod q p).inl)
  let g ← .step [1111, 2, 2] (← (vector q p k).inl)
  let G ← .step [1111, 2, 3] (y.1 - vecMulVec g r)
  let z ← .step [1111, 2, 4] (y.2 - c • g)
  let x ← (toLWE p n (G, z)).inl
  if (← query x) = some true then .step [1111, 2, 6] c else do
    let u ← (Draw.unif (q - 1) p).inl
    .step [1111, 2, 8] (c + 1 + u)

variable [SFT]

/-- The inverter of Lemma 3.4. Among the members of the list that pass the test it selects one at random, so that it can
return the error vector itself, which Lemma 4.8 uses, and not only another solution of the knapsack instance. -/
@[expose]
noncomputable def inverter (n : ℕ) (τ : ℚ) (y : Knapsack q k m) : Alg (Sg q m n) (Option (Fin m → ZMod q)) := do
  let R ← (matrix q p (SFT.draws m q τ) m).inl
  let Q ← .step [1111, 3, 4, 1] (SFT.queries τ R)
  let h ← mapA Q.dedup fun r => (r, ·) <$> predict p n y r
  let L ← .step [1111, 3, 4, 2] (SFT.list m τ (Q.map fun r => (h.lookup r).getD 0))
  let L' ← .step [1111, 3, 4, 3] (L.filter (y.1 *ᵥ · = y.2))
  let i ← (Draw.unif L'.length p).inl
  .step [1111, 3, 4, 4] L'[i]?

/-! ## Proposition 4.10 (ii) -/

/-- The threshold `τ = ε² / 4` for the bias `ε = δ / (2 q)`. -/
@[expose] def threshold (q : ℕ) (δ : ℚ) : ℚ := (δ / (2 * q)) ^ 2 / 4

/-- The precision of the uniform choices. -/
@[expose] def precision (m q : ℕ) (δ : ℚ) : ℕ :=
  Nat.clog 2 (⌈2400 * (m + 2) ^ 2 * q ^ 11 / δ ^ 4⌉₊ + 6 * SFT.draws m q (threshold q δ) * m)

/-- The algorithm for a distinguisher with advantage `δ`: the error vector, then the secret. -/
@[expose]
noncomputable def invert (δ : ℚ) (x : Samples (ZMod q) (ZMod q) m n) : Alg (Sg q m n) (Option (Fin n → ZMod q)) := do
  let y ← (toKnapsack (precision m q δ) (m - n) x).inl
  let e ← inverter (precision m q δ) n (threshold q δ) y
  .step [1111, 4, 10, 1] (e.map fun e => solveMod x.1 (x.2 - e))

/-- The advantage exceeds the probabilities that the matrices of Lemmas 4.8 and 4.9 are singular; in the text,
`m ≥ n + ω(log n)` and `δ` is noticeable. -/
structure Params (n m q : ℕ) (δ : ℚ) : Prop where
  le : n ≤ m
  rank : 32 ≤ δ * q ^ n
  samples : 32 ≤ δ * q ^ (m - n)

/-- The success probability. -/
@[expose] def successProb (m q : ℕ) (δ : ℚ) : ℚ := δ ^ 5 / (10 ^ 5 * (m + 1) * q ^ 12)

end QL.MM11

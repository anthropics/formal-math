/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GramSchmidt
public import QLStatement.P02.Text.Three.Grid

/-! TRUSTED. Paper 2, Sections 21 and 22: the numbers of the algorithms; Appendix B.2: the number `p₁`, and the numbers
and samples that the changes (i)–(iv) leave open. -/

public section

namespace QL.P02

open Euclid Real Submodule MeasureTheory Matrix Common

/-! ## The numbers of Sections 21 and 22 -/

/-- A subfield of `ℝ`. -/
class Emb (K : Type) [Field K] [LinearOrder K] extends IsStrictOrderedRing K where
  hom : K →+* ℝ
  mono : StrictMono hom

noncomputable instance : Emb ℚ := { hom := Rat.castHom ℝ, mono := Rat.cast_strictMono }
noncomputable instance : Emb ℝ := { hom := .id ℝ, mono := strictMono_id }

variable {K : Type} [Field K] [LinearOrder K] {n q : ℕ}

/-- An element of `K` as a real number. -/
abbrev re [Emb K] : K →+* ℝ := Emb.hom

/-- A vector over `K` as a real one. -/
@[expose] def vecK [Emb K] {ι : Type} (x : ι → K) : P02.Vec ι := WithLp.toLp 2 fun i => re (x i)

/-- `K₀` of Proposition 20.9 (d) -/
@[expose] def K0 (m n : ℕ) : ℕ := 38 * m * (n + 1) ^ 2

/-- `α⁺`; this number and the next four are those of Convention 21.1. -/
@[expose] noncomputable def alphaUp (m : ℕ) (δ α : ℝ) : ℝ := 2 * √(log (4 * m / (δ * α)))

/-- `h` -/
@[expose] noncomputable def lenH (m : ℕ) (δ α : ℝ) : ℝ := log (√2 * alphaUp m δ α / α)

/-- `ϖ` -/
@[expose] noncomputable def varpi {K : Type} [Field K] (δ : K) : K := 3 / 8 * δ

/-- `θ₀` -/
@[expose] noncomputable def theta0 {K : Type} [Field K] (δ h : K) : K := (varpi δ / (2 * h)) ^ 2

/-- The bound for `ε` in Convention 21.1. -/
@[expose] noncomputable def epsMax (n m : ℕ) (δ α : ℝ) : ℝ := varpi δ / (2 * 10 ^ 5 * n ^ 3 * m * lenH m δ α)

/-- The uniform distribution on `[0, h]`. -/
@[expose] noncomputable def unifSeg (h : ℝ) : Measure ℝ := (ENNReal.ofReal h)⁻¹ • volume.restrict (Set.Icc 0 h)

/-- The real parameters of Section 21, and the numbers of batches, vectors and experiments. -/
structure Arith (K : Type) : Type where
  (χ₀ h : K)
  /-- `2π` -/
  τ : K
  /-- `s(ϱ)` -/
  s : K → K
  /-- `e^(μ₀) = √2 / c_ū`, for `‖ū‖²` -/
  start : K → K
  /-- `e^h` -/
  top : K
  /-- `h_μ = ln x`, for `x = σ⁺ / (e^μ σ₀) > 1` -/
  path : K → K
  /-- the number `⌈32 ln (1/p)⌉` of batches -/
  batches : K → ℕ
  /-- the number `⌈5 v / ε²⌉` of vectors of a batch -/
  size : K → K → ℕ
  /-- the number `⌈lg (32 N₀)⌉` of experiments for a score matrix -/
  tries : ℕ → ℕ

/-- The number of vectors of `Y` for a batch of `N` copies with `c` score matrices each and `t` experiments for a
matrix. -/
@[expose] def vecCount (m N c t : ℕ) : ℕ := N * c * t * (2 * m)

/-- The same for the number of experiments of `A`. -/
abbrev Arith.vecs (A : Arith K) (m N c : ℕ) : ℕ := vecCount m N c (A.tries (N * c))

/-- The same on a path of length `H`. -/
@[expose] noncomputable def Arith.pathCount (A : Arith K) (n m : ℕ) (δ H : K) : ℕ :=
  A.vecs m (A.size (2 * H ^ 2 * K0 m n) (varpi δ / (300 * n ^ 2))) 1

/-- The input of Iterate, the numbers of Convention 21.1, and the real parameters and counts of Algorithm 22.1. -/
structure Iter (K : Type) (n : ℕ) : Type where
  A : Arith K
  (α δ ε : K)
  B : List (QVec n)
  (ϱ ε₁ : K)
  /-- `P₁ ‖B̃‖` -/
  floor : K
  /-- `σ⁺` -/
  sigmaUp : K
  /-- `ϱ⁺` -/
  rhoUp : K
  /-- `N` -/
  count : ℕ
  /-- `N₁` -/
  tests : ℕ
  /-- the number of runs in Corollary 19.7 -/
  runs : ℕ

namespace Iter

variable [FloorRing K] (I : Iter K n) (q)

/-- `r₀ = max {q ϱ, P₁ ‖B̃‖}` -/
@[expose] def r₀ : K := max (q * I.ϱ) I.floor

/-- `rᵢ` -/
@[expose] def r (i : ℕ) : K := max (q * I.ϱ) ((3 / 4) ^ i * I.r₀ q)

/-- `ϱᵢ` -/
@[expose] def rho (i : ℕ) : K := I.r q i / q

/-- The number `l` of rounds. -/
@[expose] noncomputable def rounds : ℕ := sInf {j | I.r q j = q * I.ϱ} + 1

/-- `ε₀` -/
@[expose] noncomputable def ε₀ : K := I.ε₁ / (4 * I.rounds q)

/-- `lg R`, for the least power of two `R ≥ 2` with (Discretization) for `r = q ϱ⁺`. -/
@[expose] noncomputable def lgR : ℕ :=
  max 1 (Nat.clog 4 ⌈16 * n * (q * I.rhoUp) ^ 2 * (((dualL I.B).map normSq).foldr max 0 : ℚ)⌉₊)

/-- `f₀` -/
@[expose] def f₀ : K := min (I.ε / 2) (1 / (3072 * I.count))

/-- P02 (22.1). -/
@[expose] def Large : Prop := 16 ≤ n ∧ 0.18 ^ n ≤ I.f₀ / 2 ∧ 32 * I.count ≤ 2 ^ n

variable [Emb K]

/-- The exact number `ϱ⁺` of Algorithm 22.1. -/
@[expose] noncomputable def exactUp (I : Iter K n) (m q : ℕ) : ℝ :=
  10 * (exp (lenH m (re I.δ) (re I.α)) + integerSmoothing (re I.ε)) *
    (max (q * re I.ϱ) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) / q + maxGramSchmidtNorm (fam I.B))

end Iter

/-- The hypotheses of Proposition 22.2 on the numbers. -/
structure Nums (n m q : ℕ) (α δ ε ε₁ : ℝ) : Prop where
  m_pos : 1 ≤ m
  two_le : 2 ≤ n
  q_ge : 2 ≤ q
  α_pos : 0 < α
  α_lt : α < 1
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  rate : 2 * √n ≤ α * q
  ε_pos : 0 < ε
  ε_le : ε ≤ epsMax n m δ α
  ε₁_pos : 0 < ε₁
  ε₁_lt : ε₁ < 1

/-- The number `p₁` of Proposition B.2, for paths of length at most `H`. -/
@[expose] def precFor (p n : ℕ) (ε : ℚ) (H : ℕ) : ℕ := 257 * (p + Nat.size (⌈ε⁻¹⌉₊ + H)) + 10 * n + 2

/-- The number `p₁` for Iterate. -/
@[expose] def precOf (p : ℕ) (ε ϱ : ℚ) (B : List (QVec n)) : ℕ :=
  precFor p n ε (⌈ε⁻¹⌉₊ + Nat.size ⌈32 + 2 * gsMaxSq B / ϱ ^ 2⌉₊)

/-- The rational numbers and the counts that the changes (iii) and (iv) leave open. -/
structure Figures : Type where
  A : Arith ℚ
  (floor sigmaUp rhoUp : ℚ)
  (count tests runs : ℕ)

/-- The samples of the changes (i), (ii) and (iv), as procedures or as laws; `r` is the rank. -/
structure Lots.{u} (F : Type → Type u) (k m q r : ℕ) : Type u where
  (factor noise : ℚ → F ℚ)
  bit : F Bool
  rerand : F (Rerand k m q)
  onX : ℚ → F (Fin r → ℤ)
  onG : ℕ → ℚ → F (Fin r → ℤ)

/-! ## Choices for all inputs, made by programs -/

/-- The numbers of the test and of Proposition 22.2. -/
structure Par : Type where
  (k m q p : ℕ)
  (α δ ε ε₁ : ℚ)
  [pos : NeZero q]

attribute [instance] Par.pos

/-- An input of the finite-precision algorithms; `j` is the precision `p₁`. -/
structure Job (n : ℕ) : Type extends Par where
  B : List (QVec n)
  ϱ : ℚ
  j : ℕ

/-- The hypotheses of Proposition 22.2, and the precision of Proposition B.2. -/
structure Job.Ok (J : Job n) : Prop extends Nums n J.m J.q J.α J.δ J.ε J.ε₁ where
  ne : J.B ≠ []
  indep : Indep J.B
  rank : J.B.length ≤ J.k
  ϱ_pos : 0 < J.ϱ
  prec : precOf J.p J.ε J.ϱ J.B ≤ J.j

/-- The input of Iterate, with the numbers `c`. -/
@[expose, reducible] def Job.iterWith (J : Job n) (c : Figures) : Iter ℚ n := { J, c with }

/-- What is written of an input. -/
abbrev Job.written {n : ℕ} (J : Job n) := ((n, J.k, J.m, J.q, J.p, J.j), (J.α, J.δ, J.ε, J.ε₁, J.ϱ), J.B)

/-- The number in which the running times are polynomial, besides the length of the input. -/
abbrev Job.told {n : ℕ} (J : Job n) : ℕ := n + J.k + J.m + J.p + J.j + ⌈J.ε⁻¹⌉₊

/-- An input of Proposition 22.2 and an argument. -/
structure Request (A : Type) : Type where
  {n : ℕ}
  J : Job n
  ok : J.Ok
  arg : A

/-- For each input, numbers and laws of samples. -/
structure Precision : Type where
  figures : ∀ {n}, Job n → Figures
  laws : ∀ {n} (J : Job n), Lots PMF J.k J.m J.q J.B.length

/-- Programs for the numbers and for the samples. -/
structure Makers : Type 1 where
  (reals counts s start path batches size tries : Crypto.Prog Empty Empty × ℕ)
  (factor noise bit rerand onX onG : PolyOracleProgram)

end QL.P02

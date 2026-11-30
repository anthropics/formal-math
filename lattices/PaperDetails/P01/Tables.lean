/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartTwo

/-! # Paper 1: Module-LWE on tables of coefficients

An element of `R` is written as its `n` coefficients, a vector as a row for each entry; the entry `(i, j)` of a matrix
with `d` columns is row `d i + j`. The notions of `PaperDefs/P01/PartTwo` in this form. -/

@[expose] public section

namespace QL.P01.ModuleLWE

open Matrix Real MeasureTheory ProbabilityTheory Negacyclic
open ModuleLattices (decodingRatio leastListIndex)

/-- Vectors of `l` elements of `R`. -/
abbrev Rows (l n : ℕ) : Type := Matrix (Fin l) (Fin n) ℤ

/-- Vectors of `l` elements of `R/qR`, with coefficients in `[0, q)`. -/
abbrev Residues (l n q : ℕ) : Type := Fin l → Fin n → Fin q

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

section
variable {d m n q : ℕ}

/-- Residues as integers. -/
def Residues.rows {l : ℕ} (A : Residues l n q) : Rows l n := .of fun i t => (A i t : ℕ)

/-- A vector modulo `q`. -/
noncomputable def reduce {l : ℕ} (q : ℕ) (u : Rows l n) (i : Fin l) : NegacyclicMod n q :=
  ofCoefficients fun t => (u i t : ZMod q)

/-- A matrix modulo `q`. -/
noncomputable def reduceMatrix (q : ℕ) (A : Rows (m * d) n) : Matrix (Fin m) (Fin d) (NegacyclicMod n q) :=
  .of fun i j => reduce q A (finProdFinEquiv (i, j))

/-- `u ≡ A s + e` modulo `q`. -/
def Solves (q : ℕ) (A : Rows (m * d) n) (u : Rows m n) (s : Rows d n) (e : Rows m n) : Prop :=
  reduce q u = reduceMatrix q A *ᵥ reduce q s + reduce q e

/-- The `(d + m) n` coefficients of `(s, e)`. -/
def coefficient (s : Rows d n) (e : Rows m n) (p : (Fin d ⊕ Fin m) × Fin n) : ℤ := Sum.elim s e p.1 p.2

/-- The point `(ω s, e)`; its norm is `‖(s, e)‖_ω`. -/
noncomputable def scaledPoint (ω : ℝ) (p : Rows d n × Rows m n) : EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n) :=
  WithLp.toLp 2 fun i => Sum.elim (fun _ => ω) (fun _ => 1) i.1 * coefficient p.1 p.2 i

/-- The output is the list of all solutions `(s, e)` with `‖(s, e)‖_ω ≤ ϱ`, or generators `(x, y)`, `y ≡ A x`, of a
sublattice `W ≠ 0` of `Λ_A^ω` with `nd W ≤ c`. -/
def IsDecoding (q : ℕ) (ω : ℝ) (A : Rows (m * d) n) (u : Rows m n) (ϱ c : ℝ) :
    List (Rows d n × Rows m n) ⊕ List (Rows d n × Rows m n) → Prop :=
  Sum.elim (fun l => l.Nodup ∧ ∀ p, p ∈ l ↔ Solves q A u p.1 p.2 ∧ ‖scaledPoint ω p‖ ≤ ϱ) fun l =>
    (∀ p ∈ l, Solves q A p.2 p.1 0) ∧ (∃ p ∈ l, p ≠ 0) ∧
      Euclid.normalizedDet (Submodule.span ℤ (scaledPoint ω '' {p | p ∈ l})) ≤ c

/-- The coefficients of `(s, e)` are independent random variables. -/
def Independent (s : Ω → Rows d n) (e : Ω → Rows m n) : Prop :=
  (∀ p, AEMeasurable (fun ω => coefficient (s ω) (e ω) p) μ) ∧ iIndepFun (fun p ω => coefficient (s ω) (e ω) p) μ

end

namespace Numbers

variable (x : Numbers)

/-- Pairs `(s, e)`. -/
abbrev Pair : Type := Rows x.d x.n × Rows x.m x.n

/-- A list of at most `(1 + 2/v_J)^(J-1)` members that contains `p`; for `γ₀ > 2` it consists of `p` alone. -/
def Listed (p : x.Pair) (y : List x.Pair ⊕ List x.Pair) : Prop :=
  ∃ l, y = .inl l ∧ p ∈ l ∧ (2 < x.γ₀ → l = [p]) ∧
  l.length ≤ (1 + 2 / decodingRatio (leastListIndex x.γ₀)) ^ (leastListIndex x.γ₀ - 1)

/-- The hypotheses of Theorem C on `A`, `s`, `e`. -/
structure Drawn (σs σe : ℝ) (A : Ω → Residues (x.m * x.d) x.n x.q) (s : Ω → Rows x.d x.n) (e : Ω → Rows x.m x.n) :
    Prop where
  uniform : HasLaw A (uniformOn Set.univ) μ
  independent : Independent μ s e
  secret : ∀ i t, SecondMoment μ (s · i t) σs
  error : ∀ i t, SecondMoment μ (e · i t) σe

/-- The hypotheses of Theorem C (c) on `n`, `q`, `A`, `s`, `e'` and the rounding `χ`; `z.2` is a uniform residue. -/
structure DrawnRounded (σs σe B₀ : ℝ) (A : Ω → Residues (x.m * x.d) x.n x.q) (s : Ω → Rows x.d x.n)
    (e' : Ω → Rows x.m x.n) (χ : ZMod x.q → ℤ) : Prop where
  degree : 2 ≤ x.n
  prime : x.q.Prime
  uniform : HasLaw A (uniformOn Set.univ) μ
  independent : Independent μ s e'
  apart : IndepFun A (fun ω => coefficient (s ω) (e' ω)) μ
  secret : ∀ i t, SecondMoment μ (s · i t) σs
  secret_le : ∀ i t, ∀ᵐ ω ∂μ, |(s ω i t : ℝ)| ≤ B₀ * σs
  small : B₀ * σs ≤ √(x.q / x.n)
  error : ∀ i t, SecondMoment (μ.prod (uniformOn Set.univ)) (fun z : Ω × Fin x.q => e' z.1 i t + χ (z.2 : ℕ)) σe
  error_le : ∀ i t, ∀ᵐ z : Ω × Fin x.q ∂μ.prod (uniformOn Set.univ), |((e' z.1 i t + χ (z.2 : ℕ) : ℤ) : ℝ)| ≤ B₀ * σe

/-- The bound for the probability in (a) and (b); the last term is `p₀`. -/
noncomputable def failing (σs σe B₀ : ℝ) (s : Ω → Rows x.d x.n) (e : Ω → Rows x.m x.n) : ℝ :=
  x.badMatrices + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) +
    μ.real {ω | (∃ i t, B₀ * σs < |(s ω i t : ℝ)|) ∨ ∃ i t, B₀ * σe < |(e ω i t : ℝ)|}

/-- The bound for the probability in (c). -/
noncomputable def failingRounded (B₀ : ℝ) (s : Ω → Rows x.d x.n) : ℝ :=
  x.badMatrices + 2 * exp (-x.η ^ 2 * (x.k * x.n) / (2 * B₀ ^ 4)) + μ.real {ω | s ω = 0}

end Numbers

end QL.P01.ModuleLWE

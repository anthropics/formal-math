/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.Base.Lattice.LWE
public import QLStatement.Cited.Text.LWE.BLPRS13
public import Mathlib.Analysis.Fourier.ZMod
public import PaperDetails.P03.Acceptance

/-! TRUSTED. Brakerski, Langlois, Peikert, Regev, Stehlé, Classical hardness of learning with errors: Corollary 3.2 and
Theorem 4.1, in the model with real numbers. The maps take real numbers and hand real numbers to the test; on rational
inputs and with rounded outputs, as paper 4 uses them, they are run with random bits (`P04.End.LemMaps`). Nothing is
assumed; the hypotheses can be met with positive bounds (`exists_switching`, `exists_binary` in `QL/Consistency`). -/

public section

namespace QL.BLPRS

open MeasureTheory Matrix Common Real

section
variable {n : ℕ} (m q : ℕ) [NeZero q]

/-- `m` samples from `A_(q,s,D_α(s))` for a secret `s` of law `D`; an element `a/q` of `𝕋_q` is held as `a`. -/
@[expose] noncomputable def lweLaw (D : PMF (Fin n → ℤ)) (α : (Fin n → ℤ) → ℝ) : Measure (Fin m → Pair n q) :=
  .sum fun s => D s • Measure.pi fun _ => torusSample (α s) fun j => s j

variable (n)

/-- `m` uniform samples. -/
@[expose] noncomputable def unifLaw : Measure (Fin m → Pair n q) := .pi fun _ => unifPair n q

/-- Uniform secrets in `{0, …, q - 1}^n`. -/
@[expose] noncomputable def anySecret : PMF (Fin n → ℤ) := (uniformLaw (Fin n → ZMod q)).map fun s j => (s j).val

/-- Uniform secrets in `{0, 1}^n`. -/
@[expose] noncomputable def binSecret : PMF (Fin n → ℤ) := (uniformLaw (Fin n → Bool)).map fun z j => (z j).toNat

end

/-- The advantage of a test that accepts `x` with probability `T x`. -/
@[expose]
noncomputable def adv {X : Type} [MeasurableSpace X] (T : X → ℝ) (μ ν : Measure X) : ℝ := |∫ x, T x ∂μ - ∫ x, T x ∂ν|

/-- `T` has advantage at least `ζ` on `LWE_(n,m,q,≤α)(D)` (Definition 2.14): for every noise rate `β(s) ∈ (0, α]`. -/
@[expose] def Wins {n m q : ℕ} [NeZero q] (T : (Fin m → Pair n q) → ℝ) (D : PMF (Fin n → ℤ)) (α ζ : ℝ) : Prop :=
  ∀ β : (Fin n → ℤ) → ℝ, (∀ s, β s ∈ Set.Ioc 0 α) → ζ ≤ adv T (lweLaw m q D β) (unifLaw n m q)

section
variable {n m q : ℕ}

/-- Samples in registers: `n + 1` registers for each, `b ∈ [0, 1)` and then the entries of `a`, in `{0, …, q - 1}`. -/
@[expose] noncomputable def put (x : Fin m → Pair n q) (r : ℕ) : ℝ :=
  if h : r / (n + 1) < m then
    (Fin.cons (AddCircle.equivIco 1 0 (x ⟨_, h⟩).2).1 fun j => ((x ⟨_, h⟩).1 j).val : Fin (n + 1) → ℝ) (.ofNat _ r)
  else 0

/-- The samples that registers hold. -/
@[expose] noncomputable def get (s : ℕ → ℝ) : Fin m → Pair n q := fun i =>
  (fun j => (⌊s (i * (n + 1) + (j + 1))⌋ : ℤ), s (i * (n + 1)))

/-- A transformation reduction chooses a program with the law `μ` (`none`: it aborts and rejects), runs it on the input
`x` and applies `T` to the result. -/
@[expose]
noncomputable def pull {n' q' : ℕ} (μ : PMF (Option RProg)) (T : (Fin m → Pair n' q') → ℝ) (x : Fin m → Pair n q) : ℝ :=
  ∑' P : RProg, (μ (some P)).toReal * ∫ s, T (get s) ∂P.run (put x)

end

/-- Nothing is assumed. [BLPRS13] Corollary 3.2, in the model of `RealModel`. `P` writes the map down; it is given
rational numbers `B²` and `ρ = r²`, for an `r` as in Lemma 3.5 whose bound `α² + 2 (rB)²` for the square of the noise
rate is at most `β²`. The printed hypothesis `β² ≥ α² + (4/π) ln(2n(1 + 1/ε)) (B/q')²` says that there is such a real
`r`; see `ModulusSwitching.printed`. The program `switchProg` is the list of the steps of Lemma 3.5 for `G = I`. -/
@[expose] def ModulusSwitching (P : PolyOracleProgram) : Prop :=
  P.Untold ∧ ∀ (m n q q' : ℕ) [NeZero q] [NeZero q'] (ρ B₂ : ℚ), 1 ≤ n → q' ≤ q → 0 ≤ B₂ →
  let R := switchProg m n q q' ρ B₂
  P.Maps (m + n) (m, n, q, q', ρ, B₂) R ∧ R.Above (q' ^ 2 * ρ) ∧
    ∀ (D : PMF (Fin n → ℤ)) (δ α β ε ζ : ℝ) (T : (Fin m → Pair n q') → ℝ),
      D.prob {s | B₂ < (s ⬝ᵥ s : ℤ)} ≤ δ → 0 < α → 0 < β → 0 < ε → ε < 1 / 2 →
      2 / π * log (2 * n * (1 + 1 / ε)) / q' ^ 2 ≤ ρ → α ^ 2 + 2 * ρ * B₂ ≤ β ^ 2 → IsAcceptanceFunction T →
        Wins T D β ζ →
        IsAcceptanceFunction (pull (n := n) (q := q) (.pure (some R)) T) ∧
        Wins (q := q) (pull (.pure (some R)) T) D α (ζ - (δ + 14 * ε * m))

/-- The input `(i, k, m, n, q, α²)`. -/
@[expose] def Par.input (p : Par) : Fin 3 × ℕ × ℕ × ℕ × ℕ × ℚ := (p.i, p.k, p.m, p.n, p.q, p.α₂)

/-- Nothing is assumed. [BLPRS13] Theorem 4.1, in the model of `RealModel`; `μ i` is the law of the `i`-th map, for
a rational number `α²`. `P` executes the text that writes the maps; its own queries, the uniform choices, need no narrow
Gaussian. A draw from a discrete Gaussian on `ℤ` is one operation of the model (printed: Lemma 2.3). In the maps the
widths are at least `q α`; from `q α ≥ 1` on, the model can be run with random bits. -/
@[expose] def BinarySecret (P : PolyOracleProgram) : Prop :=
  P.Untold ∧ (∀ p : Par, P.Executes (p.k + p.m) p.input realBd p.text) ∧
  ∀ (k m n q : ℕ) [NeZero q] (α₂ : ℚ), 1 ≤ k → 1 ≤ n → n ≤ m → 0 < α₂ →
  ∃ μ : Fin 3 → PMF (Option RProg), (∀ i, P.Runs (k + m) (i, k, m, n, q, α₂) realSpec (·.1.Above 1) ⊤ (· = μ i)) ∧
    (∀ i R, μ i (some R) ≠ 0 → R.Above (q ^ 2 * α₂)) ∧
    ∀ (ε δ ζ : ℝ) (T : (Fin m → Pair n q) → ℝ), 0 < ε → ε < 1 / 2 → 0 < δ →
      (k + 1) * logb 2 q + 2 * logb 2 (1 / δ) ≤ n → √(log (2 * n * (1 + 1 / ε)) / π) / q ≤ √α₂ →
        IsAcceptanceFunction T →
      Wins T (binSecret n) (√(10 * n) * √α₂) ζ → (∀ i, IsAcceptanceFunction (pull (n := k) (q := q) (μ i) T)) ∧
      ∃ i, (ζ - δ) / (3 * m) - 41 * ε / 2 - ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1) ≤
        adv (pull (μ i) T) (lweLaw m q (anySecret k q) fun _ => √α₂) (unifLaw k m q)

end QL.BLPRS

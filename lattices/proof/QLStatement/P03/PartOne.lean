/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Applied
public import QLStatement.Base.Tie.Given.Sent
public import QLStatement.Base.Tie.Given.Untold
public import QLStatement.P02.Text.Tower
public import QLStatement.P03.Quick
public import QLStatement.P03.Text.One.Fixed
public import QLStatement.Base.Model.Lawful

/-! TRUSTED. Paper 3, Part 1: Theorems A and 5.1 and their consequences for LWE and for Regev's cryptosystem. Nothing is
assumed. -/

public section

namespace QL.P03

open QL.Common Real Matrix MeasureTheory P02.End Filter
open Euclid (dual)
open scoped ENNReal RealInnerProductSpace

/-! The given circuits are over the set `G` of gates (Section 2.1), and so are the circuits that call them, except in
the forms on the quantum machine; the statements are proved for every standard set (`GateSet.Standard`). -/

variable (G : Type) [Gates G] [Gates.Matrices G]

/-! ## Theorem A: short dual vectors from a distinguisher -/

/-- An input `(B, τ², δ, p, 𝒟)`; `acc y` is the law of the answer of `𝒟` at the grid point `y`. The value `p = 0`, which
the paper leaves out, is admitted. -/
structure Instance : Type where
  (n p : ℕ)
  B : RatMatrix n n
  (τ2 δ : ℚ)
  D : QuantumCircuit G
  acc : (Fin n → ZMod (2 ^ p)) → PMF Bool
  one_le : 1 ≤ n
  basis : HasIndependentColumns B
  τ_pos : 0 < τ2
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  test : IsTest D (n * p)
  tests : Tests D (fun y => List.ofFn (vecBits p y)) acc

namespace Instance

variable {G} (I : Instance G) (C : ℕ)

/-- The input without `𝒟`; the precision `p` is written in unary. -/
abbrev data : RatMatrix I.n I.n × ℚ × ℚ × List Unit := (I.B, I.τ2, I.δ, unary I.p)

/-- If the advantage at width `τ` is at least `δ`, an output with the law `μ` is a short dual vector with probability at
least `1/2`. -/
@[expose] def Finds (μ : PMF (Option (RatVector I.n))) : Prop := I.δ ≤ advantage I.B I.p √I.τ2 I.acc →
  1 / 2 ≤ μ.prob {o | ∃ d ∈ o, ShortDual I.B (normA C I.n I.τ2 I.δ) d}

end Instance

variable [Enc G]

/-- No assumption. P03 Theorem A. The input `x` contains `p` in unary. `P` is a classical program, in time polynomial in
the size of `x`, that is not given `𝒟` and generates circuits with copies of `𝒟°` and of its inverse. `R` is given `𝒟`
and has these circuits run gate by gate (their list has every property `E` that it surely has in the runs of `P`, and it
executes what `P` executes): at most `Q` coherent calls, and at most `δ⁻¹ |𝒟|` times a polynomial in the size of `x`
gates. It is told only the lengths of `x` and `𝒟`; its time on the machine has the further factor `ω`, the number of
words for a qubit's number. On the quantum machine, `P'` is told the same and applies the circuits to qubits, each gate
as a word over its own gates, with errors that add up to `2^(-|x|)`; its time is `δ⁻¹ |𝒟|` times a polynomial in the
size of `x` and in `lg |𝒟|`, and it applies at most `Q` copies, whatever the outcomes are. The outputs of `P` and `R`
have the law `μ`; that of `P'` meets the same claim. `P` follows the printed text, hence so do the programs that execute
what it executes. The decoder of Proposition 11.7 is written down over `G`. The records of gates are longer by `l` for
longer gates, `Z` lists the gates that are written around the copies and for tests and exchanges, `width` gives the
length of a query, `C` is the absolute constant, and `e` is the degree of the polynomial in the size `N` of the circuits
of `P`, where a call is one step. -/
@[expose] def ThmA (P R : PolyOracleProgram) (P' : PolyQuantumProgram) (C e : ℕ) : Prop :=
  ∃ l Z width, ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Series) (_ : P02.Turns) (_ : Draw.Reals), ∀ I : Instance G, ∃ μ,
  let x := I.data
  let Q := callsA C I.n I.δ
  let N := ⌈1 / I.δ⌉₊ * ((bitsOf x).length + 2) ^ e
  let _ := Alphabet.of G
  I.Finds C μ ∧ P.Coherent 0 x I.D Q N (· = μ) G ∧
    (∀ E, P.Asks 0 x (I.D.spec G) E → R.Unrolls l Z width P x I.D (.basis 0) N E (· = μ)) ∧
    P'.Applies l Z P x I.D Q ⌈1 / I.δ⌉₊ (2⁻¹ ^ (bitsOf x).length) (I.Finds C) ∧
    P.Follows I.D 0 x (thmA I.B I.τ2 I.δ I.p) G

/-- No assumption. P03 Section 5.1, Section 13.1: THE CONVERSE of Theorem A. From `B`, `d` and `p` (in unary) the
program `M` computes a circuit, in polynomial time with the exponent `C`. If `d` is a nonzero vector of `L*`, it is a
distinguisher with `p` bits of precision that accepts the grid point `y` with probability `(1 + cos 2π⟪d, B y⟫) / 2`, up
to `2^(1-p)`; its advantage at every width `τ` is `exp(-π τ² ‖d‖²) / 2` up to the rounding error
`(π ‖Bᵀ d‖₁ + 4) 2^(-p)`. -/
@[expose] def Converse (M : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ D : ∀ n, RatMatrix n n → RatVector n → ℕ → QuantumCircuit G,
    FPBy M C (fun z : Σ n, RatMatrix n n × RatVector n × ℕ => (z.2.1, z.2.2.1, unary z.2.2.2))
      (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    ∀ n (B : RatMatrix n n) (d : RatVector n) (p : ℕ),
      HasIndependentColumns B → toSpace d ∈ dual (latticeOf B) → d ≠ 0 →
      IsTest (D n B d p) (n * p) ∧ ∃ acc, Tests (D n B d p) (fun y => List.ofFn (vecBits p y)) acc ∧
        (∀ y, |(acc y).real true - (1 + cos (2 * π * (d ⬝ᵥ B *ᵥ fun i => (y i).val / 2 ^ p : ℚ))) / 2| ≤ 2 * 2⁻¹ ^ p) ∧
        ∀ τ : ℝ, 0 < τ →
        |advantage B p τ acc - exp (-π * τ ^ 2 * ‖toSpace d‖ ^ 2) / 2| ≤ (π * (∑ i, |(Bᵀ *ᵥ d) i| : ℚ) + 4) * 2⁻¹ ^ p

/-! ### The text after Theorem A -/

/-- No assumption. P03 Section 5.1: AMPLIFICATION by at most `k` runs, at the cost of a factor `2` in the bound on the
norm, in the forms of Theorem A. Half of the failure probability `2 · 2^(-k)` is room for the words that replace gates
on the machine. -/
@[expose] def Amplified (P R : PolyOracleProgram) (P' : PolyQuantumProgram) (C e : ℕ) : Prop :=
  ∃ l Z width, ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Series) (_ : P02.Turns) (_ : Draw.Reals) (up : ℕ → ℚ → ℚ → ℚ),
  Brackets C up ∧ ∀ (I : Instance G) (k : ℕ), ∃ μ,
  let x := (I.data, unary k)
  let Q := k * callsA C I.n I.δ
  let N := ⌈1 / I.δ⌉₊ * ((bitsOf x).length + 2) ^ e
  let Φ (μ : PMF (Option (RatVector I.n))) := I.δ ≤ advantage I.B I.p √I.τ2 I.acc →
    1 - 2 * 2⁻¹ ^ k ≤ μ.prob {o | ∃ d ∈ o, ShortDual I.B (2 * normA C I.n I.τ2 I.δ) d}
  let _ := Alphabet.of G
  Φ μ ∧ P.Coherent 0 x I.D Q N (· = μ) G ∧
    (∀ E, P.Asks 0 x (I.D.spec G) E → R.Unrolls l Z width P x I.D (.basis 0) N E (· = μ)) ∧
    P'.Applies l Z P x I.D Q ⌈1 / I.δ⌉₊ (2⁻¹ ^ (bitsOf x).length) Φ ∧
    P.Follows I.D 0 x (amplifiedA (up I.n I.τ2) I.B I.τ2 I.p k I.δ) G

/-- No assumption. P03 Section 5.1: ELLIPTICAL NOISE. The map `S⁻¹` sends the Gaussian noise `μ` with covariance
`S Sᵀ / 2π` to noise of width `1` and `L` onto `S⁻¹ L`; on the grid, the noise `μ` modulo `L` is the noise of width `1`
modulo `S⁻¹ L`, so that Theorem A applies to `(S⁻¹ B, 1)` with the same distinguisher. -/
@[expose] def Elliptical : Prop := ∀ n (S B : RatMatrix n n), HasIndependentColumns S →
  let act (M : RatMatrix n n) (z : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ := (M.map (↑) : Matrix _ _ ℝ) *ᵥ z
  let μ := ProbabilityTheory.multivariateGaussian 0 ((2 * π)⁻¹ • (S * Sᵀ).map (↑) : Matrix (Fin n) (Fin n) ℝ)
  μ.map (act S⁻¹) = Measure.pi (fun _ => realGaussian 1) ∧
    act S⁻¹ '' latticeOf B = WithLp.ofLp '' (latticeOf (S⁻¹ * B) : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∀ p, μ.map (fun z i => ((round (2 ^ p * act B⁻¹ z i) : ℤ) : ZMod (2 ^ p))) = (noiseOnGrid (S⁻¹ * B) p 1).toMeasure

/-! ## Theorem 5.1: classical preprocessing and decoding

The distinguisher is only run: it is an oracle whose answer at the grid point `y` has the law `acc y`. -/

section

variable {n k p : ℕ}

/-- Runs of the distinguisher. -/
@[expose] def runs (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool) : OracleClass (Fin n → ZMod (2 ^ p)) fun _ => Bool :=
  fun y => {(acc y).map some}

/-- The Fourier coefficient `â(d)` of `a(z) = Pr[𝒟 accepts the rounding of B⁻¹ z]`; `z = B x` with `x` uniform in `[0,
1)^n`. -/
@[expose] noncomputable def fourier (B : RatMatrix n n) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool) (d : RatVector n) :
    ℂ :=
  ∫ x in Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1, (acc fun i => (round (2 ^ p * x i) : ℤ)).prob {true} *
    Complex.exp (-(2 * π * ((fun i => (d i : ℝ)) ⬝ᵥ (B.map (↑) : Matrix _ _ ℝ) *ᵥ x) : ℝ) * Complex.I)

/-- The columns of `D` are a basis of a primitive sublattice `L'` of `L*`, `Γ` is positive definite, and part (b),
holds; `weight` is (5.1). -/
structure Position (B : RatMatrix n n) (τ δ κ : ℝ) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool) (D : RatMatrix n k)
    (Γ : RatMatrix k k) :
    Prop where
  one_le : 1 ≤ k
  basis : HasIndependentColumns D
  primitive : (latticeOf D : Set (EuclideanSpace ℝ (Fin n))) =
    (dual (latticeOf B) : Set (EuclideanSpace ℝ (Fin n))) ∩ Submodule.span ℝ
      (latticeOf D : Set (EuclideanSpace ℝ (Fin n)))
  posDef : Γ.PosDef
  dominates : ∀ x : Fin k → ℤ, τ * ‖toSpace (D *ᵥ fun j => x j)‖ ≤ √((fun j => (x j : ℚ)) ⬝ᵥ Γ *ᵥ fun j => x j : ℚ)
  det : Γ.det ≤ κ ^ (2 * k)
  nd : Euclid.normalizedDet (latticeOf D) ≤ κ / τ
  weight : ∃ a : ℂ, HasSum (fun x : {x : Fin k → ℤ // x ≠ 0} => fourier B acc (D *ᵥ fun j => x.1 j) *
    exp (-π * ((fun j => (x.1 j : ℚ)) ⬝ᵥ Γ *ᵥ fun j => x.1 j : ℚ))) a ∧ δ / 2 ≤ ‖a‖

/-- Given `x` and told neither `N` nor `w`, the program halts within `N + 1` times a polynomial in the size of `x` and
in `w`, for EVERY oracle on `w` words and all coins; a run with `Q` queries takes `Q + 1` times this polynomial. Oracles
of `L` exist; with each of them it asks at most `N` queries, and the law `μ` of its output (`none`: no output) satisfies
`Φ`. -/
@[expose] def RunsFor {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ y, Enc (O y)] (P : BitwiseOracleProgram)
    (N : ℕ) (x : α) (w : ℕ) (L : OracleClass I O) (Φ : PMF (Option γ) → Prop) : Prop :=
  let κ := (wordsOf x).length
  L.Total ∧ ∀ T, (N + 1) * (bitSize x + w + 2) ^ P.timeExponent ≤ T →
    (HaltsWith (oracleAndCoin (64 * w)) P.prog [κ] T (wordsOf x) ∧
      ∀ O, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * w)) P.prog [κ] T (wordsOf x) O 0,
        r.cost ≤ (r.side.base.log.length + 1) * (bitSize x + w + 2) ^ P.timeExponent) ∧ ∀ K : AnswerLaw (64 * w),
          Obeys K L →
      let pr := K.law.prob (m := 64 * w) P.prog [κ] T (wordsOf x)
      pr (·.side.base.log.length ≤ N) = 1 ∧ ∃ μ, Φ μ ∧ ∀ y, pr (Says ·.out y) = μ (some y)

/-- A probabilistic program with an oracle, and the exponent `d` of the number of words in which queries and output are
written. The program is not told this number; it must find it, as it fixes the place of an answer. In Theorem 5.1 the
number is `(|x| + 2)^d`, and the queries are grid points; in Section 12 it is `(|x| + u + 2)^d` (`Runners.Return`),
where `u` is a function of the input. -/
structure Runner : Type 1 where
  P : BitwiseOracleProgram
  d : ℕ

section
variable {α γ : Type} [Enc α] [Enc γ] (R : Runner)

/-- At most `Q` runs; the time is the number of runs plus one times a polynomial in the size of `x`. -/
@[expose]
def Runner.Runs (Q : ℕ) (x : α) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool) (Φ : PMF (Option γ) → Prop) : Prop :=
  RunsFor R.P Q x ((bitSize x + 2) ^ R.d) (runs acc) Φ

/-- The program executes the text `t`. -/
@[expose] def Runner.Executes (x : α) (t : Alg (RunSig (Grid p n)) γ) : Prop :=
  R.P.Executes x ((bitSize x + 2) ^ R.d) (fun _ => 2) t

end

/-- Given the string `w`, any `τ'²` and any vector, `P` runs every distinguisher at most `Q` times, in time `Q + 1`
times a polynomial; outputs are read as `k` integers. -/
@[expose] def InTime (P : Runner) (Q n p k : ℕ) (w : List Bool) : Prop :=
  ∀ (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool) (σ2 : ℚ) (x : RatVector n), P.Runs (γ := Fin k → ℤ) Q (w, σ2, x) acc ⊤

/-- Part (c), with at most `Q` runs; `w` is the bit string, `σ2` is `τ'²`, `l` is `λ`, `ap z` are the approximations of
the coordinates of `z`, and `fail x` bounds the probability of failure on `x`. -/
@[expose]
def DecodesBy (R : ℚ → RatVector n → (PMF (Option (Fin k → ℤ)) → Prop) → Prop) (h : ℕ) (B : RatMatrix n n) (τ κ : ℝ)
    (D : RatMatrix n k) : Prop :=
  ∀ σ2 : ℚ, 0 < σ2 → √σ2 ≤ τ / κ → ∀ l ∈ latticeOf B, ∀ ap : (Fin n → ℝ) → RatVector n,
    (∀ y, MeasurableSet (ap ⁻¹' {y})) → (∀ z i, |ap z i - z i| ≤ 2⁻¹ ^ h) → ∃ fail : RatVector n → ℝ≥0∞,
      (∀ x, R σ2 x fun μ : PMF (Option (Fin k → ℤ)) =>
        μ.toOuterMeasure {o | ¬∃ y ∈ o, ∀ j, (y j : ℝ) = ⟪l, toSpace (D.col j)⟫} ≤ fail x) ∧
      ∫⁻ e, fail (ap (l.ofLp + e)) ∂Measure.pi (fun _ => realGaussian √σ2) ≤ .ofReal 1e-4

/-- The same for the program `P`, which is given the string `w` and runs the distinguisher at most `Q` times. -/
@[expose]
def Decodes (P : Runner) (Q h : ℕ) (B : RatMatrix n n) (τ κ : ℝ) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool)
    (D : RatMatrix n k) (w : List Bool) : Prop :=
  DecodesBy (fun σ2 x => P.Runs Q (w, σ2, x) acc) h B τ κ D

/-- `w` is an advice string (Definition 11.5) for a lattice of rank `n` and some `δ` with `0 < δ ≤ 1`. -/
@[expose] def IsString (n : ℕ) (w : List Bool) : Prop := ∃ p, ∃ s : Str n p, Range n s.δ ∧ (enc s).prefixCode = w

/-- No assumption. P03 Theorem 5.1: `K` computes `κ`, in time polynomial in `n` and the size of `δ`; `H` computes `h`
from the bit string, `P₁` and `P₂` are the two algorithms, and `C` is the constant in the bound for `κ` and the degree
of the polynomials. They are given their inputs only; the input of `P₁` contains `p` in unary, and its output
`some none` is `⊥`. On a bit string that is no advice string `P₂` returns `0`, of length `0`, without a run (proof of
Lemma 11.6, first sentence). -/
structure Classical (κ : ℕ → ℚ → ℕ) (K H : PolyOracleProgram) (P₁ P₂ : Runner) (C : ℕ) : Prop where
  /-- `K` is given `n` and `δ`; it is not told the number `n` in the bound for its time. -/
  untold : K.Untold
  kappa : ∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 →
    κ n δ ≤ C * log (2 * n / δ) ∧ K.Maps n (n, δ) (κ n δ)
  /-- Part (a), with the bounds of the last sentence of the theorem. -/
  main : ∀ n p (B : RatMatrix n n) (τ2 δ ε : ℚ) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool),
    1 ≤ n → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 →
    let Q := (n + ⌈1 / δ⌉₊ + ⌈1 / ε⌉₊.size) ^ C
    P₁.Runs Q (B, τ2, δ, ε, UnaryNumber.mk p) acc fun μ : PMF (Option (Option (Prepared n))) =>
      (∀ k D Γ w, some (some (.inr ⟨k, D, Γ, w⟩)) ∈ μ.support → InTime P₂ Q n p k w) ∧
      (δ ≤ advantage B p √τ2 acc → (1 : ℝ) - ε ≤ μ.prob {o | match o.join with
        | none => False
        | some (.inl d) => ShortDual B (√(κ n δ) / √τ2) d
        | some (.inr ⟨_, D, Γ, w⟩) => Position B √τ2 δ (κ n δ) acc D Γ ∧ ∃ h : ℕ, H.Maps 0 w h ∧
            h ≤ ((bitsOf (B, τ2, δ)).length + p + 2) ^ C ∧ Decodes P₂ Q h B √τ2 (κ n δ) acc D w})
  executes : ∃ _ : Reals, κ = P03.kappa ∧ (∀ n p (s : Str n p), s.Check → H.Maps 0 (enc s).prefixCode s.hIn) ∧
    (∀ n p (hn : 0 < n) (B : RatMatrix n n) (τ2 δ ε : ℚ), HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 →
      0 < ε → ε < 1 → P₁.Executes (B, τ2, δ, ε, UnaryNumber.mk p) (first hn B τ2 δ ε p)) ∧
    ∀ n p (s : Str n p), Range n s.δ → InTime P₂ ((n + ⌈1 / s.δ⌉₊) ^ C) n p s.ψ.k (enc s).prefixCode ∧
      ∀ (σ2 : ℚ) (x : RatVector n), P₂.Executes ((enc s).prefixCode, σ2, x) (s.decodeAt σ2 x)
  other : ∀ n p w (σ2 : ℚ) (x : RatVector n) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool), ¬IsString n w →
    P₂.Runs 0 (w, σ2, x) acc (· = .pure (some (0 : Fin 0 → ℤ)))

end

/-! ## Corollary 5.2: LWE with a fixed matrix -/

variable {G} in
omit [Enc G] in
/-- If `D` has the advantage `δ`, an output with the law `μ` is a short vector `x` with `Aᵀ x ≡ 0` with probability at
least `1/2`. -/
@[expose] def FindsShort (C : ℕ) {m n : ℕ} (q g : ℕ) [NeZero q] [NeZero g] (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ)
    (D : QuantumCircuit G) (μ : PMF (Option (Fin m → ℤ))) : Prop :=
  ∀ acc, Tests D modBits acc → δ ≤ Cryptography.testAdvantage acc (rounded q g √α2 A) (uniformLaw _) →
    1 / 2 ≤ μ.prob {o | ∃ x ∈ o, ShortKernel q A (normA C m α2 δ) x}

/-- No assumption. P03 Corollary 5.2, in the forms of Theorem A; `C` is the absolute constant, `e` the degree of the
polynomial, and `α2` is `α²`. -/
@[expose] def Fixed (P R : PolyOracleProgram) (P' : PolyQuantumProgram) (C e : ℕ) : Prop :=
  ∃ l Z width, ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Series) (_ : P02.Turns) (_ : Draw.Reals),
  ∀ (m n q g : ℕ) [NeZero q] [NeZero g] (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (D : QuantumCircuit G),
    1 ≤ m → 1 ≤ n → 2 ≤ q → 0 < α2 → 0 < δ → δ ≤ 1 → IsTest D (m * Nat.clog 2 (g * q)) →
    ∃ μ,
    let x := (A, q, g, α2, δ)
    let Q := callsA C m δ
    let N := fixedSize e δ x
    let Φ := FindsShort C q g A α2 δ D
    let _ := Alphabet.of G
    Φ μ ∧ P.Coherent 0 x D Q N (· = μ) G ∧
      (∀ E, P.Asks 0 x (D.spec G) E → R.Unrolls l Z width P x D (.basis 0) N E (· = μ)) ∧
      P'.Applies l Z P x D Q ⌈1 / δ⌉₊ (2⁻¹ ^ (bitsOf x).length) Φ ∧ P.Follows D 0 x (fixedText thmA q g A α2 δ) G

/-- `P` is the first form of Corollary 5.2, with templates over the gates `G`. The given circuit is over any set `G'` of
gates; it may be a single gate, so that every unitary operation that its input controls is admitted. In the forms over
the gates of the given circuit, the named program is that of `Fixed`; in the forms on the quantum machine it is a
program for the same text, with templates over the gates of the machine. The proofs of Section 12 use that this program
succeeds with probability `1/2 + 0.01` (from the margin of Theorem A; not part of this clause); the `0.01` covers the
errors with which the circuits are carried out. -/
@[expose] def FixedBy [Reals] [Means] [P02.Prep.Angles] [Draw.Reals] (P : PolyOracleProgram) (C e : ℕ) : Prop :=
  ∀ (G' : Type) [Gates G'] [Gates.Matrices G'] [Gates.Lawful G'] (m n q g : ℕ) [NeZero q] [NeZero g]
    (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (D : QuantumCircuit G'),
    1 ≤ m → 1 ≤ n → 2 ≤ q → 0 < α2 → 0 < δ → δ ≤ 1 → IsTest D (m * Nat.clog 2 (g * q)) →
    let x := (A, q, g, α2, δ)
    P.Coherent 0 x D (callsA C m δ) (fixedSize e δ x) (FindsShort C q g A α2 δ D) G ∧
      let _ := Alphabet.of G
      P.Follows D 0 x (fixedText thmA q g A α2 δ) G

/-! ## Corollary 12.1 and Remarks 12.2, 12.3: decision LWE and Regev's cryptosystem -/

/-- The hypotheses on the numbers; `α2` is `α²`. -/
structure CvpParams (C n m q : ℕ) (α2 δ : ℚ) : Prop where
  (n2 : 2 ≤ n) (m2 : 2 ≤ m) (q2 : 2 ≤ q)
  (α0 : 0 < α2) (α1 : α2 < 1) (δ0 : 0 < δ) (δ1 : δ ≤ 1)
  wide : C * √m * logb 2 (m / δ) ≤ √α2 * q

/-- The approximation factor of Corollary 12.1. -/
@[expose]
noncomputable def cvpFactor (C n m : ℕ) (α δ : ℝ) : ℝ := C * √(n * m * logb 2 (n * m / (α * δ))) * logb 2 (m / δ) / α

/-- The approximation factor of Remark 12.2. -/
@[expose]
noncomputable def wideFactor (C n m : ℕ) (α δ : ℝ) : ℝ := C * √(n * m * logb 2 (n * m / δ)) * logb 2 (m / δ) / α

/-- `ε = (q^(n+1) / 2^m)^(1/2)` -/
@[expose] noncomputable def hashErr (n m q : ℕ) : ℝ := √(q ^ (n + 1) / 2 ^ m)

variable {G} in
omit [Enc G] in
/-- `D` accepts `(𝐀, 𝐛)` and `(𝐀, u)` with probabilities that differ by at least `δ`. -/
@[expose] def BreaksLWE (n m q g : ℕ) [NeZero q] [NeZero g] (α δ : ℝ) (D : QuantumCircuit G) : Prop :=
  IsTest D (keyLen n m q g) ∧
    ∃ acc, Tests D keyBits acc ∧ δ ≤ Cryptography.testAdvantage acc (keyLaw n m q g α) (uniformLaw _)

variable {G} in
omit [Enc G] in
/-- `D` accepts a key with an encryption of `0` and of `1` with probabilities that differ by at least `δ`. -/
@[expose] def BreaksRegev (n m q : ℕ) [NeZero q] (α δ : ℝ) (D : QuantumCircuit G) : Prop :=
  IsTest D (viewLen n m q) ∧ ∃ acc, Tests D viewBits acc ∧
    δ ≤ Cryptography.testAdvantage acc ((keyLaw n m q 1 α).bind (encrypt false))
      ((keyLaw n m q 1 α).bind (encrypt true))

/-- The time is polynomial in this number, which the programs are not told, and the sizes of the input and the
circuit. -/
@[expose] def cvpTime (m : ℕ) (α2 δ : ℚ) : ℕ := m + ⌈1 / δ⌉₊ + ⌈1 / α2⌉₊

/-- The integer `β²` in the proof of Corollary 12.1, for the constant `c` of Corollary 5.2. -/
@[expose] def betaSq (c m : ℕ) (α2 δ : ℚ) : ℕ := ⌈(c ^ 2 * m * ceilLog (4 * m / δ) ^ 2 : ℕ) / α2⌉₊

/-! ### On the quantum machine: the circuit is given, and words replace its gates

The time may grow with the given circuit, so that the statements, also those over `G`, say of the methods left open that
they take polynomial time (`QuickCvp`). -/

/-- No assumption; range `CvpParams C`. P03 Corollary 12.1, part (a): `P₁` approximates the filtration by minima and
`P₂` solves CVP. `Q` (Corollary 5.2, with the constant `c` and the degree `e`) and `Q₁`, `Q₂` (Proposition 11.6 of paper
2, in the proof of Theorem 4.6) are the programs that are run. The form over `G` is `LweOverGates`. -/
@[expose] def CvpFromLWE (P₁ P₂ : QRunner) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) (Q₁ Q₂ : PolyOracleProgram) : Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ),
  QuickCvp Crypto.Gate ∧ c ≤ C ∧ FixedBy Crypto.Gate Q c e ∧ P02.TowerBy Q₁ Q₂ ∧
  ∀ (n m q g : ℕ) [NeZero m] [NeZero q] [NeZero g] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    BreaksLWE n m q g √α2 δ D →
    let u := cvpTime m α2 δ
    let a := ((n, m, q, g, α2, δ), D)
    let b := betaSq c m α2 δ
    (P₁.Solves u a (MinimaFiltration n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      P₂.Solves u a (CVP (n - 1) (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n)) ∧
    (∀ B, HasIndependentColumns B → P₁.FollowsOver (2⁻¹ ^ m) D u (a, B)
      (viaKeys Crypto.Gate Q e α2 δ b (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B) g)) ∧
    ∀ z : RatMatrix (n - 1) (n - 1) × RatVector (n - 1), HasIndependentColumns z.1 → P₂.FollowsOver (2⁻¹ ^ m) D u (a, z)
      (viaKeys Crypto.Gate Q e α2 δ b (P02.small₂ Q₂ (n - 1) m q b b.sqrt (δ / 4) z) g)

/-- No assumption; range `CvpParams C`. P03 Corollary 12.1, part (b); the programs have the roles that they have in
`CvpFromLWE`. The form over `G` is `RegevOverGates`. -/
@[expose] def CvpFromRegev (P₁ P₂ : QRunner) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) (Q₁ Q₂ : PolyOracleProgram) :
    Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ),
  QuickCvp Crypto.Gate ∧ c ≤ C ∧ FixedBy Crypto.Gate Q c e ∧ P02.TowerBy Q₁ Q₂ ∧
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D →
    let u := cvpTime m α2 δ
    let a := ((n, m, q, α2, δ), D)
    let b := betaSq c m α2 δ
    (P₁.Solves u a (MinimaFiltration n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      P₂.Solves u a (CVP (n - 1) (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n)) ∧
    (∀ B, HasIndependentColumns B → P₁.FollowsOver (2⁻¹ ^ m) D u (a, B)
      (viaViews Crypto.Gate Q e α2 δ b (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B))) ∧
    ∀ z : RatMatrix (n - 1) (n - 1) × RatVector (n - 1), HasIndependentColumns z.1 → P₂.FollowsOver (2⁻¹ ^ m) D u (a, z)
      (viaViews Crypto.Gate Q e α2 δ b (P02.small₂ Q₂ (n - 1) m q b b.sqrt (δ / 4) z))

/-- No assumption; range `CvpParams C` and `α q ≥ C √(n m lg n) lg (m/δ)`. P03 Remark 12.2, for the parts (a) (the
program `P`) and (b) (the program `P'`) of Corollary 12.1; `Q`, `c`, `e` as in `CvpFromLWE`. The form over `G` is
`MinimaWideOver`. -/
@[expose] def MinimaWide (P P' : QRunner) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) : Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ),
  QuickCvp Crypto.Gate ∧ c ≤ C ∧ FixedBy Crypto.Gate Q c e ∧
  ∀ (n m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G),
    CvpParams C n m q α2 δ → C * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q →
    let u := m + ⌈1 / δ⌉₊
    let b := betaSq c m α2 δ
    (∀ (g : ℕ) [NeZero g], BreaksLWE n m q g √α2 δ D →
      P.Solves u ((n, m, q, g, α2, δ), D) (MinimaFiltration n (wideFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → P.FollowsOver (2⁻¹ ^ m) D u (((n, m, q, g, α2, δ), D), B)
        (viaKeys Crypto.Gate Q e α2 δ b (P02.thmA₁ n m q b (δ / 4) B) g)) ∧
    (BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D →
      P'.Solves u ((n, m, q, α2, δ), D) (MinimaFiltration n (wideFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → P'.FollowsOver (2⁻¹ ^ m) D u (((n, m, q, α2, δ), D), B)
        (viaViews Crypto.Gate Q e α2 δ b (P02.thmA₁ n m q b (δ / 4) B)))

/-! ### Over the gates of the given circuit

The programs are classical, and they are told the lengths of their inputs only. -/

/-- The program `calls` is not given `D`, only the numbers of its input and output qubits (as in `templateAccess`: the
calls must fit them), and generates circuits over `G` with copies of `D` and of its inverse; a copy counts as one step,
so that `N` calls stand for `N |D|` gates. The program `sends` is given `D` and has these circuits run gate by gate. -/
structure Runners : Type 1 where
  (calls sends : Runner)

section
variable {G} {α I β : Type} {O : I → Type} [Enc α] [Enc I] [Enc β] [∀ z, Enc (O z)] (P : Runners) (u : ℕ) (a : α)
  (D : QuantumCircuit G)

/-- Given `a` and `z`, and not told `u`, both programs return an output whose law satisfies `Φ`. For `calls`, one
polynomial `N` in `u` and the length of its input `x` bounds the words of a query and of the output, the number of calls
and the size of the circuits; it halts within `u^C (|x| + N + 2)^C` steps, where `C` is its exponent. For `sends`, whose
input `y` contains `D`, queries and output have `N'` words; it halts within `u^C' (|y| + N' + 2)^C'` steps, where `C'`
is its exponent: in time polynomial in `u` and the sizes of the input and the circuit. -/
@[expose] def Runners.Return (z : I) (Φ : PMF (Option β) → Prop) : Prop :=
  let x := ((a, unary D.inputQubits, unary D.outputQubits), z)
  let N := (bitSize x + u + 2) ^ P.calls.d
  let y := ((a, D), z)
  let N' := (bitSize y + u + 2) ^ P.sends.d
  P.calls.P.Coherent u x N D G N N Φ ∧ P.sends.P.Sends u y N' D Φ

/-- Given `a` and an instance, the programs solve `S` with probability at least `p`. -/
@[expose] def Runners.SolvesOver (S : Search I O) (p : ℝ) : Prop :=
  ∀ z, S.IsInstance z → P.Return u a D z (p ≤ S.wins z ·)

/-- In the same format, `calls` follows the text `A` on the instance `z`. It executes a text `τ` whose templates follow
`A` with copies of every circuit that has as many input and output qubits as `D`, and `sends` sends the templates of
`τ` written out with the gates of `D` and the lines `Z`. -/
@[expose] def Runners.FollowsOver (Z : Glue G) (z : I) (A : Printed (Option β)) : Prop :=
  let x := ((a, unary D.inputQubits, unary D.outputQubits), z)
  let N := (bitSize x + u + 2) ^ P.calls.d
  let y := ((a, D), z)
  let N' := (bitSize y + u + 2) ^ P.sends.d
  P.calls.P.Follows x N D G A ∧ ∃ τ : Alg (Ask (Template G) fun _ => List Bool) (Option β),
    (∀ D' : QuantumCircuit G, D'.WellFormed → D'.inputQubits = D.inputQubits → D'.outputQubits = D.outputQubits →
      τ.Follows D' A) ∧
    P.calls.P.Executes x N (·.qubits * 2 + 1) τ ∧ P.sends.P.SendsWritten y N' D Z τ

end

/-- No assumption; range `CvpParams C`. P03 Corollary 12.1, part (a), over `G`; `P₁`, `P₂`, `Q`, `c`, `e`, `Q₁`, `Q₂`
have the roles that they have in `CvpFromLWE`, and `Z` lists the gates around the copies of `D`. -/
@[expose] def LweOverGates (P₁ P₂ : Runners) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) (Q₁ Q₂ : PolyOracleProgram) :
    Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ) (Z : Glue G),
  QuickCvp G ∧ c ≤ C ∧ FixedBy G Q c e ∧ P02.TowerBy Q₁ Q₂ ∧
  ∀ (n m q g : ℕ) [NeZero m] [NeZero q] [NeZero g] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    BreaksLWE n m q g √α2 δ D →
    let u := cvpTime m α2 δ
    let a := (n, m, q, g, α2, δ)
    let b := betaSq c m α2 δ
    (P₁.SolvesOver u a D (MinimaFiltration n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      P₂.SolvesOver u a D (CVP (n - 1) (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n)) ∧
    (∀ B, HasIndependentColumns B →
      P₁.FollowsOver u a D Z B (viaKeys G Q e α2 δ b (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B) g)) ∧
    ∀ z : RatMatrix (n - 1) (n - 1) × RatVector (n - 1), HasIndependentColumns z.1 →
      P₂.FollowsOver u a D Z z (viaKeys G Q e α2 δ b (P02.small₂ Q₂ (n - 1) m q b b.sqrt (δ / 4) z) g)

/-- No assumption; range `CvpParams C`. P03 Corollary 12.1, part (b), over `G`; the roles of the programs and `Z` as in
`LweOverGates`. -/
@[expose] def RegevOverGates (P₁ P₂ : Runners) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) (Q₁ Q₂ : PolyOracleProgram) :
    Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ) (Z : Glue G),
  QuickCvp G ∧ c ≤ C ∧ FixedBy G Q c e ∧ P02.TowerBy Q₁ Q₂ ∧
  ∀ (n m q : ℕ) [NeZero m] [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D →
    let u := cvpTime m α2 δ
    let a := (n, m, q, α2, δ)
    let b := betaSq c m α2 δ
    (P₁.SolvesOver u a D (MinimaFiltration n (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      P₂.SolvesOver u a D (CVP (n - 1) (cvpFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n)) ∧
    (∀ B, HasIndependentColumns B →
      P₁.FollowsOver u a D Z B (viaViews G Q e α2 δ b (P02.small₁ Q₁ n m q b b.sqrt (δ / 4) B))) ∧
    ∀ z : RatMatrix (n - 1) (n - 1) × RatVector (n - 1), HasIndependentColumns z.1 →
      P₂.FollowsOver u a D Z z (viaViews G Q e α2 δ b (P02.small₂ Q₂ (n - 1) m q b b.sqrt (δ / 4) z))

/-- No assumption; range as in `MinimaWide`. P03 Remark 12.2, over `G`: `P` for part (a), `P'` for part (b); `Q`, `c`,
`e` and `Z` as in `LweOverGates`. -/
@[expose] def MinimaWideOver (P P' : Runners) (C : ℕ) (Q : PolyOracleProgram) (e : ℕ) : Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Angles) (_ : Draw.Reals) (_ : P02.Reals) (c : ℕ) (Z : Glue G),
  QuickCvp G ∧ c ≤ C ∧ FixedBy G Q c e ∧
  ∀ (n m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit G), CvpParams C n m q α2 δ →
    C * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q →
    let u := m + ⌈1 / δ⌉₊
    let b := betaSq c m α2 δ
    (∀ (g : ℕ) [NeZero g], BreaksLWE n m q g √α2 δ D →
      P.SolvesOver u (n, m, q, g, α2, δ) D (MinimaFiltration n (wideFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B →
        P.FollowsOver u (n, m, q, g, α2, δ) D Z B (viaKeys G Q e α2 δ b (P02.thmA₁ n m q b (δ / 4) B) g)) ∧
    (BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D →
      P'.SolvesOver u (n, m, q, α2, δ) D (MinimaFiltration n (wideFactor C n m √α2 δ)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B →
        P'.FollowsOver u (n, m, q, α2, δ) D Z B (viaViews G Q e α2 δ b (P02.thmA₁ n m q b (δ / 4) B)))

/-! ### Regev's parameters -/

/-- `m = ⌈(1 + t)(n + 1) lg q⌉` -/
@[expose] noncomputable def regevM (t : ℝ) (n q : ℕ) : ℕ := ⌈(1 + t) * (n + 1) * logb 2 q⌉₊

/-- `α² = 1 / (n ⌈lg n⌉⁴)` -/
@[expose] def regevAlphaSq (n : ℕ) : ℚ := 1 / (n * Nat.clog 2 n ^ 4)

/-- No assumption; large `n`. P03 Remark 12.3, third sentence, on the quantum machine; the program is given
`δ = n^(-c) / 4`, and `C` is the constant of `O_(c,t)` and the degree of the bound for `cvpTime`. -/
@[expose] def CvpFromRegevParams (P : QRunner) : Prop :=
  ∀ (c : ℕ) (t : ℝ), 0 < t → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (D : QuantumCircuit G),
    q.Prime → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksRegev n (regevM t n q) q √(regevAlphaSq n) (1 / n ^ c) D →
      cvpTime (regevM t n q) (regevAlphaSq n) (1 / (4 * n ^ c)) ≤ n ^ C ∧
      P.Solves (cvpTime (regevM t n q) (regevAlphaSq n) (1 / (4 * n ^ c))) ((n, regevM t n q, q, regevAlphaSq n,
        (1 / (4 * n ^ c) : ℚ)), D)
        (CVP (n - 1) (C * n ^ (3 / 2 : ℝ) * log n ^ 4)) (1 - 2⁻¹ ^ n)

/-- No assumption; large `n`. P03 Remark 12.3, third sentence, over `G`; the program is given `δ = n^(-c) / 4`. The text
that it follows is named in `RegevOverGates` and `CvpThroughSis`. -/
@[expose] def RegevParamsOver (P : Runners) : Prop :=
  ∀ (c : ℕ) (t : ℝ), 0 < t → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (D : QuantumCircuit G),
    let m := regevM t n q
    let α2 := regevAlphaSq n
    let δ : ℚ := 1 / (4 * n ^ c)
    q.Prime → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksRegev n m q √α2 (1 / n ^ c) D → cvpTime m α2 δ ≤ n ^ C ∧
      P.SolvesOver (cvpTime m α2 δ) (n, m, q, α2, δ) D (CVP (n - 1) (C * n ^ (3 / 2 : ℝ) * log n ^ 4)) (1 - 2⁻¹ ^ n)

/-- No assumption; large `n`. P03 Remark 12.3, fifth and sixth sentence: the same without Theorem A, through search LWE
and SIS; `n = k + 1`. `P` runs on the quantum machine; the programs `R` generate circuits over `G`. The rotations and
phase shifts are `τ` over `G` and `τ'` on the machine; `σ` computes their angles, and `Z` is as in `LweOverGates`. -/
@[expose] def CvpThroughSis (P : QRunner) (R : Runners) : Prop := CvpFromRegevParams G P ∧ RegevParamsOver G R ∧
  ∃ (_ : P02.Reals) (_ : Draw.Reals) (_ : MM11.SFT) (K : ∀ (q : ℕ) [Fact q.Prime], MM11.Kernels q) (_ : Means)
    (σ : P02.Prep.Series) (τ τ' : P02.Turns) (Z : Glue G),
  (P02.Reals.Quick ∧ QuickSvp ∧ MM11.SFT.Quick ∧ MM11.Kernels.Quick K ∧
    @P02.Turns.Quick G _ _ _ τ ∧ @P02.Turns.Quick Crypto.Gate _ _ _ τ') ∧
  ∀ (c : ℕ) (t : ℝ), 0 < t → ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime] (D : QuantumCircuit G),
    let n := k + 1
    let m := regevM t n q
    let α2 := regevAlphaSq n
    let δ : ℚ := 1 / (4 * n ^ c)
    n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → D.WellFormed → ∀ [NeZero (padded n m q)] (z : RatMatrix k k × RatVector k),
      HasIndependentColumns z.1 →
      let T (τ : P02.Turns) (H) [Gates H] [Gates.Matrices H] [Enc H] :=
        let _ : P02.Prep.Angles := { σ, τ with }
        throughSis H k m q α2 δ z
      P.FollowsOver (2⁻¹ ^ n) D (cvpTime m α2 δ) (((n, m, q, α2, δ), D), z) (T τ' Crypto.Gate) ∧
        R.FollowsOver (cvpTime m α2 δ) (n, m, q, α2, δ) D Z z (T τ G)

end QL.P03

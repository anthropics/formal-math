/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Families
public import QLStatement.Base.Lattice.Given
public import QLStatement.P01.Data.Verified
public import QLStatement.P01.Keys.ModuleLWE
public import QLStatement.P01.Data.Modules
public import PaperDefs.P01.Notions

/-! TRUSTED. Search Module-LWE over `R`: Theorems 9.1 and C of paper 1, and the parameter families of Section 12.5.
The hypothesis (Sampler) of the printed theorems is not part of these statements: they are asserted under it, and of
programs that use the sampler of Corollary 1.5, which meets it. -/

public section

namespace QL

open Crypto MeasureTheory ProbabilityTheory Real

/-! ## Theorem 9.1: normal form

In each of the two forms: ONE program for all `n = 2^a`, ranks `D` and numbers `m` of samples, with ONE constant `C`. -/

/-- The `(D + m) n` coefficients of `(s, e)`. -/
@[expose] def allCoeffs {D m n : ℕ} (s : Matrix (Fin D) (Fin n) ℤ) (e : Matrix (Fin m) (Fin n) ℤ)
    (p : (Fin D ⊕ Fin m) × Fin n) : ℤ := Sum.elim s e p.1 p.2

/-- The hypotheses of Theorem 9.1 on `q`, `A`, `s` and `e`. -/
structure IsNormalForm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {D m n : ℕ} (q : ℕ) (σ B : ℝ)
    (A : Ω → Fin (m * D) → Fin n → Fin q) (s : Ω → Matrix (Fin D) (Fin n) ℤ) (e : Ω → Matrix (Fin m) (Fin n) ℤ) :
    Prop where
  prime : q.Prime
  /-- `t₀ = 10 (log n + 2)`, or any number with (12.2) (Remark 9.2, third item) -/
  large : ∃ t₀, (t₀ = 10 * (log n + 2) ∨ ∃ a, n = 2 ^ a ∧ MLWE.IsT0 a q t₀) ∧
    2 * t₀ ^ (D + m) ≤ (q : ℝ) ^ ((D * m : ℝ) / (D + m))
  small : 3 * σ * √((D + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (D + m))
  uniform : HasLaw A (uniformOn Set.univ) μ
  measurable : ∀ p, AEMeasurable (fun ω => allCoeffs (s ω) (e ω) p) μ
  independent : iIndepFun (fun p ω => allCoeffs (s ω) (e ω) p) μ
  bounded : ∀ p, ∀ᵐ ω ∂μ, |(allCoeffs (s ω) (e ω) p : ℝ)| ≤ B * σ
  moment : ∀ p, ∫ ω, (allCoeffs (s ω) (e ω) p : ℝ) ^ 2 ∂μ ≤ σ ^ 2

namespace ModuleLattices

/-- Vectors of `l` elements of `R`. -/
abbrev Rows (l n : ℕ) : Type := Matrix (Fin l) (Fin n) ℤ

/-- The rows of residues as rows of integers. -/
@[expose] def lift {l n q : ℕ} (A : Fin l → Fin n → Fin q) : Rows l n := .of fun i t => (A i t : ℕ)

/-- `2^(C (k² log n + k⁴)²) β^C` for an input of `κ` words. -/
@[expose] noncomputable def searchSteps (C n k κ : ℕ) : ℝ := 2 ^ (C * (k ^ 2 * log n + k ^ 4) ^ 2) * (64 * κ) ^ C

/-- Theorem 9.1, of THIS `P`; the input is `(n, D, m, q, A, b)`, the output a pair of vectors. -/
structure SolvesNormalForm (P : Prog Empty Empty) (C : ℕ) : Prop where
  /-- the number of steps, and «failure» with probability at most `1/2`, on every instance -/
  answers : ∀ (a D m q : ℕ) (A : Rows (m * D) (2 ^ a)) (b : Rows m (2 ^ a)) κ, 1 ≤ D → 1 ≤ m → 2 ≤ q → 1 ≤ κ →
    SolvesWithin P κ (2 ^ a, D, m, q, A, b) (searchSteps C (2 ^ a) (D + m) κ) fun _ : Pair D m (2 ^ a) => True
  /-- except with small probability over `A`, `s`, `e`, every output other than «failure» is `(s, e)` -/
  correct : ∀ a D m q : ℕ, 1 ≤ D → 1 ≤ m →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ B : ℝ), 0 ≤ σ → 1 ≤ B →
    ∀ A (s : Ω → Rows D (2 ^ a)) (e b : Ω → Rows m (2 ^ a)), IsNormalForm μ q σ B A s e →
      (∀ ω, IsModuleSample q (lift (A ω)) (s ω) (e ω) (b ω)) →
      μ.real {ω | ¬∀ κ, 1 ≤ κ → SolvesWithin P κ (2 ^ a, D, m, q, lift (A ω), b ω)
        (searchSteps C (2 ^ a) (D + m) κ) (· = (s ω, e ω))} ≤
        13 * (3 / 2) ^ (D + m) * log (2 * q) * exp (-(2 ^ a : ℕ) / (10 * B ^ 4))

end ModuleLattices

/-! Beside the paper's form above, because `PaperDefs/P01/Cases` reads its input from tables of words: a second program
for the same algorithm. -/

/-- A random instance, written in the words `x`. -/
structure IsRandomInstance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {κ D m n : ℕ} (q : ℕ) (σ B : ℝ)
    (x : Ω → InstanceWord κ D m n) (A : Ω → Fin (m * D) → Fin n → Fin q) (s : Ω → Matrix (Fin D) (Fin n) ℤ)
    (e : Ω → Matrix (Fin m) (Fin n) ℤ) : Prop extends IsNormalForm μ q σ B A s e where
  /-- the words spell `q`, `A` and some `b ≡ A s + e` -/
  spells : ∀ ω, (x ω).1.mat 0 0 = q ∧ (∀ i t, (x ω).2.1.mat i t = (A ω i t : ℕ)) ∧
    IsModuleSample q (x ω).2.1.mat (s ω) (e ω) (x ω).2.2.mat

/-- Theorem 9.1 on tables, of THIS `P`; `n`, `κ`, `D`, `m` tell the format of the input, `N` bounds steps and qubits,
and the zero word says «failure». -/
structure SearchMLWE (P : Prog Empty Empty) (N : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ) : Prop where
  halts : ∀ a κ D m T : ℕ, 1 ≤ κ → 1 ≤ D → 1 ≤ m → N (2 ^ a) κ D m ≤ T →
    HaltsWithin P [2 ^ a, κ, D, m] (N (2 ^ a) κ D m) T
  /-- `2^(C (k² log n + k⁴)²) β^C` -/
  fast : ∀ a κ D m : ℕ, 1 ≤ κ → 1 ≤ D → 1 ≤ m → N (2 ^ a) κ D m ≤
    (2 : ℝ) ^ (C * ((D + m) ^ 2 * log (2 ^ a : ℕ) + (D + m) ^ 4) ^ 2) * instanceBits κ D m (2 ^ a) ^ C
  /-- «failure» has probability at most `1/2`, on every instance -/
  answers : ∀ a κ D m T : ℕ, 1 ≤ κ → 1 ≤ D → 1 ≤ m → N (2 ^ a) κ D m ≤ T →
    ∀ x : InstanceWord κ D m (2 ^ a), 2 ≤ x.1.mat 0 0 →
      1 / 2 ≤ outputWeight P [2 ^ a, κ, D, m] T x.words fun y : MatrixInMemory κ (1 + (D + m)) (2 ^ a) => y ≠ 0
  /-- except with small probability over `A`, `s`, `e`, every output other than «failure» is `(s, e)` -/
  correct : ∀ a κ D m T : ℕ, 1 ≤ κ → 1 ≤ D → 1 ≤ m → N (2 ^ a) κ D m ≤ T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℕ) (σ B : ℝ), 0 ≤ σ → 1 ≤ B →
    ∀ (x : Ω → InstanceWord κ D m (2 ^ a)) A s e, IsRandomInstance μ q σ B x A s e →
      μ.real {ω | ∃ r ∈ runs P [2 ^ a, κ, D, m] T (x ω).words (matrixBits κ (1 + (D + m)) (2 ^ a)),
        r.weight ≠ 0 ∧ r.out ≠ 0 ∧ ¬IsKeyWord (κ := κ) r.out (s ω) (e ω)} ≤
        13 * (3 / 2) ^ (D + m) * log (2 * q) * exp (-(2 ^ a : ℕ) / (10 * B ^ 4))

/-! ## Theorem C: list decoding, arbitrary secrets, rounded samples

An element of `R` is its row of `n` integer coefficients; the entry `(i, j)` of a matrix with `d` columns is row
`d i + j`. -/

namespace ModuleLattices

section
variable {d m n : ℕ}

/-- The point `(ω x, y)`; its norm is `‖(x, y)‖_ω`. -/
@[expose] noncomputable def scaled (ω : ℝ) (p : Pair d m n) : EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n) :=
  WithLp.toLp 2 fun i => Sum.elim (fun _ => ω) (fun _ => 1) i.1 * allCoeffs p.1 p.2 i

/-- The outputs: a list of pairs, or generators of a sublattice of `Λ_A^ω`. -/
abbrev Answer (d m n : ℕ) : Type := List (Pair d m n) ⊕ List (Pair d m n)

/-- The list of all solutions of norm at most `ϱ`, or a sublattice `W ≠ 0` of `Λ_A^ω` with `nd W ≤ c`. -/
@[expose] def IsAnswer (q : ℕ) (A : Rows (m * d) n) (u : Rows m n) (ω ϱ c : ℝ) : Answer d m n → Prop
  | .inl l => l.Nodup ∧ ∀ p, p ∈ l ↔ IsModuleSample q A p.1 p.2 u ∧ ‖scaled ω p‖ ≤ ϱ
  | .inr B => (∀ p ∈ B, IsModuleSample q A p.1 0 p.2) ∧ (∃ p ∈ B, p ≠ 0) ∧
      normalizedDet (Submodule.span ℤ (scaled ω '' {p | p ∈ B})) ≤ c

/-- The outputs of part (b): a list of triples `(s, e, s₀)`, or generators of a sublattice. -/
abbrev SecretAnswer (d m n : ℕ) : Type := List (Pair d m n × Rows d n) ⊕ List (Pair d m n)

/-- The list of all `(s, e, s₀)` with `u₁ ≡ A₁ s₀ + s`, `u ≡ A s₀ + e`, `‖(s, e)‖_ω ≤ ϱ` and the coefficients of `s₀` in
`[0, q)`, or a sublattice `W ≠ 0` of the lattice of `-A A₁⁻¹` with `nd W ≤ c`. -/
@[expose]
def IsSecretAnswer (q : ℕ) (A₁ : Rows (d * d) n) (u₁ : Rows d n) (A : Rows (m * d) n) (u : Rows m n) (ω ϱ c : ℝ) :
    SecretAnswer d m n → Prop
  | .inl l => l.Nodup ∧ ∀ p, p ∈ l ↔ (∀ i t, 0 ≤ p.2 i t ∧ p.2 i t < q) ∧ IsModuleSample q A₁ p.2 p.1.1 u₁ ∧
      IsModuleSample q A p.2 p.1.2 u ∧ ‖scaled ω p.1‖ ≤ ϱ
  | .inr B => (∀ p ∈ B, ∃ z, IsModuleSample q A₁ z 0 p.1 ∧ IsModuleSample q A z 0 (-p.2)) ∧ (∃ p ∈ B, p ≠ 0) ∧
      normalizedDet (Submodule.span ℤ (scaled ω '' {p | p ∈ B})) ≤ c

end

/-- A list of at most `(1 + 2/v_J)^(J-1)` members that contains `p`; for `γ₀ > 2` it consists of `p` alone. -/
@[expose] def IsListWith {α : Type} (γ₀ : ℝ) (p : α) (l : List α) : Prop :=
  p ∈ l ∧ l.length ≤ (1 + 2 / decodingRatio (leastListIndex γ₀)) ^ (leastListIndex γ₀ - 1) ∧ (2 < γ₀ → l = [p])

/-- The numbers that do not depend on the instance. -/
structure Numbers : Type where
  (a d m q : ℕ) (γ₀ η ωsq : ℚ)
  one_le_d : 1 ≤ d
  one_le_m : 1 ≤ m
  two_le : 2 ≤ q
  one_lt : 1 < γ₀
  pos : 0 < η
  le_one : η ≤ 1
  one_le : 1 ≤ ωsq

namespace Numbers

variable (x : Numbers)

/-- The ring degree. -/
abbrev n : ℕ := 2 ^ x.a
/-- `k = d + m` -/
abbrev k : ℕ := x.d + x.m
/-- The scaling factor. -/
noncomputable abbrev ω : ℝ := √x.ωsq
/-- `λ_q` -/
noncomputable abbrev lam : ℝ := MLWE.lamq x.d x.m x.q x.ω
/-- The numbers as they are written. -/
@[expose] def data : ℕ × ℕ × ℕ × ℕ × ℚ × ℚ × ℚ := (x.n, x.d, x.m, x.q, x.γ₀, x.η, x.ωsq)

/-- Definition 12.8: the numbers `σ_s`, `σ_e`, `B₀`. -/
structure Widths (σs σe B₀ : ℝ) : Prop where
  pos : 0 < σs
  ratio : σe / σs = x.ω
  one_le : 1 ≤ B₀

/-- `σ = σ_s^(d/k) σ_e^(m/k)` -/
@[expose] noncomputable def σ (σs σe : ℝ) : ℝ := σs ^ ((x.d : ℝ) / x.k) * σe ^ ((x.m : ℝ) / x.k)

/-- … with (Small ratio). -/
structure LowRate (σs σe B₀ : ℝ) : Prop extends x.Widths σs σe B₀ where
  small : x.σ σs σe / x.q ≤ (x.q : ℝ) ^ (-(x.d : ℝ) / x.k) / (2 ^ (x.η : ℝ) * x.γ₀ * √(x.k * x.n))

/-- … and (Large modulus). -/
structure Rate (σs σe B₀ : ℝ) : Prop extends x.LowRate σs σe B₀ where
  large : MLWE.LargeModulus x.n x.q x.d x.m x.ω (MLWE.tZero x.n)

/-- `e^(-η/3) λ_q ≤ γ₀ ϱ ≤ e^(-η/4) λ_q` -/
@[expose] def HasRadius (ϱ : ℝ) : Prop := exp (-x.η / 3) * x.lam ≤ x.γ₀ * ϱ ∧ x.γ₀ * ϱ ≤ exp (-x.η / 4) * x.lam

/-- `12 (3/2)^k log(2q) e^(-η n/5)` -/
@[expose] noncomputable def bad : ℝ := 12 * (3 / 2) ^ x.k * log (2 * x.q) * exp (-(x.η * x.n) / 5)

end Numbers

variable {d m n q : ℕ}

section Random
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- `𝔼 x² ≤ σ²` -/
@[expose] def Moment (x : Ω → ℤ) (σ : ℝ) : Prop := Integrable (fun ω => (x ω : ℝ) ^ 2) μ ∧ ∫ ω, (x ω : ℝ) ^ 2 ∂μ ≤ σ ^ 2

/-- The coefficients of `(s, e)` are independent random variables. -/
@[expose] def Independent (s : Ω → Rows d n) (e : Ω → Rows m n) : Prop :=
  (∀ p, AEMeasurable (fun ω => allCoeffs (s ω) (e ω) p) μ) ∧ iIndepFun (fun p ω => allCoeffs (s ω) (e ω) p) μ

/-- The first hypothesis of Theorem C. -/
structure Small (s : Ω → Rows d n) (e : Ω → Rows m n) (σs σe : ℝ) : Prop where
  independent : Independent μ s e
  moment_s : ∀ i t, Moment μ (s · i t) σs
  moment_e : ∀ i t, Moment μ (e · i t) σe

/-- The number `p₀`. -/
@[expose] noncomputable def pZero (s : Ω → Rows d n) (e : Ω → Rows m n) (σs σe B₀ : ℝ) : ℝ :=
  μ.real {ω | (∃ i t, B₀ * σs < |(s ω i t : ℝ)|) ∨ ∃ i t, B₀ * σe < |(e ω i t : ℝ)|}

/-- The hypotheses of part (c) on `A`, `s`, `e'` and `χ`. -/
structure Rounded (A : Ω → Fin (m * d) → Fin n → Fin q) (s : Ω → Rows d n) (e' : Ω → Rows m n) (χ : ZMod q → ℤ)
    (σs σe B₀ : ℝ) : Prop where
  independent : Independent μ s e'
  independent_A : IndepFun A (fun ω => allCoeffs (s ω) (e' ω)) μ
  moment_s : ∀ i t, Moment μ (s · i t) σs
  bound_s : ∀ i t, ∀ᵐ ω ∂μ, |(s ω i t : ℝ)| ≤ B₀ * σs
  small : B₀ * σs ≤ √(q / n)
  moment_e : ∀ i t, Moment (μ.prod (uniformOn Set.univ)) (fun z : Ω × Fin q => e' z.1 i t + χ (z.2 : ℕ)) σe
  bound_e : ∀ i t, ∀ᵐ z : Ω × Fin q ∂μ.prod (uniformOn Set.univ), |((e' z.1 i t + χ (z.2 : ℕ) : ℤ) : ℝ)| ≤ B₀ * σe

end Random

/-- The coefficients of `s` have absolute values at most `Bs`, those of `e` at most `Be`. -/
@[expose] def Bounded (Bs Be : ℕ) (p : Pair d m n) : Prop := (∀ i t, |p.1 i t| ≤ Bs) ∧ ∀ i t, |p.2 i t| ≤ Be

variable (d m n q) in
/-- The probability, over `A`, that some instance `(A, u)` has more than one solution within the bounds. -/
@[expose] noncomputable def ambiguous (Bs Be : ℕ) : ℝ :=
  (uniformOn Set.univ).real {A : Fin (m * d) → Fin n → Fin q |
    ∃ u, ¬{p : Pair d m n | IsModuleSample q (lift A) p.1 p.2 u ∧ Bounded Bs Be p}.Subsingleton}

/-- Lemma 12.13. -/
@[expose] def UniqueBounded : Prop := ∀ a d m q Bs Be : ℕ, 2 * Be < q →
  ambiguous d m (2 ^ a) q Bs Be ≤ ((4 * Bs + 1) ^ d * (2 * Bs * (4 * Be + 1) * √(2 ^ a) / q) ^ m) ^ 2 ^ a

/-- The matrix over `R_q` whose entry `(i, j)` has the coefficients in row `D i + j`. -/
@[expose] noncomputable def _root_.QL.MLWE.matOfRows {D m n : ℕ} (q : ℕ) (A : Matrix (Fin (m * D)) (Fin n) ℤ) :
    Matrix (Fin m) (Fin D) (NegacyclicMod n q) :=
  .of fun i j => Negacyclic.reduceCoefficients q (ofCoefficients (A (finProdFinEquiv (i, j))))

variable (P : Prog Empty Empty) (C : ℕ)

/-- On the numbers `x` and the samples `z`, `P` computes a `good` output, and a string, with zero error within
`2^(C log² m_*) β^C` steps. -/
@[expose] def Computes {α β : Type} [Enc α] [Enc β] (x : Numbers) (z : α) (good : β → Prop) : Prop :=
  ∀ κ, 1 ≤ κ → SolvesWithin P κ (x.data, z) (steps C x.n (decodingRank x.k x.γ₀) κ)
    fun o : β × List Bool => good o.1

open MLWE Negacyclic Matrix in
/-- Theorem C (a), (b), (c), of the program `P`, the verifier `V` and the radius `ϱ`. The sentence of (b) on the
invertibility of `A₁` is `SecretMLWE.invertible`. -/
structure ListMLWE (V : Prog Empty Empty) (ϱ : ℕ → ℕ → ℕ → ℚ → ℚ → ℚ → ℝ) : Prop where
  radius : ∀ x : Numbers, x.HasRadius (ϱ x.d x.m x.q x.ωsq x.γ₀ x.η)
  /-- for every instance: the list, or a sublattice -/
  answer : ∀ (x : Numbers) (A : Rows (x.m * x.d) x.n) (u : Rows x.m x.n) (κ : ℕ), 1 ≤ κ →
    SolvesVerifiably P V C κ (x.data, A, u) (steps C x.n (decodingRank x.k x.γ₀) κ)
      (certBits C x.n (decodingRank x.k x.γ₀) κ) (2 ^ (leastListIndex x.γ₀ + 1) ^ 2)
      (IsAnswer x.q A u x.ω (ϱ x.d x.m x.q x.ωsq x.γ₀ x.η) (x.γ₀ * ϱ x.d x.m x.q x.ωsq x.γ₀ x.η))
  /-- (a), on the search problem in normal form of Definition 12.1; the members of the list are solutions -/
  contains : ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e u : Ω → Rows x.m x.n),
    x.Rate σs σe B₀ → HasLaw A (uniformOn Set.univ) μ → Small μ s e σs σe →
    (∀ ω, IsModuleSample x.q (lift (A ω)) (s ω) (e ω) (u ω)) →
      μ.real {ω | ¬Computes P C x (lift (A ω), u ω) fun y : Answer x.d x.m x.n =>
        ∃ l, y = .inl l ∧ IsListWith x.γ₀ (s ω, e ω) l ∧ ∀ p ∈ l, IsModuleSample x.q (lift (A ω)) p.1 p.2 (u ω)} ≤
        x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + pZero μ s e σs σe B₀
  /-- (b): `s₀ = A₁⁻¹ (u₁ - s)` -/
  secret : ∀ (x : Numbers) (A₁ : Rows (x.d * x.d) x.n) (s₀ s u₁ : Rows x.d x.n), IsUnit (matOfRows x.q A₁) →
    IsModuleSample x.q A₁ s₀ s u₁ →
      reduceVector x.q (ofRows s₀) =
        (matOfRows x.q A₁)⁻¹ *ᵥ (reduceVector x.q (ofRows u₁) - reduceVector x.q (ofRows s))
  /-- (b): conditionally on `A₁`, part (a) holds for `A' ≡ -A A₁⁻¹` and `u' ≡ u - A A₁⁻¹ u₁` -/
  arbitrary : ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (A₁ : Ω → Fin (x.d * x.d) → Fin x.n → Fin x.q)
    (A' : Ω → Rows (x.m * x.d) x.n) (s₀ s u₁ : Ω → Rows x.d x.n) (e u u' : Ω → Rows x.m x.n) (B),
    x.Rate σs σe B₀ → HasLaw A (uniformOn Set.univ) μ → Small μ s e σs σe → HasLaw A₁ (uniformOn Set.univ) μ →
    IndepFun A₁ (fun ω => (A ω, allCoeffs (s ω) (e ω))) μ →
    (∀ ω, IsModuleSample x.q (lift (A₁ ω)) (s₀ ω) (s ω) (u₁ ω)) →
    (∀ ω, IsModuleSample x.q (lift (A ω)) (s₀ ω) (e ω) (u ω)) → IsUnit (matOfRows x.q (lift B)) →
    (∀ ω, matOfRows x.q (A' ω) = -(matOfRows x.q (lift (A ω)) * (matOfRows x.q (lift (A₁ ω)))⁻¹)) →
    (∀ ω, IsModuleSample x.q (A' ω) (u₁ ω) (u ω) (u' ω)) →
      (μ[|A₁ ⁻¹' {B}]).real {ω | ¬Computes P C x (A' ω, u' ω)
        fun y : Answer x.d x.m x.n => ∃ l, y = .inl l ∧ IsListWith x.γ₀ (s ω, e ω) l} ≤
        x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + pZero μ s e σs σe B₀
  /-- (c): `v ≡ A s + e'`, `e = e' + χ(v)`, `u = v + χ(v)`; the members of the list are solutions -/
  rounded : ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e' v : Ω → Rows x.m x.n) (χ : ZMod x.q → ℤ),
    2 ≤ x.n → x.q.Prime → x.Rate σs σe B₀ → HasLaw A (uniformOn Set.univ) μ → Rounded μ A s e' χ σs σe B₀ →
    (∀ ω, IsModuleSample x.q (lift (A ω)) (s ω) (e' ω) (v ω)) →
      μ.real {ω | ¬Computes P C x (lift (A ω), v ω + (v ω).map fun c => χ c) fun y : Answer x.d x.m x.n =>
        ∃ l, y = .inl l ∧ IsListWith x.γ₀ (s ω, e' ω + (v ω).map fun c => χ c) l ∧
          ∀ p ∈ l, IsModuleSample x.q (lift (A ω)) p.1 p.2 (v ω + (v ω).map fun c => χ c)} ≤
        x.bad + 2 * exp (-x.η ^ 2 * (x.k * x.n) / (2 * B₀ ^ 4)) + μ.real {ω | s ω = 0}

open MLWE (matOfRows) in
/-- Theorem C (b), of the program `P`, which is given the `m + d` samples, the verifier `V` and the radius `ϱ` of part
(a). -/
structure SecretMLWE (V : Prog Empty Empty) (ϱ : ℕ → ℕ → ℕ → ℚ → ℚ → ℚ → ℝ) : Prop where
  radius : ∀ x : Numbers, x.HasRadius (ϱ x.d x.m x.q x.ωsq x.γ₀ x.η)
  /-- for all samples with an invertible `A₁`: the list, or a sublattice -/
  answer : ∀ (x : Numbers) (A₁ : Rows (x.d * x.d) x.n) (u₁ : Rows x.d x.n) (A : Rows (x.m * x.d) x.n) (u : Rows x.m x.n)
    (κ : ℕ), IsUnit (matOfRows x.q A₁) → 1 ≤ κ →
    SolvesVerifiably P V C κ (x.data, A₁, u₁, A, u) (steps C x.n (decodingRank x.k x.γ₀) κ)
      (certBits C x.n (decodingRank x.k x.γ₀) κ) (2 ^ (leastListIndex x.γ₀ + 1) ^ 2)
      (IsSecretAnswer x.q A₁ u₁ A u x.ω (ϱ x.d x.m x.q x.ωsq x.γ₀ x.η) (x.γ₀ * ϱ x.d x.m x.q x.ωsq x.γ₀ x.η))
  finds : ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (A₁ : Ω → Fin (x.d * x.d) → Fin x.n → Fin x.q)
    (s₀ : Ω → Fin x.d → Fin x.n → Fin x.q) (s u₁ : Ω → Rows x.d x.n) (e u : Ω → Rows x.m x.n) (B),
    x.Rate σs σe B₀ → HasLaw A (uniformOn Set.univ) μ → Small μ s e σs σe → HasLaw A₁ (uniformOn Set.univ) μ →
    IndepFun A₁ (fun ω => (A ω, allCoeffs (s ω) (e ω))) μ →
    (∀ ω, IsModuleSample x.q (lift (A₁ ω)) (lift (s₀ ω)) (s ω) (u₁ ω)) →
    (∀ ω, IsModuleSample x.q (lift (A ω)) (lift (s₀ ω)) (e ω) (u ω)) → IsUnit (matOfRows x.q (lift B)) →
      (μ[|A₁ ⁻¹' {B}]).real {ω | ¬Computes P C x (lift (A₁ ω), u₁ ω, lift (A ω), u ω)
        fun y : SecretAnswer x.d x.m x.n => ∃ l, y = .inl l ∧ IsListWith x.γ₀ ((s ω, e ω), lift (s₀ ω)) l} ≤
        x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + pZero μ s e σs σe B₀
  invertible : ∀ a d q : ℕ, 2 ≤ q →
    let p := (uniformOn Set.univ).real {A₁ : Fin (d * d) → Fin (2 ^ a) → Fin q | IsUnit (matOfRows q (lift A₁))}
    (q.Prime → q ≠ 2 → 1 / 2 ≤ p) ∧ 1 / (8 * √(log (2 * q))) ≤ p

end ModuleLattices

/-! ## Section 12.5

The parameter FAMILIES for ML-KEM and ML-DSA, and the statement that Theorem C applies to their members with `n ≥ 2^30`.
The standards have `n = 256`; nothing is said here about `n < 2^30`. The degree `2^30` marks where success is proved;
with the constants of the named program exhaustive search meets the bound for the time up to far larger `n`. -/

namespace KEM

open ModuleLattices

/-- `t₁ = 2^(-13) (t - t_l)` for one coefficient. -/
@[expose] def highPart {q : ℕ} (t : ZMod q) : ℤ := (t.val - lowPart t) / 2 ^ 13

/-- `A` is uniform, the coefficients of `s` and `e'` have the laws of the family, all are independent, and
`v ≡ A s + e'`. -/
structure Family.Drawn (F : Family) {d m n q : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Fin (m * d) → Fin n → Fin q) (s : Ω → Rows d n) (e' v : Ω → Rows m n) : Prop where
  uniform : HasLaw A (uniformOn Set.univ) μ
  lawS : ∀ i t, HasLaw (s · i t) F.lawS μ
  lawE : ∀ i t, HasLaw (e' · i t) F.lawE μ
  independent : Independent μ s e'
  independent_A : IndepFun A (fun ω => allCoeffs (s ω) (e' ω)) μ
  sample : ∀ ω, IsModuleSample q (lift (A ω)) (s ω) (e' ω) (v ω)

variable (P : Prog Empty Empty) (C : ℕ)

/-- Given `γ₀`, `η`, `ω²`, `A` and `u`, the program `P` computes a short list in which `p` is the only member within the
bounds of the family. -/
@[expose] def Family.Singles (F : Family) (x : Numbers) (A : Rows (x.m * x.d) x.n) (u : Rows x.m x.n)
    (p : Pair x.d x.m x.n) : Prop :=
  Computes P C x (A, u) fun y : Answer x.d x.m x.n =>
    ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l ∧ ∀ p', p' ∈ l ∧ Bounded F.Bs F.Be p' ↔ p' = p

/-- For every member with `n ≥ 2^30` and `lg q ≤ n`: this holds for `u = v + χ(v)` and `(s, e' + χ(v))`, except with
probability at most `2^(-n/k')`. -/
@[expose] def Family.Solved (F : Family) (γ₀ η ωsq : ℚ) (k' : ℕ) : Prop :=
  ∀ (x : Numbers) (χ : ZMod x.q → ℤ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e' v : Ω → Rows x.m x.n),
    (x.d, x.m, x.γ₀, x.η, x.ωsq) = (F.d, F.m, γ₀, η, ωsq) → F.Member x.a χ → 2 ^ 30 ≤ x.n → x.q.log2 ≤ x.n →
    F.Drawn μ A s e' v →
      μ.real {ω | ¬F.Singles P C x (lift (A ω)) (v ω + (v ω).map fun c => χ c)
        (s ω, e' ω + (v ω).map fun c => χ c)} ≤ 2 ^ (-(x.n : ℝ) / k')

/-- Section 12.5, before Table 12.1: THEOREM C APPLIES TO THE FAMILIES, `n ≥ 2^30`; numbers `γ₀`, `η`, `ω²` for each of
them. -/
structure FamiliesFrom30 : Prop where
  key512 : (kemKey 2 3).Solved P C (291 / 200) (1 / 64) 1 (2 ^ 16)
  key768 : (kemKey 3 2).Solved P C (137 / 100) (1 / 10) 1 (2 ^ 9)
  key1024 : (kemKey 4 2).Solved P C (1271 / 1000) (1 / 256) 1 (2 ^ 18)
  cipher512 : (kemCipher 2 3 2 (3076 / 3329)).Solved P C (171 / 125) (1 / 80) (193 / 150) (2 ^ 18)
  cipher768 : (kemCipher 3 2 2 (3076 / 3329)).Solved P C (1241 / 1000) (1 / 128) (193 / 100) (2 ^ 19)
  cipher1024 : (kemCipher 4 2 1 (1281 / 3329)).Solved P C (117 / 100) (1 / 200) (1387 / 1000) (2 ^ 19)
  dsa44 : (dsaKey 4 4 2).Solved P C (26 / 25) (1 / 100) (5620369 / 2) (2 ^ 15)
  dsa65 : (dsaKey 6 5 4).Solved P C (26 / 25) (1 / 100) (8430561 / 10) (2 ^ 14)
  dsa87 : (dsaKey 8 7 2).Solved P C (26 / 25) (1 / 100) (5620369 / 2) (2 ^ 14)

/-- For every member with `n ≥ 2^30`, and all `γ₀`, `η`, `σ_s`, `σ_e`, `B₀` that meet (Small ratio) and the
hypotheses of Theorem C on the coefficients; (Large modulus) is not assumed. -/
structure Family.Identified (F : Family) : Prop where
  /-- the last sentence before Table 12.1; the members of the list are solutions (`ListMLWE.answer`) -/
  unique : ∀ a q (χ : ZMod q → ℤ), F.Member a χ → 30 ≤ a → ambiguous F.d F.m (2 ^ a) q F.Bs F.Be ≤ (1 / 2) ^ 2 ^ a
  /-- without rounding: `2^(-n)` and the bound in Theorem C (a) -/
  plain : ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e u : Ω → Rows x.m x.n),
    (x.d, x.m) = (F.d, F.m) → F.Member x.a (0 : ZMod x.q → ℤ) → 2 ^ 30 ≤ x.n → x.LowRate σs σe B₀ →
    F.Drawn μ A s e u → Small μ s e σs σe →
      μ.real {ω | ¬F.Singles P C x (lift (A ω)) (u ω) (s ω, e ω)} ≤
        (1 / 2) ^ x.n + (x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + pZero μ s e σs σe B₀)
  /-- rounded samples: `2^(-n)` and the bound in Theorem C (c) -/
  rounded : ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e' v : Ω → Rows x.m x.n) (χ : ZMod x.q → ℤ),
    (x.d, x.m) = (F.d, F.m) → F.Member x.a χ → 2 ^ 30 ≤ x.n → x.LowRate σs σe B₀ →
    F.Drawn μ A s e' v → Rounded μ A s e' χ σs σe B₀ →
      μ.real {ω | ¬F.Singles P C x (lift (A ω)) (v ω + (v ω).map fun c => χ c) (s ω, e' ω + (v ω).map fun c => χ c)} ≤
        (1 / 2) ^ x.n + (x.bad + 2 * exp (-x.η ^ 2 * (x.k * x.n) / (2 * B₀ ^ 4)) + μ.real {ω | s ω = 0})

/-- The last sentence of Section 12.5, for `n ≥ 2^30`. -/
@[expose] def IdentifiedFrom30 : Prop := ∀ F ∈ families, F.Identified P C

/-- For every `n ≥ 2^30` and every prime `q ≥ 32736 n` with `lg q ≤ n`, `t ≡ A s₁ + s₂` with coefficients in `[0, q)`:
given `A` and `2^13 t₁`, the program `P` computes a short list that contains `(s₁, s₂ - t_l)`, except with probability
at most `2^(-n/k')`. -/
@[expose] def PublicKeysSolved (k l η₁ : ℕ) (ωsq : ℚ) (k' : ℕ) : Prop :=
  ∀ (x : Numbers) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s₁ : Ω → Rows x.d x.n) (s₂ t : Ω → Rows x.m x.n),
    (x.d, x.m, x.γ₀, x.η, x.ωsq) = (l, k, 26 / 25, 1 / 100, ωsq) → x.q.Prime → 32736 * x.n ≤ x.q → 2 ^ 30 ≤ x.n →
    x.q.log2 ≤ x.n → (dsaKey k l η₁).Drawn μ A s₁ s₂ t → (∀ ω i j, 0 ≤ t ω i j ∧ t ω i j < x.q) →
      μ.real {ω | ¬Computes P C x (lift (A ω), (t ω).map fun c => 2 ^ 13 * highPart (c : ZMod x.q))
        fun y : Answer x.d x.m x.n => ∃ l, y = .inl l ∧
          IsListWith x.γ₀ (s₁ ω, s₂ ω - (t ω).map fun c => lowPart (c : ZMod x.q)) l} ≤ 2 ^ (-(x.n : ℝ) / k')

/-- THE PUBLIC KEYS IN THE FAMILIES OF ML-DSA-44, -65 AND -87, `n ≥ 2^30`. -/
@[expose] def PublicKeysFrom30 : Prop :=
  PublicKeysSolved P C 4 4 2 (5620369 / 2) (2 ^ 15) ∧ PublicKeysSolved P C 6 5 4 (8430561 / 10) (2 ^ 14) ∧
    PublicKeysSolved P C 8 7 2 (5620369 / 2) (2 ^ 14)

end KEM

end QL

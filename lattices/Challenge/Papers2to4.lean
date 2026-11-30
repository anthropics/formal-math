/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import PaperDefs
import PaperDetails

/-! The files of `PaperDefs/` and `PaperDetails/` define propositions. This file states that those on
the papers 2, 3 and 4 hold. -/

/-! ## Paper 2, the theorems (`PaperDefs/`) -/

/-- Theorem A: with an oracle for SIS of success probability at least `δ` and `q ≥ C β √(n log n)`, two classical
algorithms succeed with probability at least `1 - 2^(-n)`. (a) In rank `n`, independent lattice vectors such that every
sublattice `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, `ε = (δ / (n m))^C`; they approximate
the filtration by minima within `C β √(n log (n m / δ))`. (b) CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
The time bounds hold for every oracle. -/
theorem QL.P02.theorem_A : _root_.QL.P02.Theorem_A := by sorry

/-- Abstract, second sentence, and the text after Definition 1.2: search SVP, and also SMP, SIVP and SAP, reduce to SIS
with the hypotheses and the factor of Theorem A (a). For CVP see Theorem A (b). -/
theorem QL.P02.abstract_SIS : _root_.QL.P02.Abstract_SIS := by sorry

/-- Theorem B, all in rank `n`: (a) SIVP from Hermite-SVP for a random lattice or its dual, with at most `C n²/δ`
non-adaptive queries; (b) the filtration by minima, and SVP, from a solver for SIVP; (c) the filtration from
Hermite-SVP for a random lattice. Each program is given only the numbers of its part. -/
theorem QL.P02.theorem_B : _root_.QL.P02.Theorem_B := by sorry

/-- Abstract, last paragraph: SIVP within `C √n g` and search SVP within the factor of Theorem B (c) reduce to
Hermite-SVP within `g` on random lattices of rank `n`. -/
theorem QL.P02.abstract_random_lattices : _root_.QL.P02.Abstract_random_lattices := by sorry

/-- Theorem C: given a `δ`-solver or a `δ`-distinguisher for `LWE_(k,m,q,α)` with `α q ≥ 2 √n` and `n ≤ k` as a circuit,
with copies of its quantum advice, a quantum algorithm finds with probability at least `1 - 2^(-n)` independent lattice
vectors such that every sublattice `L' ≠ 0` lies in the span of those of norm at most `(C n / α) η_ε(L')`, where
`ε = (δ / (n m ln (2/α)))^C`; as in Table 2, they approximate the filtration by minima in rank `n` within
`C n √(log (n m ln (2/α) / δ)) / α`. The time is polynomial in `m/δ` and the length of the input. -/
theorem QL.P02.theorem_C : _root_.QL.P02.Theorem_C := by sorry

/-- Abstract, third sentence: search SVP reduces quantumly to search and decision LWE, with the hypotheses, the
probability and the time of Theorem C and its factor for the filtration by minima. -/
theorem QL.P02.abstract_LWE : _root_.QL.P02.Abstract_LWE := by sorry

/-- Corollary 18.2: given a circuit that solves `GapSVP_γ` in rank `m + 1` on the instances of polynomial bit length, a
quantum algorithm approximates the filtration by minima in rank `n` within `O(n √(m log m) γ)`, in time polynomial in
`m` and the length of the input. For `γ ≤ n^c` one can take `m = O_c(n)`, here a multiple of `n`, and the factor is
`O_c(n^(3/2) √(log n) γ)`. The circuit may have advice. -/
theorem QL.P02.corollary_18_2 : _root_.QL.P02.Corollary_18_2 := by sorry

/-- Abstract, last paragraph: for `γ ≤ n^c`, search SVP within `O_c(n^(3/2) √(log n)) γ` reduces quantumly to
`GapSVP_γ` in rank `m + 1 = O_c(n)`. The number `m` and the circuit are given, as in Corollary 18.2. -/
theorem QL.P02.abstract_GapSVP : _root_.QL.P02.Abstract_GapSVP := by sorry

/-- After Definition 1.2: ordered by their norms, vectors that approximate the filtration by minima within `γ` solve
`SMP_γ` and `SIVP_γ`, and the first one solves `SVP_γ`; a shortest one outside a subspace solves `SAP_γ`. -/
theorem QL.P02.statement_minimaFiltrationSolves : _root_.QL.P02.Statement_minimaFiltrationSolves := by sorry

/-- Corollary 9.1 (a), (b) and the last claim, for `q` prime to 3 and `2^(m-1) ≥ 4 m q^n`: the minima of `Λ^⊥(A)`; an
oracle that solves `SVP_γ` on `Λ^⊥(A)` for a uniform `A`, or Hermite-SVP within `γ √m`, is an oracle for SIS with
`β² = ⌊9 γ² m⌋`; if `q ≥ C γ √(m n log n)`, with it the filtration by minima in rank `n` and CVP in rank `n - 1` are
found within `C γ √(m n log (n m γ / δ))`. -/
theorem QL.P02.corollary_9_1ab : _root_.QL.P02.Corollary_9_1ab := by sorry

/-- Corollary 9.1 (c) and the last claim with `δ = 1/2`, for numbers as in (a), (b): a solver for SVP, SIVP, SMP, SAP or
CVP within `γ` in rank `m` yields, with at most `m` queries and in polynomial time, an oracle for SIS with
`β² = ⌊9 γ² m⌋` and success probability at least `1/2`; if `q ≥ C γ √(m n log n)`, with the solver the filtration in
rank `n` and CVP in rank `n - 1` are found within `C γ √(m n log (2 n m γ))`. -/
theorem QL.P02.corollary_9_1c : _root_.QL.P02.Corollary_9_1c := by sorry

/-- After Corollary 9.1, with the parameters of the Overview: for `γ` and `1/δ` polynomial in `n` its hypotheses hold
for some `m = O(n log n)` and `q ≤ poly(n)`, and the factor is `O(γ n log n)`. -/
theorem QL.P02.corollary_9_1_parameters : _root_.QL.P02.Corollary_9_1_parameters := by sorry

/-- Theorem 10.2: Theorem A (a) for module lattices and Module-SIS over `ℤ[x]/(x^N + 1)`, where `N = 2^a` and `q` is a
prime power. -/
theorem QL.P02.theorem_10_2 : _root_.QL.P02.Theorem_10_2 := by sorry

/-- Theorem 11.1: every modulus `q > β`, for an oracle whose solutions have entries of absolute value at most `β_∞`. -/
theorem QL.P02.theorem_11_1 : _root_.QL.P02.Theorem_11_1 := by sorry

/-- Corollary 11.2: the same with an oracle that finds collisions of Ajtai's function, for `q² > m`. -/
theorem QL.P02.corollary_11_2 : _root_.QL.P02.Corollary_11_2 := by sorry

/-- After Corollary 11.2, with the parameters of the Overview: for the least `q ≥ 2` with `q² ≥ 2 ⌈2 n log q⌉` and
`m = ⌈2 n log q⌉` we have `q = Θ(√(n log n))`, every matrix has a collision, and the factor is `O(n log n)` if `1/δ`
is polynomial in `n`. -/
theorem QL.P02.corollary_11_2_parameters : _root_.QL.P02.Corollary_11_2_parameters := by sorry

/-- Proposition 13.5: let `ℒ ∼ 𝒲_n` and let `T` be independent with the Gaussian density of width `2^(-6n)`. Then
`‖T - Id‖ ≤ 2^(-5n)` except with probability `e^(-3^n)`, and `T⁻¹ S⁻¹ ℒ` is within `2^(-4n)` of a lattice that is
Haar-random up to scaling and whose determinant `τ` has the density `ω(τ) / (τ ln 2)`. Here `μ` is the law of
Haar-random lattices, and `point Λ` is the determinant and the class of `Λ`, which a lattice of rank `n` determines. -/
theorem QL.P02.proposition_13_5 : _root_.QL.P02.Proposition_13_5 := by sorry

/-- Corollary 16.4: worst-case SIVP within `C n γ` from SIVP within `γ` on random lattices. -/
theorem QL.P02.corollary_16_4 : _root_.QL.P02.Corollary_16_4 := by sorry

/-- Corollary 16.6: for `δ ≥ 2^(3-n)`, SIVP within `C √n g` from an oracle that succeeds on all perturbed Haar-random
lattices, after at most `C n²/δ` queries, which are bases of bit length polynomial in `n`. -/
theorem QL.P02.corollary_16_6 : _root_.QL.P02.Corollary_16_6 := by sorry

/-- Theorem 17.2: from primal-dual pairs, vectors that approximate the filtration by minima and the smoothing
filtration relative to `ε = (δ/n)^C` (Definition 3.8). -/
theorem QL.P02.theorem_17_2 : _root_.QL.P02.Theorem_17_2 := by sorry

/-- Corollary 17.5: CVP within `C γ⁴ n^(7/2) log n` in rank `n` reduces to SIVP in rank `n + 1`; the five problems
reduce to each other, with the rank raised by at most one and the factor `γ` replaced by `(n γ)^e`. The reductions
succeed with probability `2/3`, as the solvers do. -/
theorem QL.P02.corollary_17_5 : _root_.QL.P02.Corollary_17_5 := by sorry

/-- Theorem 18.1, with the hypotheses and the number `ε` of Theorem C: for `n ≥ C' ln (n m ln (2/α) / δ)` and `s > 0`, a
quantum algorithm finds a basis `U` of a primitive sublattice between `L_(s)` and `L_(C' √n s / α)`, and as many
independent vectors `V` of it of norm at most `(C' n / α) s`. -/
theorem QL.P02.theorem_18_1 : _root_.QL.P02.Theorem_18_1 := by sorry

/-- Proposition 23.1 (a), with the number `ε` of Theorem C and the hypotheses of Theorem 18.1: for `q ≥ 2^(n/2)` and a
`δ`-distinguisher `T` that is given as an oracle, a classical algorithm finds a sublattice as in that theorem, in time
polynomial in `m/δ`, `k + p` and the length of the input. -/
theorem QL.P02.proposition_23_1a : _root_.QL.P02.Proposition_23_1a := by sorry

/-- There is a standard set of gates. -/
theorem QL.standardGatesExist : _root_.QL.StandardGatesExist := by sorry

/-! ## Paper 2, the details (`PaperDetails/`) -/

theorem QL.P02.remark_3_11 : _root_.QL.P02.Remark_3_11 := by sorry
theorem QL.P02.theorem_A_detailed : _root_.QL.P02.Theorem_A_detailed := by sorry
theorem QL.P02.abstract_SIS_detailed : _root_.QL.P02.Abstract_SIS_detailed := by sorry
theorem QL.P02.remark_A : _root_.QL.P02.Remark_A := by sorry
theorem QL.P02.remark_8_6 : _root_.QL.P02.Remark_8_6 := by sorry
theorem QL.P02.corollary_9_1ab_detailed : _root_.QL.P02.Corollary_9_1ab_detailed := by sorry
theorem QL.P02.corollary_9_1c_detailed : _root_.QL.P02.Corollary_9_1c_detailed := by sorry
theorem QL.P02.theorem_10_2_detailed : _root_.QL.P02.Theorem_10_2_detailed := by sorry
theorem QL.P02.theorem_11_1_detailed : _root_.QL.P02.Theorem_11_1_detailed := by sorry
theorem QL.P02.corollary_11_2_detailed : _root_.QL.P02.Corollary_11_2_detailed := by sorry
theorem QL.P02.theorem_4_5 : _root_.QL.P02.Theorem_4_5 := by sorry
theorem QL.P02.corollary_4_6 : _root_.QL.P02.Corollary_4_6 := by sorry
theorem QL.P02.theorem_6_6 : _root_.QL.P02.Theorem_6_6 := by sorry
theorem QL.P02.theorem_8_3 : _root_.QL.P02.Theorem_8_3 := by sorry
theorem QL.P02.theorem_B_detailed : _root_.QL.P02.Theorem_B_detailed := by sorry
theorem QL.P02.remark_B_converse : _root_.QL.P02.Remark_B_converse := by sorry
theorem QL.P02.theorem_B_stateful : _root_.QL.P02.Theorem_B_stateful := by sorry
theorem QL.P02.abstract_random_lattices_detailed : _root_.QL.P02.Abstract_random_lattices_detailed := by sorry
theorem QL.P02.corollary_16_4_detailed : _root_.QL.P02.Corollary_16_4_detailed := by sorry
theorem QL.P02.proposition_16_1 : _root_.QL.P02.Proposition_16_1 := by sorry
theorem QL.P02.corollary_16_6_detailed : _root_.QL.P02.Corollary_16_6_detailed := by sorry
theorem QL.P02.theorem_17_2_detailed : _root_.QL.P02.Theorem_17_2_detailed := by sorry
theorem QL.P02.corollary_17_5_stateful : _root_.QL.P02.Corollary_17_5_stateful := by sorry
theorem QL.P02.remark_14_3 : _root_.QL.P02.Remark_14_3 := by sorry
theorem QL.P02.theorem_14_4 : _root_.QL.P02.Theorem_14_4 := by sorry
theorem QL.P02.theorem_C_detailed : _root_.QL.P02.Theorem_C_detailed := by sorry
theorem QL.P02.abstract_LWE_detailed : _root_.QL.P02.Abstract_LWE_detailed := by sorry
theorem QL.P02.theorem_18_1_detailed : _root_.QL.P02.Theorem_18_1_detailed := by sorry
theorem QL.P02.corollary_18_2_detailed : _root_.QL.P02.Corollary_18_2_detailed := by sorry
theorem QL.P02.abstract_GapSVP_detailed : _root_.QL.P02.Abstract_GapSVP_detailed := by sorry
theorem QL.P02.theorem_19_6 : _root_.QL.P02.Theorem_19_6 := by sorry
theorem QL.P02.proposition_23_1_detailed : _root_.QL.P02.Proposition_23_1_detailed := by sorry
theorem QL.P02.remark_23_2a : _root_.QL.P02.Remark_23_2a := by sorry
theorem QL.P02.remark_23_2b : _root_.QL.P02.Remark_23_2b := by sorry
theorem QL.P02.quantumStep : _root_.QL.P02.QuantumStep := by sorry

/-! ## Paper 3, the theorems (`PaperDefs/`) -/

/-- Theorem A. From a distinguisher `D` with advantage `δ` for Gaussian noise of width `τ` modulo `L = B ℤⁿ`, a quantum
algorithm finds a nonzero vector of `L*` of norm at most `C √n ln(2n/δ) / τ` with probability `1/2`, with at most
`C n⁷ δ⁻¹ ln³(2n/δ)` coherent calls, in time linear in `1/δ` and, up to a power of `log |D|`, in the size of `D`. The
bounds for the calls and the time hold for every distinguisher (`finds 0`). -/
theorem QL.P03.theorem_A : _root_.QL.P03.Theorem_A := by sorry

/-- The converse of Theorem A (abstract, Section 5.1). From `B`, a nonzero `d ∈ L*` and `p` in unary, a distinguisher
is computed in polynomial time. Its advantage at every width `τ` is `exp(-π τ² ‖d‖²) / 2` up to the rounding error
`(π ‖Bᵀ d‖₁ + 4) 2^(-p)`; it is inverse polynomial if `‖d‖ ≤ c √(ln n) / τ` and `p` is large enough. -/
theorem QL.P03.abstract_converse : _root_.QL.P03.Abstract_converse := by sorry

/-- The second result of the abstract, as Remark 12.3 states it. With Regev's parameters (`q` prime in `[n², 2n²]`,
`m = ⌈(1 + t)(n + 1) log q⌉`, `α = 1/(√n ⌈log n⌉²)`) and for large `n`, from a circuit that breaks the cryptosystem with
advantage `n^(-c)` a quantum program solves CVP in rank `n - 1` within `O(n^(3/2) ln⁴ n)`, with probability
`1 - 2^(-n)` and in polynomial time. It is also given `n`, `m`, `q` and, in unary, `c`. -/
theorem QL.P03.abstract_Regev : _root_.QL.P03.Abstract_Regev := by sorry

/-- Theorem B. From a `δ`-solver or a `δ`-distinguisher for LWE with a modulus `q = 2^l`, a quantum algorithm solves
SIVP in rank `n` within `C n^(5/4) √ℓ α^(-1/2)`, if `α q ≥ Q` and `n ≤ ξ (k l / log (Q/α) - C √n)`, where
`ℓ = ln (n m/δ)` and `Q = C n^(5/2) √(ℓ ln n)`. It makes at most `(n m/δ)^C` coherent calls. -/
theorem QL.P03.theorem_B : _root_.QL.P03.Theorem_B := by sorry

/-- Theorem C. A classical polynomial-time algorithm is given `N` samples of LWE, truncated to `p ≥ log (C N/α)` digits,
and a solution `z` of `SIVP_γ` for `Λ^⊥(A)` whose law `Z A`, given the samples, depends on `A` only. It finds every
secret `s` except with probability `ε + 2^(-N/8)`, if `1/α ≥ C γ √(N ln (N/ε)) q^(k/N)`, `N ≥ C`, `k ≤ 3N/4`,
`q^(k/N) ≥ C √N` and `log q ≤ 2^N`. -/
theorem QL.P03.theorem_C : _root_.QL.P03.Theorem_C := by sorry

/-- Theorem 20.1, the equivalence of the title. Let `q = 2^l`, `log (1/α) ≥ C log k` and
`log (1/α) + C log k ≤ l ≤ k^K`. In all ranks `n` between `N_*/K` and `K N_*`: (a) SIVP within `2^((1+ε) ϑ n)` from a
`δ`-solver or a `δ`-distinguisher for LWE with `m ≤ k^K` samples, `δ ≥ k^(-K)`; (b) a solver for LWE with `⌈N_*⌉`
samples from a solver for SIVP within `2^((1-ε) ϑ n)`; (c) a solver for LWE with parameters `(k', q', α')`,
`ϑ' ≥ (1+ε) ϑ`, and some number `m' ≤ 5 K N_*` of samples from a circuit as in (a). With `K + 1` for `K` and
`m = ⌈N_*⌉`, (a) and (b) concern the same problem (for `N_* ≤ m ≤ k^(K+1)`: `Equivalence_of_LWE_and_SIVP` in
`PaperDetails/P03`). `C₀` is the constant in the number of digits. Each algorithm calls the circuit at most `k^C` times
and runs in time polynomial in `k`, the bit lengths and the size of the circuit; in (b) the circuit need only be correct
on instances of bit length at most `k^C`. -/
theorem QL.P03.theorem_20_1 : _root_.QL.P03.Theorem_20_1 := by sorry

/-- Corollary 18.9. From a solver for `SVP_γ` in rank `n + 1` on instances of bit length at most `b`, a quantum
algorithm solves SIVP within `C n √γ` in rank `n`. It makes at most `C n²` calls and a number of further steps that is
polynomial in the bit lengths of the basis and of `γ`. As in Fact 2.2, these steps touch only the `b` input and `C b³`
output qubits that are read, to which the registers of `V` are cut. -/
theorem QL.P03.corollary_18_9 : _root_.QL.P03.Corollary_18_9 := by sorry

/-- The last result of the abstract. A polynomial-time black-box reduction to a rank of at most `n + d`, for `n ≥ n₀`
and all rational `γ ∈ [n^c, 2^n]`, from SVP within `n^a γ^θ` to `SIVP_γ` with `θ < 2`, or from SIVP within `n^a γ^θ` to
`SVP_γ` with `θ < 1/2`, gives quasi-polynomial quantum time for SVP within polynomial factors, and also for SIVP, as in
Theorem 21.2. The solver takes instances of the ranks in a set `R(n, γ)`: one rank, or all ranks up to `n + d`. -/
theorem QL.P03.abstract_exponents : _root_.QL.P03.Abstract_exponents := by sorry

/-- Theorem 5.1, parts (a), (b), (c). The integer `κ(n, δ) = O(ln(2n/δ))` is computed in polynomial time from `n` in
unary and `δ`. Except with probability `ε`, the first program `P₁` returns a short dual vector, or a sublattice with a
matrix as in (b) and a bit string with which the second program `P₂` decodes as in (c); `H` computes `h` from this
string. Both run the distinguisher at most `u^C` times, where `u` is the sum of `n`, `⌈1/δ⌉` and the number of binary
digits of `⌈1/ε⌉`, for every distinguisher; `P₂` on every string that `P₁` can return. `P₁` is told `u`, and `P₂` is
told `u + p`; both run in time polynomial in this number and the bit length of their input. A run costs the words of
the query and of the answer. The law of the answer on the grid point `y` is `a y`; for a circuit `D`, `a` is
`circuitAnswer D (digits p)`. -/
theorem QL.P03.theorem_5_1 : _root_.QL.P03.Theorem_5_1 := by sorry

/-- Corollary 5.2. From a distinguisher for LWE with the fixed matrix `A`, a quantum algorithm finds `x ≠ 0` with
`Aᵀ x ≡ 0 mod q` and `‖x‖ ≤ C √m ln(2m/δ) / α` with probability `1/2`, with at most `C m⁷ δ⁻¹ ln³(2m/δ)` coherent
calls. The time is as in Theorem A. -/
theorem QL.P03.corollary_5_2 : _root_.QL.P03.Corollary_5_2 := by sorry

/-- Corollary 12.1. From a distinguisher for decision LWE (a) or for encryptions in Regev's cryptosystem (b), quantum
programs approximate the filtration by minima in rank `n` and solve CVP in rank `n - 1` within
`γ = C √(n m log (n m/(α δ))) log (m/δ) / α`, with probability `1 - 2^(-n)` and in time polynomial in the bit length of
the input, the size of the circuit, `m`, `1/δ` and `1/α`. A shortest of the vectors that approximate the filtration
solves SVP (`Corollary_12_1_for_SVP` in `PaperDetails/P03`). -/
theorem QL.P03.corollary_12_1 : _root_.QL.P03.Corollary_12_1 := by sorry

/-- Proposition 13.1. For `n ≥ 6` there are a lattice `L ⊂ ℝⁿ` with a basis `b`, a width `τ` and an acceptance function
on `ℝⁿ/L` (Borel, with values in `[0, 1]`, periodic) with advantage at least `0.72` at width `τ`, such that all nonzero
vectors of `L*` have norm at least `0.07 √n / τ`. -/
theorem QL.P03.proposition_13_1 : _root_.QL.P03.Proposition_13_1 := by sorry

/-- Proposition 16.5. From a solver or a distinguisher for LWE with `q = 2^l`, a quantum algorithm approximates the
filtration by minima within `C n^(3/2) ℓ / α`, if `α q ≥ C n √ℓ` and `n log (C n √ℓ/α) ≤ k l`, where
`ℓ = ln (n m/δ)`. It makes at most `(n m/δ)^C` coherent calls. For search SVP within the same factor, as Section 14.1
presents the result, see `Proposition_16_5_detailed` in `PaperDetails/P03`. -/
theorem QL.P03.proposition_16_5 : _root_.QL.P03.Proposition_16_5 := by sorry

/-- The sentence of the Overview on moduli that are not powers of two, which is the last claim of Remark 18.7. Theorem B
holds for all moduli `q`, with `log (q/n)` in place of `l` and `α q ≥ n Q` in place of `α q ≥ Q`. -/
theorem QL.P03.overview_moduli : _root_.QL.P03.Overview_moduli := by sorry

/-- Corollary 18.10. Let `V` solve SIS with the norm bound `β` with probability `δ`, and let `α ∈ [1/(5β), 1/(4β)]`. (a)
A distinguisher for LWE with advantage `δ/C₀`, which reads `⌈log (25 m/α)⌉` digits and has one output bit, is computed
from `V` in polynomial time (`m` in unary). (b) Under the hypotheses of Theorem B with `δ/C₀` in place of `δ`, a quantum
algorithm solves SIVP within `C n^(5/4) √(β ln (n m/δ))`, with the same `C` as in these hypotheses. -/
theorem QL.P03.corollary_18_10 : _root_.QL.P03.Corollary_18_10 := by sorry

/-- Corollary 19.4. In rank `N = ⌈N_*⌉`, a classical polynomial-time program that runs a solver `𝒪` for `SIVP_γ`,
`γ = α^(-1/2) / (C √(N ln N))`, at most three times, each time on a basis of a lattice of rank `N`, is a `1/2`-solver
for `LWE_(k,N,q,α)`, in the printed range of the parameters and for `p ≥ log (C N/α)` digits; `W x` is the law of its
output on the samples `x`. With the algorithm of Theorem C: `Corollary_19_4_detailed` in `PaperDetails/P03`. -/
theorem QL.P03.corollary_19_4 : _root_.QL.P03.Corollary_19_4 := by sorry

/-- Proposition 20.4. From a solver for SIVP within `2^f` in rank `N`, a quantum algorithm, given an integer
`f₀ ∈ [f, f + 2]`, solves SIVP within `2^((1+ε) f n/N)` in all ranks `r ≤ n`, with probability `1 - 2^(-r)` as in
Definition 20.2; calls and time are as in Theorem 20.1, with `N` for `k`. -/
theorem QL.P03.proposition_20_4 : _root_.QL.P03.Proposition_20_4 := by sorry

/-- Theorem 21.2. A reduction linear in the number of gates from SIVP to SIVP that changes the rank `n` by at most the
factor `c` and lowers the ratio `(log γ)/n` by the factor `1 - ε`, up to a factor `poly(n)` in `γ`, for all parameters
in the range of `ImprovesSIVP`, gives quasi-polynomial quantum time for SIVP and SVP within polynomial factors. -/
theorem QL.P03.theorem_21_2 : _root_.QL.P03.Theorem_21_2 := by sorry

/-- Corollary 21.3, for `n ≥ n₀` and `γ = 2^f` with `c log n ≤ f ≤ K n`. A reduction linear in the number of gates (a)
from SVP within `n^c γ^θ` to `SIVP_γ` or `GapSVP_γ`, `θ K < 2`, or (b) from SIVP within `n^c γ^θ` to `SVP_γ`,
`2 θ K < 1`, in a rank of at most `K n + c`, gives one as in Theorem 21.2, and so the conclusion of that theorem. The
given solver takes instances of the ranks in a set `R(n, f)`: one rank, or all ranks up to `K n + c`; for GapSVP every
`(B, d)` with `d > 0` is an instance. A reduction from `SVP_γ` to `SIVP_γ` or `GapSVP_γ` in the same rank, the second
question of the Overview, has `θ = K = 1` (`Reduction_in_the_same_rank` in `PaperDetails/P03`). -/
theorem QL.P03.corollary_21_3 : _root_.QL.P03.Corollary_21_3 := by sorry

/-! ## Paper 3, the details (`PaperDetails/`) -/

theorem QL.P03.theorem_A_detailed : _root_.QL.P03.Theorem_A_detailed := by sorry
theorem QL.P03.theorem_A_amplified : _root_.QL.P03.Theorem_A_amplified := by sorry
theorem QL.P03.theorem_A_unknown_advantage : _root_.QL.P03.Theorem_A_unknown_advantage := by sorry
theorem QL.P03.elliptical_noise : _root_.QL.P03.Elliptical_noise := by sorry
theorem QL.P03.abstract_converse_detailed : _root_.QL.P03.Abstract_converse_detailed := by sorry
theorem QL.P03.theorem_5_1_detailed : _root_.QL.P03.Theorem_5_1_detailed := by sorry
theorem QL.P03.corollary_5_2_detailed : _root_.QL.P03.Corollary_5_2_detailed := by sorry
theorem QL.P03.abstract_Regev_detailed : _root_.QL.P03.Abstract_Regev_detailed := by sorry
theorem QL.P03.corollary_12_1_for_SVP : _root_.QL.P03.Corollary_12_1_for_SVP := by sorry
theorem QL.P03.corollary_12_1_polynomial_factors : _root_.QL.P03.Corollary_12_1_polynomial_factors := by sorry
theorem QL.P03.remark_12_2 : _root_.QL.P03.Remark_12_2 := by sorry
theorem QL.P03.theorem_7_3 : _root_.QL.P03.Theorem_7_3 := by sorry
theorem QL.P03.theorem_10_3 : _root_.QL.P03.Theorem_10_3 := by sorry
theorem QL.P03.remark_10_5 : _root_.QL.P03.Remark_10_5 := by sorry
theorem QL.P03.proposition_13_1_detailed : _root_.QL.P03.Proposition_13_1_detailed := by sorry
theorem QL.P03.proposition_13_3 : _root_.QL.P03.Proposition_13_3 := by sorry
theorem QL.P03.proposition_13_2a : _root_.QL.P03.Proposition_13_2a := by sorry
theorem QL.P03.proposition_13_2b : _root_.QL.P03.Proposition_13_2b := by sorry
theorem QL.P03.theorem_B_detailed : _root_.QL.P03.Theorem_B_detailed := by sorry
theorem QL.P03.theorem_B_asymptotic : _root_.QL.P03.Theorem_B_asymptotic := by sorry
theorem QL.P03.theorem_16_3 : _root_.QL.P03.Theorem_16_3 := by sorry
theorem QL.P03.proposition_16_5_detailed : _root_.QL.P03.Proposition_16_5_detailed := by sorry
theorem QL.P03.theorem_18_6 : _root_.QL.P03.Theorem_18_6 := by sorry
theorem QL.P03.corollary_18_9_detailed : _root_.QL.P03.Corollary_18_9_detailed := by sorry
theorem QL.P03.corollary_18_10_detailed : _root_.QL.P03.Corollary_18_10_detailed := by sorry
theorem QL.P03.theorem_C_detailed : _root_.QL.P03.Theorem_C_detailed := by sorry
theorem QL.P03.corollary_19_4_detailed : _root_.QL.P03.Corollary_19_4_detailed := by sorry
theorem QL.P03.theorem_20_1_detailed : _root_.QL.P03.Theorem_20_1_detailed := by sorry
theorem QL.P03.proposition_20_4_detailed : _root_.QL.P03.Proposition_20_4_detailed := by sorry
theorem QL.P03.equivalence_of_LWE_and_SIVP : _root_.QL.P03.Equivalence_of_LWE_and_SIVP := by sorry
theorem QL.P03.corollary_21_3_detailed : _root_.QL.P03.Corollary_21_3_detailed := by sorry
theorem QL.P03.abstract_exponents_detailed : _root_.QL.P03.Abstract_exponents_detailed := by sorry
theorem QL.P03.reduction_in_the_same_rank : _root_.QL.P03.Reduction_in_the_same_rank := by sorry
theorem QL.P03.abstract_exponents_linearInGates : _root_.QL.P03.Abstract_exponents_linearInGates := by sorry
theorem QL.P03.factor_cannot_be_lowered : _root_.QL.P03.Factor_cannot_be_lowered := by sorry

/-! ## Paper 4, the theorems (`PaperDefs/`) -/

/-- Theorem 1.2: for `k, m, p, 1/α ≤ n^c` and `α q ≥ 2^(n/2)`, with a test of advantage `1/p` on `LWE_(kn, m, q, α)` as
oracle, `λ₁(L) ≤ d` or `λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` is decided in time polynomial in `n ⌈log₂ n⌉^k` and the length
of the input. -/
theorem QL.P04.theorem_1_2 : _root_.QL.P04.Theorem_1_2 := by sorry

/-- Theorem 1.3, likewise: `nd_min(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided in time polynomial in
`n^k` and the length of the input. -/
theorem QL.P04.theorem_1_3 : _root_.QL.P04.Theorem_1_3 := by sorry

/-- Corollary 1.4 (a), with the sentence on decryption errors after it: a polynomial-time adversary against Regev's
scheme with modulus `2^n` in dimension `kn`, for constant `k`, with advantage `n^(-c)` for infinitely many `n` gives a
polynomial-time algorithm for GapSVP within `C n^(1 + 1/k) (ln n)^(1 + 2/k)` in almost all of these ranks. -/
theorem QL.P04.corollary_1_4a : _root_.QL.P04.Corollary_1_4a := by sorry

/-- Corollary 1.4 (b), likewise: `k` is the largest integer with `⌈log₂ n⌉^k ≤ n^c₀`, so `k = Θ(ln n / ln ln n)`, and
the factor is `C n (ln n)^(3/2 + 1/c₀)`. -/
theorem QL.P04.corollary_1_4b : _root_.QL.P04.Corollary_1_4b := by sorry

/-- Corollary 8.3: let `k` be as in Corollary 1.4 (b), `n' = (kn + 3) n`, `n^(-c) ≤ β < 1`, `2 √(n n')/β ≤ q' ≤ 2^n` and
`m' ≤ n^c'`, computed from `n` in polynomial time. With a test of advantage `n^(-c')` on `LWE_(n', m', q', β)` as
oracle, a polynomial-time algorithm solves GapSVP within `C n (ln n)^(3/2 + (1 + c)/c₀)` for large `n`. -/
theorem QL.P04.corollary_8_3 : _root_.QL.P04.Corollary_8_3 := by sorry

/-- The statement on polynomial moduli in the abstract and in Section 1.1: Corollary 8.3, with the same meaning of `c`
and `c'`, in a dimension `Θ(n² ln n / ln ln n)` and with the factor `n (ln n)^(3/2 + δ)`. The dimension is that of
Corollary 8.3 for any integer `c₀ > (1 + c)/δ`, as the sentence after its proof says. -/
theorem QL.P04.abstract_polynomialModuli : _root_.QL.P04.Abstract_polynomialModuli := by sorry

/-- Section 1.1 on the second reduction, for the numbers, the time and the probability `2/3` of Theorem 1.2:
`λ₁(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided. -/
theorem QL.P04.statement_secondReduction : _root_.QL.P04.Statement_secondReduction := by sorry

/-- Corollary 8.4: for `0 < ε ≤ 1/2`, `η_ε(L') ≤ s` or `η_ε(L') > 2 γ (10 (ln n + 2) + √(ln(1/ε))) s` is decided. The
factor `γ` and the time have the form of Theorem 1.3; one algorithm serves all `ε`. -/
theorem QL.P04.corollary_8_4 : _root_.QL.P04.Corollary_8_4 := by sorry

/-! ## Paper 4, the details (`PaperDetails/`) -/

theorem QL.P04.theorem_1_2_detailed : _root_.QL.P04.Theorem_1_2_detailed := by sorry
theorem QL.P04.theorem_1_3_detailed : _root_.QL.P04.Theorem_1_3_detailed := by sorry
theorem QL.P04.statement_secondReduction_detailed : _root_.QL.P04.Statement_secondReduction_detailed := by sorry
theorem QL.P04.statement_toldNumber : _root_.QL.P04.Statement_toldNumber := by sorry
theorem QL.P04.theorem_1_2_sharper : _root_.QL.P04.Theorem_1_2_sharper := by sorry
theorem QL.P04.theorem_1_3_sharper : _root_.QL.P04.Theorem_1_3_sharper := by sorry
theorem QL.P04.theorem_1_2_general : _root_.QL.P04.Theorem_1_2_general := by sorry
theorem QL.P04.theorem_1_3_general : _root_.QL.P04.Theorem_1_3_general := by sorry
theorem QL.P04.theorem_6_3 : _root_.QL.P04.Theorem_6_3 := by sorry
theorem QL.P04.theorem_7_15 : _root_.QL.P04.Theorem_7_15 := by sorry
theorem QL.P04.theorem_7_15_densest : _root_.QL.P04.Theorem_7_15_densest := by sorry
theorem QL.P04.proposition_A_1_first : _root_.QL.P04.Proposition_A_1_first := by sorry
theorem QL.P04.proposition_A_1_second : _root_.QL.P04.Proposition_A_1_second := by sorry
theorem QL.P04.corollary_8_4_detailed : _root_.QL.P04.Corollary_8_4_detailed := by sorry
theorem QL.P04.corollary_1_4b_sharper : _root_.QL.P04.Corollary_1_4b_sharper := by sorry
theorem QL.P04.choicesExist : _root_.QL.P04.ChoicesExist := by sorry

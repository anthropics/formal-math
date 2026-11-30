/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import PaperDefs
import PaperDetails

/-! The files of `PaperDefs/` and `PaperDetails/` define propositions. This file states that those on
paper 1 hold. -/

/-! ## Paper 1, the theorems (`PaperDefs/`) -/

/-- Theorem 1.1: an orthonormal basis of a lattice isometric to `ℤ^m`, by a Las Vegas quantum program. -/
theorem QL.P01.theorem_1_1 : _root_.QL.P01.Theorem_1_1 := by sorry

/-- Theorem 1.4 (a): a full-rank set in the dual lattice, of norm at most `12 m`, by a Las Vegas quantum program. -/
theorem QL.P01.theorem_1_4a : _root_.QL.P01.Theorem_1_4a := by sorry

/-- Theorem 1.4 (b): given such vectors, the lattice point at distance less than `1/2` from `t`, if there is one; the
other output is `none`. The number of qubits is bounded like that of the steps. -/
theorem QL.P01.theorem_1_4b : _root_.QL.P01.Theorem_1_4b := by sorry

/-- Theorem 1.4 (c): given such vectors, a sample of the discrete Gaussian on the dual lattice. -/
theorem QL.P01.theorem_1_4c : _root_.QL.P01.Theorem_1_4c := by sorry

/-- Theorem 1.4 (d): given such vectors, the indecomposable unimodular summands. -/
theorem QL.P01.theorem_1_4d : _root_.QL.P01.Theorem_1_4d := by sorry

/-- Corollary 1.5, the Gaussian sampler: the Las Vegas program `A₀` computes an advice string from the Gram matrix
alone; given it, `A₁` samples as in Theorem 1.4 (c), in a time that does not count it. -/
theorem QL.P01.corollary_1_5 : _root_.QL.P01.Corollary_1_5 := by sorry

/-- Remark 1.6 (b), first clause: for a scalar `Σ = s²` a condition on the width is a lower bound for `s`. (Width) is
the case `a = 4 ln(8/ε)`, `w = √(2π)`; the conditions of Parts 4 and 5 have the same form. So the least width is of
the order of `√m + √ln(1/ε)`. -/
theorem QL.P01.remark_1_6b : _root_.QL.P01.Remark_1_6b := by sorry

/-- Theorem A: computation and certification of the canonical filtration, given a sampling oracle. -/
theorem QL.P01.theorem_A : _root_.QL.P01.Theorem_A := by sorry

/-- For `c ≥ 5` there are Gaussian sampling oracles (proof of Corollary 24.8). -/
theorem QL.P01.gaussianOraclesExist : _root_.QL.P01.GaussianOraclesExist := by sorry

/-- Corollary 9.9: a quantum program computes the canonical filtration and a certificate with zero error, within
`2^(C ln² m_*) β^C` steps and qubits; the polynomial-time program `verify` accepts no other chain. -/
theorem QL.P01.corollary_9_9 : _root_.QL.P01.Corollary_9_9 := by sorry

/-- Corollary 24.8. The canonical filtration of every module lattice, its terms given by any generators, has a string of
at most `(2kn)^(C k²) β^C` bits that the program `verify` of Theorem A accepts. -/
theorem QL.P01.corollary_24_8 : _root_.QL.P01.Corollary_24_8 := by sorry

/-- Corollary 24.9. For module lattices of rank at most `k₀`, the set of the semistable ones is in NP ∩ coNP, and so is
the set of triples `(Λ, j, λ²)` with `1 ≤ j ≤ r`, `λ² > 0` and `nd_j(Λ) ≤ λ`. -/
theorem QL.P01.corollary_24_9 : _root_.QL.P01.Corollary_24_9 := by sorry

/-- Theorem B (a): list decoding up to the distance `nd_min(Λ)/γ`. The output is `ϱ²` and the list of all `x ∈ Λ` with
`‖t - x‖ ≤ ϱ`. -/
theorem QL.P01.theorem_Ba : _root_.QL.P01.Theorem_Ba := by sorry

/-- Theorem B (b): approximate SIVP. -/
theorem QL.P01.theorem_Bb : _root_.QL.P01.Theorem_Bb := by sorry

/-- Theorem B (c): approximate CVP. The output is the point `y` and the number `L²`. -/
theorem QL.P01.theorem_Bc : _root_.QL.P01.Theorem_Bc := by sorry

/-- Theorem B (d): Gaussian samples. -/
theorem QL.P01.theorem_Bd : _root_.QL.P01.Theorem_Bd := by sorry

/-- Theorem 9.1: one quantum program solves search Module-LWE with short secret. It is given `q`, `A` and `A s + e` in
`κ` words, so `β = 64 κ`. The bounds for the steps and for «failure» hold on every input. Under the two inequalities,
every output other than «failure» is `p = (s, e)`, except with the printed probability over `A`, `s`, `e`. -/
theorem QL.P01.theorem_9_1 : _root_.QL.P01.Theorem_9_1 := by sorry

/-- Theorem C, the assertions on the program: one quantum program `P` decodes Module-LWE with zero error within
`2^(C ln² m_*) β^C` steps (`Numbers.Computes`). The radius `ϱ` depends on `d`, `m`, `q`, `ω`, `γ₀`, `η` only. On every
instance, whatever the modulus (the text after the theorem), `P` returns the list of all solutions of norm at most `ϱ`,
or generators `(x, y)`, `y ≡ A x`, of a sublattice `W ≠ 0` of `Λ_A^ω` with `nd W ≤ γ₀ ϱ`. Under (Large modulus) and
(Small ratio), `P` returns a list of at most `(1 + 2/v_J)^(J-1)` members with the solution, for `γ₀ > 2` the
solution alone, except with the printed probability: (a) on random instances; (b) on the matrix `A' = -A A₁⁻¹` and the
vector `u' = u + A' u₁` that come from samples `u₁ = A₁ s₀ + s`, `u = A s₀ + e`, conditionally on an invertible `A₁`,
where the secret `s₀` may depend on the other choices; (c) on rounded samples, where for `v = A s + e'` the error is
`e' + χ(v)` and the sample is `v + χ(v)`. -/
theorem QL.P01.theorem_C : _root_.QL.P01.Theorem_C := by sorry

/-- Theorem C (b), the assertions on `A₁`: if it is invertible, then `s₀ = A₁⁻¹ (u₁ - s)`; a uniform `A₁` is invertible
with probability at least `1/2` for an odd prime `q`, and at least `1/(8 ln^(1/2) 2q)` for every `q ≥ 2`. -/
theorem QL.P01.theorem_C_invertible : _root_.QL.P01.Theorem_C_invertible := by sorry

/-- Theorem D (a). For `1 ≤ d < k`, `q ≥ 2` and every matrix `A` over `R/q`, a quantum algorithm computes with zero
error a vector `y ≠ 0` of `R^k` with `A y = 0` modulo `q`, `‖y‖ ≤ Φ_(kn) q^(d/k)` and `‖y‖_∞ ≤ Φ^∞_(kn) q^(d/k)`.
(On coefficient vectors this is the problem `ModuleSIS` of paper 2.) -/
theorem QL.P01.theorem_Da : _root_.QL.P01.Theorem_Da := by sorry

/-- Theorem D (b): the densest rank-one submodule in rank two. -/
theorem QL.P01.theorem_Db : _root_.QL.P01.Theorem_Db := by sorry

/-- The text after Theorem D, on NTRU lattices. Let `L` be the saturated rank-one submodule of `M_h` that contains
`(f, g) ≠ 0` (a secret key, for instance), and `nd L < √q`. The program of Theorem D (b) returns `L` on every module
lattice `Λ` that writes `M_h`, up to an isometry `φ`; and a quantum program that is given `q` and `h` computes
generators of `L` with zero error. -/
theorem QL.P01.theorem_D_NTRU : _root_.QL.P01.Theorem_D_NTRU := by sorry

/-- Abstract: the canonical filtration, and SIVP and CVP within factors `O(k n)`. -/
theorem QL.P01.abstract_smallRanks : _root_.QL.P01.Abstract_smallRanks := by sorry

/-- Abstract: for all large `n`, Mod-GIVP with the factor `γ = √(8 N d) f(n) / α` of Proposition 13.5, for
every noise rate `α` at which `n^e` samples determine the secret with probability `n^(-e')`. -/
theorem QL.P01.abstract_allNoiseRates : _root_.QL.P01.Abstract_allNoiseRates := by sorry

/-- Abstract: in rank two, the densest rank-one submodule `L`, if it is denser than the lattice, as the middle term of a
chain. In an NTRU lattice `M_h` with a key of norm below `√q`, the submodule `L` of the key is the middle term of the
canonical filtration, and `nd L < √q = nd M_h`; so the program of `Theorem_D_NTRU` computes it. -/
theorem QL.P01.abstract_densestSubmodule : _root_.QL.P01.Abstract_densestSubmodule := by sorry

/-- Abstract, Module-LWE: for all large `n`, rank `d` and `d` samples, independent coefficients in
`[-σ, σ]`, `σ ≥ 1`, and primes `q` with `K d σ² n ≤ q ≤ 2^n`, the output is `p = (s, e)` or «failure», except with
probability `exp(-n/20)` over the instance. -/
theorem QL.P01.abstract_moduleLWE : _root_.QL.P01.Abstract_moduleLWE := by sorry

/-- Abstract, Module-SIS: a solution within a factor `O(√(k n))` of the bound `√(k n) q^(d/k)` in
Minkowski's first theorem, for all moduli `q ≥ 2`. -/
theorem QL.P01.abstract_moduleSIS : _root_.QL.P01.Abstract_moduleSIS := by sorry

/-- Theorem 10.1. Every Euclidean lattice `X` has exactly one chain of primitive sublattices with semistable quotients
of increasing normalized determinants. Isometries of `X` preserve its terms. The chain is the canonical filtration. For
a module lattice of rank `k`, the terms are submodules and `s ≤ k`. -/
theorem QL.P01.theorem_10_1 : _root_.QL.P01.Theorem_10_1 := by sorry

/-- Corollary 11.4 (c), for a Euclidean lattice `X` of rank `r ≥ 1`: `nd_j ≤ λ_j`, `λ_1 ≤ √r nd_1` and
`(2/3) nd_r ≤ η_(1/2)`. -/
theorem QL.P01.corollary_11_4c : _root_.QL.P01.Corollary_11_4c := by sorry

/-- There is a filtration oracle; the two statements below hold for every such oracle. -/
theorem QL.P01.exists_filtrationOracle : _root_.QL.P01.FiltrationOraclesExist := by sorry

/-- The existence form of Theorem 11.14, which `PaperDetails` states of Construction 11.13: list decoding reduces to
the canonical filtration. Given `(Λ, t, ϱ², J)` in `β` bits, a deterministic program with a filtration oracle returns
the list of all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`, or a sublattice `W ≠ 0` with `nd(W) ≤ v_J ϱ`; if `v_J ϱ < nd_min(Λ)`, it
returns the list, which has at most `(1 + 2/v_J)^(J-1)` members. It takes at most `2^((J+1)²) β^C` steps and asks at
most one query of each ring degree, of rank `k + 1` or at most `2J - 1`. -/
theorem QL.P01.statement_listDecoding : _root_.QL.P01.Statement_listDecoding := by sorry

/-- Corollary 12.2: Module-LWE reduces to the canonical filtration. Given `(q, A, u, ω², J, ϱ²)`, a deterministic
program with a filtration oracle returns the list of all solutions `(s, e)` with `‖(ω s, e)‖ ≤ ϱ`, or generators of a
sublattice `W ≠ 0` of `Λ_A^ω = {(ω x, y) : y ≡ A x}` with `nd(W) ≤ v_J ϱ`. The steps and the queries are bounded as in
Theorem 11.14, for `k = d + m`. -/
theorem QL.P01.corollary_12_2 : _root_.QL.P01.Corollary_12_2 := by sorry

/-- Proposition 13.5 (a), for `Λ` of rank `d = Λ.k` and `N = n d = Λ.r ≥ 9`; `F` is the value `f(n)`, and
`γ = √(8 N d) f(n) / α`. If `α ≤ f(n)/√n`, then `γ ≥ √8 N ≥ (3/2) Φ_N`, and a quantum program solves Mod-GIVP within the
steps of Theorem B (b): it computes `N` linearly independent vectors of norm at most `γ η_ε(Λ)`. Here `ε` is any number
in `(0, 1/2]`; the other printed hypotheses on `f`, `α` and `q` are not needed. -/
theorem QL.P01.proposition_13_5a : _root_.QL.P01.Proposition_13_5a := by sorry

/-- Proposition 13.5 (b). If `α > f(n)/√n`, the spherical Gaussian of width `α` is within negligible statistical
distance of the uniform distribution on `K_ℝ / R^∨`, and no algorithm solves M-SLWE from `n^e` samples with probability
`n^(-c)`. -/
theorem QL.P01.proposition_13_5b : _root_.QL.P01.Proposition_13_5b := by sorry

/-- Theorem 14.1. One classical program with a sampling oracle is given a lattice `U` of rank `δ ≥ 2` over `𝓞_N` whose
metric is defined over `E_N`, and `0 < η ≤ 1`, in `β` bits; let `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`
(`rankBound`). For every sampling oracle, every execution that ends returns (`Approximates`) (a) a chain `𝒲` of
terms of the canonical filtration that contains every term at which the slope falls by more than `3η/8`, (b) a
certificate that `p_U ≤ p_𝒲 + 3η/16` (which says that `0` and `U` belong to `𝒲`), and (c) an integral form on `U` that
is nearly a multiple of the metric. (d) The calls have rank at most `m_*` and at most `(m_* β)^C` bits. (e) The
program takes at most `2^(C log² 2N) (m_* β)^C` steps on average if the oracle is Gaussian. The constant `C` may depend
on the constant `c` of the oracle. -/
theorem QL.P01.theorem_14_1 : _root_.QL.P01.Theorem_14_1 := by sorry

/-- Theorem 25.1 (a). For a lattice `U` of rank `δ` over any number field, a shape `ν ≠ 0` and a chain `W` for `ν`:
`∑ a_g deg W_g ≤ μ_max(L_ν(U)) ≤ p_U(ν) + (ln 𝖽(ν)) / 2`. The metrics stand at all complex embeddings; a totally real
field with real forms is the case of real entries (over the real places: `Theorem_25_1a_detailed` in `PaperDetails`). -/
theorem QL.P01.theorem_25_1a : _root_.QL.P01.Theorem_25_1a := by sorry

/-- Theorem 25.1 (b). Over `E_N`, `N = 2^k`, the minimum `t` of `ln ‖φ‖_T` over the integral forms `φ` on `L_ν(U)` has
`2 ∑ a_g deg W_g ≤ 2 μ_max(L_ν(U)) ≤ t ≤ 2 p_U(ν) + ln (4 N³ r³ 𝖽(ν))`, where `r` is the rank of `L_ν(U)`. -/
theorem QL.P01.theorem_25_1b : _root_.QL.P01.Theorem_25_1b := by sorry

/-- Corollary 15.14 (soundness). A certificate that `p_U ≤ p_𝒲 + η` proves `p_𝒲 ≤ p_U ≤ p_𝒲 + η`. -/
theorem QL.P01.corollary_15_14 : _root_.QL.P01.Corollary_15_14 := by sorry

/-- Remark 24.10, first sentence. Theorem A and Corollary 24.8 hold for the lattices of rank `δ` over `𝓞_N` whose
metrics are defined over `E_N`, with `N` and `δ` in place of `n` and `k`. Theorem A (b): `verify` rejects every chain of
sublattices other than the canonical filtration. Corollary 24.8: the canonical filtration, its terms given by any
generators, has a certificate. Theorem A (a), (c): `find` returns the canonical filtration, by HNF bases, and a
certificate. The constant `C₀` of `verify` and of the certificate does not depend on the constant `c` of the oracle
(Remark 24.7). -/
theorem QL.P01.remark_24_10a : _root_.QL.P01.Remark_24_10a := by sorry

/-- Corollary 25.17. Over `E_N`, `N = 2^k`, let `δ ≥ 2`, `0 < η ≤ 1`, and let `𝒲` consist of the terms of the canonical
filtration of `U`. For every `m ≥ 1` with `3 ln 2N + (5/4) δ² ln (m + δ) ≤ 2 η m`, and for every
`m ≥ 3 δ² ln (2 δ N / η) / η`, there is a certificate that `p_U ≤ p_𝒲 + η` with the exponent `m`. -/
theorem QL.P01.corollary_25_17 : _root_.QL.P01.Corollary_25_17 := by sorry

/-- Theorem 26.1 (a). `G` is the Gram matrix and the rows of `X` are the short dual vectors. The output is always a set
of lattice points within distance one of `t`, and with probability at least `1 - ε` it holds all of them. -/
theorem QL.P01.theorem_26_1a : _root_.QL.P01.Theorem_26_1a := by sorry

/-- Theorem 26.1 (b): a sample within `ε` of the discrete Gaussian on the dual lattice; and, over every set of gates as
in Definition A.8, a unitary circuit of size `T(m, β)` that prepares the Gaussian state within `ε`. So that the circuit
holds no advice, the classical program `W` writes it from the input in `T(m, β)` steps. An entry of a sample has at most
`β^C'` words (Convention A.9: registers have polynomially many qubits). -/
theorem QL.P01.theorem_26_1b : _root_.QL.P01.Theorem_26_1b := by sorry

/-- There is a set of gates as in Definition A.8. -/
theorem QL.P01.elementaryGatesExist : _root_.QL.P01.ElementaryGatesExist := by sorry

/-- Theorem 26.3. With `Z = k + ln 2n`, Las Vegas quantum programs compute (a) an integral form `b` on an ideal `𝔪` and
a number `a ≤ C n Z Nm(𝔪)^(-2/n)` with `a ‖x‖²/3 ≤ b(x, x) ≤ a ‖x‖²`, and (b) `n` independent elements of an ideal `I`
with `‖y_i‖ ≤ C n^(3/2) Z^(1/2) rd_K Nm(I)^(1/n) ≤ C n Z^(1/2) rd_K λ₁(I)`, in `k^(log n) T(n, β)` steps on average and
on `T(n, β)` qubits. As `λ₁ ≤ λ_n`, (b) solves SVP and SIVP with the factor `C n Z^(1/2) rd_K` (Table 1). `C'` is the
exponent of `β` in `T`. -/
theorem QL.P01.theorem_26_3 : _root_.QL.P01.Theorem_26_3 := by sorry

/-- Abstract: SVP and SIVP on ideals within a factor `n^O(1) rd_K`, here `C n² rd_K`, in quasi-polynomial time, here
`n^(log n) T(n, β)` steps on average, with at most `T(n, β)` qubits held at one time. The `n` elements of `I` are
independent, and their norms are within this factor of `λ₁(I)`; as `λ₁ ≤ λ_n`, this is SVP and SIVP. -/
theorem QL.P01.abstract_ideals : _root_.QL.P01.Abstract_ideals := by sorry

/-- Proposition 30.5: for an ideal `I` of a subfield `E`, as many independent elements as the degree of `E`, with
`‖y_i‖ ≤ C n Z^(1/2) rd_E λ₁(I)`; steps and qubits as in Theorem 26.3. -/
theorem QL.P01.proposition_30_5 : _root_.QL.P01.Proposition_30_5 := by sorry

/-- Proposition 30.6: Gaussian samples from ideals. `I₀` computes an advice string, with steps and qubits as in
Theorem 26.3. Given this and `s² ≥ C n Z (n + ln(1/ε)) rd_K² Nm(I)^(2/n)`, `I₁` returns a sample within `2 ε` of
`D_(I,s,u)`, always in `T(n, β)` steps and on `T(n, β)` qubits, where `β` does not count the advice string. -/
theorem QL.P01.proposition_30_6 : _root_.QL.P01.Proposition_30_6 := by sorry

/-- Theorem 31.1: orthogonal decomposition. The output is a matrix `U ∈ GL_m(ℤ)` with `Uᵀ G U` block diagonal and the
number of the block of each column. With probability at least `1 - ε` the blocks are the indecomposable summands and, if
`G = Bᵀ B` with `B ∈ GL_m(ℤ)`, then `Uᵀ G U = 1` and `B U` is a signed permutation matrix. -/
theorem QL.P01.theorem_31_1 : _root_.QL.P01.Theorem_31_1 := by sorry

/-- Theorem 31.2 (a): the indecomposable orthogonal summands of `L` that lie in `N`, given full-rank sets in `L` and in
`N♯` whose Gram-Schmidt norms `R₁`, `R₂` have squares at most `R₁sq`, `R₂sq`; `R = max(1, R₁ R₂)`. -/
theorem QL.P01.theorem_31_2a : _root_.QL.P01.Theorem_31_2a := by sorry

/-- Theorem 31.2 (b): the same without the full-rank sets. -/
theorem QL.P01.theorem_31_2b : _root_.QL.P01.Theorem_31_2b := by sorry

/-- Theorem 31.4: `O(L; 𝔮)` is a finite `2`-group (35.3 (c)); generators, given full-rank sets as in 31.2 (a) and
generators (printed: a basis) of a subgroup `𝔮` of `𝔯` with (31.2); the sets `Ω_i` are given as lists. -/
theorem QL.P01.theorem_31_4 : _root_.QL.P01.Theorem_31_4 := by sorry

/-- Theorem 31.5: for integral lattices of rank `m = u e`, `e = 2^a`, on which a root of unity of order `2 e` acts by
`Z` and `Z'`, linear isometries `φ_i : Λ → Λ'` and `α_j : Λ → Λ` that describe all linear isometries. -/
theorem QL.P01.theorem_31_5 : _root_.QL.P01.Theorem_31_5 := by sorry

/-- Abstract (module-LIP), and the first paragraph of Section 31: for modules of rank `u ≤ log m` as in Theorem 31.5, a
linear isometry or `none`, in `m^(O(log m)) β^C` steps; with probability at least `1 - ε`, `none` only if there is no
linear isometry. -/
theorem QL.P01.abstract_moduleIsometries : _root_.QL.P01.Abstract_moduleIsometries := by sorry

/-- Corollary 39.8. Let `A` be a connected CM-order with the basis `b` and the conjugation `bar`, acting by `ρ` on the
lattice `ℤ^m` with the Gram matrix `G`. If this is isometric to `A^u` with the form `∑ Tr(x_i ȳ_i)`: the matrix `Φ` of
an `A`-linear isometry in the basis `b`, with probability at least `1 - ε`, in `T_u(m, β)` steps and quantum space
`T_1(m, β)`. -/
theorem QL.P01.corollary_39_8 : _root_.QL.P01.Corollary_39_8 := by sorry

/-- Theorem 31.7 (a): `P(X♯, X)` is a `2`-subgroup of `O(X)` that isometries carry along (so it is normal);
generators. -/
theorem QL.P01.theorem_31_7a : _root_.QL.P01.Theorem_31_7a := by sorry

/-- Theorem 31.7 (b): if `P(X♯, X)` spans the endomorphisms, all isometries `X → X'` (none unless the ranks agree). -/
theorem QL.P01.theorem_31_7b : _root_.QL.P01.Theorem_31_7b := by sorry

/-- Theorem 31.7 (c): the hypothesis of (b) holds for Barnes-Wall lattices of rank `n = 4^j ≥ 4` with
`X♯/X ≅ 𝔽₂^(n/2)`. -/
theorem QL.P01.theorem_31_7c : _root_.QL.P01.Theorem_31_7c := by sorry

/-- For each rank `4^j ≥ 4` there is a lattice as in 31.7 (c) (Lemma 41.5). -/
theorem QL.P01.barnesWallLatticesExist : _root_.QL.P01.BarnesWallLatticesExist := by sorry

/-- Abstract, and the text after Theorem 31.7: all isometries `X → X'`, hence search LIP, for Barnes-Wall lattices `X`
of rank `4^j` in any scaling, within the bounds of Theorem 31.7 (b). -/
theorem QL.P01.abstract_barnesWall : _root_.QL.P01.Abstract_barnesWall := by sorry

/-- Theorem 38.3 (a): short dual vectors and a dual basis of Gram-Schmidt norm at most `12 m`. -/
theorem QL.P01.theorem_38_3a : _root_.QL.P01.Theorem_38_3a := by sorry

/-- Theorem 38.3 (b): all lattice points within distance `1 - τ` of `t`, in polynomial quantum space. -/
theorem QL.P01.theorem_38_3b : _root_.QL.P01.Theorem_38_3b := by sorry

/-- Theorem 38.3 (c): a sample of the discrete Gaussian on the dual lattice. And, over every set of gates as in
Definition A.8, a unitary circuit that prepares the Gaussian state. -/
theorem QL.P01.theorem_38_3c : _root_.QL.P01.Theorem_38_3c := by sorry

/-- Theorem 38.3 (d): the indecomposable unimodular summands, in `(k m)^(log R₁²) β^C` steps (for `R₁ = 12 m` in
`T_k(m, β)` steps, which is less) and in polynomial quantum space. -/
theorem QL.P01.theorem_38_3d : _root_.QL.P01.Theorem_38_3d := by sorry

/-- Corollary 38.4: the Gaussian sampler with the bound `T₁`, under (Width for radius `1/√2`). As in Corollary 1.5,
the advice string is a set of short dual vectors. -/
theorem QL.P01.corollary_38_4 : _root_.QL.P01.Corollary_38_4 := by sorry

/-- Theorem 38.5, for a number field `K` of degree `n` that is Galois over a totally real subfield and has `k` complex
conjugations; `Z = k + ln 2n`. Las Vegas programs compute (a) an integral form on an ideal `𝔪` that lies between
`a ‖x‖²/3` and `a ‖x‖²` for a number `a ≤ C n Z Nm(𝔪)^(-2/n)`, (b) `n` independent elements of an ideal `I` of norm at
most `C n Z^(1/2) rd_K λ₁(I)`, (c) for an ideal of a subfield, as many as its degree, with its root discriminant in
the bound, and (d) an advice string, from which `I₁` samples discrete Gaussians on `I`. They take `k^(log n) T₁(n, β)`
steps on average, `I₁` always at most `T₁(n, β)` steps, and the quantum space is `T₁(n, β)`, which also bounds
the number of qubits of Definition A.8. -/
theorem QL.P01.theorem_38_5 : _root_.QL.P01.Theorem_38_5 := by sorry

/-- Section 31.4, second half: the bound for search LIP fails for `ℤ^n`, that for distinguishing
LIP for `2ℤ^m ⊥ 3ℤ^m` and `ℤ^m ⊥ 6ℤ^m`, each by one program for all `c` and all bounds `n^a` for the length of the
input. -/
theorem QL.P01.abstract_lowerBoundsFail : _root_.QL.P01.Abstract_lowerBoundsFail := by sorry

/-- Table 31.1: if `β` is bounded by a fixed polynomial in `m`, then `T_k(m, β) < T(m, β)` for `1 ≤ k ≤ m + 1` and all
large `m`, whatever the two exponents of `β` are. -/
theorem QL.P01.statement_smallerBounds : _root_.QL.P01.Statement_smallerBounds := by sorry

/-- Theorem 40.3 (a): `P` is a `2`-group; generators of `P`, and an isometry that commutes with `π`, `π'` and maps the
flag `(V_i)` onto a given flag `(V'_i)`, or «none». -/
theorem QL.P01.theorem_40_3a : _root_.QL.P01.Theorem_40_3a := by sorry

/-- Theorem 40.3 (b): isometries `φ_i` that map the flag to distinct flags, and elements of `P`; with probability at
least `1 - ε` these generate `P`, and every isometry that commutes with `π`, `π'` is `φ_i α` for exactly one `i` and
`α ∈ P`. -/
theorem QL.P01.theorem_40_3b : _root_.QL.P01.Theorem_40_3b := by sorry

/-- Theorem 40.3 (c): `P₁` is a `2`-group; generators of `P₁`, and an isometry that commutes with `π`, `π'` and induces
a given isomorphism `Λ/πΛ → Λ'/π'Λ'`, or «none». The isomorphism is given by a matrix `Θ` that induces it. -/
theorem QL.P01.theorem_40_3c : _root_.QL.P01.Theorem_40_3c := by sorry

/-- Proposition 42.1: for `G₁ = Uᵀ G₂ U` and `c ≥ 3`, the form `b` is integral on `𝖬 = {(u, w) | w ≡ U u mod c}`, and
`𝖬` is the orthogonal sum of the graph of `U`, with the form `G₁`, and of the `(-(c - 1) z, U z)`, with the form
`(c - 1) G₁`. -/
theorem QL.P01.proposition_42_1 : _root_.QL.P01.Proposition_42_1 := by sorry

/-- Corollary 42.4: the output of Theorem 31.1 for an integer Gram matrix, in polynomial quantum space, if the
Gram-Schmidt norm of the standard basis is at most `√g`. -/
theorem QL.P01.corollary_42_4 : _root_.QL.P01.Corollary_42_4 := by sorry

/-- Corollary 42.6 (a): for the Construction A lattice `L` of a code with trivial hull, an isometry `L → L'` or `none`;
with probability at least `1 - ε`, `none` only if there is no isometry. The program is given `q`, not the code. -/
theorem QL.P01.corollary_42_6a : _root_.QL.P01.Corollary_42_6a := by sorry

/-- One quantum program finds an orthonormal basis of every rotation of `ℤ^m`, given by a Gram matrix of `β` bits, for
every rank `m`, in time `2^(O(log² m)) β^(O(1))`. -/
theorem QL.Minimal.rotation : _root_.QL.Minimal.RotationTheorem := by sorry

/-- One quantum program writes `rank` rows among which, up to sign, are all vectors of norm one, for every integral
lattice of every rank, in time `2^(O(log² rank))` times a polynomial in the length of the input. -/
theorem QL.Minimal.unitVectorsFromGram : _root_.QL.Minimal.UnitVectorsFromGramTheorem := by sorry

/-- One quantum program, told the degree and the shape of the matrix, finds a nonzero kernel vector of norm at most
`normBound` for every matrix in time `2^(O(columns⁸ log² n))`, for all shapes with more columns than rows, all powers
of two `n ≥ 32` and all moduli `q ≤ 2ⁿ` above the bound (so that `(q, 0, …, 0)` is no solution). -/
theorem QL.Minimal.moduleSIS_exists : _root_.QL.Minimal.ModuleSISTheorem := by sorry

/-- One program and one constant `C` for all admissible numbers and samplers: the program halts on every input within
`time C` steps and qubits, and it finds `s` with probability at least `(1 - badFraction) / 2`, over a uniform instance
and its own coins and measurements. -/
theorem QL.Minimal.ModuleLWEGeneral.allRanks : _root_.QL.Minimal.ModuleLWEGeneral.AllRanksTheorem := by sorry

/-- One quantum program, told the degree and the shape of `A`, finds the secret for all matrices `A` but a fraction
`2^(-n / (240 rank))` and, at these, for every `s` and `e`, in time `2^(O(rank⁸ log² n))`, for all ranks, all powers of
two `n` that are large for the rank, all noise bounds and all moduli `11 rank noise² n ≤ q ≤ 2ⁿ`. -/
theorem QL.Minimal.moduleLWE_exists : _root_.QL.Minimal.ModuleLWETheorem := by sorry

/-- One quantum program, told the degree and the number of rows, which determines the parameter set, finds `s₁` for all
coins of key generation but a fraction `2^(-n / 2^15)`, in time `2^(O(log² n))`, for all parameter sets, all powers of
two `n ≥ 2^30` and all primes `32736 n ≤ q ≤ 2ⁿ` (the standard has `8380417 = 32736 · 256 + 1`). -/
theorem QL.Minimal.MLDSALike.keyRecoveryInFamilies : _root_.QL.Minimal.MLDSALike.KeyRecoveryInFamiliesTheorem := by sorry

/-- One quantum program, told the degree and the rank, which determines the parameter set, finds the secret key for all
coins of key generation but a fraction `2^(-n / 2^17)`, in time `2^(O(log² n))`, for all parameter sets, all powers of
two `n ≥ 2^29` and all primes `13 n ≤ q ≤ 2ⁿ` (the standard has `3329 = 13 · 256 + 1`). -/
theorem QL.Minimal.MLKEMLike.keyRecoveryInFamilies : _root_.QL.Minimal.MLKEMLike.KeyRecoveryInFamiliesTheorem := by sorry

/-- One quantum program, told the degree and the rank, finds every message, each for all coins of key generation and
encryption but a fraction `2^(-n / 2^19)`, in time `2^(O(log² n))`, for all parameter sets, all powers of two
`n ≥ 2^30`, all primes `13 n ≤ q ≤ 2ⁿ` and all `uBits ≤ n` that compress `u` no more than the standard does. -/
theorem QL.Minimal.MLKEMLike.messageRecoveryInFamilies : _root_.QL.Minimal.MLKEMLike.MessageRecoveryInFamiliesTheorem := by sorry

/-! ## Paper 1, the details (`PaperDetails/`) -/

theorem QL.P01.proposition_2_1 : _root_.QL.P01.Proposition_2_1 := by sorry
theorem QL.P01.proposition_2_3 : _root_.QL.P01.Proposition_2_3 := by sorry
theorem QL.P01.theorem_3_5 : _root_.QL.P01.Theorem_3_5 := by sorry
theorem QL.P01.proposition_3_8 : _root_.QL.P01.Proposition_3_8 := by sorry
theorem QL.P01.theorem_4_11 : _root_.QL.P01.Theorem_4_11 := by sorry
theorem QL.P01.theorem_5_2 : _root_.QL.P01.Theorem_5_2 := by sorry
theorem QL.P01.proposition_6_3 : _root_.QL.P01.Proposition_6_3 := by sorry
theorem QL.P01.proposition_7_3 : _root_.QL.P01.Proposition_7_3 := by sorry
theorem QL.P01.proposition_7_4 : _root_.QL.P01.Proposition_7_4 := by sorry
theorem QL.P01.proposition_7_5 : _root_.QL.P01.Proposition_7_5 := by sorry
theorem QL.P01.section_1_4_iterativeStep : _root_.QL.P01.Section_1_4_iterativeStep := by sorry
theorem QL.P01.statement_countedQubits : _root_.QL.P01.Statement_countedQubits := by sorry
theorem QL.P01.theorem_10_1_detailed : _root_.QL.P01.Theorem_10_1_detailed := by sorry
theorem QL.P01.theorem_10_7 : _root_.QL.P01.Theorem_10_7 := by sorry
theorem QL.P01.corollary_10_8 : _root_.QL.P01.Corollary_10_8 := by sorry
theorem QL.P01.equation_11_1 : _root_.QL.P01.Equation_11_1 := by sorry
theorem QL.P01.proposition_11_11 : _root_.QL.P01.Proposition_11_11 := by sorry
theorem QL.P01.proposition_12_7 : _root_.QL.P01.Proposition_12_7 := by sorry
theorem QL.P01.corollary_9_9_detailed : _root_.QL.P01.Corollary_9_9_detailed := by sorry
theorem QL.P01.corollary_24_8_detailed : _root_.QL.P01.Corollary_24_8_detailed := by sorry
theorem QL.P01.corollary_9_11 : _root_.QL.P01.Corollary_9_11 := by sorry
theorem QL.P01.theorem_11_14 : _root_.QL.P01.Theorem_11_14 := by sorry
theorem QL.P01.corollary_11_15 : _root_.QL.P01.Corollary_11_15 := by sorry
theorem QL.P01.corollary_11_17 : _root_.QL.P01.Corollary_11_17 := by sorry
theorem QL.P01.theorem_Ba_detailed : _root_.QL.P01.Theorem_Ba_detailed := by sorry
theorem QL.P01.corollary_12_2_detailed : _root_.QL.P01.Corollary_12_2_detailed := by sorry
theorem QL.P01.theorem_C_detailed : _root_.QL.P01.Theorem_C_detailed := by sorry
theorem QL.P01.remark_9_2_inequalities : _root_.QL.P01.Remark_9_2_inequalities := by sorry
theorem QL.P01.remark_9_2_probability : _root_.QL.P01.Remark_9_2_probability := by sorry
theorem QL.P01.corollary_12_10 : _root_.QL.P01.Corollary_12_10 := by sorry
theorem QL.P01.lemma_12_13 : _root_.QL.P01.Lemma_12_13 := by sorry
theorem QL.P01.statement_parameterFamilies : _root_.QL.P01.Statement_parameterFamilies := by sorry
theorem QL.P01.statement_parameterSets : _root_.QL.P01.Statement_parameterSets := by sorry
theorem QL.P01.statement_familiesBeyondNormalForm : _root_.QL.P01.Statement_familiesBeyondNormalForm := by sorry
theorem QL.P01.corollary_13_2a : _root_.QL.P01.Corollary_13_2a := by sorry
theorem QL.P01.corollary_13_2b : _root_.QL.P01.Corollary_13_2b := by sorry
theorem QL.P01.proposition_13_5a_detailed : _root_.QL.P01.Proposition_13_5a_detailed := by sorry
theorem QL.P01.corollary_13_6 : _root_.QL.P01.Corollary_13_6 := by sorry
theorem QL.P01.corollary_13_6c : _root_.QL.P01.Corollary_13_6c := by sorry
theorem QL.P01.corollary_13_8 : _root_.QL.P01.Corollary_13_8 := by sorry
theorem QL.P01.theorem_Db_detailed : _root_.QL.P01.Theorem_Db_detailed := by sorry
theorem QL.P01.theorem_D_NTRU_detailed : _root_.QL.P01.Theorem_D_NTRU_detailed := by sorry
theorem QL.P01.abstract_moduleSIS_detailed : _root_.QL.P01.Abstract_moduleSIS_detailed := by sorry
theorem QL.P01.statement_afterEveryHistory : _root_.QL.P01.Statement_afterEveryHistory := by sorry
theorem QL.P01.corollary_10_8_terms : _root_.QL.P01.Corollary_10_8_terms := by sorry
theorem QL.P01.statement_flagSpace : _root_.QL.P01.Statement_flagSpace := by sorry
theorem QL.P01.theorem_15_12 : _root_.QL.P01.Theorem_15_12 := by sorry
theorem QL.P01.proposition_16_6 : _root_.QL.P01.Proposition_16_6 := by sorry
theorem QL.P01.theorem_17_16 : _root_.QL.P01.Theorem_17_16 := by sorry
theorem QL.P01.theorem_20_16 : _root_.QL.P01.Theorem_20_16 := by sorry
theorem QL.P01.theorem_21_2a : _root_.QL.P01.Theorem_21_2a := by sorry
theorem QL.P01.theorem_21_2b : _root_.QL.P01.Theorem_21_2b := by sorry
theorem QL.P01.theorem_21_2c : _root_.QL.P01.Theorem_21_2c := by sorry
theorem QL.P01.proposition_21_14 : _root_.QL.P01.Proposition_21_14 := by sorry
theorem QL.P01.theorem_22_4 : _root_.QL.P01.Theorem_22_4 := by sorry
theorem QL.P01.proposition_23_5 : _root_.QL.P01.Proposition_23_5 := by sorry
theorem QL.P01.theorem_24_5 : _root_.QL.P01.Theorem_24_5 := by sorry
theorem QL.P01.remark_24_10b : _root_.QL.P01.Remark_24_10b := by sorry
theorem QL.P01.theorem_25_1a_detailed : _root_.QL.P01.Theorem_25_1a_detailed := by sorry
theorem QL.P01.statement_after_26_1 : _root_.QL.P01.Statement_after_26_1 := by sorry
theorem QL.P01.theorem_26_1b_detailed : _root_.QL.P01.Theorem_26_1b_detailed := by sorry
theorem QL.P01.theorem_38_3c_detailed : _root_.QL.P01.Theorem_38_3c_detailed := by sorry
theorem QL.P01.remark_26_4 : _root_.QL.P01.Remark_26_4 := by sorry
theorem QL.P01.abstract_ideals_detailed : _root_.QL.P01.Abstract_ideals_detailed := by sorry
theorem QL.P01.remark_26_4_fields : _root_.QL.P01.Remark_26_4_fields := by sorry
theorem QL.P01.remark_26_4b : _root_.QL.P01.Remark_26_4b := by sorry
theorem QL.P01.remark_26_4d : _root_.QL.P01.Remark_26_4d := by sorry
theorem QL.P01.remark_26_4_samples : _root_.QL.P01.Remark_26_4_samples := by sorry
theorem QL.P01.remark_26_4_widths : _root_.QL.P01.Remark_26_4_widths := by sorry
theorem QL.P01.abstract_moduleIsometries_detailed : _root_.QL.P01.Abstract_moduleIsometries_detailed := by sorry
theorem QL.P01.abstract_barnesWall_detailed : _root_.QL.P01.Abstract_barnesWall_detailed := by sorry
theorem QL.P01.abstract_conjecturesImplyBounds : _root_.QL.P01.Abstract_conjecturesImplyBounds := by sorry
theorem QL.P01.statement_searchBoundFails : _root_.QL.P01.Statement_searchBoundFails := by sorry
theorem QL.P01.statement_distinguishingBoundFails : _root_.QL.P01.Statement_distinguishingBoundFails := by sorry
theorem QL.P01.statement_randomCodes : _root_.QL.P01.Statement_randomCodes := by sorry
theorem QL.P01.statement_invariantsAreGenus : _root_.QL.P01.Statement_invariantsAreGenus := by sorry
theorem QL.P01.statement_leastScale : _root_.QL.P01.Statement_leastScale := by sorry
theorem QL.P01.theorem_32_16 : _root_.QL.P01.Theorem_32_16 := by sorry
theorem QL.P01.theorem_32_16_applications : _root_.QL.P01.Theorem_32_16_applications := by sorry
theorem QL.P01.theorem_33_2 : _root_.QL.P01.Theorem_33_2 := by sorry
theorem QL.P01.theorem_33_7 : _root_.QL.P01.Theorem_33_7 := by sorry
theorem QL.P01.lemma_A_1 : _root_.QL.P01.Lemma_A_1 := by sorry
theorem QL.P01.theorem_34_3 : _root_.QL.P01.Theorem_34_3 := by sorry
theorem QL.P01.proposition_35_3 : _root_.QL.P01.Proposition_35_3 := by sorry
theorem QL.P01.proposition_35_3_automorphisms : _root_.QL.P01.Proposition_35_3_automorphisms := by sorry
theorem QL.P01.theorem_36_3 : _root_.QL.P01.Theorem_36_3 := by sorry
theorem QL.P01.corollary_36_5 : _root_.QL.P01.Corollary_36_5 := by sorry
theorem QL.P01.theorem_37_13 : _root_.QL.P01.Theorem_37_13 := by sorry
theorem QL.P01.theorem_37_13_applications : _root_.QL.P01.Theorem_37_13_applications := by sorry
theorem QL.P01.theorem_37_14 : _root_.QL.P01.Theorem_37_14 := by sorry
theorem QL.P01.proposition_38_1a : _root_.QL.P01.Proposition_38_1a := by sorry
theorem QL.P01.proposition_38_1b : _root_.QL.P01.Proposition_38_1b := by sorry
theorem QL.P01.proposition_38_2a : _root_.QL.P01.Proposition_38_2a := by sorry
theorem QL.P01.proposition_38_2b : _root_.QL.P01.Proposition_38_2b := by sorry
theorem QL.P01.proposition_38_2c : _root_.QL.P01.Proposition_38_2c := by sorry
theorem QL.P01.proposition_39_3 : _root_.QL.P01.Proposition_39_3 := by sorry
theorem QL.P01.theorem_39_6 : _root_.QL.P01.Theorem_39_6 := by sorry
theorem QL.P01.theorem_41_3a : _root_.QL.P01.Theorem_41_3a := by sorry
theorem QL.P01.theorem_41_3b : _root_.QL.P01.Theorem_41_3b := by sorry
theorem QL.P01.corollary_41_6 : _root_.QL.P01.Corollary_41_6 := by sorry
theorem QL.P01.remark_42_2 : _root_.QL.P01.Remark_42_2 := by sorry
theorem QL.P01.corollary_42_6b : _root_.QL.P01.Corollary_42_6b := by sorry
theorem QL.Minimal.IntegralLattice.unitVectors : _root_.QL.Minimal.IntegralLattice.UnitVectorsTheorem := by sorry
theorem QL.Minimal.IntegralLattice.summands : _root_.QL.Minimal.IntegralLattice.SummandsTheorem := by sorry

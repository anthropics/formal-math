/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Keys.MLKEM
public import QLStatement.P01.Keys.Search

/-! TRUSTED. Section 12.5 of paper 1: the range of parameters of Theorem C, Table 12.1.
Nothing is assumed. -/

public section

namespace QL.ModuleLattices

open Crypto Filter MeasureTheory MLWE ProbabilityTheory Real

/-- `σ √(k n) ≤ c q^(m/k)` -/
@[expose] def Numbers.RateBelow (x : Numbers) (σs σe c : ℝ) : Prop :=
  x.σ σs σe * √(x.k * x.n) ≤ c * (x.q : ℝ) ^ ((x.m : ℝ) / x.k)

/-- Section 12.5, «The range of parameters of Theorem C»: the claims on numbers. -/
structure RangeOfRates : Prop where
  square : ∀ (x : Numbers) (σs σe B₀ ε : ℝ), x.Widths σs σe B₀ → x.m = x.d → ε < 1 →
    (x.RateBelow σs σe (1 - ε) ↔ (1 - ε) ^ (-2 : ℤ) * x.k * σs * σe * x.n ≤ x.q)
  limit : ∀ (x : Numbers) (σs σe B₀ : ℝ), x.LowRate σs σe B₀ → x.σ σs σe / x.q < (√x.n)⁻¹

/-- «Solved in the sense of Theorem C (a)», of the program `P` of that part, for the ranks `d`, `m` and the parameters
in `range`: for bounded `B₀`, `log q` and the length of `ω²` at most `2^(O(lg² n))`, it returns within `2^(O(lg² n))`
steps a list of `O(1)` pairs that contains `(s, e)`, except with probability `o(1) + p₀`. The input is given in
`2^(c₁ lg² n)` words, which hold it. -/
@[expose] def SolvedIn (P : Prog Empty Empty) (d m : ℕ) (γ₀ η : ℚ) (range : Numbers → ℝ → ℝ → Prop) : Prop :=
  ∀ (c : ℕ) (B : ℝ), ∃ c₁ c' : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ a in atTop,
  ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n) (e : Ω → Rows x.m x.n)
    (u : Ω → Fin x.m → Fin x.n → Fin x.q),
    (x.a, x.d, x.m, x.γ₀, x.η) = (a, d, m, γ₀, η) → x.Widths σs σe B₀ → B₀ ≤ B → log x.q ≤ 2 ^ (c * a ^ 2) →
    (bitsOf x.ωsq).length ≤ 2 ^ (c * a ^ 2) → LargeModulus x.n x.q d m x.ω (tZero x.n) → range x σs σe →
    HasLaw A (uniformOn Set.univ) μ → Small μ s e σs σe →
    (∀ ω, IsModuleSample x.q (lift (A ω)) (s ω) (e ω) (lift (u ω))) →
      let κ := 2 ^ (c₁ * a ^ 2)
      (∀ ω, ∃ input, Gives κ input (x.data, lift (A ω), lift (u ω))) ∧
        μ.real {ω | ¬SolvesWithin P κ (x.data, lift (A ω), lift (u ω)) (2 ^ (c' * a ^ 2))
          fun o : Answer x.d x.m x.n × List Bool => ∃ l, o.1 = .inl l ∧ IsListWith γ₀ (s ω, e ω) l} ≤
          δ + pZero μ s e σs σe B₀

/-- Section 12.5, «The range of parameters of Theorem C», of the program `P` of part (a). -/
structure RangeSolved (P : Prog Empty Empty) : Prop where
  range : ∀ (d m : ℕ), ∀ ε > (0 : ℝ), ∃ γ₀ η : ℚ, 1 < γ₀ ∧ 0 < η ∧ η ≤ 1 ∧
    SolvedIn P d m γ₀ η fun x σs σe => x.RateBelow σs σe (1 - ε)
  /-- Ring-LWE with one sample -/
  ring : ∀ ε > (0 : ℝ), ∃ γ₀ η : ℚ, 1 < γ₀ ∧ 0 < η ∧ η ≤ 1 ∧
    SolvedIn P 1 1 γ₀ η fun x σs σe => (2 + ε) * σs * σe * x.n ≤ x.q
  /-- unique decoding (`γ₀ > 2`), with canonical filtrations of module lattices of rank at most three -/
  unique : ∃ γ₀ : ℚ, 2 < γ₀ ∧ decodingRank 2 γ₀ = 3 ∧ SolvedIn P 1 1 γ₀ 1 fun x σs σe => 33 * σs * σe * x.n ≤ x.q

end QL.ModuleLattices

/-! ## Table 12.1 -/

namespace QL.KEM

open MeasureTheory ModuleLattices Real

/-- The column of Table 12.1 with `q ≥ ρ n` and `σ √(k n) ≤ c q^(m/k)`: numbers `σ_s`, `σ_e`, `B₀` for which, in every
member, the conditions of the table and the hypotheses of Theorem C (c) on the coefficients hold, and (Large modulus)
for `n ≥ 2^30`. -/
@[expose] def Family.InTable (F : Family) (ρ : ℕ) (c : ℝ) : Prop := F.ratio = ρ ∧ F.d ≤ F.m ∧
  ∃ (σs σe B₀ : ℝ) (ωsq : ℚ), 1 ≤ ωsq ∧ ∀ (x : Numbers) (χ : ZMod x.q → ℤ), (x.d, x.m, x.ωsq) = (F.d, F.m, ωsq) →
    F.Member x.a χ → x.Widths σs σe B₀ ∧ B₀ * σs ≤ √(x.q / x.n) ∧ x.RateBelow σs σe c ∧
    (2 ^ 30 ≤ x.n → MLWE.LargeModulus x.n x.q x.d x.m x.ω (MLWE.tZero x.n)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] A (s : Ω → Rows x.d x.n)
      (e' v : Ω → Rows x.m x.n), F.Drawn μ A s e' v → Rounded μ A s e' χ σs σe B₀

/-- The number `ξ` in the text after Lemma 12.13. -/
@[expose] noncomputable def Family.xi (F : Family) (n q : ℕ) : ℝ := 2 * F.Bs * (4 * F.Bs + 1) * (4 * F.Be + 1) * √n / q

/-- Table 12.1, and the claims on the parameter sets of the standards. -/
structure Table : Prop where
  kem : ∀ F ∈ families.take 6, F.InTable 13 0.86
  dsa : ∀ F ∈ families.drop 6, F.InTable 32736 0.95
  /-- the parameter sets are members: `n = 256`, `q = 3329` or `q = 8380417` -/
  keys : ∀ F ∈ families.take 3, F.Member 8 (0 : ZMod 3329 → ℤ)
  ciphertexts : List.Forall₂ (fun F du => F.Member 8 fun y : ZMod 3329 => -roundErr du y) ((families.drop 3).take 3)
    [10, 10, 11]
  publicKeys : ∀ F ∈ families.drop 6, F.Member 8 fun y : ZMod 8380417 => -lowPart y
  /-- for `m = d` and `q` close to the lower bound the condition of Theorem 9.1 fails, if `σ²` bounds the second moment
  of the error -/
  fails : ∀ F ∈ families, F.m = F.d → ∀ (n q : ℕ) (σ : ℝ), q < 4 * F.ratio * n → 0 ≤ σ →
    ∫ x : ℤ, (x : ℝ) ^ 2 ∂F.lawE + F.moment ≤ σ ^ 2 → ¬3 * σ * √((F.d + F.m) * n) ≤ (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m))
  /-- for the rounded samples of the parameter sets of ML-DSA the first term of the bound in Theorem C exceeds `1` -/
  exceeds : ∀ F ∈ families.drop 6, ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] A (s : Ω → Rows x.d x.n) (e' v : Ω → Rows x.m x.n),
    (x.a, x.d, x.m, x.q) = (8, F.d, F.m, 8380417) → F.Drawn μ A s e' v →
    Rounded μ A s e' (fun y : ZMod x.q => -lowPart y) σs σe B₀ → x.LowRate σs σe B₀ → 1 < x.bad

end QL.KEM

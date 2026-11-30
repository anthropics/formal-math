/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Model.Quantum
import QL.Papers.P03Basic
import QL.P03.Inhabited
import QL.P03.Limits.Equivalence
import QL.P03.Sivp.FromSvp
import QL.Analysis.Asymp.Tactic.Rules
import QL.Num.Logs.Basic

/-! # Paper 3, Part 2: the hypotheses of the statements of `PaperDefs/P03` can be met, whatever the constants are -/

public section

namespace QL.P03

open QL.Common Real Filter

variable {𝒢 : GateSet} {C n : ℕ} {ξ K ε : ℝ}

private theorem kitted (standard : 𝒢.Standard) : Gates.Kitted 𝒢.Gate :=
  have ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  inferInstance

/-- Theorem B, for powers of two. -/
theorem exists_hypotheses_B (standard : 𝒢.Standard) (hξ : 1 ≤ ξ) (hC : 1 ≤ C) (hn : 2 ≤ n) (solver : Bool) :
    ∃ (k m p l : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let Q := C * n ^ (5 / 2 : ℝ) * √(log (n * m / δ) * log n)
      AttacksLWE V solver k m (2 ^ l) p α δ ∧ Q ≤ α * (2 ^ l : ℕ) ∧ n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) := by
  have := kitted standard
  obtain ⟨⟨k, m, _, p, α, δ, _⟩, V, rfl, ⟨valid, -, l, rfl, noise, rank⟩, broken⟩ :=
    exists_inRange 𝒢.Gate (σ := C) hξ (Nat.one_le_cast.2 hC) hn solver
  exact ⟨k, m, p, l, α, δ, V, attacksLWE_iff.2 ⟨valid, broken⟩, noise, rank⟩

/-- Theorem B, for all large moduli. -/
theorem eventually_hypotheses_B (standard : 𝒢.Standard) (hξ : 1 ≤ ξ) (hC : 1 ≤ C) (hn : 2 ≤ n) :
    ∀ᶠ q : ℕ in atTop, ∃ (k m p : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let Q := C * n ^ (5 / 2 : ℝ) * √(log (n * m / δ) * log n)
      AttacksLWE V false k m q p α δ ∧ n * Q ≤ α * q ∧ n ≤ ξ * (k * logb 2 (q / n) / logb 2 (Q / α) - C * √n) := by
  have := kitted standard
  filter_upwards [eventually_inRange' 𝒢.Gate (σ := C) hξ (Nat.one_le_cast.2 hC) hn] with q
    ⟨⟨k, m, _, p, α, δ, _⟩, V, rfl, rfl, _, ⟨valid, _, noise, rank⟩, broken⟩
  exact ⟨k, m, p, α, δ, V, attacksLWE_iff.2 ⟨valid, broken⟩, noise, rank⟩

/-- Theorem B in the form of the abstract, both sets of hypotheses, for `c = 2`: `n = k`, `m = 2 k`, `q = 2^(4 k)`,
`α = 2^(-3 k)`. -/
theorem exists_hypotheses_B_asymptotic (standard : 𝒢.Standard) (hε : ε ≤ 1) (C : ℕ) :
    ∃ (k m l p n : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      (C ≤ n ∧ m ≤ n ^ 2 ∧ 1 / δ ≤ n ^ 2) ∧ AttacksLWE V true k m (2 ^ l) p α δ ∧
      (C * n ^ (5 / 2 : ℝ) * log n ≤ α * (2 ^ l : ℕ) ∧ n ≤ (2 - ε) * (k * l / (logb 2 (1 / α) + 5 / 2 * logb 2 n))) ∧
        n ^ C ≤ 1 / α ∧ n ^ C ≤ α * (2 ^ l : ℕ) ∧ n ≤ (2 - ε) * (k * l / logb 2 (1 / α)) := by
  have := kitted standard
  have large : ∀ᶠ k : ℕ in atTop, C ≤ k ∧ 128 ≤ k ∧ 2048 * (k : ℝ) ^ 2 ≤ 2 ^ k ∧ (k : ℝ) ^ C ≤ 2 ^ k ∧
      C * k ^ (5 / 2 : ℝ) * log k ≤ 2 ^ k ∧ 5 / 2 * logb 2 k ≤ k := by asymp
  obtain ⟨k, le, hk, square, power, modulus, lg_le⟩ := large.exists
  obtain ⟨V, broken⟩ := (invertRange_pow hk square).exists_broken 𝒢.Gate le_rfl
  have product : (2⁻¹ ^ (3 * k) * (2 ^ (4 * k) : ℕ) : ℚ) = 2 ^ k := by
    rw [show 4 * k = 3 * k + k by ring, Nat.cast_pow, pow_add, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
    simp
  have lg : logb 2 (1 / (2⁻¹ ^ (3 * k) : ℚ)) = 3 * k := by simp [logb_pow]
  have lg_nonneg : 0 ≤ logb 2 k := logb_nonneg one_lt_two (mod_cast (by omega))
  have k_pos : (0 : ℝ) < k := mod_cast (by omega)
  have rank {x : ℝ} (pos : 0 < x) (le : x ≤ 4 * k) : k ≤ (2 - ε) * (k * (4 * k : ℕ) / x) :=
    le_trans ((le_div_iff₀ pos).2 (by push_cast; gcongr)) (le_mul_of_one_le_left (by positivity) (by linarith))
  have power' : (k : ℚ) ^ C ≤ 2 ^ k := mod_cast power
  have success : (1 / (1 / 2) : ℚ) ≤ k ^ 2 := by
    rw [one_div_one_div]
    exact_mod_cast (by nlinarith : 2 ≤ k ^ 2)
  refine ⟨k, 2 * k, 4 * k, _, k, 2⁻¹ ^ (3 * k), 1 / 2, V, ⟨le, by nlinarith, success⟩,
    attacksLWE_iff.2 ⟨⟨show 1 ≤ k by omega, show 1 ≤ 2 * k by omega, Nat.le_self_pow (by omega) 2, by positivity,
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega), by norm_num, by norm_num⟩, broken⟩,
    ⟨modulus.trans_eq (mod_cast product.symm), lg ▸ rank (by positivity) (by linarith)⟩, power'.trans ?_,
    product ▸ power', lg ▸ rank (by positivity) (by linarith)⟩
  rw [one_div, inv_pow, inv_inv]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-- Theorem 16.3: there are parameters, and every basis is part of an input. -/
theorem exists_hypotheses_16_3 (standard : 𝒢.Standard) (C : ℕ) :
    ∃ (k m l p nb : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      1 ≤ nb ∧ C ≤ nb ∧ nb < k * l ∧ AttacksLWE V false k m (2 ^ l) p α δ ∧ ∀ g g' n (B : RatMatrix n n),
        1 ≤ n → n ≤ nb → HasIndependentColumns B →
          ∃ T, (Transference g g' (k * l - nb : ℝ) (l : ℝ) nb).IsInstance ⟨n, B, T⟩ := by
  have := kitted standard
  obtain ⟨⟨k, m, _, p, α, δ, _⟩, l, V, rfl, valid, rfl, lt, broken⟩ :=
    exists_transferRange 𝒢.Gate (n := C + 2) (by omega)
  refine ⟨k, m, l, p, C + 2, α, δ, V, by omega, by omega, lt, attacksLWE_iff.2 ⟨valid, broken⟩,
    fun g g' n B pos le hB => ?_⟩
  have area : (0 : ℝ) ≤ k * l - (C + 2 : ℕ) := sub_nonneg.2 (mod_cast lt.le)
  exact (exists_transfer_inst (g := g) (g' := g') (EReal.coe_nonneg.2 area) (EReal.coe_nonneg.2 l.cast_nonneg)
    hB).imp fun _ inst => ⟨⟨pos, le⟩, inst⟩

/-- Theorem 18.6, with `A = H = ∞`, so that the conditions on `H₀` hold: there is an algorithm as in Definition 15.2 if
`g g' ≥ n̄`. -/
theorem exists_hypotheses_18_6 {nb : ℕ} {g g' : ℚ} (hg : 1 ≤ g) (le : nb ≤ g * g') :
    ∃ 𝒪 : RandomFunction _ _, 𝒪.Solves (Transference g g' ⊤ ⊤ nb) (1 / 2) :=
  (transferExists g g' ⊤ ⊤ nb (by positivity) (mod_cast le)).exists_orc

/-- Proposition 16.5. -/
theorem exists_hypotheses_16_5 (standard : 𝒢.Standard) (hC : 1 ≤ C) (hn : 2 ≤ n) (solver : Bool) :
    ∃ (k m l p : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let ℓ := log (n * m / δ)
      C * n * √ℓ ≤ α * (2 ^ l : ℕ) ∧ n * logb 2 (C * n * √ℓ / α) ≤ k * l ∧ AttacksLWE V solver k m (2 ^ l) p α δ := by
  have := kitted standard
  obtain ⟨⟨k, m, _, p, α, δ, _⟩, l, V, rfl, valid, rfl, noise, rank, broken⟩ :=
    exists_minimaRange 𝒢.Gate (Nat.one_le_cast.2 hC) hn solver
  exact ⟨k, m, l, p, α, δ, V, noise, rank, attacksLWE_iff.2 ⟨valid, broken⟩⟩

/-- Corollary 18.9. -/
theorem exists_hypotheses_18_9 (standard : 𝒢.Standard) (n b : ℕ) {γ : ℚ} (hγ : 1 ≤ γ) :
    ∃ V : QuantumCircuit 𝒢.Gate, IsSolverUpToLength V (SVP (n + 1) γ) b :=
  have := kitted standard
  exists_solvesUpTo_SVP 𝒢.Gate n b (mod_cast hγ)

/-- Corollary 18.10 (a) and (b). -/
theorem exists_hypotheses_18_10 (standard : 𝒢.Standard) {C₀ : ℕ} (hC₀ : 1 ≤ C₀) (hξ : 1 ≤ ξ) (hC : 1 ≤ C)
    (hn : 2 ≤ n) : ∃ (k m l : ℕ) (β : ℝ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let Q := C * n ^ (5 / 2 : ℝ) * √(log (n * m / (δ / C₀ : ℚ)) * log n)
      (1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ 2 ^ l ∧ 1 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 / (5 * β) ≤ α ∧ α ≤ 1 / (4 * β)) ∧ V.WellFormed ∧
        δ ≤ V.solver.success (SIS k m (2 ^ l) β) (uniformLaw _) ∧
        Q ≤ α * (2 ^ l : ℕ) ∧ n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) := by
  have := kitted standard
  obtain ⟨k, m, _, β, α, δ, V, ⟨hk, hm, hq, hβ, δ_pos, δ_le, le_α, α_le, wf, _, solves⟩, -, -, l, rfl, noise, rank⟩ :=
    exists_sisRange 𝒢.Gate (σ := C) hC₀ hξ (Nat.one_le_cast.2 hC) hn
  exact ⟨k, m, l, β, α, δ, V, ⟨hk, hm, hq, hβ, δ_pos, δ_le, le_α, α_le⟩, wf, solves, noise, rank⟩

/-- Theorem C, with `k = 1`, `q = 2^(N²)`, `γ = 1` and `ε = 1/2`. -/
theorem exists_hypotheses_C (C : ℝ) : ∃ (N q p : ℕ) (α : ℝ), C ≤ N ∧ (1 : ℕ) ≤ (3 / 4 : ℝ) * N ∧ 2 ≤ q ∧
    C * √N ≤ q ^ ((1 : ℕ) / N : ℝ) ∧ logb 2 q ≤ 2 ^ N ∧ 0 < α ∧
    C * 1 * √(N * log (N / (1 / 2))) * q ^ ((1 : ℕ) / N : ℝ) ≤ 1 / α ∧ logb 2 (C * N / α) ≤ p := by
  have large : ∀ᶠ N : ℕ in atTop, C ≤ N ∧ 2 ≤ N ∧ (N : ℝ) ^ 2 ≤ 2 ^ N := by asymp
  obtain ⟨N, le, two_le, square⟩ := large.exists
  have root : ((2 ^ (N * N) : ℕ) : ℝ) ^ ((1 : ℕ) / N : ℝ) = 2 ^ N := by logs
  obtain ⟨a, ha⟩ := exists_nat_gt (max (C * 1 * √(N * log (N / (1 / 2))) * 2 ^ N) 0)
  obtain ⟨p, hp⟩ := exists_nat_ge (logb 2 (C * N / (1 / a)))
  obtain ⟨rate, pos⟩ := max_lt_iff.1 ha
  refine ⟨N, 2 ^ (N * N), p, 1 / a, le, by logs, Nat.le_self_pow (by positivity) 2, ?_, by logs, by positivity, ?_, hp⟩
  · rw [root]
    exact (mul_le_mul_of_nonneg_right le (sqrt_nonneg _)).trans (by logs)
  · rw [root, one_div_one_div]
    exact rate.le

/-- Theorem C: every lattice `Λ^⊥(A)` has a solution of `SIVP_γ`. -/
theorem exists_solution_perp {N k q : ℕ} [NeZero q] {γ : ℝ} (hγ : 1 ≤ γ) (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    ∃ z : Fin N → RatVector N, ((∀ i, toSpace (z i) ∈ kernelLattice A) ∧ LinearIndependent ℚ z) ∧
      ∀ i, ‖toSpace (z i)‖ ≤ γ * Euclid.successiveMinimum (kernelLattice A) N := by
  rw [← show latticeOf (Common.kernelBasis A) = kernelLattice A from lat_relBasis A.col]
  exact total_SIVP hγ _ (isBasis_relBasis A.col)

/-- Corollary 19.4, with `q = 1/α = 2^(2k)`, so that `N = 2 k`. -/
theorem exists_hypotheses_19_4 {C : ℝ} (hC : 0 < C) : ∃ (k q p : ℕ) (α : ℝ),
    let a := logb 2 (1 / α); let N := ⌈2 * k * logb 2 q / a⌉₊
    (1 ≤ k ∧ 2 ≤ q ∧ 0 < α ∧ α < 1 ∧ C ≤ N ∧ logb 2 (N * log N) + C ≤ a ∧ a ≤ logb 2 q ∧ logb 2 q ≤ 2 ^ N ∧
      a ^ 2 ≤ 2 * k * logb 2 q ∧ logb 2 (C * N / α) ≤ p) ∧
    ∃ 𝒪 : RandomFunction _ _, 𝒪.Solves (SIVP N (α ^ (-1 / 2 : ℝ) / (C * √(N * log N)))) (2 / 3) := by
  have large : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 2 ^ C * (2 * k : ℝ) ^ 2 ≤ 2 ^ k ∧ C * (2 * k) ≤ 2 ^ k ∧ C ≤ k := by asymp
  obtain ⟨k, hk, noise, factor, le⟩ := large.exists
  obtain ⟨p, hp⟩ := exists_nat_ge (logb 2 (C * (2 * k : ℕ) / (1 / (2 ^ (2 * k) : ℕ))))
  have rank : (2 * k * (2 * k : ℕ) / (2 * k : ℕ) : ℝ) = (2 * k : ℕ) := by logs
  refine ⟨k, 2 ^ (2 * k), p, 1 / (2 ^ (2 * k) : ℕ), ?_, (total_SIVP ?_).exists_orc (p := 2 / 3)⟩ <;>
    rw [one_div_one_div, logb_cast_two_pow, rank, Nat.ceil_natCast]
  · exact ⟨hk, Nat.le_self_pow (by omega) 2, by positivity, by logs, by logs, by logs, le_rfl, by logs, by logs, hp⟩
  · logs

/-- Theorem 20.1 (a) and (c), for `K ≥ 2`. -/
theorem exists_hypotheses_20_1 (standard : 𝒢.Standard) (hK : 2 ≤ K) (hε : ε ≤ 1) (C : ℕ) :
    ∃ (k m l n p k' q' : ℕ) (α δ α' : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let q := 2 ^ l; let N := criticalRank k q α; let a := logb 2 (1 / α); let a' := logb 2 (1 / α')
      (2 ≤ k ∧ m ≤ (k : ℝ) ^ K ∧ (k : ℝ) ^ (-K) ≤ δ ∧ C * logb 2 k ≤ a ∧ a + C * logb 2 k ≤ logb 2 q ∧
        logb 2 q ≤ (k : ℝ) ^ K ∧ N / K ≤ n ∧ n ≤ K * N) ∧ AttacksLWE V false k m q p α δ ∧
      1 ≤ k' ∧ 2 ≤ q' ∧ (0 < α' ∧ α' < 1) ∧ (a' ≤ logb 2 q' ∧ logb 2 q' ≤ (k : ℝ) ^ K) ∧ (a / K ≤ a' ∧ a' ≤ K * a) ∧
        (1 + ε) * hermiteExponent k q α ≤ hermiteExponent k' q' α' := by
  have := kitted standard
  obtain ⟨⟨k, m, _, p, α, δ, _⟩, n, V, rfl, range, broken⟩ := exists_inRanks_test 𝒢.Gate hK C
  obtain ⟨l, rfl⟩ := range.power
  obtain ⟨k', q', α', target⟩ := range.exists_target (one_le_two.trans hK) hε
  exact ⟨k, m, l, n, p, k', q', α, δ, α', V, ⟨range.dim, range.samples, range.success, range.noise, range.le_modulus,
    range.modulus_le, range.le_rank, range.rank_le⟩, attacksLWE_iff.2 ⟨range.valid, broken⟩, target.dim,
      target.modulus, target.rate,
    target.lg, target.ratio, target.slope⟩

/-- Theorem 20.1 (b). -/
theorem exists_hypotheses_20_1b (standard : 𝒢.Standard) (hK : 1 ≤ K) (hε : ε ≤ 1) (C : ℕ) :
    ∃ (k m l n : ℕ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let q := 2 ^ l; let N := criticalRank k q α; let a := logb 2 (1 / α)
      (2 ≤ k ∧ 1 ≤ m ∧ m ≤ (k : ℝ) ^ K ∧ 0 < α ∧ α < 1 ∧ (k : ℝ) ^ (-K) ≤ δ ∧ δ ≤ 1 ∧ C * logb 2 k ≤ a ∧
        a + C * logb 2 k ≤ logb 2 q ∧ logb 2 q ≤ (k : ℝ) ^ K ∧ N / K ≤ n ∧ n ≤ K * N) ∧
      IsSolverUpToLength V (SIVP n (2 ^ ((1 - ε) * hermiteExponent k q α * n))) (k ^ C) := by
  have := kitted standard
  obtain ⟨⟨k, m, _, p, α, δ, _⟩, n, V, range, solves⟩ := exists_inRanks_sivp 𝒢.Gate hK hε C
  obtain ⟨l, rfl⟩ := range.power
  have ⟨_, hm, _, α_pos, α_lt, _, δ_le⟩ := range.valid
  exact ⟨k, m, l, n, α, δ, V, ⟨range.dim, hm, range.samples, α_pos, α_lt, range.success, δ_le, range.noise,
    range.le_modulus, range.modulus_le, range.le_rank, range.rank_le⟩, solves⟩

/-- The equivalence of Section 14.1, both directions. -/
theorem exists_hypotheses_equivalence (standard : 𝒢.Standard) (hK : 1 ≤ K) (hε : ε ≤ 1) (C : ℕ) :
    ∃ (k m l n p : ℕ) (α δ : ℚ) (solver : Bool) (V V' : QuantumCircuit 𝒢.Gate),
      let q := 2 ^ l; let N := criticalRank k q α; let a := logb 2 (1 / α)
      (C * logb 2 k ≤ a ∧ a + C * logb 2 k ≤ logb 2 q ∧ logb 2 q ≤ (k : ℝ) ^ K ∧ N ≤ m ∧ m ≤ (k : ℝ) ^ (K + 1) ∧
        N / K ≤ n ∧ n ≤ K * N) ∧ (k : ℝ) ^ (-(K + 1)) ≤ δ ∧ AttacksLWE V solver k m q p α δ ∧
      IsSolverUpToLength V' (SIVP n (2 ^ ((1 - ε) * hermiteExponent k q α * n))) (k ^ C) := by
  have := kitted standard
  obtain ⟨⟨k, m, _, p, α, δ, solver⟩, n, V, V', range, le_δ, δ_le, broken, solves⟩ :=
    exists_inEquivalence 𝒢.Gate hK hε C
  have valid := (range.inRanks hK le_δ δ_le).valid
  obtain ⟨-, -, -, ⟨l, rfl⟩, range⟩ := range
  exact ⟨k, m, l, n, p, α, δ, solver, V, V', range, le_δ, attacksLWE_iff.2 ⟨valid, broken⟩, solves⟩

/-- Proposition 20.4, with `n = N`. -/
theorem exists_hypotheses_20_4 (standard : 𝒢.Standard) (hK : 1 ≤ K) (C : ℕ) :
    ∃ (N f : ℕ) (V : QuantumCircuit 𝒢.Gate), 1 ≤ N ∧ C ≤ N ∧ C * logb 2 N ≤ f ∧ N / K ≤ N ∧ N ≤ K * N ∧
      IsSolverUpToLength V (SIVP N (2 ^ (f : ℝ))) (N ^ C) := by
  have := kitted standard
  obtain ⟨f, hf⟩ := exists_nat_ge (C * logb 2 (C + 1 : ℕ))
  obtain ⟨V, solves⟩ := exists_solvesUpTo_SIVP 𝒢.Gate (C + 1) ((C + 1) ^ C) f.cast_nonneg
  exact ⟨C + 1, f, V, by omega, by omega, hf, div_le_self (Nat.cast_nonneg _) hK,
    le_mul_of_one_le_left (Nat.cast_nonneg _) hK, solves⟩

end QL.P03

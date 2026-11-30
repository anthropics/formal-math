/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.LM09
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! TRUSTED. Lyubashevsky and Micciancio, «On bounded distance decoding, unique shortest vectors, and the minimum
distance problem» (Crypto 2009) [LM09]: Theorems 1, 2 and 4 (4.1, 5.1 and 7.1 of the full version), and the
self-reduction of BDD that Theorem 1 uses, for lattices of rank `n` in `ℚ^d` (Theorem 4: `d = n`). -/

public section

namespace QL.LM09

open Common
open Euclid (successiveMinimum)

/-- `BDD_γ`: the closest vector, if the distance is less than `γ λ₁`. For `n ≥ 1`. -/
@[expose] def BDD (n : ℕ) (γ : ℝ) : Search (RatMatrix n n × RatVector n) fun _ => RatVector n :=
  ⟨fun x => HasIndependentColumns x.1 ∧ Metric.infDist (toSpace x.2) (latticeOf x.1) <
    γ * successiveMinimum (latticeOf x.1) 1, (CVP n 1).IsSolution⟩

/-- `uSVP'_γ` ([LM09], Definition 3): a nonzero vector of norm at most `γ λ₁`, if `λ₂ > γ λ₁`. -/
@[expose] def uSVP' (n : ℕ) (γ : ℝ) (d := n) : Search (RatMatrix d n) fun _ => RatVector d :=
  ⟨(uSVPIn n γ d).IsInstance, (SVPIn n γ d).IsSolution⟩

/-- `P` is a Cook reduction from `A` to `B` that tosses no coin; it is given `a` beside the instance, and its time is
polynomial in the length of this input. With any oracle, stateless or not, that solves instances of `B` with probability
at least `p`, it makes at most `Q` calls, all `ok`, and succeeds with probability at least `p`. -/
@[expose] def Cook {I I' O O' β : Type} [Enc I] [Enc I'] [Enc O] [Enc O'] [Enc β] (P : PolyOracleProgram) (a : β)
    (A : Search I fun _ => O) (B : Search I' fun _ => O') (ok : I → I' → Prop) (Q : ℕ) : Prop :=
  ∀ x, A.IsInstance x → P.NoCoin 0 (a, x) ∧ ∀ p ≤ 1, P.Runs 0 (a, x) (B.spec p) (ok x) Q fun μ => p ≤ A.wins x μ

/-- Nothing is assumed; `d ≥ 2`, `α ≤ 1/2`. The reduction of [LM09] Corollary 2 (3.3 of the full version) in the range
of `α` in which Theorem 1 applies it; other `α` are not stated. For every constant `c`, `BDD_α` reduces to
`BDD_(α (1 - 1/d)^c)` on the same lattice (the `n` of the source is the dimension `d`); the program is not told `α`. -/
@[expose] def SelfReduction (c : ℕ) (P : PolyOracleProgram) : Prop :=
  (∀ (d n : ℕ) (x : RatMatrix d n × RatVector d), HasIndependentColumns x.1 →
    P.Executes 0 ((), x) (solBd 0) (selfRounds (6 * c) x).inr) ∧ ∀ (d n : ℕ) (α : ℝ), 2 ≤ d → α ≤ 1 / 2 →
    Cook P () (BDDIn n α d) (BDDIn n (α * (1 - 1 / d) ^ c) d) (fun x y => y.1 = x.1) (shiftCount d n ^ (6 * c))

/-- Nothing is assumed; `n ≥ 1` (rank 0 has no instance). [LM09] Theorem 1: for `γ ≥ 1`, `BDD_(1/(2γ))` in rank `n`
reduces to `uSVP_γ` in rank `n + 1`; the program is not told `γ`. -/
@[expose] def Theorem1 (P : PolyOracleProgram) : Prop :=
  (∀ (d n : ℕ) (x : RatMatrix d n × RatVector d), HasIndependentColumns x.1 →
    P.Executes 0 ((), x) (solBd 0) (bddUnique x).inr) ∧ ∀ (d n : ℕ) (γ : ℝ), 1 ≤ γ →
    Cook P () (BDDIn n (1 / (2 * γ)) d) (uSVPIn (n + 1) γ (d + 1)) (fun _ => HasIndependentColumns)
      (shiftCount d n * (d * n + 1))

/-- Nothing is assumed; `n ≥ 1`. [LM09] Theorem 1 with Lemma 1: the same with an oracle for `uSVP'_γ`, hence with one
for `SVP_γ`, as paper 2 uses it in the proof of Corollary 17.5. -/
@[expose] def Theorem1Relaxed (P : PolyOracleProgram) : Prop :=
  (∀ (d n : ℕ) (x : RatMatrix d n × RatVector d), HasIndependentColumns x.1 →
    P.Executes 0 ((), x) (solBd 0) (bddVia x).inr) ∧ ∀ (d n : ℕ) (γ : ℝ), 1 ≤ γ →
    Cook P () (BDDIn n (1 / (2 * γ)) d) (uSVP' (n + 1) γ (d + 1)) (fun _ => HasIndependentColumns)
      (shiftCount d n * (d * n + 1)) ∧
    Cook P () (BDDIn n (1 / (2 * γ)) d) (SVPIn (n + 1) γ (d + 1)) (fun _ => HasIndependentColumns)
      (shiftCount d n * (d * n + 1))

/-- Nothing is assumed; `n ≥ 2` (ranks 0, 1 have no instance), `γ > 0`. [LM09] Theorem 2: `uSVP_γ` reduces to
`BDD_(1/γ)` in the same rank, in polynomial time, given an integer `g > γ - 1` in unary (the source has `γ`
polynomially bounded); for `g = ⌊γ⌋` the prime is the printed one. The calls are on pairs `(Λ', x)` with `Λ' ⊆ Λ` and
`x ∈ Λ`. -/
@[expose] def Theorem2 (P : PolyOracleProgram) : Prop :=
  (∀ (d n g : ℕ) (B : RatMatrix d n), HasIndependentColumns B → P.Executes 0 (unary g, B) (solBd 0) (usvpVia g B).inr) ∧
  ∀ (d n g : ℕ) (γ : ℝ), 0 < γ → γ < g + 1 → Cook P (unary g) (uSVPIn n γ d) (BDDIn n (1 / γ) d)
    (fun B y => HasIndependentColumns y.1 ∧ latticeOf y.1 ≤ latticeOf B ∧ toSpace y.2 ∈ latticeOf B) (n * (2 * g + 1))

/-- Nothing is assumed; `n ≥ 2`, lattices of full rank, `log` is `logb 2`. [LM09] Theorem 4: for `γ > 2 √(n / log n)`,
`GapSVP_γ` reduces to `BDD_(√(n / log n) / γ)` in probabilistic polynomial time, with error at most `2⁻ⁿ`, and without
error on NO instances, by calls on the given lattice; the program is not told `γ`. The oracle solves all instances and
is stateless: it must not see the coins of the reduction. -/
@[expose] def Theorem4 (P : PolyOracleProgram) : Prop := ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 2 * √(n / Real.logb 2 n) < γ →
  (LM09.BDD n (√(n / Real.logb 2 n) / γ)).ForSolvers 1 fun 𝒪 =>
    ∀ x, (GapSVP n γ).IsInstance x → P.Executes 0 x (solBd 0) (gapVia x) ∧
      P.Runs 0 x 𝒪.spec (·.1 = x.1) (gapRounds n) fun μ =>
        1 - 2⁻¹ ^ n ≤ (GapSVP n γ).wins x μ ∧
          (γ * x.2 < successiveMinimum (latticeOf x.1) 1 → (GapSVP n γ).wins x μ = 1)

end QL.LM09

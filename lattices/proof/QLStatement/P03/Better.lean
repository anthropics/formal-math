/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Solvers
public import QLStatement.P03.Text.Two.BlackBox
public import QLStatement.P02.Text.Five
public import QLStatement.P03.Text.Two.Better

/-! TRUSTED. Paper 3, Section 21: black-box reductions, and what better reductions would give. -/

public section

namespace QL.P03

open QL.Common Alg

/-! ## Programs that write circuits -/

section

variable (G : Type) [Gates G] [Enc G] (κ C : ℕ) [Gates.Matrices G] (n₀ d : ℕ) (par : ℕ × ℕ → ℕ × ℕ) (e : ℕ)
  (M' : Crypto.Prog Empty Empty)

/-- Assumes nothing but the reduction `M'` in the hypothesis. P03 Theorem 21.2: three hosts for the reduction. `S M'`
carries out one step; `P₁ M'` computes `𝒱_I` by these steps and runs it, and `P₂ M'` is the algorithm of Theorem 4.7
with `𝒱_I` as the solver. In small ranks both return exact solutions. `C₁` and `c` are the constants of Theorem B and
Lemma 20.3. -/
structure IteratedBy [Draw.Reals] [P02.Rand.Logs] [P02.Reals] (C₁ : ℕ) (c : ℕ → ℕ) (a E : ℕ)
    (S P₁ P₂ : Crypto.Prog Empty Empty → Crypto.Prog Empty Empty) (Q₁ Q₂ : PolyQuantumProgram) : Prop where
  hosts : Plugged S ∧ Plugged P₁ ∧ Plugged P₂
  quick : Draw.Reals.Quick ∧ P02.Rand.Logs.Quick ∧ P02.Reals.Quick
  sivp : ∀ n, 1 ≤ n → QuasiSolves (P₁ M') E (SIVP n (n ^ a))
  svp : ∀ n, 1 ≤ n → QuasiSolves (P₂ M') E (SVP n (n ^ a))
  runs : ForMethods C₁ c <| Chosen κ (1 / κ) fun T C' K ε => WithCircuits (.of G) <| ∃ room move, ∃ k₁ ≥ 1, ∃ k₂ ≥ 1,
    ∃ lll : ℕ → QuantumCircuit G, ∀ n, largeF κ C n₀ ≤ n →
    let φ := (2 * n + 4) ^ d
    let γ : ℚ := 2 ^ seqF κ C n (stepsF κ n + 1)
    n ≤ φ ∧ StepRuns (G := G) room κ C n₀ d par move e M' T C' K ε (S M') n ∧
    ImplementsSolver (lll n) (SIVP n (2 ^ ((n + 1) / 2))) φ ∧
    (lll n).Made (implementation (fun B => .alone (lllSivp B)) fun B : RatMatrix n n => HasIndependentColumns B ∧
      bitSize B ≤ φ)
      ⟨0, 0, 0, []⟩ ∧ ∀ B : RatMatrix n n, HasIndependentColumns B →
    Iterates room κ C d par move M' k₁ (lll n) (P₁ M') Q₁ B
      (.asking (O := fun _ => Fin n → RatVector n) (solBd (ceilLog γ)) (query B)) ∧
    Iterates room κ C d par move M' k₂ (lll n) (P₂ M') Q₂ B
      (.asking (solBd (ceilLog γ)) (P02.Five.svpSivp γ B))
  exact : ∃ (sivp : ∀ n : ℕ, (SIVP n 1).Method) (svp : ∀ n : ℕ+, (SVP n 1).Method),
    (QuickExact id (SIVP · 1) ∧ QuickExact PNat.val fun n => SVP n 1) ∧ ∀ n : ℕ+, n < largeF κ C n₀ →
    ∀ B : RatMatrix n n, HasIndependentColumns B → Records G (P₁ M') Q₁ B ((sivp n).out B : Fin n → RatVector n) ∧
      Records G (P₂ M') Q₂ B ((svp n).out B : RatVector n)

end

/-! ## Black-box reductions -/

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

variable (G) in
/-- No assumption. P03, the first remark after Definition 21.1, for all pairs of problems whose objects are determined
by their codes and whose solutions are short (`ShortBy`). The programs depend on `R` and the exponents only: `M R d e`
for coherent calls, `M' R e` for an oracle. -/
@[expose]
def FromBlackBox (M : PolyOracleProgram → ℕ → ℕ → Crypto.Prog Empty Empty × ℕ)
    (M' : PolyOracleProgram → ℕ → Crypto.Prog Empty Empty × ℕ) :
    Prop := ∀ {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] [∀ i, Enc.Injective (I i)]
  [∀ i x, Enc.Injective (O i x)] [∀ i, Enc.Injective (I' i)] [∀ i x, Enc.Injective (O' i x)]
  (dom : ι → Prop) (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i)) R e, ShortBy dom P P' e →
  let makes (N : Crypto.Prog Empty Empty × ℕ) (how : ι → ℕ → QuantumCircuit G → QuantumCircuit G → Prop) :=
    NearLinearReduction G dom P P' N.1 N.2 ∧ WritesMade G N.2 (fun i b => dom i ∧ bitSize i ≤ b) P' N.1 how
  (∀ d, CoherentBy G dom P P' R d → makes (M R d e) (ByCalls (fun i => (P i).IsInstance) R d e)) ∧
    ((∀ i q, dom i → (P' i).IsInstance q → ∃ y, (P' i).IsSolution q y) →
      (∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3)) → makes (M' R e) (ByOracle (fun i => (P i).IsInstance) R e))

end QL.P03

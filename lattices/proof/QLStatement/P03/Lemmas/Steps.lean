/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Unfold
public import QLStatement.Base.Tie.Text.Queries
public import QLStatement.P03.Lemmas.Estimators
public import QLStatement.P03.Lemmas.Runs
public import QLStatement.P03.Text.One.Decode

/-! TRUSTED. Paper 3: Proposition 8.8, Lemma 11.1, the setting of Section 10. Nothing is assumed. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid MeasureTheory Real
open scoped InnerProductSpace

/-- P03 Proposition 8.8, with `τ2 = τ²` and `H2 = H²`. In part (a) the estimates are arbitrary. `l` is the list of the
calls in a run or in an initial part of a run. -/
structure Preprocesses [Enc ℝ] {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (τ2 δ H2 : ℝ) (hn : 0 < n) : Prop where
  /-- the steps that the algorithm leaves open can be carried out, and every run ends -/
  ends : (∀ q, ∃ x, anyAns B τ2 δ q x) ∧ ∃ u, (reduce B τ2 δ H2 hn).Unfolds (anyAns B τ2 δ) u
  /-- a rank-one update appends a row to `W` and leads to step 2 -/
  updates : ∀ ψ, AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ → ψ.W.length ≤ bigN n
  /-- step 4 is followed by step 5 with no rows -/
  visits : ∀ l o, (reduce B τ2 δ H2 hn).Shown (.queries (anyAns B τ2 δ)) l o →
    l.countP (· matches .inl (.inr ⟨_, _, []⟩)) ≤ bigN n + 1
  estimates : ∀ ψ, AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ →
    ∀ l o, (gather B τ2 δ ψ).Shown (.queries (anyAns B τ2 δ)) l o → l.countP (· matches .inr _) ≤ mbar n δ
  profile : ∀ ψ, AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ → IsSiegelReduced (Sp.c (ψ.G B τ2)) ∧ ψ.Profile B τ2 H2
  removal : ∀ ψ, AtRemoval B τ2 δ H2 hn (anyAns B τ2 δ) ψ → ψ.W ≠ [] →
    ∀ j, ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ < 2 ^ (n / 2 : ℝ) * √H2
  /-- part (b); there are runs with accurate estimates -/
  output : ∀ a, IsAcceptOn (latK B) a → δ ≤ adv (latK B) a √τ2 →
    let returns := (reduce B τ2 δ H2 hn).Out (goodAns B τ2 δ a)
    (∃ o, returns o) ∧ ∀ o, returns o → RedGood B τ2 δ H2 a o

/-- P03 Lemma 11.1. The integer `h_ψ` is the value of the polynomial `hPsi`, which `H` computes. -/
@[expose] def BoundedSizes (H : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  FPBy H C id (fun x : ℕ × ℕ × ℕ => hPsi x.1 x.2.1 x.2.2) ∧
  ∀ n (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ H2 : ℚ) (h₀ : ℕ), Data B τ2 → ∀ hp : Params n δ H2, 1 ≤ h₀ →
    ∀ ψ₀ ψ, DyadicRun B τ2 δ H2 hp.one_le h₀ ψ₀ → (shape B τ2 H2 ψ₀).Out (anyAns B τ2 δ) (.inr ψ) →
      EigenIn (ψ.G B τ2) (2 ^ (4 * n))⁻¹ (2 ^ (4 * n) / δ) ∧ Bounded B τ2 ψ (hPsi n h₀ (leafCount (B, τ2, δ)))

/-! ## Decoding -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- The setting of Section 10. -/
structure Gradients {m : ℕ} (M : Submodule ℤ V) (f : V → ℝ) (θ : ℝ) (ζ g : Fin m → V) (J : ℕ) : Prop where
  rank : 1 ≤ Module.finrank ℝ V
  spans : IsFullRankLattice M
  accept : IsAcceptOn (dual M) f
  pos : 0 < θ
  system : IsSystem f θ ζ g
  fine : FineJ J θ m

end QL.P03

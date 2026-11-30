/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Filtered
public import QLStatement.P01.Text.Three.Round
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Tie.Text.Expected

/-! TRUSTED. No machine here. Notions for the results of Section 19 of paper 1 on the texts of its algorithms. -/

public section

namespace QL

open Matrix NumberField Alg

/-- Convention 17.8, "one computes": for every sampling oracle the outputs of `t` satisfy `P` and its calls are made on
sampling instances; for Gaussian oracles the expected number of calls and rounds is finite. The programs that execute
these texts: `Part3.RunBy`. -/
structure Part3.Computes {α : Type} (t : Alg SamplingAndCoins α) (P : α → Prop) : Prop where
  outputs : t.Sure ⊤ P
  calls : ∃ D, t.Asks ⊤ (OnInstance D)
  lasVegas : ∃ T : ℕ, t.Expects gauss 1 1 0 T

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]

section

variable {𝒜 : Type} [Fintype 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)]
  (C : Filtered (EN k) ι 𝒜 κ) (a : ∀ α, MForm (EN k) (κ α)) (ρ : 𝒜 → ℚ) (B : Finset 𝒜)

/-- The data of Lemma 19.5: majorized forms on the `Σ_α` and numbers `ϱ_α ≥ Θ₀(N, m_Z) ε_α exp(Ω_α / 2)`. -/
structure Filtered.Given (m : ℝ) : Prop where
  one_le : 1 ≤ m
  card_le : ∀ α ∈ B, ∀ v, (C.Z α v).card ≤ m
  maj : ∀ α ∈ B, (C.L α).IsMajorized (a α)
  le : ∀ α ∈ B, Theta0 (2 ^ k) m * C.ε α * √(a α).s ≤ ρ α

end

namespace Part3

/-- A filtered space of forms on a lattice `M` of full rank with the metric `T`. -/
structure Space (k : ℕ) : Type 1 where
  (ι 𝒜 : Type)
  κ : 𝒜 → Type
  [fι : Fintype ι] [dι : DecidableEq ι] [eι : Enumeration ι] [cι : Enc ι] [f𝒜 : Fintype 𝒜] [o𝒜 : LinearOrder 𝒜]
  [fκ : ∀ α, Fintype (κ α)] [dκ : ∀ α, DecidableEq (κ α)] [eκ : ∀ α, Enumeration (κ α)] [cκ : ∀ α, Enc (κ α)]
  M : HermitianLattice (EN k) ι
  [full : M.Full]
  T : Matrix ι ι (EN k)
  over : M.metric.Over T
  C : Filtered (EN k) ι 𝒜 κ
  valid : C.Valid M

end Part3

end QL

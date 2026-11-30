/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Quotients
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QLStatement.P01.Lemmas.Descent.Sampling

/-! TRUSTED; no machine here. The lattices `(𝓞², 𝔤_ξ)` and their lines: notions for Proposition 22.8, Lemma 22.9 and
Lemma 22.12 (d) of paper 1. Here `N = 2^k`, and the module `Σ` is given in coordinates of `Σ_E`. -/

public section

namespace QL.Descent

open Matrix NumberField RankTwo Real

namespace Pair

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (d : Pair k ι)

namespace Valid

variable {d} {M : HermitianLattice (EN k) ι} (h : d.Valid M)
include h

theorem r_pos : 0 < d.r := two_pos.trans_le h.two_le_r

/-- The lattice `(𝓞², 𝔤_ξ)`. -/
noncomputable abbrev plane (ξ : ι → EN k) : HermitianLattice (EN k) (Fin 2) := RankTwo.plane h.r_pos (d.t ξ)

/-- The lattice `(𝓞², 𝔤_ξ)` has a line of degree at least `ϰ`. -/
@[expose] def HasLine (ϰ : ℝ) (ξ : ι → EN k) : Prop :=
  ∃ ℓ : (h.plane ξ).Saturated, moduleRank ℓ.1 = 1 ∧ ϰ ≤ (h.plane ξ).metric.degree ℓ.1

/-- The lines of `(𝓞², 𝔤_ξ)`. -/
abbrev Line (ξ : ι → EN k) : Type := {ℓ : (h.plane ξ).Saturated // moduleRank ℓ.1 = 1}

/-- The lines of `(𝓞², 𝔤_ξ)` and of `(𝓞², 𝔤_ξ')` have the same degrees. -/
@[expose] def SameDegrees (ξ ξ' : ι → EN k) : Prop :=
  ∃ e : h.Line ξ ≃ h.Line ξ', ∀ ℓ, (h.plane ξ').metric.degree (e ℓ).1.1 = (h.plane ξ).metric.degree ℓ.1.1

/-- `ξ` and `ξ'` agree in what fixes the events of Lemma 22.12 (d): the functional `ξ°`, the degrees of the lines of
`(𝓞², 𝔤_ξ)` and the restriction to `Γ`. -/
structure Alike (ξ ξ' : ι → EN k) : Prop where
  circ : d.circ ξ = d.circ ξ'
  degrees : h.SameDegrees ξ ξ'
  kernel : ∀ x ∈ M.carrierModule, d.χ ⬝ᵥ x = 0 → ξ ⬝ᵥ x = ξ' ⬝ᵥ x

/-- The event `A` is determined by `ξ°`, the degrees of the lines of `(𝓞², 𝔤_ξ)` and the restriction of `ξ` to `Γ`. -/
@[expose] def Determined (A : Set (ι → EN k)) : Prop :=
  ∀ ξ ∈ dualModule M.carrierModule, ∀ ξ' ∈ dualModule M.carrierModule, h.Alike ξ ξ' → (ξ ∈ A ↔ ξ' ∈ A)

end Valid

/-- The hypotheses of Lemma 22.9 on `𝗄'` and the metric `H' = q + 2 χ²/𝗄'²`. -/
structure NoLine (d : Pair k ι) (M : HermitianLattice (EN k) ι) (k' : ℝ) (H : Metric (EN k) ι) : Prop where
  pos : 0 < k'
  le : k' ≤ d.kk
  gram_eq : ∀ v, H.gram v = d.q.map v + (2 / k' ^ 2) • sqf (atPlace v d.χ)
  deg_le : ∀ Y : M.Saturated, moduleRank Y.1 = 1 → H.degree Y.1 ≤ 0

/-- The number `ς_0` of Lemma 22.9, with `ς_0² = max_v Φ'_v(u, u) + 2⁸ N/𝗄'²`. -/
@[expose]
noncomputable def width (d : Pair k ι) (k' : ℝ) : ℝ := √((⨆ v : Place (EN k), v d.uu) + 2 ^ 8 * 2 ^ k / k' ^ 2)

end Pair

end QL.Descent

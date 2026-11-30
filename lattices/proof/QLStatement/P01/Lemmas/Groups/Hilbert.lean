/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Group

/-! TRUSTED; no machine here. Paper 1, Definition 3.1 and the operators of Lemma 4.2 in every Hilbert space. -/

public section

namespace QL.Sieve

open F2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definition 3.1 in every Hilbert space; `Hides` is the case of a register (`exists_onSpace`). -/
structure HidesIn {Γ : Type} [Group Γ] (Δ : Γ →* H ≃ₗᵢ[ℂ] H) (K : Subgroup Γ) (Φ : H) : Prop where
  unit : ‖Φ‖ = 1
  one : ∀ g ∈ K, inner ℂ Φ (Δ g Φ) = 1
  zero : ∀ g ∉ K, inner ℂ Φ (Δ g Φ) = 0

/-- `P_η Ξ = 2^(-r²) ∑ z, (-1)^(η·z) Δ(2^i z) Ξ` (Lemma 4.2). -/
@[expose] noncomputable def isotypicPart {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (Δ : Gamma G k → H ≃ₗᵢ[ℂ] H) (i : ℕ)
    (η : V (r * r)) (Ξ : H) : H :=
  ((2 : ℂ) ^ r ^ 2)⁻¹ • ∑ z, (-1 : ℂ) ^ (η ⬝ᵥ z).val • Δ (Gamma.digit G k i z) Ξ

end QL.Sieve

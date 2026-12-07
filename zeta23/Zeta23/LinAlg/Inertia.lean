/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were produced first, as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper —
like all Lean code in this repository, written by Claude, under the direction of the paper's authors — and are
incorporated here unchanged; they have no upstream outside this project (see README § Provenance and attribution).
-/
import Zeta23.LinAlg.Sylvester

/-!
# Inertia under pull-back (paper §3, `lem:inertia`)

For a Hermitian form `Q` on `ℂᵐ` and a linear map `𝒜 : U → ℂᵐ`, the positive
index of the pulled-back form `Q ∘ 𝒜` is at most the positive index of `Q`.

## Matrix formulation

If `Q : Matrix m m 𝕜` is Hermitian and `B : Matrix m d 𝕜` represents a linear
map `𝕜ᵈ → 𝕜ᵐ`, then `BᴴQB` is the matrix of the pulled-back form on `𝕜ᵈ`,
and `n₊(BᴴQB) ≤ n₊(Q)`.

## Proof

Via the subspace characterization of `posIndex` (`Sylvester.lean`):
- Let `Vp := range (BᴴQB)₊`, which has dimension `posIndex h(BᴴQB)` and on
  which `BᴴQB` is positive definite (`posDefOn_range_hermPosPart`).
- For `x ∈ Vp ∖ {0}`: `(Bx)ᴴQ(Bx) = xᴴ(BᴴQB)x > 0`, so `Bx ≠ 0`; hence
  `B|_{Vp}` is injective.
- `B(Vp) ⊆ 𝕜ᵐ` has dimension `= dim Vp` and `Q` is positive definite on it.
- By `finrank_le_posIndex_of_posDefOn hQ`, `dim B(Vp) ≤ posIndex hQ`.
-/

noncomputable section

open Matrix Finset Submodule
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m d : Type*} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]

/-- **Subadditivity of the positive index** (paper §3, after `lem:inertia`).
`n₊(Q₁ + Q₂) ≤ n₊(Q₁) + n₊(Q₂)`. -/
theorem posIndex_add_le {Q₁ Q₂ : Matrix m m 𝕜}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) :
    posIndex (hQ₁.add hQ₂) ≤ posIndex hQ₁ + posIndex hQ₂ := by
  obtain ⟨Vp, hposV, hdimV⟩ := posIndex_eq_max_finrank_posDefOn (hQ₁.add hQ₂)
  rw [← hdimV]
  set P := hermPosPart hQ₁ + hermPosPart hQ₂
  have hPsub_psd : (P - (Q₁ + Q₂)).PosSemidef := by
    rw [show P - (Q₁ + Q₂) = hermNegPart hQ₁ + hermNegPart hQ₂ by
      simp only [P, ← hermPosPart_sub_hermNegPart hQ₁, ← hermPosPart_sub_hermNegPart hQ₂]; abel]
    exact (hermNegPart_posSemidef hQ₁).add (hermNegPart_posSemidef hQ₂)
  calc Module.finrank 𝕜 Vp ≤ P.rank := finrank_le_rank_of_posDefOn hposV hPsub_psd
    _ ≤ (hermPosPart hQ₁).rank + (hermPosPart hQ₂).rank :=
        (Submodule.finrank_mono fun _ h => by
          rcases h with ⟨x, hx⟩; rw [← hx]; simp only [P, mulVecLin_apply, add_mulVec]
          exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩).trans
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
    _ = posIndex hQ₁ + posIndex hQ₂ := by rw [rank_hermPosPart, rank_hermPosPart]

end RHLinalg

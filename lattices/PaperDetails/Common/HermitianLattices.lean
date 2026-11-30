/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Forms
public import PaperDefs.P01.Hermitian
public import PaperDetails.Common.Saturated

/-! # Vectors and forms at a place, spans and intersections, beyond `PaperDefs/P01/Hermitian` (paper 1) -/

@[expose] public section

namespace QL

open NumberField Module Matrix

attribute [ext] Metric HermitianLattice

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι κ : Type}

/-- A vector over `E` at the place `v`. -/
def atPlace (v : E →+* K) : (ι → E) →ₛₗ[v] (ι → K) :=
  ⟨(castVec v).toAddHom, fun a x => funext fun i => map_mul v a (x i)⟩

/-- `X ⊗_v K`, the span of `X` at `v`. -/
def spanAt (X : Submodule (𝓞 E) (ι → E)) (v : E →+* K) : Submodule K (ι → K) := Submodule.span K ((v ∘ ·) '' X)

section

variable [NumberField E]

variable (E 𝕜) in
/-- All embeddings of `E` have values in `𝕜`: either `𝕜 = ℂ`, or `E` is totally real. -/
class AllPlaces : Prop where
  card_eq : Fintype.card (Place E 𝕜) = finrank ℚ E

end

namespace Metric

variable [Fintype ι] (h : Metric E ι 𝕜)

/-- `h_v(x, y)` for vectors over `𝕜`; it is linear in `x`. -/
noncomputable def form (v : Place E 𝕜) (x y : ι → 𝕜) : 𝕜 := (h.gram v).sesq (starRingEnd 𝕜) y x

/-- `h_v(x, y)` for vectors over `E`. -/
noncomputable def bilinearAt (v : Place E 𝕜) (x y : ι → E) : 𝕜 := h.form v (atPlace v x) (atPlace v y)

/-- The Gram matrix `(h_v(e_i, e_l))` of a family. -/
noncomputable def gramOf (v : Place E 𝕜) (e : κ → ι → E) : Matrix κ κ 𝕜 := .of fun i l => h.bilinearAt v (e i) (e l)

end Metric

namespace HermitianLattice

/-- The form `F` has values in `𝓞` on `M × M` (Definition 15.4). -/
def HasIntegralValues (M : HermitianLattice E ι 𝕜) [Fintype ι] (F : Matrix ι ι E) : Prop :=
  ∀ x ∈ M.carrierModule, ∀ y ∈ M.carrierModule, IsIntegral ℤ (x ⬝ᵥ F *ᵥ y)

variable (M : HermitianLattice E ι 𝕜)

/-- The saturated submodules of `M`, as a bounded lattice. -/
abbrev Saturated : Type := Sat M.carrierModule E

/-- The space `M_E` that `M` spans. -/
def span : Submodule E (ι → E) := Submodule.span E (M.carrierModule : Set (ι → E))

/-- The lattice spans `E^ι`. -/
class Full : Prop where
  span_eq : M.span = ⊤

/-- The space `M ⊗_v K`; at a real place it is the space `M_v` of Definition 10.3. -/
abbrev fiber (v : E →+* K) : Submodule K (ι → K) := spanAt M.carrierModule v

/-- `M ∩ S` for a subspace `S`. -/
def intersection (S : Submodule E (ι → E)) : Submodule (𝓞 E) (ι → E) := M.carrierModule ⊓ S.restrictScalars (𝓞 E)

/-- `M ∩ S` as a saturated submodule. -/
def saturatedCut (S : Submodule E (ι → E)) : M.Saturated := ⟨M.intersection S, isSaturated_inf _ S⟩

end HermitianLattice

end QL

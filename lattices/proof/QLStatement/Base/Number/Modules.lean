/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Places
public import QLStatement.Base.Number.Slopes
public import PaperDetails.Common.Metrics

/-! TRUSTED. No machine here. Lattices over the ring of integers of a number field, beyond `PaperDefs/P01/Hermitian`
and `PaperDetails/Common/Metrics` (paper 1, Definitions 10.3, 10.4, 15.4, 15.8).

Ranges. A metric is given on all of `E^ι`; only its restriction to the span of the module matters (`IsMetricOn`).
`mean`, `inner`, `deg` and `submoduleSlope` have their meaning under `AllPlaces`, the slope for `X ≠ 0`; `dualModule X`
is the dual module if `X` has full rank; `TotLe` compares forms on the whole space (on `M_v`: `IsAtMostAt`);
`log 0 = 0`, where the paper writes `-∞`. -/

public section

namespace QL

/-! ## Metrics; rank and degree -/

section

open NumberField Module Matrix
open scoped Kronecker InnerProductSpace nonZeroDivisors ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type}

namespace Metric

/-- The metric `∑ x_i ȳ_i`. -/
@[expose] def std [DecidableEq ι] : Metric E ι 𝕜 := ⟨fun _ => 1, fun _ => PosDef.one, fun _ => transpose_one.symm⟩

theorem over_ofE (G : Matrix ι ι E) (hG : TotPos G) : (ofE G hG).Over G := fun _ => rfl

variable [Fintype ι] [NumberField E] (h : Metric E ι 𝕜)

/-- The Euclidean inner product `mean_v Re h_v(x, y)` (Definition 15.4). -/
@[expose] noncomputable def inner (x y : ι → E) : ℝ := mean fun v => RCLike.re (h.bilinearAt v x y)

end Metric

end

/-! ## Lattices and saturated submodules -/

section

open NumberField Module Matrix

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type}

theorem mem_directSumOfIdeals {𝔞 : ι → FractionalIdealOf E} {x : ι → E} : x ∈ directSumOfIdeals 𝔞 ↔ ∀ i, x i ∈ 𝔞 i := by
  simp [directSumOfIdeals, Submodule.mem_pi]

variable [NumberField E] [Fintype ι]

theorem fg_directSumOfIdeals (𝔞 : ι → FractionalIdealOf E) : (directSumOfIdeals 𝔞).FG :=
  Submodule.fg_pi fun i => (FractionalIdeal.isNoetherian (𝔞 i)).noetherian ⊤ |> fun h => (Submodule.fg_top _).1 h

namespace HermitianLattice

variable (M : HermitianLattice E ι 𝕜)

/-- The lattice `⨁ 𝔞_i e_i ⊆ E^ι` with the metric `h` (Definition C.2). -/
@[expose] def ofIdeals (𝔞 : ι → FractionalIdealOf E) (h : Metric E ι 𝕜) : HermitianLattice E ι 𝕜 :=
  ⟨directSumOfIdeals 𝔞, fg_directSumOfIdeals 𝔞, h⟩

/-- The lattice `𝓞^ι` with the metric `h`. -/
@[expose] def free (h : Metric E ι 𝕜) : HermitianLattice E ι 𝕜 := ofIdeals (fun _ => 1) h

omit [NumberField E] in
/-- A lattice that contains a nonzero multiple of every unit vector has full rank. -/
theorem full_of_single [DecidableEq ι] (h : ∀ i, ∃ a : E, a ≠ 0 ∧ Pi.single i a ∈ M.carrierModule) : M.Full := by
  refine ⟨eq_top_iff.2 fun z _ => ?_⟩
  rw [pi_eq_sum_univ' z]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨a, h0, ha⟩ := h i
  exact (Submodule.smul_mem_iff _ h0).1 (Submodule.subset_span (by simpa [← Pi.single_smul] using ha))

theorem full_ofIdeals {𝔞 : ι → FractionalIdealOf E} (h𝔞 : ∀ i, 𝔞 i ≠ 0) (h : Metric E ι 𝕜) : (ofIdeals 𝔞 h).Full := by
  classical
  refine full_of_single _ fun i => ?_
  obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff _).1 (FractionalIdeal.coeToSubmodule_ne_bot.2 (h𝔞 i))
  refine ⟨a, h0, mem_directSumOfIdeals.2 fun j => ?_⟩
  by_cases hj : j = i
  · simpa [hj] using ha
  · simpa [hj] using FractionalIdeal.zero_mem _

/-- The degree. -/
noncomputable abbrev deg : ℝ := M.metric.degree M.carrierModule

end HermitianLattice

end

/-! ## Lists of subspaces -/

namespace HermitianLattice

open Module NumberField

variable {E ι : Type} [Field E]

open Classical in
/-- The set of the saturated submodules `U ∩ S`, `S ∈ l`. -/
@[expose]
noncomputable def satSet (U : HermitianLattice E ι) (l : List (Submodule E (ι → E))) : Finset U.Saturated :=
  (l.map U.saturatedCut).toFinset

end HermitianLattice

/-! ## The degree on the saturated submodules -/

section

open NumberField

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι]

/-- What Section 10 proves of the rank and the degree of the saturated submodules of `M`. -/
structure HermitianLattice.DegreeLaws (M : HermitianLattice E ι 𝕜) : Prop where
  rk_bot : QL.moduleRank (⊥ : M.Saturated).1 = 0
  deg_bot : M.metric.degree (⊥ : M.Saturated).1 = 0
  rk_strictMono : StrictMono fun W : M.Saturated => QL.moduleRank W.1
  rk_modular :
    ∀ a b : M.Saturated, QL.moduleRank a.1 + QL.moduleRank b.1 = QL.moduleRank (a ⊓ b).1 + QL.moduleRank (a ⊔ b).1
  supermodular :
    ∀ a b : M.Saturated, M.metric.degree a.1 + M.metric.degree b.1 ≤
      M.metric.degree (a ⊓ b).1 + M.metric.degree (a ⊔ b).1
  finite_le : ∀ c : ℝ, {W : M.Saturated | c ≤ M.metric.degree W.1}.Finite
  exists_rk : ∀ g ≤ QL.moduleRank (⊤ : M.Saturated).1, ∃ W : M.Saturated, QL.moduleRank W.1 = g

/-- A theorem that the definitions below need; the library proves it. The instance stands in
`QL/Lattice/Hermitian/Degree/Laws` (`degreeLaws`). -/
class DegreeFacts : Prop where
  laws : ∀ {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] (M : HermitianLattice E ι 𝕜),
    M.DegreeLaws

variable [DegreeFacts] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)

/-- Rank and degree on the saturated submodules of `M`. -/
@[expose] noncomputable def HermitianLattice.degree : Degree M.Saturated :=
  { DegreeFacts.laws M with rk W := QL.moduleRank W.1, deg W := M.metric.degree W.1 }

/-- `μ_max(M)`. -/
noncomputable abbrev HermitianLattice.muMax : EReal := M.degree.muMax

/-- `μ_min(M)`. -/
noncomputable abbrev HermitianLattice.muMin : EReal := M.degree.muMin

/-- `M` is nonzero and semistable. -/
abbrev HermitianLattice.Semistable : Prop := M.degree.Semistable

/-- The canonical polygon `p_M`. -/
noncomputable abbrev HermitianLattice.polygon : ℕ → ℝ := M.degree.polygon

/-- The polygon `p_𝒲`. -/
noncomputable abbrev HermitianLattice.polygonOf (𝒲 : Finset M.Saturated) : ℕ → ℝ := M.degree.polygonOf 𝒲

end

/-! ## Integral forms -/

open Matrix NumberField
open scoped MatrixOrder Kronecker

variable {E : Type} [Field E] {ι : Type}

/-- `F ≤ G` for forms over `E` on the whole space: `G_v - F_v` is positive semidefinite at every place (Definition
15.4). -/
@[expose] def TotLe (F G : Matrix ι ι E) : Prop := ∀ v : Place E, F.map v ≤ G.map v

/-- `±F ≤ G` (Definition 15.4). -/
@[expose] def AbsLe (F G : Matrix ι ι E) : Prop := TotLe F G ∧ TotLe (-F) G

end QL

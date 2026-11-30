/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Forms

/-! TRUSTED. No machine here. The hypotheses and outputs of randomized roundings; filtered spaces of forms (paper 1,
Proposition 19.3, Definition 19.4). -/

public section

namespace QL

open Matrix NumberField
open scoped MatrixOrder

variable {E : Type} [Field E] {ι : Type} [Fintype ι]

open Classical in
/-- The map `ι_v` on `Σ_v^*` that an `E`-linear map `ι` from functionals to forms induces at the place `v`. -/
@[expose] noncomputable def liftAt {κ : Type} (lift : (ι → E) →ₗ[E] Matrix κ κ E) (v : Place E) (u : ι → ℝ) :
    Matrix κ κ ℝ := ∑ i, u i • (lift (Pi.single i 1)).map v

namespace NLat

variable {κ : Type} (S : NLat E ι) (lift : (ι → E) →ₗ[E] Matrix κ κ E) (A : Matrix κ κ E)

/-- The hypotheses of Proposition 19.3 on `ι`, `A`, `ε_ι`, `m_Z`. -/
structure RoundingData (ε m : ℝ) : Prop where
  inj : Function.Injective lift
  symm : ∀ u, (lift u).IsSymm
  pos : TotPos A
  ε_pos : 0 < ε
  one_le : 1 ≤ m
  /-- (19.3) -/
  operator : ∀ v : Place E, ∃ Z : Finset (ι → ℂ), ↑Z ⊆ S.P v ∧ (Z.card : ℝ) ≤ m ∧ ∀ u : ι → ℝ,
    liftAt lift v u ≤ (ε * supFun Z u) • A.map v ∧ -liftAt lift v u ≤ (ε * supFun Z u) • A.map v

/-- The output of Proposition 19.3: `χ ∈ Σ^∨` with `±ι(χ - c) ≤ ϱ A`. -/
structure Rounded [CharZero E] (ρ : ℚ) (c χ : ι → E) : Prop where
  mem : χ ∈ dualModule S.carrierModule
  le : AbsLe (lift (χ - c)) ((ρ : E) • A)

end NLat

namespace Filtered

variable [CharZero E] {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
  (C : Filtered E ι 𝒜 κ)

/-- The space `𝒮`. -/
@[expose] def space : Submodule E (Matrix ι ι E) where
  carrier := {F | C.symm → F.IsSymm}
  add_mem' hF hG h := (hF h).add (hG h)
  zero_mem' _ := isSymm_zero
  smul_mem' a _ hF h := (hF h).smul a

/-- `(u_α) ↦ ∑ ι_α(u_α)`. -/
@[expose] def total : (∀ α, κ α → E) →ₗ[E] Matrix ι ι E := ∑ α, C.lift α ∘ₗ LinearMap.proj α

/-- The forms in `𝒮` whose components outside `U` are zero. -/
@[expose] noncomputable def on (U : Set 𝒜) : Submodule E (Matrix ι ι E) :=
  C.space ⊓ ⨅ α ∉ U, LinearMap.ker (C.comp α)

/-- `𝒮^{≥ α}`. -/
noncomputable abbrev ge (α : 𝒜) := C.on (Set.Ici α)

/-- `𝒮^{> α}`. -/
noncomputable abbrev gt (α : 𝒜) := C.on (Set.Ioi α)

/-- Definition 19.4: `C` is a filtered space of forms on the lattice `M`, which is meant to be of full rank. -/
structure Valid (M : HermitianLattice E ι) : Prop where
  /-- `Σ_α ≠ 0` -/
  nonempty : ∀ α, Nonempty (κ α)
  /-- (i) the sum is direct, with the components `comp`; in particular the `ι_α` are injective -/
  comp_total : ∀ u α, C.comp α (C.total u) = u α
  /-- (i) the sum is `𝒮` -/
  range_total : LinearMap.range C.total = C.space
  theta_inj : ∀ α, Function.Injective (C.theta α)
  ε_pos : ∀ α, 0 < C.ε α
  /-- (ii) -/
  theta_val : ∀ α, ∀ χ ∈ dualModule (C.L α).carrierModule, M.HasIntegralValues (C.theta α χ)
  /-- (ii); with (i) it gives `ϑ_α(u) ∈ 𝒮` -/
  theta_sub : ∀ α u, C.theta α u - (2 : E) • C.lift α u ∈ C.gt α
  /-- (iii) -/
  Z_sub : ∀ α v, ↑(C.Z α v) ⊆ (C.L α).P v
  /-- (iii) -/
  normLe : ∀ α (v : Place E) (u : κ α → ℝ),
    NormLe (M.metric.gram v) (liftAt (C.lift α) v u) (C.ε α * supFun (C.Z α v) u)

end Filtered

end QL

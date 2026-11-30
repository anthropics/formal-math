/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.NumberField
public import PaperDetails.Common.NumberField

/-! TRUSTED; no machine here. Points of `K_ℝ` by their components, operations with ideals, the discrete Gaussian with a
center on the lattice that a family spans. -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

/-! ## The places -/

section
variable {K : Type} [Field K]

/-- `K_v` inside `ℂ`. -/
@[expose] def completionAt (v : InfinitePlace K) : Submodule ℝ ℂ where
  carrier := {u | v.IsReal → u.im = 0}
  add_mem' hx hy hv := by simp [hx hv, hy hv]
  zero_mem' _ := rfl
  smul_mem' r x hx hv := by simp [hx hv]

open Classical in
/-- The point with the components `f v` (their real parts at the real places). -/
@[expose] noncomputable def RealAlgebra.ofFun (f : InfinitePlace K → ℂ) : RealAlgebra K :=
  ⟨fun v => if v.IsReal then (f v).re else f v, fun v hv => by simp [hv]⟩

open Classical in
/-- `ι_v(u)` -/
@[expose] noncomputable def RealAlgebra.single (v : InfinitePlace K) (u : ℂ) : RealAlgebra K := .ofFun (Pi.single v u)

open Classical ComplexConjugate in
/-- P01 Definition 29.1: the component `x_σ`; the embedding `σ`, extended to `K_ℝ`. -/
@[expose] noncomputable def RealAlgebra.ev (x : RealAlgebra K) (σ : K →+* ℂ) : ℂ :=
  if σ = (InfinitePlace.mk σ).embedding then x.at (.mk σ) else conj (x.at (.mk σ))

end

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-! ## Ideals -/

/-- The image `τ(I)` of a fractional ideal under an isomorphism. -/
@[expose] noncomputable def mapIdeal {K' : Type} [Field K'] [NumberField K'] (τ : K ≃ₐ[ℚ] K')
    (I : FractionalIdealOf K) : FractionalIdealOf K' :=
  ringEquivOfRingEquiv K K' (RingOfIntegers.mapRingEquiv τ.toRingEquiv) I

/-- The fractional ideal that a family generates. -/
@[expose] noncomputable def spanIdeal (b : Fin n → K) : FractionalIdealOf K := ∑ i, spanSingleton (𝓞 K)⁰ (b i)

/-- `𝔞^∨ = 𝔞⁻¹ R^∨`, the dual ideal of P01 Definition 29.1 by `mem_vee`. -/
@[expose] noncomputable def vee (I : FractionalIdealOf K) : FractionalIdealOf K := I⁻¹ * codifferent K

/-! ## Gaussians -/

/-- The discrete Gaussian of width `r` with the center `w` on the lattice that `b` spans (`idealAt_eq_spanAt`). -/
@[expose] noncomputable def spanAt (b : Fin n → K) (r : ℝ) (w : RealAlgebra K) : PMF K :=
  (gaussianLaw fun z : Fin n → ℤ => ‖ι₀ (∑ i, z i • b i) - w‖ ^ 2 / r ^ 2).map fun z => ∑ i, z i • b i

end QL.NumberFields

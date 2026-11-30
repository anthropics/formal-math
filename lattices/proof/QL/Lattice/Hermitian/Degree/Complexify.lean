/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Laws
public import QL.LinAlg.Positive.Hermitian
public import QL.LinAlg.Positive.Complex

/-! # A lattice over a totally real field as a lattice with metrics over `ℂ` -/

public section

namespace QL

open Matrix NumberField Module
open scoped ComplexOrder

variable {E : Type} [Field E] [IsTotallyReal E] {ι : Type}

/-- A metric over a totally real field as a Hermitian metric. -/
@[expose] noncomputable def Metric.complexify [Fintype ι] (h : Metric E ι) : Metric E ι ℂ :=
  ⟨fun v => (h.gram (realPlace v)).map (↑), fun _ => (h.posDef _).map_algebraMap, fun v => by
      rw [show star v = v from IsTotallyReal.complexEmbedding_isReal v]
      exact (Matrix.IsSymm.map (h.posDef _).isHermitian _).symm⟩

/-- A lattice over a totally real field as a Hermitian lattice. -/
@[expose] noncomputable def HermitianLattice.complexify [Fintype ι] (M : HermitianLattice E ι) :
    HermitianLattice E ι ℂ :=
  ⟨M.carrierModule, M.finitelyGenerated, M.metric.complexify⟩

namespace Metric

variable [Fintype ι] (h : Metric E ι)

theorem bilinearAt_complexify (v : Place E ℂ) (x y : ι → E) :
    h.complexify.bilinearAt v x y = h.bilinearAt (realPlace v) x y := by
  simp [Metric.bilinearAt, Metric.form_eq, complexify, dotProduct, mulVec, ← coe_realPlace]

variable [NumberField E] {X : Submodule (𝓞 E) (ι → E)}

theorem inner_complexify (x y : ι → E) : h.complexify.inner x y = h.inner x y := by
  simp only [inner, bilinearAt_complexify, RCLike.re_to_complex, Complex.ofReal_re, RCLike.re_to_real,
    mean_realPlace fun v => h.bilinearAt v x y]

theorem covol_complexify (hX : X.FG) : h.complexify.covol X = h.covol X := by
  have := finite_int_of_fg hX
  rw [← sq_eq_sq₀ (h.complexify.covol_pos hX).le (h.covol_pos hX).le, h.covol_sq (finBasis ℤ X),
    h.complexify.covol_sq (finBasis ℤ X)]
  simp only [inner_complexify]

theorem deg_complexify (hX : X.FG) : h.complexify.degree X = h.degree X := by
  rw [deg_eq_covol _ hX, h.covol_complexify hX, deg_eq_covol _ hX]

end Metric

namespace HermitianLattice

variable [Fintype ι] (M : HermitianLattice E ι)

theorem isSat_complexify {W : Submodule (𝓞 E) (ι → E)} : M.complexify.IsSaturated W ↔ M.IsSaturated W := Iff.rfl

instance [h : M.Full] : M.complexify.Full := ⟨h.span_eq⟩

/-- The saturated submodules are the same. -/
@[expose] def complexifySat : M.Saturated ≃o M.complexify.Saturated := .refl _

variable [NumberField E]

/-- Ranks and degrees of the saturated submodules are the same. -/
@[expose] noncomputable def complexifyIso : Degree.Iso M.degree M.complexify.degree :=
  .ofSurjective M.complexifySat.toOrderEmbedding M.complexifySat.surjective (fun _ => rfl)
    fun W => (M.metric.deg_complexify (M.fg_of_le W.2.le)).symm

theorem muMax_complexify : M.complexify.muMax = M.muMax := M.complexifyIso.muMax_eq.symm

theorem polygon_complexify : M.complexify.polygon = M.polygon := M.complexifyIso.polygon_eq.symm

end HermitianLattice

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Ideal.Gauss
public import QL.Algo.Draw.Gaussian.Int
public import QL.Lattice.Lwe.Torus
public import QL.Algo.Lattice.Basis.FullRank
public import QL.Algo.Lattice.Basis.Solve
public import QL.Algo.Lattice.Rat.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import QL.Lattice.Slope.PolygonOf
public import QL.Lattice.Smoothing.Smooth
public import QL.Gauss.Int.Mass
import QL.Algo.Lattice.Data.Basis
import QL.Gauss.Int.Law
import QL.Lattice.Reduce.Reduced
public import PaperDetails.Common.Norms
import QL.Host.Stacks.Given
public import QL.P01.Trace.Basic

/-! # What some trusted definitions mean, in trusted words -/

public section

namespace QL.Consistency

open Real Module MeasureTheory Euclid

/-- GUARD. Reading of `gaussianLaw`: if the mass is finite, the probabilities are proportional to `exp (-π q x)`. -/
theorem gaussLaw_spec {α : Type} [Nonempty α] {q : α → ℝ} (h : Summable fun x => exp (-π * q x)) :
    (∀ x, (gaussianLaw q).real x = exp (-π * q x) / gaussianSum q) ∧
      ∀ A : Set α, (gaussianLaw q).prob A = gaussianSum (fun x : A => q x) / gaussianSum q :=
  ⟨gaussianLaw_real h, pr_gaussianLaw h⟩

/-- GUARD. Reading of `integerGaussianAt`, the discrete Gaussian on `ℤ` of width `s` with the center `c`, and of
`integerGaussian`, which has the center `0`. -/
theorem intLaw_spec {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (integerGaussianAt s c = gaussianLaw fun z : ℤ => (z - c) ^ 2 / s ^ 2) ∧
    (∀ z : ℤ, (integerGaussianAt s c).real z = exp (-π * ((z - c) ^ 2 / s ^ 2)) / intMass s c) ∧
    integerGaussianAt s 0 = integerGaussian s :=
  ⟨QL.integerGaussianAt_eq hs c, integerGaussianAt_real hs c, integerGaussianAt_zero s⟩

/-- GUARD. Reading of `gaussianMeasure` on the line. -/
theorem gaussMeasure_real (s : ℝ) : gaussianMeasure ℝ s = Common.realGaussian s := gaussianMeasure_real s

/-- GUARD. Reading of `PMF.avg`: the mixture of a measurable family of laws. -/
theorem avg_apply {X α : Type} [MeasurableSpace X] [Countable α] [Nonempty α] (ν : Measure X) [IsProbabilityMeasure ν]
    {K : X → PMF α} (h : ∀ a, Measurable fun x => K x a) (a : α) : PMF.avg ν K a = ∫⁻ x, K x a ∂ν :=
  PMF.avg_apply ν h a

section

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}

/-- GUARD. Reading of `successiveMinimum` and `normalizedDet`: `λ_j` is attained, and `nd(L)^(rk L)
= covol L`. -/
theorem lam_nd_spec (h : IsDiscreteLattice L) :
    normalizedDet L ^ latticeRank L = covolume L ∧ ∀ j, 1 ≤ j → j ≤ latticeRank L →
    IsLeast {l | j ≤ finrank ℝ (Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})} (successiveMinimum L j) :=
  ⟨h.nd_pow, fun _ => isLeast_lam h⟩

/-- GUARD. `ε_L(s) ≤ ε` means `s ≥ η_ε(L)`. -/
theorem flat_le_iff (h : IsDiscreteLattice L) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    flatness L s ≤ ε ↔ smoothingParameter ε L ≤ s :=
  Euclid.flatness_le_iff h hs hε

omit [FiniteDimensional ℝ F] in
/-- GUARD. Reading of `IsSiegelReduced`: it holds for bases that are reduced in the sense of [LLL82]. -/
theorem isRed_of_isLLL {k : ℕ} {b : Fin k → F} (hb : LinearIndependent ℝ b) (h : IsLLL (Matrix.gram ℝ b)) :
    IsSiegelReduced b :=
  Euclid.IsSiegelReduced.of_gram hb h

end

/-- GUARD. Reading of `latticeWithNorm` and `qlat`: the lattice of the columns, as points and as rational vectors. -/
theorem mem_latP_iff {d n : ℕ} (p : ENNReal) (B : RatMatrix d n) (v : RatVector d) :
    toLpSpace p v ∈ latticeWithNorm p B ↔ v ∈ Common.qlat B := Common.mem_latticeWithNorm

/-- CONSISTENCY. Reading of `TimeWithOracles`: without a named bound the memory is not restricted. -/
theorem timeWithOracles_iff {Ω α β : Type} [DecidableEq Ω] [Enc α] [Enc β] {ar : Crypto.Arity Ω Empty}
    {P : Crypto.Prog Ω Empty} {x : α} {T : ℝ} {ok : β → Prop} {told : List ℕ} :
    TimeWithOracles ar P x T ok told ↔ ∃ S, TimeWithOracles ar P x T ok told S :=
  ⟨fun h => ⟨T, h⟩, fun ⟨_, h⟩ => h.later⟩

/-- GUARD. Reading of `SVP`: every instance has a solution. -/
theorem total_SVP {d n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ : 1 ≤ γ) : (Common.SVPIn n γ d).Total := Common.total_SVP hn hγ

/-- GUARD. Reading of `lweTorusAt`: the law of samples on the torus, cut after `p` binary places. -/
theorem lweTorusAt_spec {k q : ℕ} [NeZero q] (s : Fin k → ZMod q) (m p : ℕ) (α : ℝ) :
    (Measure.pi fun _ : Fin m => Common.torusSample α s).map (Common.truncAll p) =
      (Common.lweTorusAt m q p α s).toMeasure :=
  Common.pi_torusSample_map_truncAll s m p α

/-- GUARD. Reading of `firstMinimum` and `lastMinimum`. -/
theorem ideal_spec {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} (hI : I ≠ 0) :
    successiveMinimum (NumberFields.lat I) 1 = NumberFields.firstMinimum I ∧
      successiveMinimum (NumberFields.lat I) (finrank ℚ K) = NumberFields.lastMinimum I :=
  ⟨NumberFields.lam_lat_one hI, NumberFields.lam_lat_last I⟩

/-- GUARD. Reading of `hOf` and `repsOf`. -/
theorem hOf_repsOf (k : ℕ) {p : ℕ} (hp : 1 ≤ p) : Draw.hOf k p = ⌈2 * √(p + logb 2 k)⌉₊ ∧
    Draw.repsOf k p = ⌊100 * Draw.hOf k p * (p + logb 2 k)⌋₊ :=
  ⟨Draw.hOf_eq hp, Draw.repsOf_eq k p⟩

/-- GUARD. Reading of `majorant`: the least concave function on `{0, …, r}` above the points of `P`. -/
theorem majorant_spec {r : ℕ} {P : Set (ℕ × ℝ)} (le : ∀ p ∈ P, p.1 ≤ r) (zero : ∃ y, (0, y) ∈ P)
    (last : ∃ y, (r, y) ∈ P) (finite : ∀ c, {p ∈ P | c ≤ p.2}.Finite) :
    ConcaveUpTo r (majorant P) ∧ (∀ p ∈ P, p.2 ≤ majorant P p.1) ∧
      ∀ u, ConcaveUpTo r u → (∀ p ∈ P, p.2 ≤ u p.1) → ∀ g ≤ r, majorant P g ≤ u g :=
  have h : IsPlot r P := ⟨le, zero, last, finite⟩
  ⟨h.concave, fun _ => h.le_majorant, fun _ hu hP _ => h.majorant_le hu hP⟩

open Submodule in
/-- GUARD. A nonzero `v ∈ L` is primitive if and only if it is not of the form `k u`, `u ∈ L`, `k ≥ 2`. -/
theorem isPrim_iff_not_smul {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ F} {v : F} (h : IsDiscreteLattice L) (hv : v ∈ L) (h0 : v ≠ 0) :
    IsPrim L v ↔ ∀ u ∈ L, ∀ k : ℕ, 2 ≤ k → v ≠ k • u := by
  refine ⟨fun prim u hu k two_le e => ?_, fun not_mul => ?_⟩
  · have := Int.isUnit_iff.1 (prim.isUnit hu (e.trans (natCast_zsmul ..).symm))
    omega
  obtain ⟨u, hu, k, ne, rfl⟩ := h.exists_isPrim hv h0
  have as_nat : k • u = k.natAbs • k.sign • u := by rw [← natCast_zsmul, smul_smul, mul_comm, Int.sign_mul_natAbs]
  have small : ¬2 ≤ k.natAbs := fun two_le => not_mul _ (smul_mem _ _ hu.mem) _ two_le as_nat
  obtain rfl | rfl : k = 1 ∨ k = -1 := by omega
  exacts [by simpa using hu, by simpa using hu.neg]

end QL.Consistency

namespace QL

/-- Paper 1, Definition 29.9: the indicator vectors are near themselves. -/
theorem NumberFields.nearInd_ind {K : Type} [Field K] [NumberField K] {η : ℝ} (hη : 0 ≤ η) :
    NumberFields.NearInd (K := K) η NumberFields.Conjugation.ind :=
  fun c => ⟨c.fixes_iff.2 c.ind_mem, fun σ => by simpa [c.ev_ind] using hη⟩

end QL

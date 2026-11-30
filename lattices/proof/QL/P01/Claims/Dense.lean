/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Dense.Cvp
import QL.P01.Dense.Gauss
public import QL.P01.Counts.Theorems.ExactTheoremA
import QL.P01.Claims.Lattices.Examples
import QL.P01.Decode.Lattice.VJ
import QL.Lattice.Gauss.Mass.Basic
public import QL.P01.Dense.Query

/-! # Further claims in the proofs and in the running text of Sections 11.2, 13.2 and 13.3 -/

public section

namespace QL

open Alg Euclid Matrix Module
open scoped ENNReal RealInnerProductSpace Pointwise

/-! ## Section 13.2 -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {M : Submodule ℤ F} {s : ℝ}

/-- PAPER. Proof of Theorem B, part (d), first paragraph: the dual lattice of `Λ = M*` with respect to `S = ς² b` is
`ς⁻² M`. In coordinates: `DgsQuery.Valid.law_step`. -/
theorem Euclid.dual_dual_dilate (h : IsDiscreteLattice M) (hs : 0 < s) (y : F) :
    (y ∈ linearSpan (dual M) ∧ ∀ x ∈ dual M, ∃ z : ℤ, s ^ 2 * ⟪y, x⟫ = z) ↔ y ∈ (s ^ 2)⁻¹ • M := by
  have h0 : s ^ 2 ≠ 0 := by positivity
  rw [mem_smul_iff (inv_ne_zero h0), inv_inv]
  conv_rhs => rw [← h.dual_dual, mem_dual]
  exact and_congr (Submodule.smul_mem_iff _ h0).symm (by simp only [real_inner_smul_left])

/-- PAPER. Proof of Theorem B, part (d), first paragraph: `y ↦ ς² y` transforms the discrete Gaussian on `ς⁻² M` of
width `1` and center `ς⁻² c`, taken with respect to `S = ς² b`, into `D_{M,ς,c}`. In coordinates:
`DgsQuery.Valid.law_step`. -/
theorem map_gaussLaw_dilate (h : IsDiscreteLattice M) (hs : 0 < s) (c : F) :
    (gaussianLaw fun y : ↥((s ^ 2)⁻¹ • M) => s ^ 2 * ⟪(y : F) - (s ^ 2)⁻¹ • c, (y : F) - (s ^ 2)⁻¹ • c⟫).map
      (fun y : ↥((s ^ 2)⁻¹ • M) => s ^ 2 • (y : F)) = (latticeGaussian M s c).map Subtype.val := by
  have h0 : s ^ 2 ≠ 0 := by positivity
  let e : ↥((s ^ 2)⁻¹ • M) ≃ M := (MulAction.toPerm (Units.mk0 _ h0)).subtypeEquiv fun _ =>
    (mem_smul_iff (inv_ne_zero h0)).trans (by rw [inv_inv]; rfl)
  have := gaussianLaw_map_equiv e (q := fun y => ‖(y : F) - c‖ ^ 2 / s ^ 2)
    (by simpa only [sub_eq_add_neg] using! summable_rho h hs (-c))
  have display (y : F) : s ^ 2 * ⟪y - (s ^ 2)⁻¹ • c, y - (s ^ 2)⁻¹ • c⟫ = ‖s ^ 2 • y - c‖ ^ 2 / s ^ 2 := by
    rw [show s ^ 2 • y - c = s ^ 2 • (y - (s ^ 2)⁻¹ • c) by rw [smul_sub, smul_inv_smul₀ h0],
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (sq_nonneg s)]
    field_simp
  rw [latticeGaussian, ← this, PMF.map_comp]
  exact congrArg (fun q : ↥((s ^ 2)⁻¹ • M) → ℝ => (gaussianLaw q).map (Subtype.val ∘ e)) (funext fun y => display y)

omit [FiniteDimensional ℝ F] in
/-- PAPER. Proof of Theorem B, part (d), last sentence: `S(ς⁻² c, e_i) = b(c, e_i)`. The data `q.dual` give `Λ = M*` in
the basis `(e_i)` that is dual to the basis `v` of `M`, and these numbers are the coordinates of `c`, as `DgsQuery.step`
has them. -/
theorem inner_center_dualFamily {r : ℕ} {q : Given r} {v : Fin r → F} {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes v M ζ)
    (hs : 0 < s) (c : Fin r → ℚ) : q.dual.Realizes (dualFamily v) (dual M) ζ ∧ ∀ i,
      s ^ 2 * ⟪(s ^ 2)⁻¹ • rationalPoint v c, dualFamily v i⟫ = ⟪rationalPoint v c,
        dualFamily v i⟫ ∧ ⟪rationalPoint v c, dualFamily v i⟫ = c i := by
  refine ⟨hq.dualFamily, fun i => ⟨by rw [real_inner_smul_left, mul_inv_cancel_left₀ (by positivity)], ?_⟩⟩
  rw [real_inner_comm]
  simp [rationalPoint, inner_sum, inner_smul_right, inner_dualFamily hq.linearIndependent]

/-- PAPER. Section 13.2, last paragraph, and the text after Theorem B: on the dual of an integral lattice `X` every
width `ς ≥ ς_ε(r)` satisfies the hypothesis of Theorem B (d). -/
theorem minWidth_mul_dmax_dual_le {X : Submodule ℤ F} (hX : IsDiscreteLattice X)
    (integral : ∀ x ∈ X, ∀ y ∈ X, ∃ z : ℤ, ⟪x, y⟫ = z) {ε s : ℝ} (wide : minWidth ε (latticeRank (dual X)) ≤ s) :
    minWidth ε (latticeRank (dual X)) * determinantSmoothing (dual X) ≤ s :=
  (mul_le_of_le_one_right (by unfold minWidth; positivity) (Text.one_le_ndMin hX integral).2).trans wide

/-! ## Section 13.3 -/

variable {r n k : ℕ} {q : Given r}

/-- PAPER. Proof of Corollary 13.2, Step 3: the vectors `ζⁱ y` span the span over `K` of the samples, the least subspace
over `ℚ` that contains them and is invariant under `ζ`. -/
theorem Given.Valid.isLeast_ratSpan_turns (hq : q.Valid n k) (u : List (Fin r → ℤ)) :
    IsLeast {V : Submodule ℚ (Fin r → ℚ) | (∀ y ∈ u, (fun i => (y i : ℚ)) ∈ V) ∧ ∀ v ∈ V, q.Z *ᵥ v ∈ V}
      (ratSpan (q.turns n u)) := by
  have eq : ratSpan (q.turns n u) = .span ℚ {v | ∃ y ∈ u, ∃ i < n, q.Z ^ i *ᵥ (fun j => (y j : ℚ)) = v} := by
    refine congrArg _ (Set.ext fun v => ?_)
    simp [Given.turns, Fin.exists_iff]
    exact exists_congr fun y => and_congr_right' (exists_congr fun i => and_congr_right'
      (hq.cast_pow_mulVec y i).congr_left)
  obtain ⟨a, ha⟩ := hq.pow_two
  have hn : 0 < n := ha ▸ Nat.two_pow_pos a
  have h0 y (hy : y ∈ u) : (fun i => (y i : ℚ)) ∈ ratSpan (q.turns n u) :=
    eq ▸ Submodule.subset_span ⟨y, hy, 0, hn, by simp⟩
  refine ⟨⟨h0, fun v hv => ?_⟩, fun V hV => eq ▸ Submodule.span_le.2 ?_⟩
  · refine (show ratSpan _ ≤ (ratSpan _).comap q.Z.mulVecLin from eq.trans_le (Submodule.span_le.2 ?_)) hv
    rintro _ ⟨y, hy, i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← pow_succ']
    obtain e | hi := (Nat.succ_le_of_lt hi).eq_or_lt
    · simpa [show i + 1 = n from e, hq.pow, neg_mulVec] using h0 y hy
    · exact eq ▸ Submodule.subset_span ⟨y, hy, _, hi, rfl⟩
  · rintro _ ⟨y, hy, i, -, rfl⟩
    induction i with
    | zero => simpa using hV.1 y hy
    | succ i ih => simpa only [pow_succ', mulVec_mulVec] using! hV.2 _ ih

/-- PAPER. Section 13.3, "Terms and quotients", second item: some even power of `α_(i+1) = nd (M_(i+1) / M_i)` is
rational. The two equations of this item are `ModuleLattices.terms_roles`. -/
theorem exists_nd_pow_rational {b : Fin r → F} {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes b M ζ) (hM : IsModLat n k M ζ)
    {Y s i} (hY : IsCanonical M Y s) (hi : i < s) :
    ∃ g ≥ 1, ∃ D : ℚ, normalizedDet (quotientLattice (Y i) (Y (i + 1))) ^ (2 * g) = D := by
  obtain ⟨rfl, same⟩ := (isCanonical_iff hM.isLat).1 hY
  have pair := List.getElem?_eq_getElem ((length_termPairs (hq.map_filtration hM.isLat)).symm ▸ hi)
  obtain ⟨-, ⟨pos, power⟩, -⟩ := termPair_roles hq hM pair
  rw [same i hi.le, same (i + 1) hi]
  exact ⟨_, pos, _, power⟩

/-- Section 13.3, "Terms and quotients", first item, in the calculus of sizes; in trusted words it is
`Text.exists_bitlen_terms_le`. -/
theorem Small.termsQuotients {Γ : Ctx} {r : Γ.ι → ℕ} {q : ∀ i, Given (r i)} (hq : Poly Γ q) (hp : ∀ i, (q i).G.PosDef) :
    Small Γ (fun i => SubGiven (r i) × SubGiven (r i)) fun i v => ∃ W ∈ QL.filtrationOf (q i).G,
      v = ((q i).onTerm W, (q i).over W) := by
  refine ((Small.filtrationOf (Given.poly_G hq) hp).of_leafCount_le fun _ _ h => ⟨_, rfl, leafCount_le_of_mem h⟩).image
    (f := fun i W => ((q i).onTerm W, (q i).over W)) ?_
  exact (hq.weaken.given_onTerm .var).mk (hq.weaken.given_over .var)

/-- The calls that Find makes on the query `x` are made on sampling instances of dimension at most `D`. -/
@[expose]
def FiltQuery.FindsOn [Part3.Apps] (D : ℕ) (x : FiltQuery) : Prop :=
  x.Valid ∧ (x.find Approx.approxN).Asks ⊤ (OnInstance D)

/-- Text after Theorem B, all four parts: on a query of ring degree at most `n` and rank at most `k_*`, Find calls the
sampling oracle on instances of dimension at most `m_*`; in trusted words it is `Text.exists_find_asks`. -/
theorem FiltQuery.Within.findsOn [Part3.Apps] {x : FiltQuery} (hx : x.Within n k) :
    x.FindsOn (ModuleLattices.samplingRank Const.CA n k) :=
  have ⟨v, pos, hn, hk⟩ := hx
  have ⟨_, degree⟩ := v.pow_two
  have dim : 2 ^ dimExp x.n x.k ≤ ModuleLattices.samplingRank Const.CA x.n x.k := degree ▸ two_pow_dimExp_le pos
  ⟨v, v.find_asks.mono (OnInstance.mono
    (dim.trans (ModuleLattices.mStar_mono ((Nat.two_pow_pos _).trans_le (v.bounds.1.trans hn)) le_rfl hn hk)))⟩

end QL

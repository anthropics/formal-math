/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Input.Input
public import QL.Algo.Lattice.Given.Enc
import QL.Algo.Lattice.Given.Sizes
import QL.LinAlg.Matrix.Inverse

/-! # Quotients and duals of given lattices; Lemma C.1 in the bit length of Definition C.2 -/

public section

namespace QL

open Matrix

namespace Given

variable {r : ℕ} {q : Given r} {W : Submodule ℤ (Fin r → ℤ)} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}

private theorem pt_dualFamily {G} (h : IsGram G b) (x : Fin r → ℚ) : rationalPoint
    (Euclid.dualFamily b) x = rationalPoint b (G⁻¹ *ᵥ x) := by
  have e : (gramOn (innerₗ F) b)⁻¹ = G⁻¹.map (Rat.castHom ℝ) :=
    (congrArg _ h.gram_eq).trans (inv_map_ringHom (Rat.castHom ℝ) G)
  simp only [pt_apply, LinearMap.BilinForm.dualFamily, e, Finset.smul_sum, mulVec, dotProduct, Rat.cast_sum,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [smul_smul, mul_comm, h.posDef.inv.isSymm.apply]

/-- A point of the real span with rational inner products has rational coordinates. -/
private theorem exists_pt {G} (h : IsGram G b) {x : F} (hx : x ∈ linearSpan (latOf b ⊤))
    (hq : ∀ j, ∃ a : ℚ, inner ℝ x (b j) = a) : ∃ y, rationalPoint b y = x := by
  choose a ha using hq
  rw [latOf_top, linearSpan, Submodule.span_span_of_tower] at hx
  refine ⟨G⁻¹ *ᵥ a, ?_⟩
  rw [← pt_dualFamily h, Euclid.eq_sum_inner_smul_dualFamily h.linearIndependent hx, pt_apply]
  simp only [ha]

private theorem inner_dual {G} (h : IsGram G b) (u : Fin r → ℚ) (v : Fin r → ℤ) :
    inner ℝ (rationalPoint b u) (latticePoint (Euclid.dualFamily b) v) = (ratV v ⬝ᵥ u : ℚ) := by
  rw [← pt_intCast, pt_dualFamily h, h.inner_pt, bilin_apply, mulVec_inv_cancel _ h.posDef.isUnit_det, dotProduct_comm]

variable [FiniteDimensional ℝ F]

section
omit [FiniteDimensional ℝ F]

/-- `q.dual` gives `X^*` in the basis that is dual to `b`. -/
theorem Realizes.dualFamily (h : q.Realizes b Λ ζ) :
    q.dual.Realizes (Euclid.dualFamily b) (Euclid.dual Λ) ζ := by
  have hG := h.posDef.isUnit_det
  have iso : q.Zᵀ * q.G * q.Z = q.G := Matrix.ext fun i j => by
    have e := ζ.inner_map_map (rationalPoint b (Pi.single i 1)) (rationalPoint b (Pi.single j 1))
    rw [← h.zeta, ← h.zeta, h.inner_pt, h.inner_pt, sesq_mulVec, Rat.cast_inj] at e
    simpa [bilin_apply] using e
  have hZ : q.Z⁻¹ = q.G⁻¹ * q.Zᵀ * q.G := inv_eq_left_inv (by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc q.Zᵀ, iso, nonsing_inv_mul _ hG])
  have hs : q.Gᵀ = q.G := h.posDef.isHermitian
  refine ⟨h.toIsGram.dual, h.lat_eq ▸ h.latOf_dual, fun x => ?_⟩
  rw [pt_dualFamily h.toIsGram, pt_dualFamily h.toIsGram, ← h.zeta, mulVec_mulVec, mulVec_mulVec, dual, hZ]
  simp [transpose_nonsing_inv, hs, nonsing_inv_mul_cancel_left _ _ hG]

/-- Lemma C.1 (c) for `X^*`. -/
theorem Realizes.dual (h : q.Realizes b Λ ζ) : ∃ b', q.dual.Realizes b' (Euclid.dual Λ) ζ := ⟨_, h.dualFamily⟩

private theorem Realizes.latOf_perp (h : q.Realizes b Λ ζ) : latOf (Euclid.dualFamily b) (perp W) =
    Euclid.dual Λ ⊓ (linearSpan (latOf b W))ᗮ.restrictScalars ℤ := by
  have key (v : Fin r → ℤ) : latticePoint (Euclid.dualFamily b) v ∈ (linearSpan (latOf b W))ᗮ ↔ v ∈ perp W := by
    have e (u : Fin r → ℤ) : inner ℝ (latticePoint b u) (latticePoint (Euclid.dualFamily b) v) = (u ⬝ᵥ v : ℤ) := by
      rw [← pt_intCast, inner_dual h.toIsGram]
      simp [dotProduct, mul_comm]
    rw [← latOf_basisOf_top, latOf_top, linearSpan, Submodule.span_span_of_tower,
      ← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm, Submodule.isOrtho_span]
    simp only [Set.forall_mem_range, Set.mem_singleton_iff, forall_eq, e, Int.cast_eq_zero]
    exact funext_iff.symm
  rw [← h.dualFamily.lat_eq]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, trivial, rfl⟩, (key v).2 hv⟩
  · rintro _ ⟨⟨v, -, rfl⟩, hv⟩
    exact ⟨v, (key v).1 hv, rfl⟩

end

/-- The basis of `q.quot W`, with the coordinates of the images of points. -/
theorem Realizes.quot_pt (h : q.Realizes b Λ ζ) (hW : Euclid.IsSubmod ζ (latOf b W) Λ) :
    ∃ b', (q.quot W).Realizes b' (Euclid.quotientLattice (latOf b W) Λ) ζ ∧ ∀ t,
      rationalPoint b' ((hnfOf (perp W)).map (Int.cast : ℤ → ℚ) *ᵥ t) =
        (linearSpan (latOf b W))ᗮ.starProjection (rationalPoint b t) := by
  have hl : Euclid.IsDiscreteLattice (Euclid.quotientLattice (latOf b W) Λ) := by
    simpa only [Euclid.quotientLattice, linearSpan_satOf hW.le] using
      (satOf Λ (latOf b W)).2.isLat_along (h.lat_eq ▸ h.isLat ⊤)
  have e := h.latOf_perp.trans (Euclid.dual_along hW.le).symm
  have hd := h.dualFamily
  refine ⟨_, hl.dual_dual ▸ e ▸ (hd.sub_of_pt (W := perp W) ?sub).dualFamily, fun t => ?pt⟩
  case sub =>
    rintro _ hx
    obtain ⟨v, -, rfl⟩ := id hx
    refine exists_pt (hd.basisOf _) ?_ fun j => ⟨_, by rw [← pt_intCast, ← pt_intCast, ← hd.zeta, hd.inner_pt]⟩
    rw [latOf_basisOf_top, e, hl.linearSpan_dual, Euclid.sp_along _ _ hW.le]
    refine ⟨?_, ?_⟩
    · rw [← (h.lat_eq ▸ h.isLat ⊤ : Euclid.IsDiscreteLattice Λ).linearSpan_dual, ← hd.lat_eq, ← pt_intCast, ← hd.zeta]
      exact pt_mem_sp _
    · rw [← hW.map_linearSpan]
      rintro _ ⟨y, hy, rfl⟩
      exact (ζ.inner_map_map ..).trans ((h.latOf_perp.le hx).2 y hy)
  · have hx : (linearSpan (latOf b W))ᗮ.starProjection (rationalPoint b t) ∈
        linearSpan (latOf (Euclid.dualFamily b) (perp W)) := by
      rw [e, hl.linearSpan_dual, Euclid.quotientLattice, linearSpan_linearImage, ← h.lat_eq]
      exact ⟨_, pt_mem_sp t, rfl⟩
    rw [← latOf_basisOf_top, latOf_top, linearSpan, Submodule.span_span_of_tower] at hx
    rw [Euclid.eq_sum_inner_smul_dualFamily (hd.basisOf _).linearIndependent hx, pt_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
      (h.latOf_perp.le ⟨hnfOf (perp W) j, (rowSpan_basisOf _).le (Submodule.subset_span ⟨j, rfl⟩), rfl⟩).2,
        inner_dual h.toIsGram]
    rfl

/-- Lemma C.1 (c) for `X / W`; for `ζ = 1`, `Z = 1` it covers all sublattices of Euclidean lattices. -/
theorem Realizes.quot (h : q.Realizes b Λ ζ) (hW : Euclid.IsSubmod ζ (latOf b W) Λ) :
    ∃ b', (q.quot W).Realizes b' (Euclid.quotientLattice (latOf b W) Λ) ζ := (h.quot_pt hW).imp fun _ => And.left

end Given

section
variable {Γ : Ctx} {r : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {W : ∀ i, Submodule ℤ (Fin (r i) → ℤ)}

private theorem dual_of_low (hr : PolyU Γ r) (hq : Poly Γ q) (form : Low Γ fun i => (q i).G⁻¹)
    (action : Low Γ fun i => (q i).Z⁻¹) : Poly Γ fun i => (q i).dual :=
  (((Given.poly_G hq).matrix_inv (.const 1) (.fin hr)).resize_low hr hr form).mk
    ((Poly.transpose (.fin hr) (((Given.poly_Z hq).matrix_inv (.const 1) (.fin hr)).resize_low hr hr action)).resize_low
      hr hr action.transpose)

/-- Lemma C.1 (c): polynomial time for `X^*`. -/
@[poly] theorem Poly.given_dual (hq : Poly Γ q) : Poly Γ fun i => (q i).dual :=
  dual_of_low hq.given_rank hq (.inv_of_poly (Given.poly_G hq)) (.inv_of_poly (Given.poly_Z hq))

/-- The basis of `X^* ∩ W^⊥` is that of the kernel of an integer matrix. -/
private theorem low_perp (hr : PBd Γ r) (hW : Poly Γ W) : Low Γ fun i => hnfOf (Given.perp (W i)) :=
  .of_int (hr.add ((hr.add ((PBd.const 2).mul hW.leafCount)).mul hr.min_left)) fun _ =>
    abs_hnfOf_ker_le _ (abs_hnfOf_le_leafCount _)

@[poly] theorem Poly.given_perp (hW : Poly Γ W) : Poly Γ fun i => Given.perp (W i) :=
  have index := hW.zsub_zero.enum_of_fun
  have ⟨_, hm, ht⟩ := low_perp index.un.bd hW
  resize_min (.intSub index.un.bd hm) (fun i => ht_int.1 (ht i))
    (zker_int index (pi_zero hW.hnfOf.enum_of_matrix (const 0)) (mulVec (const 1) hW.hnfOf.weaken var))

/-- `X / W` from `X^*`; heights bound the sizes. -/
private theorem quot_of_dual (hq : Poly Γ q) (hW : Poly Γ W) (dual : Poly Γ fun i => (q i).dual) :
    Poly Γ fun i => (q i).quot (W i) :=
  hW.given_perp.share fun kernel =>
    have hr := hq.weaken.given_rank
    have rank := Poly.un_subRank hr kernel
    have card := rank.bd.of_le fun _ => (Fintype.card_fin _).le
    have ⟨sub, form, action⟩ := Poly.given_sub_low hr kernel (low_perp hr.bd hW.weaken) dual.weaken
      (.inv_of_poly (Given.poly_G hq.weaken)) (Low.inv_of_poly (Given.poly_Z hq.weaken)).transpose
    sub.share fun sub => dual_of_low rank.weaken sub ((form.inv card).le Ctx.Le.refl.ext)
      ((action.inv card).le Ctx.Le.refl.ext)

/-- Lemma C.1 (c): `W`, `X / W` and `X^*` together. -/
theorem Poly.given_parts (hq : Poly Γ q) (hW : Poly Γ W) :
    Poly Γ fun i => ((q i).sub (W i), (q i).quot (W i), (q i).dual) :=
  hq.given_dual.share fun dual => (hq.given_sub hW).weaken.mk ((quot_of_dual hq.weaken hW.weaken dual).mk dual)

end

/-! ## Closed forms -/

open Real

/-- A subgroup of `ℤ^r` is given by its HNF basis. -/
noncomputable instance {r : ℕ} : HasBits (Submodule ℤ (Fin r → ℤ)) := ⟨fun W => bits (hnfOf W)⟩

instance {r : ℕ} : BitsLe (Submodule ℤ (Fin r → ℤ)) := ⟨fun W => by
  have e : bits W = bits (List.ofFn (hnfOf W).row) := by rw [bits_list, List.map_ofFn, List.sum_ofFn]; rfl
  exact e.trans_le ((BitsLe.le _).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))⟩

/-- PAPER. Section C.1, before Lemma C.1: `hnfOf W` is the basis of `W` in Hermite normal form. -/
theorem hnfOf_spec {r : ℕ} (W : Submodule ℤ (Fin r → ℤ)) (T : Matrix (Fin (Module.finrank ℤ W)) (Fin r) ℤ) :
    T = hnfOf W ↔ IsHNF T ∧ rowSpan T = W :=
  have ⟨normal, spans⟩ := hnfBasis_spec (P := W) rfl
  ⟨fun e => e ▸ ⟨normal, spans⟩, fun ⟨normal', spans'⟩ => normal'.eq_of_rowSpan_eq normal (spans'.trans spans.symm)⟩

open Module Euclid in
/-- PAPER. Lemma C.1 (a): `W` is a sublattice of `ℤ^r ⊆ ℝ^r` of rank `g` and determinant `d`. -/
theorem sizes_entries {r g : ℕ} {d : ℝ} {W : Submodule ℤ (Fin r → ℤ)} (rank : finrank ℤ W = g)
    (det : covolume (latOf (EuclideanSpace.single · (1 : ℝ)) W) = d) (i j) : (|hnfOf W i j| : ℝ) ≤ g * d ^ 2 := by
  have units := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin r)
  have gram : IsGram 1 (EuclideanSpace.single · (1 : ℝ) : Fin r → _) :=
    ⟨(gram_eq_one_iff_orthonormal.2 units).trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm,
      units.linearIndependent⟩
  exact rank ▸ det ▸ sizes_hermite gram W i j

/-- The positive definite rational matrices of positive order. -/
private abbrev grams : Ctx := .ofBits fun p : {p : Σ r, Matrix (Fin r) (Fin r) ℚ // 0 < p.1 ∧ p.2.PosDef} => p.1.2

private theorem two_le_grams (p : grams.ι) : 2 ≤ grams.sz p := (le_bits_rat p.2.1 p.1.2).2

/-- Lemma C.1 (b), for the quadratic form. -/
theorem exists_form_ge : ∃ C : ℕ, ∀ r (Q : Matrix (Fin r) (Fin r) ℚ), Q.PosDef → ∀ x : Fin r → ℝ,
    (2 ^ bitLength Q ^ C)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q.map (↑) *ᵥ x := by
  obtain ⟨m, hm, h⟩ := exists_eigen_ge (Γ := grams) Ctx.Has.self.poly fun p => p.2.2
  obtain ⟨C, hC⟩ := hm.exists_le_pow two_le_grams
  refine ⟨C, fun r Q hQ x => ?_⟩
  obtain rfl | hr := r.eq_zero_or_pos
  · simp [dotProduct]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (dotProduct_self_star_nonneg x)) (h ⟨⟨r, Q⟩, hr, hQ⟩ x)
  gcongr
  exacts [one_le_two, bitLength_eq (two_le_grams ⟨⟨r, Q⟩, hr, hQ⟩) ▸ hC ⟨⟨r, Q⟩, hr, hQ⟩]

/-- PAPER. Lemma C.1 (b). -/
theorem sizes_eigen : ∃ C : ℕ, ∀ r (Q : Matrix (Fin r) (Fin r) ℚ) β, Q.PosDef → bitLength Q ≤ β →
    ∀ μ ∈ spectrum ℝ (Q.map (↑) : Matrix (Fin r) (Fin r) ℝ), (2 ^ β ^ C)⁻¹ ≤ μ := by
  obtain ⟨C, form⟩ := exists_form_ge
  refine ⟨C, fun r Q β pos short μ hμ => ?_⟩
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨x, eigen⟩ := hμ.exists_hasEigenvector
  have value := form r Q pos x
  rw [← toLin'_apply, eigen.apply_eq_smul, dotProduct_smul, smul_eq_mul] at value
  have square : 0 < x ⬝ᵥ x := by simpa using dotProduct_self_star_pos_iff.2 eigen.2
  calc _ ≤ (2 ^ bitLength Q ^ C : ℝ)⁻¹ := by gcongr; exact one_le_two
    _ ≤ μ := le_of_mul_le_mul_right value square

/-- Lemma C.1 (c), first assertion, for all sublattices. -/
theorem exists_bitLength_hnfOf_le :
    ∃ C : ℕ, ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] r
    (Q : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → F), IsGram Q b → ∀ (W : Submodule ℤ (Fin r → ℤ)) (G : ℝ), 0 ≤ G →
      Euclid.covolume (latOf b W) ≤ 2 ^ G → (bitLength (hnfOf W) : ℝ) ≤ (bitLength Q + G) ^ C := by
  have hQ : Poly (grams.all fun _ => UnaryNumber) fun p => p.1.1.2 := Ctx.Has.self.poly.weaken
  have hs := Small.sublattice hQ (fun p => p.1.2.2) ((PBd.const 2).mul (PolyU.bd .var))
  obtain ⟨m, hm, le⟩ := hs.exists_bitLength_le
  obtain ⟨C, hC⟩ := hm.exists_le_add_pow two_le_grams
  refine ⟨C, fun F _ _ _ r Q b hb W G hG hW => ?_⟩
  obtain rfl | hr := r.eq_zero_or_pos
  · simpa [bitLength, bits_matrix] using one_le_pow₀ (le_add_of_nonneg_right hG)
  refine le_trans (Nat.cast_le.2 (le ⟨⟨⟨r, Q⟩, hr, hb.posDef⟩, ⟨⌈G⌉₊⟩, trivial⟩ W ((Rat.cast_le (K := ℝ)).1 ?_)))
    (bitLength_eq (two_le_grams ⟨⟨r, Q⟩, hr, hb.posDef⟩) ▸ hC ⟨⟨r, Q⟩, hr, hb.posDef⟩ G hG)
  have := hW.trans ((rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil G)).trans_eq (rpow_natCast ..))
  rw [← hb.covol_sq, Rat.cast_pow, pow_mul']
  exact pow_le_pow_left₀ (hb.isLat W).covol_pos.le this 2

/-- PAPER. Lemma C.1 (c), first assertion: `X = latOf b ⊤` has the basis `b` with the Gram matrix `Q`, and `W` is given
by its coordinates. -/
theorem sizes_hnf : ∃ C : ℕ, ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] r
    (Q : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → F) β, IsGram Q b → bitLength Q ≤ β →
      ∀ (W : Submodule ℤ (Fin r → ℤ)) (G : ℝ), IsSaturated (latOf b W) (latOf b ⊤) → 0 ≤ G →
        Euclid.covolume (latOf b W) ≤ 2 ^ G → (bitLength (hnfOf W) : ℝ) ≤ (β + G) ^ C :=
  exists_bitLength_hnfOf_le.imp fun _ few F _ _ _ r Q b _ gram short W G _ nonneg det =>
    (few F r Q b gram W G nonneg det).trans (by gcongr)

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Order
public import QL.NumberField.Order.House

/-! # Traces in CM-orders (LS19, Sections 3, 5 and 7) -/

public section

namespace QL.LS

open Module Matrix Polynomial
open scoped ComplexConjugate ComplexOrder

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-! ## The homomorphisms to `ℂ` -/

theorem finrank_rat : finrank ℚ K = rank K := (finrank_eq_card_basis (basisQ K)).trans (Fintype.card_fin _)

noncomputable instance : Fintype (K →+* ℂ) := .ofFinite _

theorem card_hom (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] : Fintype.card (K →+* ℂ) = rank K :=
  (card_ringHom K).trans finrank_rat

theorem map_star_eq (ψ : K →+* ℂ) (x : K) : ψ (star x) = conj (ψ x) := CMOrder.map_star ψ x

theorem star_eq_of_idem {e : K} (h : IsIdempotentElem e) : star e = e := ext_hom fun ψ => by
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (h.map ψ) with value | value <;> simp [map_star_eq, value]

theorem map_mul_star (ψ : K →+* ℂ) (x : K) : ψ (x * star x) = (‖ψ x‖ ^ 2 : ℝ) := by
  rw [map_mul, map_star_eq, Complex.mul_conj', Complex.ofReal_pow]

theorem trace_one_eq_rank : Algebra.trace ℚ K 1 = rank K := by
  have := trace_eq_sum_hom (1 : K)
  simp only [map_one, Finset.sum_const, Finset.card_univ, card_hom, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

theorem trace_star (x : K) : Algebra.trace ℚ K (star x) = Algebra.trace ℚ K x := by
  have real : conj (Algebra.trace ℚ K x : ℂ) = Algebra.trace ℚ K x := map_ratCast _ _
  rw [← Rat.cast_inj (α := ℂ), ← real, trace_eq_sum_hom, trace_eq_sum_hom, map_sum]
  simp only [map_star_eq]

/-! ## Positive elements -/

omit [StarRing K] [Algebra ℚ K] [CMOrder K] in
theorem totallyPositive_iff {w : K} : TotallyPositive w ↔ ∀ ψ : K →+* ℂ, 0 < ψ w :=
  forall_congr' fun ψ => ⟨fun ⟨_, pos, e⟩ => e ▸ mod_cast pos, fun h =>
    ⟨(ψ w).re, (Complex.pos_iff.1 h).1, Complex.ext rfl (Complex.pos_iff.1 h).2.symm⟩⟩

namespace TotallyPositive

variable {w : K} (h : TotallyPositive w)
include h

theorem isUnit : IsUnit w := isUnit_iff_forall_map_ne_zero.2 fun ψ => (totallyPositive_iff.1 h ψ).ne'

theorem star_eq : star w = w := ext_hom fun ψ => by
  obtain ⟨t, -, e⟩ := h ψ
  rw [map_star_eq, e, Complex.conj_ofReal]

theorem inverse : TotallyPositive (Ring.inverse w) := fun ψ => by
  obtain ⟨t, pos, e⟩ := h ψ
  have mul_eq : ψ w * ψ (Ring.inverse w) = 1 := by rw [← map_mul, Ring.mul_inverse_cancel _ h.isUnit, map_one]
  exact ⟨t⁻¹, inv_pos.2 pos, by rw [eq_inv_of_mul_eq_one_right mul_eq, e, Complex.ofReal_inv]⟩

omit [StarRing K] [Algebra ℚ K] [CMOrder K] in
theorem pow (k : ℕ) : TotallyPositive (w ^ k) :=
  totallyPositive_iff.2 fun ψ => by simpa using pow_pos (totallyPositive_iff.1 h ψ) k

end TotallyPositive

theorem map_mul_star_nonneg (ψ : K →+* ℂ) (x : K) : 0 ≤ ψ (x * star x) := by
  rw [map_mul_star]
  positivity

theorem totallyPositive_mul_star {u : K} (h : IsUnit u) : TotallyPositive (u * star u) :=
  fun ψ => ⟨_, pow_pos (norm_pos_iff.2 (h.map ψ).ne_zero) 2, map_mul_star ψ u⟩

theorem trace_nonneg_of_map {x : K} (h : ∀ ψ : K →+* ℂ, 0 ≤ ψ x) : 0 ≤ Algebra.trace ℚ K x := by
  have : (0 : ℂ) ≤ Algebra.trace ℚ K x := trace_eq_sum_hom x ▸ Finset.sum_nonneg fun ψ _ => h ψ
  rw [← Complex.ofReal_ratCast] at this
  exact_mod_cast this

theorem eq_zero_of_trace_nonpos {x : K} (h : ∀ ψ : K →+* ℂ, 0 ≤ ψ x) (le : Algebra.trace ℚ K x ≤ 0) : x = 0 := by
  have sum_eq : ∑ ψ : K →+* ℂ, ψ x = 0 := by rw [← trace_eq_sum_hom, le.antisymm (trace_nonneg_of_map h), Rat.cast_zero]
  exact ext_hom fun ψ => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ => h ψ).1 sum_eq ψ (Finset.mem_univ ψ)

theorem trace_mul_star_nonneg (x : K) : 0 ≤ Algebra.trace ℚ K (x * star x) :=
  trace_nonneg_of_map (map_mul_star_nonneg · x)

/-- The form `Tr(x ȳ v)` is positive definite for `v ≫ 0` (LS19, Lemma 3.3 and Theorem 9.1). -/
theorem trace_mul_star_mul_pos {v x : K} (hv : TotallyPositive v) (hx : x ≠ 0) :
    0 < Algebra.trace ℚ K (x * star x * v) := by
  by_contra! le
  have zero := eq_zero_of_trace_nonpos
    (fun ψ => map_mul ψ _ v ▸ mul_nonneg (map_mul_star_nonneg ψ x) (totallyPositive_iff.1 hv ψ).le) le
  rw [hv.isUnit.mul_left_eq_zero] at zero
  exact hx (ext_hom fun ψ => by simpa [map_star_eq] using congrArg ψ zero)

/-- LS19, Lemma 3.3. -/
theorem trace_mul_star_pos {x : K} (hx : x ≠ 0) : 0 < Algebra.trace ℚ K (x * star x) := by
  simpa using trace_mul_star_mul_pos (v := 1) (fun ψ => ⟨1, one_pos, by simp⟩) hx

theorem map_le_trace {x : K} (h : ∀ ψ : K →+* ℂ, 0 ≤ ψ x) (ψ : K →+* ℂ) : ψ x ≤ Algebra.trace ℚ K x :=
  trace_eq_sum_hom x ▸ Finset.single_le_sum (fun φ _ => h φ) (Finset.mem_univ ψ)

/-- LS19, Lemma 5.2: for `u = a ā` and `v = φ(x ⊗ x̄)` this is `⟨a x, a x⟩ ≤ (a, a) ⟨x, x⟩`. -/
theorem trace_mul_le_mul {u v : K} (hu : ∀ ψ : K →+* ℂ, 0 ≤ ψ u) (hv : ∀ ψ : K →+* ℂ, 0 ≤ ψ v) :
    Algebra.trace ℚ K (u * v) ≤ Algebra.trace ℚ K u * Algebra.trace ℚ K v := by
  have : (Algebra.trace ℚ K (u * v) : ℂ) ≤ Algebra.trace ℚ K u * Algebra.trace ℚ K v := by
    rw [trace_eq_sum_hom (u * v), trace_eq_sum_hom v, Finset.mul_sum]
    exact Finset.sum_le_sum fun ψ _ => map_mul ψ u v ▸ mul_le_mul_of_nonneg_right (map_le_trace hu ψ) (hv ψ)
  simp only [← Complex.ofReal_ratCast] at this
  exact_mod_cast this

/-! ## Elements of the order -/

theorem repr_coe (a : order K) (i) : (basisQ K).repr a i = (basisZ K).repr a i := by
  have expand : (a : K) = ∑ j, ((basisZ K).repr a j : ℚ) • basisQ K j := by
    conv_lhs => rw [← (basisZ K).sum_repr a, ← Subring.subtype_apply, map_sum]
    simp only [map_zsmul, Int.cast_smul_eq_zsmul, basisQ_apply, Subring.subtype_apply]
  rw [expand, Basis.repr_sum_self]

theorem mem_order_iff {x : K} : x ∈ order K ↔ ∀ i, ∃ z : ℤ, coordQ x i = z := by
  rw [CMOrder.mem_order, Basis.mem_span_iff_repr_mem]
  exact forall_congr' fun i => exists_congr fun z => by rw [eq_intCast, eq_comm, coordQ, Basis.equivFun_apply]

theorem leftMulMatrix_coe (a : order K) :
    Algebra.leftMulMatrix (basisQ K) a = (Algebra.leftMulMatrix (basisZ K) a).map (Int.castRingHom ℚ) := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← repr_coe]

theorem trace_coe (a : order K) : Algebra.trace ℚ K a = Algebra.trace ℤ (order K) a := by
  rw [Algebra.trace_eq_matrix_trace (basisQ K), Algebra.trace_eq_matrix_trace (basisZ K), leftMulMatrix_coe]
  simp [Matrix.trace]

theorem trace_mem_int {x : K} (hx : x ∈ order K) : ∃ z : ℤ, Algebra.trace ℚ K x = z := ⟨_, trace_coe ⟨x, hx⟩⟩

theorem norm_coe (a : order K) : Algebra.norm ℚ (a : K) = Algebra.norm ℤ a := by
  rw [Algebra.norm_eq_matrix_det (basisQ K), Algebra.norm_eq_matrix_det (basisZ K), leftMulMatrix_coe]
  exact ((Int.castRingHom ℚ).map_det _).symm

instance : IsLocalization (Algebra.algebraMapSubmonoid (order K) (nonZeroDivisors ℤ)) K where
  map_units := by
    rintro ⟨_, d, hd, rfl⟩
    simpa using (IsUnit.mk0 (d : ℚ) (mod_cast nonZeroDivisors.ne_zero hd)).map (algebraMap ℚ K)
  surj x := by
    obtain ⟨d, pos, mem⟩ := exists_den x
    exact ⟨⟨⟨_, mem⟩, _, d, mem_nonZeroDivisors_of_ne_zero (mod_cast pos.ne'), rfl⟩, by simp [mul_comm]; rfl⟩
  exists_of_eq h := ⟨1, congrArg _ (Subtype.ext h)⟩

/-- A homomorphism `A → ℂ` extends to `K`. -/
theorem exists_hom_extend (ψ : order K →+* ℂ) : ∃ ψ' : K →+* ℂ, ∀ a : order K, ψ' a = ψ a := by
  have units (y : Algebra.algebraMapSubmonoid (order K) (nonZeroDivisors ℤ)) : IsUnit (ψ y) := by
    obtain ⟨_, d, hd, rfl⟩ := y
    simpa using nonZeroDivisors.ne_zero hd
  exact ⟨IsLocalization.lift units, IsLocalization.lift_eq units⟩

private theorem disc_mul_mem_of_dvd {x : K} {d : ℕ} (pos : 0 < d) (mem : d * x ∈ order K)
    (h : ∀ k, (d : ℤ) ∣ Algebra.trace ℤ (order K) (basisZ K k * ⟨_, mem⟩)) : disc (tab (basisZ K)) * x ∈ order K := by
  obtain ⟨η, hη⟩ := dvd_disc_mul h
  have scaled : (d : K) * (disc (tab (basisZ K)) * x) = d * η := by
    simpa [mul_left_comm] using congrArg Subtype.val hη
  exact (isUnit_natCast pos).mul_left_cancel scaled ▸ η.2

/-- A multiple `a = d e` in `A` of an idempotent `e` has `a ^ 2 = d a`. -/
theorem disc_mul_mem_of_idem {e : K} (idem : IsIdempotentElem e) : (disc (tab (basisZ K)) : K) * e ∈ order K :=
  have ⟨d, pos, mem⟩ := exists_den e
  disc_mul_mem_of_dvd pos mem fun _ => dvd_trace_of_sq (basisZ K) (mod_cast pos.ne')
    (Subtype.ext (by push_cast; linear_combination d * d * idem.eq)) _

/-- The discriminant multiplies `Â` (LS19, Definition 3.6) into `A`. -/
theorem disc_mul_mem {x : K} (h : ∀ a ∈ order K, ∃ z : ℤ, Algebra.trace ℚ K (a * x) = z) :
    (disc (tab (basisZ K)) : K) * x ∈ order K := by
  obtain ⟨d, pos, mem⟩ := exists_den x
  refine disc_mul_mem_of_dvd pos mem fun k => ?_
  obtain ⟨z, hz⟩ := h _ (basisZ K k).2
  refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
  rw [← trace_coe, Subring.coe_mul, mul_left_comm, ← nsmul_eq_mul, map_nsmul, hz]
  simp

open scoped Classical in
/-- The product of the nonzero values at an element of `A` is an integer: a coefficient of the characteristic
polynomial, up to sign. -/
theorem one_le_prod_norm (a : order K) : 1 ≤ ∏ ψ : K →+* ℂ with ψ a ≠ 0, ‖ψ a‖ := by
  set S : Finset (K →+* ℂ) := {ψ | ψ a ≠ 0}
  have split : ∏ ψ : K →+* ℂ, (X - C (ψ a)) = (∏ ψ ∈ S, (X - C (ψ a))) * X ^ Sᶜ.card := by
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_const]
    exact congrArg _ (Finset.prod_congr rfl fun ψ hψ => by simp [show ψ a = 0 by simpa [S] using hψ])
  have coeff_eq := congrArg (coeff · (0 + Sᶜ.card)) ((charpoly_eq_prod_hom (basisQ K) (a : K)).trans split)
  simp only [coeff_mul_X_pow, coeff_zero_eq_eval_zero, eval_prod, leftMulMatrix_coe, Matrix.charpoly_map,
    coeff_map] at coeff_eq
  generalize (Algebra.leftMulMatrix (basisZ K) a).charpoly.coeff _ = z at coeff_eq
  have norm_eq : ∏ ψ ∈ S, ‖ψ a‖ = |z| := by simpa using (congrArg norm coeff_eq).symm
  have pos : 0 < ∏ ψ ∈ S, ‖ψ a‖ := Finset.prod_pos fun ψ hψ => by simpa [S] using hψ
  rw [norm_eq] at pos ⊢
  exact_mod_cast pos

/-- An element of `A` all of whose values lie between `0` and `1` is an idempotent. -/
theorem mul_self_of_map_le_one {a : order K} (nonneg : ∀ ψ : K →+* ℂ, 0 ≤ ψ a) (le : ∀ ψ : K →+* ℂ, ψ a ≤ 1) :
    (a : K) * a = a := by
  classical
  have norm_le (ψ : K →+* ℂ) : ‖ψ a‖ ≤ 1 := mod_cast (Complex.norm_of_nonneg' (nonneg ψ)).trans_le (le ψ)
  refine ext_hom fun ψ => ?_
  obtain zero | ne := eq_or_ne (ψ a) 0
  · simp [zero]
  have one_le := one_le_prod_norm a
  grw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ ψ, ne⟩),
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun φ _ => norm_le φ, mul_one] at one_le
  rw [map_mul, ← Complex.norm_of_nonneg' (nonneg ψ), (norm_le ψ).antisymm one_le, Complex.ofReal_one, mul_one]

/-- Only finitely many elements of `A` have all their values in a given disk. -/
theorem finite_norm_le (r : ℝ) : {a : order K | ∀ ψ : K →+* ℂ, ‖ψ a‖ ≤ r}.Finite := by
  obtain ⟨A, inverse⟩ := Finite.exists_le fun p : _ × _ => |((Algebra.traceMatrix ℚ (basisQ K))⁻¹ p.1 p.2 : ℝ)|
  obtain ⟨B, basis⟩ := Finite.exists_le fun j => house K (basisQ K j)
  set c := ⌈|rank K ^ 2 * A * B| * |r|⌉
  refine (Set.Finite.pi fun j => Set.finite_Icc (-c) c).preimage
    (basisZ K).equivFun.injective.injOn |>.subset fun a ha j _ => abs_le.1 ?_
  have le := abs_equivFun_le (basisQ K) (fun i j => inverse (i, j)) basis a j
  grw [Basis.equivFun_apply, repr_coe, Fintype.card_fin, le_abs_self (_ * B),
    house_le (abs_nonneg r) fun ψ => (ha ψ).trans (le_abs_self r), Int.le_ceil (_ * _)] at le
  exact (Int.cast_le (R := ℝ)).1 (by simpa [c] using le)

/-- LS19, Proposition 7.4, (i) and (iv). -/
theorem isOfFinOrder_iff_mul_star {a : order K} : IsOfFinOrder a ↔ a * star a = 1 := by
  have iff_norm : a * star a = 1 ↔ ∀ ψ : K →+* ℂ, ‖ψ a‖ = 1 := by
    refine ⟨fun h ψ => ?_, fun h => Subtype.ext (ext_hom fun ψ => by simp [map_mul_star, h, -map_mul])⟩
    have := map_mul_star ψ a
    rw [← coe_star, ← Subring.coe_mul, h, Subring.coe_one, map_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast this.symm)
  refine ⟨fun h => iff_norm.2 fun ψ => (ψ.comp (order K).subtype).toMonoidHom.isOfFinOrder h |>.norm_eq_one,
    fun h => ?_⟩
  obtain ⟨u, rfl⟩ : IsUnit a := .of_mul_eq_one _ h
  have powers := (finite_norm_le (K := K) 1).subset (t := Set.range fun k : ℕ => (u : order K) ^ k) (by
    rintro _ ⟨k, rfl⟩ ψ
    simp [iff_norm.1 h ψ])
  refine Units.isOfFinOrder_val.2 (finite_powers.1 (.of_finite_image (powers.subset ?_) Units.val_injective.injOn))
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨k, (Units.val_pow_eq_pow_val u k).symm⟩

end QL.LS

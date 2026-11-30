/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.RealSubfield.Trace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/-! # The ring `𝓞_N`: the basis `θ_j`, coordinates, `𝓞^♯` (P01 Lemma 15.2 (a), (b)) -/

public section

namespace QL

open NumberField Module Polynomial

variable (k : ℕ)

/-! ## The span of the `θ_j` is the ring of integers -/

/-- Proof of Lemma 15.2: `θ_{N+i} = -θ_{N-i}`. -/
private theorem theta_add {i : ℕ} (hi : i < 2 ^ k) : theta k (2 ^ k + i) = -theta k (2 ^ k - i) := by
  rw [theta_of_ne k (by omega), theta_of_ne k (by omega), ← cheb_neg k (2 ^ k - i : ℕ), ← cheb_add_two_mul,
    Nat.cast_sub hi.le, Nat.cast_add]
  congr 1
  ring

private theorem theta_mem_span {m : ℕ} (hm : m < 2 * 2 ^ k) :
    theta k m ∈ Submodule.span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j) := by
  rcases lt_trichotomy m (2 ^ k) with h | rfl | h
  · exact Submodule.subset_span ⟨⟨m, h⟩, rfl⟩
  · rw [theta_of_ne k (by positivity), cheb_pow]
    exact zero_mem _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [theta_add k (by omega)]
    exact neg_mem (Submodule.subset_span ⟨⟨_, by omega⟩, rfl⟩)

/-- Proof of Lemma 15.2: the span of `θ_0, …, θ_{N-1}` is a ring. -/
private theorem mul_mem_span {x y : EN k} (hx : x ∈ Submodule.span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j))
    (hy : y ∈ Submodule.span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j)) :
    x * y ∈ Submodule.span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j) := by
  have product := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at product
  refine Submodule.span_le.2 ?_ product
  rintro _ ⟨_, ⟨⟨j, hj⟩, rfl⟩, _, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
  change theta k j * theta k l ∈ Submodule.span ℤ _
  obtain rfl | hj0 := eq_or_ne j 0
  · simpa using theta_mem_span k (m := l) (by omega)
  obtain rfl | hl0 := eq_or_ne l 0
  · simpa using theta_mem_span k (m := j) (by omega)
  rcases lt_trichotomy l j with h | rfl | h
  · exact theta_mul_theta k hl0 h ▸ add_mem (theta_mem_span k (by omega)) (theta_mem_span k (by omega))
  · have one_mem := theta_mem_span k (m := 0) (by omega)
    rw [theta_mul_self k hl0, show (2 : EN k) = theta k 0 + theta k 0 from one_add_one_eq_two.symm]
    exact add_mem (theta_mem_span k (by omega)) (add_mem one_mem one_mem)
  · rw [mul_comm]
    exact theta_mul_theta k hj0 h ▸ add_mem (theta_mem_span k (by omega)) (theta_mem_span k (by omega))

/-- Proof of Lemma 15.2: `θ_j ∈ ℤ[θ_1]`, as `θ_2 = θ_1² - 2` and `θ_{j+1} = θ_1 θ_j - θ_{j-1}`. -/
private theorem theta_mem_adjoin (j : ℕ) : theta k j ∈ Algebra.adjoin ℤ {theta k 1} := by
  have gen_mem := Algebra.self_mem_adjoin_singleton ℤ (theta k 1)
  induction j using Nat.twoStepInduction with
  | zero => exact one_mem _
  | one => exact gen_mem
  | more j h h' =>
    obtain rfl | hj := eq_or_ne j 0
    · exact eq_sub_of_add_eq (theta_mul_self k one_ne_zero).symm ▸ sub_mem (mul_mem gen_mem gen_mem) (ofNat_mem _ 2)
    · exact eq_sub_of_add_eq (theta_mul_theta k one_ne_zero (show 1 < j + 1 by omega)).symm ▸
        sub_mem (mul_mem h' gen_mem) h

/-- Proof of Lemma 15.2: the span of `θ_0, …, θ_{N-1}` is `ℤ[θ_1]`. -/
private theorem mem_span_iff {x : EN k} :
    x ∈ Submodule.span ℤ (Set.range fun j : Fin (2 ^ k) => theta k j) ↔ x ∈ Algebra.adjoin ℤ {theta k 1} :=
  have h : 1 < 2 * 2 ^ k := by have := Nat.two_pow_pos k; omega
  ⟨fun hx => Submodule.span_le (p := (Algebra.adjoin ℤ {theta k 1}).toSubmodule).2
      (Set.range_subset_iff.2 fun j : Fin (2 ^ k) => theta_mem_adjoin k j) hx,
    fun hx => Algebra.adjoin_le (S := Submodule.toSubalgebra _ (theta_mem_span k (m := 0) (by omega))
      fun _ _ => mul_mem_span k) (Set.singleton_subset_iff.2 (theta_mem_span k h)) hx⟩

/-- Proof of Lemma 15.2: the `N` elements `θ_j` generate `ℤ[θ_1]`, which spans the space `E_N` of dimension `N`. -/
theorem linearIndependent_theta : LinearIndependent ℚ fun j : Fin (2 ^ k) => theta k j := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← Algebra.top_toSubmodule, ← adjoin_theta_one, Algebra.adjoin_eq_span]
  exact Submodule.span_le.2 fun x hx => Submodule.span_le_restrictScalars ℤ ℚ _ ((mem_span_iff k).2
    ((Algebra.adjoin_eq_span ℤ {theta k 1}).ge (Submodule.subset_span hx)))

@[simp] theorem thetaBasis_apply (j : Fin (2 ^ k)) : thetaBasis k j = theta k j := by
  simp [thetaBasis, linearIndependent_theta]

variable {k}

@[simp] theorem ofCoord_coord (x : EN k) : ofCoord (coord x) = x := by
  simpa [ofCoord, coord] using (thetaBasis k).sum_repr x

@[simp] theorem coord_ofCoord (c : Fin (2 ^ k) → ℚ) : coord (ofCoord c) = c := by
  ext j
  simp only [coord, ofCoord, ← thetaBasis_apply, (thetaBasis k).repr_sum_self c]

theorem coord_injective : Function.Injective (coord : EN k → Fin (2 ^ k) → ℚ) :=
  Function.LeftInverse.injective ofCoord_coord

theorem coord_add (x y : EN k) : coord (x + y) = coord x + coord y := by ext; simp [coord]

theorem coord_smul (c : ℚ) (x : EN k) : coord (c • x) = c • coord x := by ext; simp [coord]

theorem coord_natCast_mul (d : ℕ) (x : EN k) (j) : coord ((d : EN k) * x) j = d * coord x j := by
  rw [show (d : EN k) * x = (d : ℚ) • x by simp [Rat.smul_def], coord_smul, Pi.smul_apply, smul_eq_mul]

theorem coord_sum_smul {ι : Type} [Fintype ι] (c : ι → ℚ) (y : ι → EN k) (l) :
    coord (∑ j, c j • y j) l = ∑ j, c j * coord (y j) l := by
  simp [coord, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]

theorem coord_eq_tr (x : EN k) (j : Fin (2 ^ k)) : coord x j = tr (x * theta k j) / thetaSq j := by
  have trace_eq := tr_sum_mul k (coord x) j
  rw [← ofCoord, ofCoord_coord] at trace_eq
  rw [trace_eq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (thetaSq_pos j).ne')]

theorem tr_eq_coord (x : EN k) : tr x = coord x ⟨0, by positivity⟩ := by simp [coord_eq_tr, thetaSq]

theorem tr_mul_theta (x : EN k) (j : Fin (2 ^ k)) : tr (x * theta k j) = thetaSq j * coord x j := by
  rw [coord_eq_tr, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (thetaSq_pos j).ne')]

theorem tr_mul_eq_sum (x y : EN k) : tr (x * y) = ∑ j : Fin (2 ^ k), thetaSq j * (coord x j * coord y j) := by
  conv_lhs => rw [← ofCoord_coord y, ofCoord, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, map_smul, tr_mul_theta, smul_eq_mul]; ring

private theorem mem_adjoin_of_coord {x : EN k} (h : ∀ j, ∃ z : ℤ, coord x j = z) :
    x ∈ Algebra.adjoin ℤ {theta k 1} := by
  rw [← ofCoord_coord x]
  refine sum_mem fun j _ => ?_
  obtain ⟨z, hz⟩ := h j
  rw [hz, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (theta_mem_adjoin k j) z

private theorem coord_of_mem_adjoin {x : EN k} (h : x ∈ Algebra.adjoin ℤ {theta k 1}) (j : Fin (2 ^ k)) :
    ∃ z : ℤ, coord x j = z := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((mem_span_iff k).2 h)
  exact ⟨c j, by simpa only [ofCoord, Int.cast_smul_eq_zsmul] using congrFun (coord_ofCoord fun j => (c j : ℚ)) j⟩

/-- The text after P01 Definition 15.1: `ℤ[θ_1]` is the ring of integers. -/
theorem isIntegral_iff_mem_adjoin {x : EN k} : IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ {theta k 1} := by
  refine ⟨fun hx => ?_, fun hx => .of_mem_of_fg _ (isIntegral_theta k 1).fg_adjoin_singleton _ hx⟩
  have trace_int (j : Fin (2 ^ k)) : ∃ z : ℤ, 2 ^ k * (thetaSq j * coord x j) = z := by
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := ℚ) (hx.mul (isIntegral_theta k j)))
    refine ⟨z, ?_⟩
    rw [← tr_mul_theta, tr_apply, finrank_EN, ← hz]
    simp [mul_div_cancel₀]
  cases k with
  | zero => exact mem_adjoin_of_coord fun j => by simpa [thetaSq, show j.1 = 0 by omega] using trace_int j
  | succ k =>
    obtain ⟨B, hB⟩ := exists_powerBasis (k + 1)
    have minpoly_eq : minpoly ℤ (theta (k + 1) 1) = cN ℤ (k + 1) :=
      map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) <| by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_theta _ 1), minpoly_theta_one, map_cN]
    rw [← hB]
    refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (n := k + 2) Int.prime_two
      (hB ▸ isIntegral_theta _ 1) hx ?_ (by rw [hB, minpoly_eq]; exact isEisensteinAt_cN k)
    rw [hB]
    refine mem_adjoin_of_coord fun j => ?_
    obtain ⟨z, hz⟩ := trace_int j
    rw [← Int.cast_smul_eq_zsmul ℚ, coord_smul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨c, hc⟩ := exists_mul_thetaSq j
    exact ⟨c * z, by push_cast; rw [← hz]; linear_combination -2 ^ (k + 1) * coord x j * hc⟩

/-- Lemma 15.2 (a): the `θ_j` are a `ℤ`-basis of `𝓞_N`. -/
theorem isIntegral_iff_coord {x : EN k} : IsIntegral ℤ x ↔ ∀ j, ∃ z : ℤ, coord x j = z :=
  ⟨fun h => coord_of_mem_adjoin (isIntegral_iff_mem_adjoin.1 h),
    fun h => isIntegral_iff_mem_adjoin.2 (mem_adjoin_of_coord h)⟩

variable (k)

/-- The `ℤ`-basis `θ_0, …, θ_{N-1}` of `𝓞_N` (Lemma 15.2 (a)). -/
noncomputable def thetaInt : Basis (Fin (2 ^ k)) ℤ (ON k) :=
  .mk (v := fun j => thetaO k j)
    (.of_comp (IsScalarTower.toAlgHom ℤ (ON k) (EN k)).toLinearMap ((linearIndependent_theta k).restrict_scalars' ℤ))
    fun x _ => by
      choose z hz using isIntegral_iff_coord.1 x.isIntegral_coe
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, RingOfIntegers.ext ?_⟩
      rw [← ofCoord_coord (x : EN k), ofCoord]
      simp [hz, Int.cast_smul_eq_zsmul]

@[simp] theorem thetaInt_apply (j : Fin (2 ^ k)) : thetaInt k j = thetaO k j := Basis.mk_apply ..

theorem thetaInt_repr (x : ON k) (j : Fin (2 ^ k)) : ((thetaInt k).repr x j : ℚ) = coord (x : EN k) j := by
  have expand : (x : EN k) = ofCoord fun j => (thetaInt k).repr x j := by
    conv_lhs => rw [← (thetaInt k).sum_repr x]
    simp [ofCoord, Int.cast_smul_eq_zsmul]
  rw [expand, coord_ofCoord]

/-- The discriminant, from the orthogonal basis of Lemma 15.2 (a). -/
theorem abs_discr_EN : |discr (EN k)| = 2 ^ (2 ^ k - 1) * (2 ^ k) ^ 2 ^ k := by
  have discr_eq := Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (EN k) (Rₘ := ℚ) (thetaInt k)
  have diagonal : Algebra.traceMatrix ℚ ((thetaInt k).localizationLocalization ℚ (nonZeroDivisors ℤ) (EN k)) =
      .diagonal fun j : Fin (2 ^ k) => (thetaSq j * 2 ^ k : ℚ) := by
    ext i j
    have orthogonal := tr_theta_mul k i j
    rw [tr_apply, finrank_EN, div_eq_iff (by positivity)] at orthogonal
    simpa [Matrix.diagonal_apply] using orthogonal
  rw [discr_eq_discr, Algebra.discr_def, diagonal, Matrix.det_diagonal, Finset.prod_mul_distrib, ← Nat.cast_prod,
    prod_thetaSq, eq_intCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at discr_eq
  rw [show discr (EN k) = 2 ^ (2 ^ k - 1) * (2 ^ k) ^ 2 ^ k from mod_cast discr_eq.symm, abs_of_pos (by positivity)]

variable {k}

/-! ## The dual `𝓞^♯` -/

/-- Lemma 15.2 (a): `tr 𝓞 = ℤ`; the other inclusion is `tr_one`. -/
theorem exists_tr_eq_int {x : EN k} (hx : IsIntegral ℤ x) : ∃ z : ℤ, tr x = z :=
  tr_eq_coord x ▸ isIntegral_iff_coord.1 hx _

/-- Lemma 15.2 (b): `𝓞^♯` has the `ℤ`-basis `θ_0, θ_1 / 2, …, θ_{N-1} / 2`. -/
theorem mem_sharp_iff_coord {x : EN k} : x ∈ sharp (EN k) ↔ ∀ j : Fin (2 ^ k), ∃ z : ℤ, thetaSq j * coord x j = z := by
  rw [mem_sharp]
  refine ⟨fun h j => tr_mul_theta x j ▸ h _ (isIntegral_theta k j), fun h y hy => ?_⟩
  choose z hz using h
  choose w hw using isIntegral_iff_coord.1 hy
  exact ⟨∑ j, z j * w j, by simp [tr_mul_eq_sum, ← mul_assoc, hz, hw]⟩

/-- Lemma 15.2 (b): `𝓞 ⊆ 𝓞^♯`. -/
theorem mem_sharp_of_isIntegral {x : EN k} (hx : IsIntegral ℤ x) : x ∈ sharp (EN k) :=
  mem_sharp.2 fun _ hy => exists_tr_eq_int (hx.mul hy)

/-- Lemma 15.2 (b): `𝓞^♯ ⊆ 𝓞 / 2`. -/
theorem isIntegral_two_mul_of_mem_sharp {x : EN k} (hx : x ∈ sharp (EN k)) : IsIntegral ℤ (2 * x) := by
  refine isIntegral_iff_coord.2 fun j => ?_
  obtain ⟨z, hz⟩ := mem_sharp_iff_coord.1 hx j
  rw [two_mul, coord_add, Pi.add_apply]
  obtain ⟨c, hc⟩ := exists_mul_thetaSq j
  exact ⟨c * z, by push_cast; rw [← hz]; linear_combination -coord x j * hc⟩

/-- Lemma 15.2 (b): `4 (𝓞^♯)² ⊆ 𝓞`. -/
theorem isIntegral_four_mul {x y : EN k} (hx : x ∈ sharp (EN k)) (hy : y ∈ sharp (EN k)) :
    IsIntegral ℤ (4 * (x * y)) := by
  convert (isIntegral_two_mul_of_mem_sharp hx).mul (isIntegral_two_mul_of_mem_sharp hy) using 1
  ring

end QL

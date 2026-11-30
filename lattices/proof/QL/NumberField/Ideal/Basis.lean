/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Ideal.Basic
public import QL.LinAlg.Integer.Basis
public import QLStatement.Base.Number.Ideals
public import QLStatement.Base.Number.Modules

/-! # Bases of fractional ideals; discriminants -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {n : ℕ}

local notation "d" => finrank ℚ K

theorem fg_grp (I : FractionalIdealOf K) : (grp I).FG := (fg_of_isNoetherianRing le_rfl I).restrictScalars

theorem isIdealBasis_iff {b : Fin n → K} : IsIdealBasis I b ↔ I ≠ 0 ∧ IsBasis b (grp I) ℚ := by
  have span : (∀ x, x ∈ I ↔ ∃ z : Fin n → ℤ, x = ∑ i, z i • b i) ↔ spannedLattice b = grp I := by
    simp [Submodule.ext_iff, Submodule.mem_span_range_iff_exists_fun, eq_comm]
  exact ⟨fun h => ⟨h.ne, h.indep, span.1 h.span⟩, fun h => ⟨h.1, h.2.indep, span.2 h.2.spannedLattice_eq⟩⟩

theorem isIdealBasis_of_span {b : Fin n → K} (ne : I ≠ 0) (indep : LinearIndependent ℚ b)
    (h : Submodule.span ℤ (Set.range b) = grp I) : IsIdealBasis I b := isIdealBasis_iff.2 ⟨ne, indep, h⟩

theorem IsIdealBasis.isBasis {b : Fin n → K} (h : IsIdealBasis I b) : IsBasis b (grp I) ℚ := (isIdealBasis_iff.1 h).2

theorem IsIdealBasis.span_eq {b : Fin n → K} (h : IsIdealBasis I b) : Submodule.span ℤ (Set.range b) = grp I :=
  h.isBasis.spannedLattice_eq

theorem IsIdealBasis.mem {b : Fin n → K} (h : IsIdealBasis I b) (i) : b i ∈ I := h.isBasis.mem i

theorem finrank_grp (hI : I ≠ 0) : finrank ℤ (grp I) = d :=
  (fractionalIdeal_rank K (Units.mk0 I hI)).trans (RingOfIntegers.rank K)

theorem IsIdealBasis.card_eq {b : Fin n → K} (h : IsIdealBasis I b) : n = d :=
  h.isBasis.latticeRank_eq.symm.trans (finrank_grp h.ne)

theorem isIdealBasis_one (o : Basis (Fin n) ℤ (𝓞 K)) : IsIdealBasis (1 : FractionalIdealOf K) fun i => (o i : K) := by
  have indep : LinearIndependent ℚ fun i => (o i : K) := by
    convert (o.localizationLocalization ℚ (nonZeroDivisors ℤ) K).linearIndependent
    simp
  refine ⟨one_ne_zero, indep, fun x => ?_⟩
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨fun ⟨y, e⟩ => ⟨o.repr y, by simp [← e, -zsmul_eq_mul, ← map_zsmul, ← map_sum]⟩,
    fun ⟨z, e⟩ => ⟨∑ i, z i • o i, by simp [e]⟩⟩

theorem coe_spanIdeal (b : Fin n → K) : (spanIdeal b : Submodule (𝓞 K) K) = Submodule.span (𝓞 K) (Set.range b) := by
  rw [spanIdeal, Submodule.span_range_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sup_insert, coe_add, ih, coe_spanSingleton, Submodule.add_eq_sup]

theorem spanIdeal_eq {b : Fin n → K} (h : IsIdealBasis I b) : spanIdeal b = I :=
  coeToSubmodule_injective ((coe_spanIdeal b).trans (by
    rw [← Submodule.span_span_of_tower ℤ, h.span_eq]
    exact Submodule.span_eq _))

/-- A nonzero ideal has a `ℤ`-basis that is a `ℚ`-basis of `K`. -/
theorem exists_idealBasis (hI : I ≠ 0) : ∃ b : Basis (Fin d) ℚ K, IsIdealBasis I b := by
  let b := basisOfFractionalIdeal K (Units.mk0 I hI)
  refine ⟨b.reindex (b.indexEquiv (finBasis ℚ K)), isIdealBasis_of_span hI (Basis.linearIndependent _) ?_⟩
  rw [Basis.range_reindex]
  exact Submodule.ext fun _ => mem_span_basisOfFractionalIdeal K (I := Units.mk0 I hI)

/-- A basis of the unit ideal is a basis of the ring of integers. -/
theorem IsIdealBasis.exists_basis {b : Fin n → K} (h : IsIdealBasis (1 : FractionalIdealOf K) b) :
    ∃ o : Basis (Fin n) ℤ (𝓞 K), ∀ i, (o i : K) = b i := by
  let v (i) : 𝓞 K := ⟨b i, isIntegral_iff_mem_one.2 (h.mem i)⟩
  refine ⟨.mk (v := v) (.of_comp (Algebra.linearMap _ K |>.restrictScalars ℤ) (h.indep.restrict_scalars' ℤ))
    fun x _ => ?_, fun i => congrArg _ (Basis.mk_apply ..)⟩
  obtain ⟨z, hz⟩ := (h.span _).1 (isIntegral_iff_mem_one.1 x.isIntegral_coe)
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, RingOfIntegers.ext (by simpa using! hz.symm)⟩

theorem element_eq (o : Basis (Fin n) ℤ (𝓞 K)) (x : Fin n → ℚ) :
    element o x = (o.localizationLocalization ℚ ℤ⁰ K).equivFun.symm x := by
  simp [element, Basis.equivFun_symm_apply]

/-! ## Norms and discriminants -/

@[sign] theorem rootDiscr_pos (K : Type) [Field K] [NumberField K] : 0 < rootDiscr K :=
  rootDiscr_def K ▸ Real.rpow_pos_of_pos (by simpa using discr_ne_zero K) _

theorem rootDiscr_pow : rootDiscr K ^ d = |(discr K : ℝ)| := by
  rw [rootDiscr_def, Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne', Int.cast_abs]

theorem IsIdealBasis.exists_basis_coe {b : Fin n → K} (h : IsIdealBasis I b) :
    ∃ c : Basis (Fin n) ℤ I, (fun i => (c i : K)) = b :=
  let e : Submodule.span ℤ (Set.range b) ≃ₗ[ℤ] I := (LinearEquiv.ofEq _ _ h.span_eq).trans
    (Submodule.restrictScalarsEquiv ℤ (𝓞 K) K I |>.restrictScalars ℤ)
  ⟨(Basis.span (h.indep.restrict_scalars' ℤ)).map e, funext fun i => by simp [e]; rfl⟩

theorem IsIdealBasis.absNorm_eq {b : Fin n → K} (h : IsIdealBasis I b) {β : Basis (Fin n) ℚ K}
    (hβ : IsIdealBasis (1 : FractionalIdealOf K) β) : absNorm I = |β.det b| := by
  obtain ⟨o, ho⟩ := hβ.exists_basis
  obtain rfl : o.localizationLocalization ℚ ℤ⁰ K = β := Basis.eq_of_apply_eq (by simpa using ho)
  obtain ⟨c, rfl⟩ := h.exists_basis_coe
  exact (abs_det_basis_change o I c).symm

/-- A `ℤ`-basis of a fractional ideal `𝔞` has the discriminant `Nm(𝔞)² disc K`. -/
theorem discr_idealBasis {σ : Type} [Fintype σ] [DecidableEq σ] (b₀ : Basis σ ℤ (𝓞 K)) {𝔞 : FractionalIdealOf K}
    (b : Basis σ ℤ 𝔞) : Algebra.discr ℚ (fun i => (b i : K)) = absNorm 𝔞 ^ 2 * discr K := by
  set c := b₀.localizationLocalization ℚ (nonZeroDivisors ℤ) K with hc
  have hd : Algebra.discr ℚ c = discr K := by
    rw [hc, Algebra.discr_localizationLocalization ℤ _ K b₀, discr_eq_discr K b₀]; rfl
  rw [← c.toMatrix_map_vecMul fun i => (b i : K), Algebra.discr_of_matrix_vecMul, hd,
    ← abs_det_basis_change b₀ 𝔞 b, sq_abs, Basis.det_apply]
  rfl

theorem IsIdealBasis.discr_eq {b : Fin d → K} (h : IsIdealBasis I b) : Algebra.discr ℚ b = absNorm I ^ 2 * discr K :=
  have ⟨c, e⟩ := h.exists_basis_coe
  e ▸ discr_idealBasis (finBasisOfFinrankEq ℤ _ (RingOfIntegers.rank K)) c

/-- A `ℚ`-linear automorphism of `K^n` that maps `𝓞^n` onto `⨁ 𝔞_i`; its determinant is `± ∏ Nm(𝔞_i)`. -/
theorem exists_basis_directSumOfIdeals {𝔞 : Fin n → FractionalIdealOf K} (h : ∀ i, 𝔞 i ≠ 0) :
    ∃ b : Basis (Σ _ : Fin n, Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ (Fin n → K),
      (directSumOfIdeals 𝔞).toAddSubgroup = .closure (Set.range b) ∧
        |(Pi.basis fun _ => integralBasis K).det b| = ∏ i, absNorm (𝔞 i) := by
  let σ (i) : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ (Units.mk0 _ (h i) : (FractionalIdealOf K)ˣ) :=
    Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank])
  let ω (i) := (basisOfFractionalIdeal K (Units.mk0 _ (h i))).reindex (σ i).symm
  have hω (i) (x) : x ∈ 𝔞 i ↔ ∀ j, (ω i).repr x j ∈ Set.range (algebraMap ℤ ℚ) := by
    rw [← Basis.mem_span_iff_repr_mem, Basis.range_reindex, mem_span_basisOfFractionalIdeal]; rfl
  refine ⟨Pi.basis ω, AddSubgroup.ext fun x => ?_, ?_⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup,
      Basis.mem_span_iff_repr_mem, mem_directSumOfIdeals]
    simp only [hω, Sigma.forall, Pi.basis_repr]
  · let φ (i) := (integralBasis K).constr ℚ (ω i)
    have factor :
        ⇑(Pi.basis ω) = (LinearMap.pi fun i => φ i ∘ₗ LinearMap.proj i) ∘ Pi.basis fun _ => integralBasis K := by
      ext ⟨i, j⟩ k
      rcases eq_or_ne k i with rfl | hk
      · simp [φ, -Basis.constr_apply_fintype, -integralBasis_apply]
      · simp [hk]
    rw [factor, Basis.det_comp, Basis.det_self, mul_one, LinearMap.det_pi, Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine .trans ?_ (det_basisOfFractionalIdeal_eq_absNorm K (Units.mk0 _ (h i)) (σ i))
    rw [← mul_one (LinearMap.det _), ← (integralBasis K).det_self, ← Basis.det_comp]
    congr 2
    exact funext fun j => (integralBasis K).constr_basis ℚ _ j

end QL.NumberFields

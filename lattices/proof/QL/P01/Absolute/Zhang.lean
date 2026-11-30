/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Absolute.Ideal
import QL.P01.Absolute.Minkowski
import QL.P01.Absolute.SymDet
import QL.Lattice.Hermitian.Degree.Extend
import QL.Num.Logs.Basic
import QL.Analysis.Asymp.Tactic.Rules
import QL.NumberField.Ideal.Basic
import QL.NumberField.Place.Span
import QL.Lattice.Hermitian.Filtration.Canonical
import QL.Lattice.Hermitian.Degree.Product
import QL.Lattice.Slope.Hull
import QL.LinAlg.Tensor.Family
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Field.Rank

/-! # Zhang's theorem and the absolute Minkowski theorem (Remark 25.18, second and last items)

If all points of a projective variety in `ℙ(U)`, over all finite extensions, span lines of degree at most `c`, then the
lattices dual to its coordinate ring have slopes at most `c m + o(m)`. The proof is a Noetherian induction: a form of
small norm, found by Minkowski's theorem, cuts the variety. -/

public section

/-! ## The lattices of tensors that a graded ideal annihilates
The contraction with a form `g` compares the lattices of `I`, `I + (g)` and `I : g`. A lower bound for the slope of the
symmetric tensors. -/

namespace QL

open Matrix NumberField Module
open scoped ComplexOrder Classical

variable {E : Type} [Field E] {ι : Type} [Fintype ι]

/-- The norm of a tensor through its slices, for a root `R` of the Gram matrix of one factor. -/
theorem Metric.sq_eq_sum_slices {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ] {h : Metric E τ ℂ}
    {h' : Metric E κ ℂ} {v : Place E ℂ} {R : Matrix σ ι ℂ} (e : ι × κ ≃ τ)
    (gram_eq : ∀ a b a' b', h.gram v (e (a, b)) (e (a', b')) = (Rᴴ * R) a a' * h'.gram v b b') (z : τ → ℂ) :
    h.squaredNormOver v z = ∑ k, h'.squaredNormOver v (∑ a, R k a • fun b => z (e (a, b))) := by
  let slice (a : ι) (b : κ) := z (e (a, b))
  simp only [Metric.squaredNormOver, ← map_sum]
  congr 1
  calc h.form v z z = ∑ a, ∑ a', (Rᴴ * R) a a' * h'.form v (slice a') (slice a) := by
        simp only [Metric.form_eq, dotProduct, mulVec, ← e.sum_comp, Fintype.sum_prod_type, gram_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
        simp [slice, mul_assoc, mul_left_comm]
    _ = ∑ k, ∑ a, ∑ a', star (R k a) * R k a' * h'.form v (slice a') (slice a) := by
        simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ k, h'.form v (∑ a, R k a • slice a) (∑ a, R k a • slice a) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
        simp [Metric.form_eq, mulVec_sum, sum_dotProduct, dotProduct_sum, mulVec_smul, Finset.mul_sum, mul_left_comm,
          mul_assoc]

/-- A bound for the maximal slope bounds the degree of every sublattice. -/
theorem HermitianLattice.deg_le_mul_rk [NumberField E] {M : HermitianLattice E ι ℂ} {t : ℝ} (h : M.muMax ≤ t)
    {X : Submodule (𝓞 E) (ι → E)} (hX : X ≤ M.carrierModule) : M.metric.degree X ≤ t * QL.moduleRank X := by
  rcases eq_or_ne X ⊥ with rfl | ne
  · simp
  have rk_pos : (0 : ℝ) < QL.moduleRank X := Nat.cast_pos.2 (Nat.pos_of_ne_zero (moduleRank_eq_zero_iff.not.2 ne))
  exact (div_le_iff₀ rk_pos).1 (EReal.coe_le_coe_iff.1 ((M.mu_le_muMax hX ne).trans h))

private theorem Metric.norm_map_dotProduct_le [DecidableEq ι] (h : Metric E ι ℂ) (v : Place E ℂ) (u x : ι → E) :
    ‖v (u ⬝ᵥ x)‖ ≤ h.dualMetric.normAt v u * h.normAt v x :=
  map_dotProduct v u x ▸ h.norm_dotProduct_le ..

namespace HermitianLattice

variable [NumberField E] {e m : ℕ} (U : HermitianLattice E ι ℂ) {I : Ideal (MvPolynomial ι E)}

/-- The lattice `U^(⊗ m) ∩ annih I m`, dual to the part of degree `m` of the coordinate ring. -/
@[expose] noncomputable def sec (I : Ideal (MvPolynomial ι E)) (m : ℕ) : HermitianLattice E (Fin m → ι) ℂ :=
  ((U.tpow m).saturatedCut (annih I m)).asLattice

theorem sec_extend (E' : Type) [Field E'] [NumberField E'] [Algebra E E'] (I : Ideal (MvPolynomial ι E)) (m : ℕ) :
    (U.sec I m).extend E' = (U.extend E').sec (idealExt E' I) m := by
  have tpow_eq : (U.tpow m).extend E' = (U.extend E').tpow m := extend_pi _ E'
  refine HermitianLattice.ext (((U.tpow m).extendMod_cut E' _).trans ?_) (congrArg HermitianLattice.metric tpow_eq :)
  rw [← annih_idealExt, tpow_eq]
  rfl

theorem rk_sec [U.Full] (I : Ideal (MvPolynomial ι E)) (m : ℕ) : (U.sec I m).rank = hilb I m := rk_saturatedCut _

/-- The lattice of one rational point is the tensor power of its line. -/
theorem deg_sec_of_isZeroOf {U : HermitianLattice E ι ℂ} [U.Full] {ξ : ι → E} (hξ : IsZeroOf ξ I) (h : hilb I m = 1) :
    (U.sec I m).deg = m * U.metric.degree (U.line ξ).1 := by
  have rk_one : QL.moduleRank (U.line ξ).1 = 1 := U.rk_line (U.mem_span ξ) hξ.1
  let power : (U.tpow m).Saturated := ⟨_, isSat_pi fun _ => U.line ξ⟩
  have rk_power : QL.moduleRank power.1 = 1 := by simp [power, rk_tensorSpanOfFamily fun _ =>
    U.fg_of_le (U.line ξ).2.le, rk_one]
  have le_annih : power.1 ≤ (annih I m).restrictScalars (𝓞 E) := multiSpan_le.2 fun x hx => by
    choose a ha using fun i => Submodule.mem_span_singleton.1 (hx i).2
    rw [← funext ha, MultilinearMap.map_smul_univ]
    exact (annih I m).smul_mem _ (hξ.vpow_mem_annih m)
  have power_eq : power = (U.tpow m).saturatedCut (annih I m) :=
    Saturated.eq_of_le_of_rk_le (le_inf power.2.le le_annih) (by rw [rk_saturatedCut, rk_power, ← h, hilb])
  rw [sec, ← power_eq]
  exact (deg_pi_of_rk_one (M := fun _ : Fin m => (U.line ξ).asLattice) fun _ => rk_one).trans
    (by simp [Saturated.asLattice, sublattice])

/-! ### The contraction with a form -/

variable {g : (Fin e → ι) → E} {L : ℝ}

/-- The contraction with `g` is integral on the lattices of `I`, with norms whose logarithms have mean at most `L`. -/
@[expose] def Contracts (I : Ideal (MvPolynomial ι E)) (g : (Fin e → ι) → E) (L : ℝ) : Prop :=
  ∃ c : Place E ℂ → ℝ, (∀ v, 0 < c v) ∧ (mean fun v => Real.log (c v)) ≤ L ∧ ∀ m,
    (U.sec I (e + m)).MapsTo (contr g m) (U.tpow m) ∧ (U.sec I (e + m)).OpLe (contr g m) (U.tpow m).metric c

omit [NumberField E] in
private theorem mapsTo_contr (hg : g ∈ dualModule (U.tpow e).carrierModule) (m : ℕ) :
    (U.tpow (e + m)).MapsTo (contr g m) (U.tpow m) := by
  refine (multiSpan_le (P := preimageUnder (contr g m) (U.tpow m).carrierModule)).2 fun x hx => mem_preimageUnder.2 ?_
  let a : 𝓞 E := ⟨_, hg _ (mem_multiSpan fun i => hx (Fin.castAdd m i))⟩
  have contr_eq : contr g m *ᵥ tensorOfFamily x = (a : E) • tensorOfFamily fun i => x (Fin.natAdd e i) := by
    ext w
    simp [a, contr_mulVec, tensorOfFamily, dotProduct, Fin.prod_univ_add, Finset.sum_mul, mul_assoc]
  exact contr_eq ▸ (U.tpow m).carrierModule.smul_mem a (mem_multiSpan fun i => hx _)

variable {U}

private theorem cut_ker_contr (hI : IsGraded I) :
    (U.sec I (e + m)).intersection (LinearMap.ker (contr g m).mulVecLin) =
      (U.sec (addForm I g) (e + m)).carrierModule := by
  simp only [sec, ← hI.annih_inf_ker g m]
  exact inf_assoc ..

private theorem mapMat_contr_le (h : (U.sec I (e + m)).MapsTo (contr g m) (U.tpow m)) :
    imageUnder (contr g m) (U.sec I (e + m)).carrierModule ≤ (U.sec (colForm I g) m).carrierModule := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨h x hx, (map_contr_annih I g m).le ⟨x, hx.2, rfl⟩⟩

theorem Contracts.muMax_le (h : U.Contracts I g L) (hI : IsGraded I) (m : ℕ) : (U.sec I (e + m)).muMax ≤
    max (U.sec (addForm I g) (e + m)).muMax ((U.sec (colForm I g) m).muMax + L) := by
  obtain ⟨c, c_pos, mean_le, H⟩ := h
  obtain ⟨maps, norm_le⟩ := H m
  refine EReal.le_of_forall_lt_iff_le.1 fun t ht => (Degree.muMaxOn_le_iff_deg _).2 fun W _ _ => ?_
  obtain ⟨add_lt, col_lt⟩ := max_lt_iff.1 ht
  have col_le : (U.sec (colForm I g) m).muMax ≤ (t - L : ℝ) :=
    (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 col_lt.le
  let kernel := W.asLattice.intersection (LinearMap.ker (contr g m).mulVecLin)
  let image := imageUnder (contr g m) W.1
  obtain ⟨rk_add : QL.moduleRank image + QL.moduleRank kernel = QL.moduleRank W.1,
      deg_le : (U.tpow (e + m)).metric.degree W.1 -
      (U.tpow (e + m)).metric.degree kernel ≤ (U.tpow m).metric.degree image + QL.moduleRank image * _⟩ :=
    W.asLattice.deg_sub_le_deg_imageUnder c_pos fun v x hx => norm_le v x (spanAt_mono W.2.le v hx)
  have kernel_le : (U.tpow (e + m)).metric.degree kernel ≤ t * QL.moduleRank kernel :=
    deg_le_mul_rk add_lt.le ((inf_le_inf_right _ W.2.le).trans_eq (cut_ker_contr hI))
  have image_le : (U.tpow m).metric.degree image ≤ (t - L) * QL.moduleRank image :=
    deg_le_mul_rk col_le ((imageUnder_mono _ W.2.le).trans (mapMat_contr_le maps))
  rw [Degree.deg_bot, Degree.rk_bot, Nat.cast_zero, sub_zero, sub_zero, degree_rk, ← rk_add]
  calc (U.tpow (e + m)).metric.degree W.1 ≤
    t * QL.moduleRank kernel + ((t - L) * QL.moduleRank image + QL.moduleRank image * L) := by
        linarith [mul_le_mul_of_nonneg_left mean_le (QL.moduleRank image).cast_nonneg]
    _ = t * (QL.moduleRank image + QL.moduleRank kernel : ℕ) := by push_cast; ring

variable [U.Full]

theorem Contracts.deg_le (h : U.Contracts I g L) (hI : IsGraded I) (m : ℕ) : (U.sec I (e + m)).deg ≤
    (U.sec (addForm I g) (e + m)).deg + (U.sec (colForm I g) m).deg + hilb (colForm I g) m * L := by
  obtain ⟨c, c_pos, mean_le, H⟩ := h
  obtain ⟨maps, norm_le⟩ := H m
  let image := imageUnder (contr g m) (U.sec I (e + m)).carrierModule
  have rk_image : QL.moduleRank image = hilb (colForm I g) m := by
    rw [QL.moduleRank, span_imageUnder, hilb, ← map_contr_annih, ← span_saturatedCut (U := U.tpow (e + m)) (annih I _)]
    rfl
  have image_le : (U.tpow m).metric.degree image ≤ (U.sec (colForm I g) m).deg :=
    Metric.deg_le_of_rk_eq _ (U.sec _ m).finitelyGenerated (mapMat_contr_le maps) (rk_image.trans (U.rk_sec ..).symm)
  have images : (U.sec I (e + m)).deg - (U.sec (addForm I g) (e + m)).deg ≤
      (U.tpow m).metric.degree image + hilb (colForm I g) m * mean fun v => Real.log (c v) := by
    simpa only [cut_ker_contr hI, ← rk_image] using! ((U.sec I (e + m)).deg_sub_le_deg_imageUnder c_pos norm_le).2
  linarith [mul_le_mul_of_nonneg_left mean_le (hilb (colForm I g) m).cast_nonneg]

/-- A functional that is integral and bounded on the lattice of degree `e`. -/
private theorem contracts_of_le (hg : g ∈ dualModule (U.sec I e).carrierModule) {c : Place E ℂ → ℝ}
    (c_pos : ∀ v, 0 < c v)
    (norm_le : ∀ v, ∀ x ∈ (U.sec I e).carrierModule, ‖v (g ⬝ᵥ x)‖ ≤ c v * (U.tpow e).metric.normAt v x) :
    U.Contracts I g (mean fun v => Real.log (c v)) := by
  have slice_mem {m t} (ht : t ∈ (U.sec I (e + m)).carrierModule) (w) :
      (fun u => t (Fin.append u w)) ∈ (U.sec I e).span :=
    (span_saturatedCut (U := U.tpow e) _).ge (slice_mem_annih ht.2 w)
  refine ⟨c, c_pos, le_rfl, fun m => ⟨fun t ht => ?_, (opLe_iff _ fun v => (c_pos v).le).2 fun v t ht => ?_⟩⟩
  · obtain ⟨P, maps, fixes⟩ := ((U.tpow e).saturatedCut (annih I e)).exists_proj
    have integral : g ᵥ* P ∈ dualModule (U.tpow e).carrierModule :=
      fun x hx => dotProduct_mulVec g P x ▸ hg _ (maps x hx)
    have same : contr g m *ᵥ t = contr (g ᵥ* P) m *ᵥ t := funext fun w => by
      rw [contr_mulVec, contr_mulVec, ← dotProduct_mulVec, fixes _ (slice_mem ht w)]
    exact same ▸ U.mapsTo_contr integral m t ht.1
  let G : Matrix Unit (Fin e → ι) E := of fun _ => g
  let line : Metric E Unit ℂ := .std
  have opLe : (U.sec I e).OpLe G line c := (opLe_iff _ fun v => (c_pos v).le).2 fun v x hx => by
    have squaredNormAt_eq : line.squaredNormAt v (G *ᵥ x) = ‖v (g ⬝ᵥ x)‖ ^ 2 := by
      simp [line, G, Metric.squaredNormAt, Metric.squaredNormOver, Metric.form_eq, Metric.std, mulVec, Complex.sq_norm,
        Complex.normSq_apply]
    rw [squaredNormAt_eq, ← Metric.normAt_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le v x hx) 2
  obtain ⟨R, hR⟩ := (U.tpow m).metric.exists_root v
  let slice (w : Fin m → ι) := atPlace v fun u => t (Fin.append u w)
  calc (U.tpow m).metric.squaredNormAt v (contr g m *ᵥ t) = ∑ k,
    line.squaredNormOver v (∑ w, R k w • fun _ => v ((contr g m *ᵥ t) w)) :=
        Metric.sq_eq_sum_slices (.prodPUnit _) (fun _ _ _ _ => by simp [line, Metric.std, hR]) _
    _ = ∑ k, line.squaredNormOver v (G.map v *ᵥ ∑ w, R k w • slice w) := by
        simp only [mulVec_sum, mulVec_smul, contr_mulVec, map_dotProduct]
        rfl
    _ ≤ ∑ k, c v ^ 2 * (U.tpow e).metric.squaredNormOver v (∑ w, R k w • slice w) :=
        Finset.sum_le_sum fun k _ => (opLe_iff_fiber _ fun v => (c_pos v).le).1 opLe v _
          (sum_mem fun w _ => Submodule.smul_mem _ _ (atPlace_mem_spanAt (slice_mem ht w) v))
    _ = c v ^ 2 * (U.tpow (e + m)).metric.squaredNormAt v t := by
        rw [Metric.squaredNormAt,
          Metric.sq_eq_sum_slices (h := (U.tpow (e + m)).metric) (h' := (U.tpow e).metric) (R := R)
          ((Equiv.prodComm ..).trans (Fin.appendEquiv e m)), Finset.mul_sum]
        · rfl
        · simp [← hR, HermitianLattice.pi, Metric.pi, tensorMatrixOfFamily, Fin.prod_univ_add, mul_comm]

variable (U)

/-- Minkowski's theorem for the dual lattice gives a form outside `I` of small norm. -/
theorem exists_contracts (h : 0 < hilb I e) : ∃ g : (Fin e → ι) → E, tensForm g ∉ I ∧ U.Contracts I g
    ((U.sec I e).deg / hilb I e + Real.log (hilb I e) / 2 + Real.log |(discr E : ℝ)| / (2 * finrank ℚ E)) := by
  set S := U.sec I e
  have rk_dual : S.coords.dual.rank = hilb I e := by rw [rk_eq_card, Fintype.card_fin, rk_sec]
  obtain ⟨y, hy, ne, short⟩ := S.coords.dual.exists_vec_ge (rk_dual ▸ h)
  have mu_le : (S.coords.dual.slopeOfLattice : EReal) ≤ S.coords.dual.muMax :=
    mu_le_muMax _ le_rfl fun e => ne (e.le hy)
  have mu_eq : S.coords.dual.slopeOfLattice = -(S.deg / hilb I e) := by rw [S.mu_dual_coords.1, ← U.rk_sec]; rfl
  let A : Matrix (Fin e → ι) (Fin S.rank) E := subMat S.span
  obtain ⟨P, hP⟩ := (mulVec_injective_iff_exists_left_inverse (A := A)).1 (subMat_injective _)
  have pair_eq (z) : (y ᵥ* P) ⬝ᵥ A *ᵥ z = y ⬝ᵥ z := by rw [← dotProduct_mulVec, mulVec_mulVec, hP, one_mulVec]
  have exists_coords {x} (hx : x ∈ S.carrierModule) : ∃ z, A *ᵥ z = x := (range_subMat _).ge (Submodule.subset_span hx)
  have integral : y ᵥ* P ∈ dualModule S.carrierModule := fun x hx => by
    obtain ⟨z, rfl⟩ := exists_coords hx
    exact pair_eq z ▸ hy z hx
  have norm_le (v x) (hx : x ∈ S.carrierModule) :
      ‖v ((y ᵥ* P) ⬝ᵥ x)‖ ≤ S.coords.dual.metric.normAt v y * (U.tpow e).metric.normAt v x := by
    obtain ⟨z, rfl⟩ := exists_coords hx
    have norm_eq : S.coords.metric.normAt v z = (U.tpow e).metric.normAt v (A *ᵥ z) :=
      congrArg (√·) (Metric.squaredNormAt_pullBack _ _ (subMat_injective _) v z)
    exact pair_eq z ▸ norm_eq ▸ S.coords.metric.norm_map_dotProduct_le v y z
  obtain ⟨c, c_pos, mean_le, H⟩ := contracts_of_le integral (fun v => S.coords.dual.metric.normAt_pos v ne) norm_le
  refine ⟨y ᵥ* P, fun mem => ne (dotProduct_eq_zero _ fun z => ?_), c, c_pos, ?_, H⟩
  · exact pair_eq z ▸ tensForm_mem_iff.1 mem _
      ((span_saturatedCut (U := U.tpow e) _).le ((range_subMat S.span).le ⟨z, rfl⟩))
  · have minkowski := EReal.coe_le_coe_iff.1 (mu_le.trans short)
    rw [mu_eq, rk_dual] at minkowski
    linarith

/-- The inequality for the maximal slopes, with some constant, for every form: an integer multiple of it is integral. -/
theorem exists_step (hI : IsGraded I) (g : (Fin e → ι) → E) : ∃ L : ℝ, ∀ m,
    (U.sec I (e + m)).muMax ≤ max (U.sec (addForm I g) (e + m)).muMax ((U.sec (colForm I g) m).muMax + L) := by
  obtain ⟨d, hd, integral⟩ := exists_nsmul_mem ((U.tpow e).dual.mem_span g)
  obtain ⟨L, contracts⟩ : ∃ L, U.Contracts I ((d : E) • g) L := by
    let c (v : Place E ℂ) := (U.tpow e).metric.dualMetric.normAt v ((d : E) • g) + 1
    refine ⟨_, contracts_of_le (fun x hx => integral x hx.1) (c := c) (fun v => ?_) fun v x _ => ?_⟩
    · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
    · exact (Metric.norm_map_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right (by simp [c]) (Real.sqrt_nonneg _))
  have unit : IsUnit (MvPolynomial.C (d : E) : MvPolynomial ι E) := (Nat.cast_ne_zero.2 hd).isUnit.map _
  have add_eq : addForm I ((d : E) • g) = addForm I g := by
    rw [addForm, tensForm_smul, Ideal.span_singleton_mul_left_unit unit]
  have col_eq : colForm I ((d : E) • g) = colForm I g := Ideal.ext fun p => by
    rw [mem_colForm, mem_colForm, tensForm_smul, mul_assoc, Ideal.unit_mul_mem_iff_mem _ unit]
  rw [← add_eq, ← col_eq]
  exact ⟨L, contracts.muMax_le hI⟩

/-! ### The slope of the symmetric tensors -/

/-- The orbit sums, with the products of the ideals, span a sublattice of full rank of the symmetric tensors. -/
private theorem le_deg_sec_bot_ofIdeals [Nonempty ι] {𝔞 : ι → FractionalIdealOf E} (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (h : Metric E ι ℂ) (m : ℕ) :
    hilb (⊥ : Ideal (MvPolynomial ι E)) m * (m * ((ofIdeals 𝔞 h).slopeOfLattice - Real.log (Fintype.card ι) / 2)) ≤
      ((ofIdeals 𝔞 h).sec ⊥ m).deg := by
  set V := ofIdeals 𝔞 h
  have : V.Full := full_ofIdeals h𝔞 h
  obtain ⟨k, hk, prod_eq⟩ := exists_prod_sym ι m
  have inj := injective_transpose_mulVec (symMat_surjective (R := E) (ι := ι) m)
  let 𝔟 (s : Sym ι m) := (s.1.map 𝔞).prod
  have h𝔟 (s) : 𝔟 s ≠ 0 := Multiset.prod_ne_zero (by simpa using fun i _ => h𝔞 i)
  have le_sec : imageUnder (symMat E ι m)ᵀ (directSumOfIdeals 𝔟) ≤ (V.sec ⊥ m).carrierModule := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(IsPseudoBasis.pi fun _ : Fin m => isPseudoBasis_directSumOfIdeals h𝔞).mem_iff.2 ⟨fun w => x (symOf w),
      fun w => prod_symOf 𝔞 w ▸ mem_directSumOfIdeals.1 hx _, funext fun w => ?_⟩, annih_bot.ge ⟨x, rfl⟩⟩
    simpa [tensorOfFamily_single, Pi.single_apply, mulVec_transpose] using symMat_transpose_mulVec x w
  have rk_eq : QL.moduleRank (imageUnder (symMat E ι m)ᵀ (directSumOfIdeals 𝔟)) = (V.sec ⊥ m).rank := by
    rw [rk_imageUnder fun x _ e => inj (e.trans (mulVec_zero _).symm), (isPseudoBasis_directSumOfIdeals h𝔟).rk_eq,
      rk_sec, hilb_bot]
  let N : ℝ := ((∏ s : Sym ι m, symCount s : ℕ) : ℝ)
  have N_pos : 0 < N := Nat.cast_pos.2 (Finset.prod_pos fun s _ => symCount_pos s)
  have log_N_le : Real.log N ≤ Fintype.card (Sym ι m) * (m * Real.log (Fintype.card ι)) := by
    rw [← Real.log_pow, ← Real.log_pow, ← Nat.cast_pow, ← Nat.cast_pow]
    exact Real.log_le_log N_pos (Nat.cast_le.2 <| Finset.prod_le_pow_card _ _ _ fun s _ => symCount_le s)
  have log_det (v) : Real.log (RCLike.re (((V.tpow m).metric.pullBack _ inj).gram v).det) =
      Real.log N + k * Real.log (RCLike.re (h.gram v).det) := by
    have pos := h.posDef v
    have gram_eq : ((V.tpow m).metric.pullBack _ inj).gram v =
        symMat ℂ ι m * (tensorMatrixOfFamily fun _ : Fin m => h.gram v) * (symMat ℂ ι m)ᵀ := by
      simp only [Metric.pullBack, transpose_map, symMat_map, ← symMat_conjTranspose, conjTranspose_conjTranspose]
      rfl
    rw [gram_eq, det_symMat_tensorMatrixOfFamily pos.1 prod_eq, ← Real.log_pow,
      ← Real.log_mul N_pos.ne' (pow_pos (RCLike.pos_iff.1 pos.det_pos).1 k).ne',
      Complex.eq_re_of_ofReal_le (r := 0) pos.det_pos.le]
    norm_cast
  have log_norm : ∑ s, Real.log (FractionalIdeal.absNorm (𝔟 s)) =
      k * ∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i)) := by
    rw [← Real.log_prod fun i _ => (absNorm_pos (h𝔞 i)).ne', ← Real.log_prod fun s _ => (absNorm_pos (h𝔟 s)).ne',
      ← Real.log_pow, ← Rat.cast_prod, ← map_prod, prod_eq]
    simp
  have deg_eq : V.deg = Fintype.card ι * V.slopeOfLattice := by
    rw [← V.rk_eq_card, slopeOfLattice, Metric.submoduleSlope, mul_div_cancel₀ _ (by rw [V.rk_eq_card]; positivity)]
  have count : (Fintype.card ι : ℝ) * k = Fintype.card (Sym ι m) * m := mod_cast hk
  calc (hilb (⊥ : Ideal (MvPolynomial ι E)) m : ℝ) * (m * (V.slopeOfLattice - Real.log (Fintype.card ι) / 2))
      ≤ k * V.deg - Real.log N / 2 := by
        rw [hilb_bot, deg_eq]
        linear_combination log_N_le / 2 - V.slopeOfLattice * count
    _ = (ofIdeals 𝔟 ((V.tpow m).metric.pullBack _ inj)).deg := by
        simp only [V, deg_ofIdeals _ h𝔞, deg_ofIdeals _ h𝔟, log_det, log_norm, mean_add, mean_mul_left, mean_const]
        ring
    _ = (V.tpow m).metric.degree (imageUnder (symMat E ι m)ᵀ (directSumOfIdeals 𝔟)) :=
      Metric.deg_pullBack _ inj (fg_directSumOfIdeals _)
    _ ≤ (V.sec ⊥ m).deg := Metric.deg_le_of_rk_eq _ (V.sec ⊥ m).finitelyGenerated le_sec rk_eq

/-- The slope of the lattice of the symmetric tensors of order `m` is at least `m (μ(U) - (log n) / 2)`, since the
multinomial coefficients are at most `n ^ m`. -/
theorem le_deg_sec_bot [Nonempty ι] (m : ℕ) :
    hilb (⊥ : Ideal (MvPolynomial ι E)) m * (m * (U.slopeOfLattice - Real.log (Fintype.card ι) / 2)) ≤
      (U.sec ⊥ m).deg := by
  obtain ⟨𝔞, A, h𝔞, unit, mod_eq : U.carrierModule = _, -⟩ := U.exists_eq_imageUnder_directSumOfIdeals
  rw [← isUnit_iff_isUnit_det] at unit
  have inj := mulVec_injective_iff_isUnit.2 unit
  let V := ofIdeals 𝔞 (U.metric.pullBack A inj)
  have : V.Full := full_ofIdeals h𝔞 _
  have maps : V.MapsTo A U := fun y hy => mod_eq.ge ⟨y, hy, rfl⟩
  have pow_inj : Function.Injective (tensorMatrixOfFamily fun _ : Fin m => A).mulVec :=
    mulVec_injective_iff_isUnit.2 ((Pi.isUnit_iff.2 fun _ => unit).map (tensorMatrixHom E fun _ => ι))
  have pull_eq : (U.tpow m).metric.pullBack _ pow_inj = (V.tpow m).metric := Metric.ext <| funext fun v => by
    simp only [V, ofIdeals, Metric.pullBack, HermitianLattice.pi, Metric.pi, tensorMatrixOfFamily_map,
      tensorMatrixOfFamily_conjTranspose, tensorMatrixOfFamily_mul]
  have mu_eq : U.slopeOfLattice = V.slopeOfLattice := by
    rw [slopeOfLattice, slopeOfLattice, Metric.submoduleSlope, Metric.submoduleSlope, ← rank, ← rank, rk_eq_card,
      rk_eq_card, mod_eq, ← U.metric.deg_pullBack inj (fg_directSumOfIdeals _)]
    rfl
  have le_sec : imageUnder (tensorMatrixOfFamily fun _ : Fin m => A) (V.sec ⊥ m).carrierModule ≤
      (U.sec ⊥ m).carrierModule := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨MapsTo.pi (fun _ => maps) x hx.1, tensorMatrixOfFamily_mulVec_mem_annih_bot A hx.2⟩
  have rk_eq : QL.moduleRank (imageUnder (tensorMatrixOfFamily fun _ : Fin m => A) (V.sec ⊥ m).carrierModule) =
      (U.sec ⊥ m).rank := by
    rw [rk_imageUnder fun x _ e => pow_inj (e.trans (mulVec_zero _).symm), ← rank, rk_sec, rk_sec]
  calc _ ≤ (V.sec ⊥ m).deg := mu_eq ▸ le_deg_sec_bot_ofIdeals h𝔞 _ m
    _ = (U.tpow m).metric.degree (imageUnder _ (V.sec ⊥ m).carrierModule) := by
      rw [← Metric.deg_pullBack _ pow_inj (V.sec ⊥ m).finitelyGenerated, pull_eq]
      rfl
    _ ≤ (U.sec ⊥ m).deg := Metric.deg_le_of_rk_eq _ (U.sec ⊥ m).finitelyGenerated le_sec rk_eq

end HermitianLattice

end QL

/-! ## Lemmas on the growth of sequences, for the proof of Zhang's theorem -/

namespace QL

open Filter Real

variable {r r₁ : ℕ → ℕ} {D D₁ : ℕ → ℝ} {e : ℕ} {ε τ : ℝ}

theorem eventually_le_mul_natCast (hε : 0 < ε) (K : ℝ) : ∀ᶠ m : ℕ in atTop, K ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop K

theorem eventually_add_iff {P : ℕ → Prop} (e : ℕ) : (∀ᶠ m in atTop, P (e + m)) ↔ ∀ᶠ m in atTop, P m := by
  conv_rhs => rw [← map_add_atTop_eq_nat e, eventually_map]
  simp only [add_comm]

/-- `log (m + 1) ^ n = o(m)`. -/
theorem eventually_log_le {n : ℕ} (hn : ∀ m, r m ≤ (m + 1) ^ n) (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, log (r m) / 2 + c ≤ ε * m := by asymp

/-- A bound that passes from `m` to `e + m` for large `m` holds uniformly. -/
theorem exists_forall_of_step {P : ℕ → ℝ → Prop} (mono : ∀ m K K', K ≤ K' → P m K → P m K') (each : ∀ m, ∃ K, P m K)
    (he : 0 < e) (step : ∀ᶠ m in atTop, ∀ K, 0 ≤ K → P m K → P (e + m) K) : ∃ K, ∀ m, P m K := by
  obtain ⟨N, step⟩ := eventually_atTop.1 step
  choose k hk using each
  obtain ⟨K, hK⟩ := ((Set.finite_lt_nat (e + N)).image k).bddAbove
  refine ⟨max K 0, fun m => ?_⟩
  induction m using Nat.strong_induction_on with | _ m ih
  rcases lt_or_ge m (e + N) with small | large
  · exact mono m _ _ (le_max_of_le_left (hK ⟨m, small, rfl⟩)) (hk m)
  · obtain ⟨m, rfl⟩ : ∃ m', m = e + m' := ⟨m - e, by omega⟩
    exact step m (by omega) _ (le_max_right ..) (ih m (by omega))

/-- If `D(m) > (3/4) τ m r(m)` for all large `m`, then `F(m) = D(m) - τ m r(m) / 12` would grow along a progression of
difference `e` by the factors `1 + 3 e / (2 m)` at most, that is, like `m^(3/2)`; but `F(m) ≥ (2/3) τ m²`. -/
theorem frequently_le_of_step (he : 0 < e) (hτ : 0 < τ) (grows : ∀ m, m ≤ r m) (hr : ∀ m, r (e + m) = r₁ (e + m) + r m)
    (h₁ : ∀ᶠ m : ℕ in atTop, D₁ m ≤ τ / 12 * m * r₁ m)
    (hD : ∀ m, D (e + m) ≤ D₁ (e + m) + D m + r m * (13 / 12 * τ * e)) :
    ∃ᶠ m : ℕ in atTop, D m ≤ 3 / 4 * τ * m * r m := fun large => by
  let F (m : ℕ) : ℝ := D m - τ / 12 * m * r m
  have lower : ∀ᶠ m : ℕ in atTop, 2 / 3 * τ * m * r m ≤ F m := large.mono fun m hm => by
    simp only [F]
    linarith [not_le.1 hm]
  obtain ⟨K, hK⟩ : ∃ K, ∀ m, F m ^ 2 / m ^ 3 ≤ K := by
    refine exists_forall_of_step (fun _ _ _ le h => h.trans le) (fun m => ⟨_, le_rfl⟩) he ?_
    filter_upwards [(eventually_add_iff e).2 h₁, lower, (eventually_add_iff e).2 lower, eventually_gt_atTop 0]
      with m first low next m_pos K _ ih
    have step : F (e + m) ≤ F m + τ * e * r m := by
      simp only [F, hr m]
      push_cast at first ⊢
      linarith [hD m]
    have factor : m * F (e + m) ≤ (m + 3 / 2 * e) * F m := by
      nlinarith [mul_le_mul_of_nonneg_left step m.cast_nonneg, mul_le_mul_of_nonneg_left low e.cast_nonneg]
    refine le_trans ?_ ih
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc F (e + m) ^ 2 * m ^ 3 = (m * F (e + m)) ^ 2 * m := by ring
      _ ≤ ((m + 3 / 2 * e) * F m) ^ 2 * m := by
          gcongr
          exact mul_nonneg m.cast_nonneg (le_trans (by positivity) next)
      _ = F m ^ 2 * ((e + m) ^ 3 - e ^ 2 * (e + 3 / 4 * m)) := by ring
      _ ≤ F m ^ 2 * (e + m : ℕ) ^ 3 := by
          rw [Nat.cast_add]
          gcongr
          exact sub_le_self _ (by positivity)
  obtain ⟨m, low, const_le, m_pos⟩ := (lower.and ((eventually_le_mul_natCast (by positivity : 0 < (2 / 3 * τ) ^ 2)
    (K + 1)).and (eventually_gt_atTop 0))).exists
  have square : (2 / 3 * τ) ^ 2 * m ≤ F m ^ 2 / m ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (2 / 3 * τ) ^ 2 * m * m ^ 3 = (2 / 3 * τ * m * m) ^ 2 := by ring
      _ ≤ (2 / 3 * τ * m * r m) ^ 2 := by gcongr; exact grows m
      _ ≤ F m ^ 2 := by gcongr
  linarith [hK m]

end QL

/-! ## Zhang's theorem and the absolute Minkowski theorem (Remark 25.18, second and last items) -/

namespace QL.HermitianLattice

open NumberField Module Filter
open scoped Classical

variable {E : Type} [Field E] {ι : Type} [Fintype ι]

/-- The lines through the zeros of `I`, over all finite extensions, have degree at most `c`. -/
@[expose] def PointsLe (U : HermitianLattice E ι ℂ) (I : Ideal (MvPolynomial ι E)) (c : ℝ) : Prop :=
  ∀ (E' : Type) [Field E'] [NumberField E'] [Algebra E E'] (ξ : ι → E'), IsZeroOf ξ I →
    (U.extend E').metric.degree ((U.extend E').line ξ).1 ≤ c

theorem PointsLe.mono {U : HermitianLattice E ι ℂ} {I I' : Ideal (MvPolynomial ι E)} {c : ℝ} (h : U.PointsLe I c)
    (hI : I ≤ I') :
    U.PointsLe I' c := fun E' _ _ _ ξ hξ => h E' ξ ⟨hξ.1, fun f hf => hξ.2 f (hI hf)⟩

theorem PointsLe.extend {U : HermitianLattice E ι ℂ} {I : Ideal (MvPolynomial ι E)} {c : ℝ} (h : U.PointsLe I c)
    (E' : Type) [Field E'] [Algebra E E'] : (U.extend E').PointsLe (idealExt E' I) c := fun E'' _ _ _ ξ hξ => by
  let : Algebra E E'' := ((algebraMap E' E'').comp (algebraMap E E')).toAlgebra
  have : IsScalarTower E E' E'' := .of_algebraMap_eq fun _ => rfl
  rw [extend_extend]
  exact h E'' ξ ((isZeroOf_idealExt E').1 hξ)

variable [NumberField E] {U : HermitianLattice E ι ℂ} [U.Full] {I : Ideal (MvPolynomial ι E)} {c : ℝ}

section Steps

variable {t : ℝ} {e : ℕ} {g : (Fin e → ι) → E}

variable (U I c) in
/-- The maximal slopes are at most `c m + o(m)`. -/
@[expose] def SlopesLe : Prop := ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, (U.sec I m).muMax ≤ ((c + ε) * m : ℝ)

private theorem SlopesLe.eventually_deg_le (h : U.SlopesLe I c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (U.sec I m).deg ≤ (c + ε) * m * hilb I m :=
  (h ε hε).mono fun m hm => U.rk_sec I m ▸ deg_le_mul_rk hm le_rfl

private theorem SlopesLe.split (hI : IsGraded I) (h₁ : U.SlopesLe (addForm I g) c) (h₂ : U.SlopesLe (colForm I g) c) :
    U.SlopesLe I c := fun ε hε => by
  obtain ⟨L, hL⟩ := U.exists_step hI g
  refine (eventually_add_iff e).1 ?_
  filter_upwards [(eventually_add_iff e).2 (h₁ ε hε), h₂ _ (half_pos hε),
    eventually_le_mul_natCast (half_pos hε) (L - (c + ε) * e)] with m sum_le colon_le loss
  refine (hL m).trans (max_le sum_le ((add_le_add_left colon_le _).trans ?_))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  push_cast
  linarith

/-- Finitely many points: induction on a bound `s` for the Hilbert function, over all fields. Over a field that contains
a zero `ξ` of `I`, a form cuts the ideal into one with the zero `ξ` and one with a smaller bound. -/
private theorem slopesLe_of_bounded (c : ℝ) (s : ℕ) :
    ∀ (E : Type) [Field E] [NumberField E] (U : HermitianLattice E ι ℂ) [U.Full]
    (I : Ideal (MvPolynomial ι E)), U.PointsLe I c → IsGraded I → (∀ᶠ m in atTop, hilb I m ≤ s) → U.SlopesLe I c := by
  induction s with
  | zero =>
    intro E _ _ U _ I _ _ hs ε _
    exact hs.mono fun m hm => (muMax_of_rk_zero ((U.rk_sec I m).trans (Nat.le_zero.1 hm))).trans_le bot_le
  | succ s ih =>
    intro E _ _ U _ I h hI hs
    by_cases vanishes : ∀ᶠ m in atTop, hilb I m = 0
    · exact ih E U I h hI (vanishes.mono fun m hm => hm.trans_le s.zero_le)
    obtain ⟨E', _, _, _, ξ, hξ⟩ := exists_isZeroOf vanishes
    suffices (U.extend E').SlopesLe (idealExt E' I) c by simpa only [SlopesLe, ← sec_extend, muMax_extend] using this
    refine (hI.idealExt E').induction (P := fun J => (U.extend E').PointsLe J c → IsZeroOf ξ J →
      (∀ᶠ m in atTop, hilb J m ≤ s + 1) → (U.extend E').SlopesLe J c) (fun J hJ prime _ h hξ hs ε hε => ?_)
      (fun J hJ e g h₁ h₂ h hξ hs => ?_) (h.extend E') ((isZeroOf_idealExt E').2 hξ)
      (by simpa only [hilb_idealExt] using hs)
    · refine .of_forall fun m => ?_
      have one : hilb J m = 1 := prime.hilb_eq_one hJ hξ hs m
      have line_le : (U.extend E').metric.degree ((U.extend E').line ξ).1 ≤ c := (U.extend E').extend_self ▸ h E' ξ hξ
      rw [muMax_of_rk_one ((rk_sec ..).trans one), deg_sec_of_isZeroOf hξ one, EReal.coe_le_coe_iff, mul_comm]
      gcongr
      linarith
    have sum_le : ∀ᶠ m in atTop, hilb (addForm J g) (e + m) + hilb (colForm J g) m ≤ s + 1 := by
      simpa only [← hJ.hilb_add g] using (eventually_add_iff e).2 hs
    by_cases hg : MvPolynomial.aeval ξ (tensForm g) = 0
    · refine .split hJ (h₁ (h.mono le_sup_left) (hξ.addForm hg) ((eventually_add_iff e).1 ?_))
        (ih E' _ _ (h.mono le_colForm) (hJ.colForm g) ?_) <;> filter_upwards [sum_le] with m hm
      · omega
      · linarith [(hξ.addForm hg).hilb_pos (e + m)]
    · refine .split hJ (ih E' _ _ (h.mono le_sup_left) (hJ.addForm g) ((eventually_add_iff e).1 ?_))
        (h₂ (h.mono le_colForm) (hξ.colForm hg) ?_) <;> filter_upwards [sum_le] with m hm
      · linarith [(hξ.colForm hg).hilb_pos m]
      · omega

/-- Minkowski's theorem in a large degree `e` gives a form of norm at most `exp ((t + η) e)`. -/
private theorem exists_small_form (h : ∃ᶠ e : ℕ in atTop, 0 < hilb I e ∧ (U.sec I e).deg ≤ t * e * hilb I e) {η : ℝ}
    (hη : 0 < η) : ∃ e > 0, ∃ g : (Fin e → ι) → E, tensForm g ∉ I ∧ U.Contracts I g ((t + η) * e) := by
  obtain ⟨e, ⟨rank_pos, deg_le⟩, log_le, e_pos⟩ := (h.and_eventually ((eventually_log_le (hilb_le_pow I) hη
    (Real.log |(discr E : ℝ)| / (2 * finrank ℚ E))).and (eventually_gt_atTop 0))).exists
  obtain ⟨g, hg, c, c_pos, mean_le, contracts⟩ := U.exists_contracts rank_pos
  have slope_le : (U.sec I e).deg / hilb I e ≤ t * e := (div_le_iff₀ (Nat.cast_pos.2 rank_pos)).2 deg_le
  exact ⟨e, e_pos, g, hg, c, c_pos, by linarith, contracts⟩

variable (hI : IsGraded I) (hp : IsFormPrime I) (larger : ∀ I', I < I' → IsGraded I' → U.SlopesLe I' c)
include hI hp larger

omit [U.Full] in
/-- For a prime ideal, a form of small norm carries the bound from degree `m` to degree `e + m`. -/
private theorem slopesLe_of_contracts (e_pos : 0 < e) (hg : tensForm g ∉ I) (contracts : U.Contracts I g (t * e))
    (ht : c ≤ t) : U.SlopesLe I t := fun ε hε => by
  refine (exists_forall_of_step (P := fun m K => (U.sec I m).muMax ≤ (K + (t + ε / 2) * m : ℝ))
    (fun _ _ _ _ h => h.trans (EReal.coe_le_coe_iff.2 (by linarith))) (fun m => ?_) e_pos ?_).elim fun K hK =>
    (eventually_le_mul_natCast (half_pos hε) K).mono fun m hm => (hK m).trans (EReal.coe_le_coe_iff.2 (by linarith))
  · rcases (U.sec I m).rank.eq_zero_or_pos with zero | pos
    · exact ⟨0, (muMax_of_rk_zero zero).trans_le bot_le⟩
    · exact ((U.sec I m).exists_muMax_eq pos).elim fun s e => ⟨s - (t + ε / 2) * m, e.trans_le (by rw [sub_add_cancel])⟩
  filter_upwards [(eventually_add_iff e).2 (larger _ (lt_addForm hg) (hI.addForm g) (t - c + ε / 2) (by linarith))]
    with m hm K hK ihm
  refine (contracts.muMax_le hI m).trans (max_le (hm.trans (EReal.coe_le_coe_iff.2 (by linarith))) ?_)
  rw [sec, hp.annih_colForm hg m]
  refine (add_le_add_left ihm _).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  push_cast
  linarith [mul_nonneg hε.le e.cast_nonneg]

/-- In positive dimension a bound `c + τ` improves itself: the degrees are small, so there are forms of smaller norm. -/
private theorem SlopesLe.improve (grows : ∀ m, m ≤ hilb I m) {τ : ℝ} (hτ : 0 < τ) (h : U.SlopesLe I (c + τ)) :
    U.SlopesLe I (c + τ * (7 / 8)) := by
  have rank_pos : ∀ᶠ m in atTop, 0 < hilb I m := (eventually_gt_atTop 0).mono fun m hm => hm.trans_le (grows m)
  obtain ⟨e, e_pos, g, hg, contracts⟩ := exists_small_form
    (rank_pos.and (h.eventually_deg_le (ε := τ / 24) (by positivity))).frequently (η := τ / 24) (by positivity)
  let D (I : Ideal (MvPolynomial ι E)) (m : ℕ) : ℝ := (U.sec I m).deg - c * m * hilb I m
  have cut_small : ∀ᶠ m : ℕ in atTop, D (addForm I g) m ≤ τ / 12 * m * hilb (addForm I g) m := by
    filter_upwards [(larger _ (lt_addForm hg) (hI.addForm g)).eventually_deg_le (ε := τ / 12) (by positivity)] with m hm
    simp only [D]
    linarith
  have step (m) : D I (e + m) ≤ D (addForm I g) (e + m) + D I m + hilb I m * (13 / 12 * τ * e) := by
    have deg_le := contracts.deg_le hI m
    rw [sec.eq_1 U (colForm I g), hilb.eq_1 (colForm I g), hp.annih_colForm hg m, ← sec, ← hilb] at deg_le
    simp only [D, hp.hilb_add hI hg, Nat.cast_add]
    linarith
  have small_deg : ∃ᶠ m : ℕ in atTop, 0 < hilb I m ∧ (U.sec I m).deg ≤ (c + 3 / 4 * τ) * m * hilb I m := by
    refine (rank_pos.and_frequently (frequently_le_of_step e_pos hτ grows (hp.hilb_add hI hg) cut_small step)).mono
      fun m hm => hm.imp_right fun le => ?_
    simp only [D] at le
    linarith
  obtain ⟨e, e_pos, g, hg, contracts⟩ := exists_small_form small_deg (η := τ / 8) (by positivity)
  rw [show c + 3 / 4 * τ + τ / 8 = c + τ * (7 / 8) by ring] at contracts
  exact slopesLe_of_contracts hI hp larger e_pos hg contracts (by linarith)

private theorem slopesLe_of_grows (grows : ∀ m, m ≤ hilb I m) : U.SlopesLe I c := fun ε hε => by
  obtain ⟨g, hg, L, contracts⟩ : ∃ g : (Fin 1 → ι) → E, tensForm g ∉ I ∧ ∃ L, U.Contracts I g L :=
    (U.exists_contracts (grows 1)).imp fun _ h => ⟨h.1, _, h.2⟩
  have iterate (k : ℕ) : U.SlopesLe I (c + (|L - c| + 1) * (7 / 8) ^ k) := by
    induction k with
    | zero =>
      obtain ⟨b, b_pos, mean_le, contracts⟩ := contracts
      exact slopesLe_of_contracts hI hp larger one_pos hg
        ⟨b, b_pos, by push_cast; linarith [le_abs_self (L - c)], contracts⟩ (le_add_of_nonneg_right (by positivity))
    | succ k ih => simpa only [pow_succ, mul_assoc] using ih.improve hI hp larger grows (by positivity)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2 / (|L - c| + 1)) (by norm_num : (7 / 8 : ℝ) < 1)
  rw [lt_div_iff₀' (by positivity)] at hk
  exact (iterate k _ (half_pos hε)).mono fun m hm =>
    hm.trans (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right (by linarith) m.cast_nonneg))

end Steps

/-- Remark 25.18, second and last items: Zhang's theorem, the upper bound for the slopes. -/
theorem PointsLe.eventually_muMax_le (h : U.PointsLe I c) (hI : IsGraded I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (U.sec I m).muMax ≤ ((c + ε) * m : ℝ) := by
  refine hI.induction (P := fun I => U.PointsLe I c → U.SlopesLe I c) (fun I hI hp ih h => ?_)
    (fun I hI e g h₁ h₂ h => .split hI (h₁ (h.mono le_sup_left)) (h₂ (h.mono le_colForm))) h ε hε
  obtain ⟨s, hs⟩ | grows := hp.hilb_cases hI
  · exact slopesLe_of_bounded c s E U I h hI hs
  · exact slopesLe_of_grows hI hp (fun I' lt hI' => ih I' lt hI' (h.mono lt.le)) grows

/-- PAPER. Remark 25.18, second item, last assertion (Gaudron and Rémond, Théorème 1.1, following Zhang). -/
theorem muMax_le_absDeg (M : HermitianLattice E ι ℂ) : M.muMax ≤ M.absDeg 1 + (Real.log M.rank / 2 : ℝ) := by
  rcases M.rank.eq_zero_or_pos with zero | pos
  · exact (muMax_of_rk_zero zero).trans_le bot_le
  obtain ⟨W, hW, e⟩ := M.exists_muMax_eq_mu pos
  have hr : QL.moduleRank W.1 ≤ M.rank := moduleRank_mono W.2.le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, M.absDeg 1 = c := ⟨_, (EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (absDeg_one_le_muMax.trans_eq e)) (bot_lt_absDeg (by omega)).ne').symm⟩
  let U := W.asLattice.coords
  have : Nonempty (Fin W.asLattice.rank) := ⟨⟨0, hW⟩⟩
  have h : U.PointsLe ⊥ c := fun E' _ _ _ ξ hξ => EReal.coe_le_coe_iff.1 <|
    (deg_le_absDeg E' ((U.extend E').line ξ).2.le ((U.extend E').rk_line (mem_span _ ξ) hξ.1)).trans
      (absDeg_coords.trans_le ((absDeg_sub_le _).trans_eq hc))
  rw [e, hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, upper, hm⟩ := ((SlopesLe.eventually_deg_le (fun _ => h.eventually_muMax_le isGraded_bot) hε).and
    (eventually_gt_atTop 0)).exists
  have lower := U.le_deg_sec_bot m
  rw [mu_coords, Fintype.card_fin] at lower
  have hp : (0 : ℝ) < m * hilb (⊥ : Ideal (MvPolynomial (Fin W.asLattice.rank) E)) m :=
    mul_pos (Nat.cast_pos.2 hm) (Nat.cast_pos.2 (hilb_bot_pos m))
  have slope_le : W.asLattice.slopeOfLattice - Real.log W.asLattice.rank / 2 ≤ c + ε :=
    le_of_mul_le_mul_left (by linarith) hp
  have log_le : Real.log W.asLattice.rank ≤ Real.log M.rank := Real.log_le_log (Nat.cast_pos.2 hW) (Nat.cast_le.2 hr)
  change W.asLattice.slopeOfLattice ≤ _
  linarith

end QL.HermitianLattice

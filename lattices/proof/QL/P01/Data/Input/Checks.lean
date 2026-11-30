/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Input.Basic
public import QL.P01.Sampler.Integral
public import QL.P01.Form.Integral
public import QL.LinAlg.Canonical.Relations
import QL.Algo.Lattice.Given.Sizes
import QL.LinAlg.Tensor.Two
import QL.Data.Algebra.RealSubfield
public import QLStatement.P01.Three.Numbers
public import QL.LinAlg.Canonical.Solve
public import QL.LinAlg.Field.Pinv

/-! # Rational criteria: definiteness, eigenvalues, integrality (Lemma C.4 (a), (b), Lemma C.6 (a)) -/

public section

namespace QL

open NumberField Module Matrix
open scoped MatrixOrder

section
variable {E : Type} [Field E] [NumberField E] {ι κ : Type} [Fintype ι] [Fintype κ] {F : Matrix ι ι E} {e : κ → ι → E}

theorem dotProduct_trGram (x y : κ → ℚ) :
    x ⬝ᵥ trGram F e *ᵥ y = tr ((∑ j, x j • e j) ⬝ᵥ F *ᵥ ∑ j, y j • e j) := by
  simp only [sum_dotProduct, mulVec_sum, dotProduct_sum, mulVec_smul, smul_dotProduct, dotProduct_smul, map_sum,
    map_smul, smul_eq_mul]
  simp only [dotProduct, mulVec, trGram, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem posDef_trGram [IsTotallyReal E] (hF : TotPos F) (he : LinearIndependent ℚ e) : (trGram F e).PosDef := by
  refine .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_
  · rw [star_trivial, trGram, of_apply, of_apply, dotProduct_mulVec, ← mulVec_transpose, hF.isSymm.eq, dotProduct_comm]
  · rw [star_trivial, dotProduct_trGram, ← Rat.cast_pos (K := ℝ), ← (Metric.over_ofE F hF).inner_eq]
    exact mean_pos fun v => Metric.squaredNormAt_pos _ v fun h => hx (funext (Fintype.linearIndependent_iff.1 he x h))

end

variable {k : ℕ} {ι : Type} [Fintype ι]

section
variable [DecidableEq ι] {F G T : Matrix ι ι (EN k)}

theorem sum_flat_smul (x : ι → EN k) : ∑ p, flat x p • thetaUnit p = x := by
  ext a
  simpa [Fintype.sum_prod_type, thetaUnit, flat, Pi.single_apply, Finset.sum_comm (s := (Finset.univ : Finset ι)),
    ofCoord] using ofCoord_coord (x a)

omit [Fintype ι] [DecidableEq ι] in
theorem flat_ofCoord (c : ι × Fin (2 ^ k) → ℚ) : flat (fun a => ofCoord (k := k) fun j => c (a, j)) = c := by
  ext; simp [flat]

theorem flat_trMat (F : Matrix ι ι (EN k)) (x y : ι → EN k) :
    flat x ⬝ᵥ trMat F *ᵥ flat y = tr (x ⬝ᵥ F *ᵥ y) := by
  rw [trMat, dotProduct_trGram, sum_flat_smul, sum_flat_smul]

/-- The coordinates of a vector of `E_ℝ^ι`. -/
private noncomputable def flatR (x : Place (EN k) → ι → ℝ) : ι × Fin (2 ^ k) → ℝ :=
  fun p => coordR (fun v => x v p.1) p.2

private theorem sum_flatR_smul (x : Place (EN k) → ι → ℝ) :
    ∑ p, flatR x p • (fun v => atPlace v (thetaUnit p)) = x := by
  ext v a
  simpa [Fintype.sum_prod_type, thetaUnit, flatR, Pi.single_apply, Finset.sum_comm (s := (Finset.univ : Finset ι)),
    apply_ite v] using sum_coordR (fun v => x v a) v

private theorem quad_trMat (F : Matrix ι ι (EN k)) (x : Place (EN k) → ι → ℝ) :
    quad ((trMat F).map (↑)) (flatR x) = mean fun v => quad (F.map v) (x v) := by
  rw [trMat, trGram_map, quad_blockGram, sum_flatR_smul, mean, card_place]

open Classical in
private theorem quad_trMat_single (F : Matrix ι ι (EN k)) (v : Place (EN k)) (y : ι → ℝ) :
    quad ((trMat F).map (↑)) (flatR (Pi.single v y)) = quad (F.map v) y / 2 ^ k := by
  rw [quad_trMat, mean, Finset.sum_eq_single v] <;> simp +contextual [quad]

private theorem isSymm_trMat : ((trMat F).map ((↑) : ℚ → ℝ)).IsSymm ↔ ∀ v : Place (EN k), (F.map v).IsSymm := by
  have e (p q) : trMat F p q = tr (F p.1 q.1 * (theta k p.2 * theta k q.2)) := by
    simp [trMat, trGram, thetaUnit, mul_comm, mul_assoc]
  refine ⟨fun h v => IsSymm.map (IsSymm.ext fun a b => coord_injective (funext fun j => ?_)) v, fun h => ?_⟩
  · simpa [e, coord_eq_tr, show (thetaSq j : ℚ) ≠ 0 by unfold thetaSq; split_ifs <;> simp] using h.apply (a, j) (b, 0)
  · obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
    exact IsSymm.ext fun p q => by
      rw [map_apply, map_apply, e, e, v.injective ((h v).apply p.1 q.1), mul_comm (theta k _)]

omit [DecidableEq ι] in
/-- Proof of C.4 (a): `tr F(x, x) = mean_v F_v(x_v, x_v)`. -/
theorem tr_form_eq_mean (F : Matrix ι ι (EN k)) (x : ι → EN k) :
    (tr (x ⬝ᵥ F *ᵥ x) : ℝ) = mean fun v => quad (F.map v) (atPlace v x) := by
  simp only [tr_eq_mean, map_form, quad_apply]

omit [DecidableEq ι] [Fintype ι] in
/-- Proof of C.4 (a): `E^r` is dense in `⨁_v ℝ^r`. -/
theorem denseRange_atPlace : DenseRange fun (x : ι → EN k) (v : Place (EN k)) => atPlace v x := by
  let φ (c : ι × Fin (2 ^ k) → ℝ) (v : Place (EN k)) (a : ι) : ℝ := ∑ j, c (a, j) * v (theta k j)
  have hs : Function.Surjective φ := fun y => ⟨flatR y, funext₂ fun v a => sum_coordR (y · a) v⟩
  have hd : DenseRange (Pi.map fun (_ : ι × Fin (2 ^ k)) (q : ℚ) => (q : ℝ)) := .piMap fun _ => Rat.denseRange_cast
  refine (hs.denseRange.comp hd (by fun_prop)).mono ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨fun a => ofCoord fun j => c (a, j),
    funext₂ fun v a => (map_eq_sum_coord ..).trans (by simp only [coord_ofCoord]; rfl)⟩

private theorem quad_trMat_eq (F : Matrix ι ι (EN k)) (c : ι × Fin (2 ^ k) → ℚ) :
    ∃ x, flat x = c ∧ quad (trMat F) c = tr (x ⬝ᵥ F *ᵥ x) :=
  ⟨_, flat_ofCoord c, by rw [← flat_trMat, flat_ofCoord, quad_apply]⟩

theorem isSymm_trMat_iff : (trMat F).IsSymm ↔ ∀ v : Place (EN k), (F.map v).IsSymm :=
  Iff.trans ⟨(·.map _), fun h => .ext fun i j => Rat.cast_injective (α := ℝ) (h.apply i j)⟩ isSymm_trMat

/-- Lemma C.4 (a), first sentence, for semidefinite forms. -/
theorem posSemidef_iff_trMat : (∀ v : Place (EN k), (F.map v).PosSemidef) ↔ (trMat F).PosSemidef := by
  simp only [posSemidef_iff_quad, forall_and, isSymm_trMat_iff, and_congr_right_iff]
  refine fun _ => ⟨fun h c => ?_, fun h v y => ?_⟩
  · obtain ⟨x, -, e⟩ := quad_trMat_eq F c
    rw [e, ← Rat.cast_nonneg (K := ℝ), tr_form_eq_mean]
    exact mean_nonneg fun v => h v _
  · classical
    have : 0 ≤ mean fun w => quad (F.map w) (Pi.single (M := fun _ => ι → ℝ) v y w) := by
      refine denseRange_atPlace.induction_on (p := fun z => 0 ≤ mean fun w => quad (F.map w) (z w)) _
        (isClosed_le continuous_const ?_) fun x => ?_
      · simp only [mean, quad_apply, dotProduct, mulVec]
        fun_prop
      · rw [← tr_form_eq_mean, Rat.cast_nonneg, ← flat_trMat]
        exact h _
    rw [mean, Finset.sum_eq_single v (by simp +contextual [quad_apply]) (by simp), le_div_iff₀ degree_pos] at this
    simpa using this

/-- Lemma C.4 (a), first sentence, for definite forms: by density the `F_v` are semidefinite, and `det F ≠ 0`. -/
theorem totPos_iff_trMat : TotPos F ↔ (trMat F).PosDef := by
  refine ⟨fun h => posDef_iff_quad.2 ⟨isSymm_trMat_iff.2 fun v => (h v).isSymm, fun c hc => ?_⟩,
    fun h v => ?_⟩
  · obtain ⟨x, rfl, e⟩ := quad_trMat_eq F c
    rw [e, ← Rat.cast_pos (K := ℝ), tr_form_eq_mean]
    exact mean_pos fun v => (h v).quad_pos fun h0 => hc (funext fun p => by
      simp [flat, show x p.1 = 0 from (map_eq_zero v).1 (congrFun h0 p.1), coord])
  · refine (posSemidef_iff_trMat.2 h.posSemidef v).posDef_iff_det_ne_zero.2 ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero]
    intro singular
    obtain ⟨x, ne, kernel⟩ := exists_mulVec_eq_zero_iff.2 singular
    have pos := (posDef_iff_quad.1 h).2 (flat x) fun zero => ne (by simpa [zero] using (sum_flat_smul x).symm)
    simp [quad_apply, flat_trMat, kernel] at pos

/-- Proof of C.4 (b), second sentence: if `τ ≥ 0` is a lower bound for the eigenvalues of the rational matrix of
`tr ∘ F`, then `τ / 2` is one for the eigenvalues of `F_v`. -/
theorem half_mul_trMat_le {τ : ℝ} (h0 : 0 ≤ τ) (h : ∀ c, τ * (c ⬝ᵥ c) ≤ c ⬝ᵥ (trMat F).map (↑) *ᵥ c) (v : Place (EN k))
    (y : ι → ℝ) : τ / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ F.map v *ᵥ y := by
  classical
  set x : Place (EN k) → ι → ℝ := Pi.single v y
  have least : τ * ∑ a, ∑ j, coordR (x · a) j ^ 2 ≤ 1 / 2 ^ k * quad (F.map v) y := by
    have := (h (flatR x)).trans_eq (quad_trMat_single F v y)
    simpa [dotProduct, Fintype.sum_prod_type, flatR, sq, div_eq_inv_mul] using this
  have traces : 1 / 2 * τ * ∑ a, mean (fun w => x w a ^ 2) ≤ τ * ∑ a, ∑ j, coordR (x · a) j ^ 2 := by
    rw [mul_comm _ τ, mul_assoc, Finset.mul_sum]
    gcongr with a
    simp only [sq, mean_mul_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold thetaSq
    split_ifs <;> nlinarith [mul_self_nonneg (coordR (x · a) j)]
  have place : 1 / 2 * τ * ∑ a, mean (fun w => x w a ^ 2) = 1 / (2 * 2 ^ k) * τ * ∑ a, y a ^ 2 := by
    have e (a) : mean (fun w => x w a ^ 2) = y a ^ 2 / 2 ^ k := by
      rw [mean, Finset.sum_eq_single v (by simp +contextual [x]) (by simp), finrank_EN]; simp [x]
    simp only [e, ← Finset.sum_div]; ring
  refine le_of_mul_le_mul_left (a := 1 / 2 ^ k) ?_ (by positivity)
  calc _ = 1 / (2 * 2 ^ k) * τ * ∑ a, y a ^ 2 := by simp only [dotProduct, sq]; ring
    _ ≤ τ * ∑ a, ∑ j, coordR (x · a) j ^ 2 := place ▸ traces
    _ ≤ _ := least

/-- Lemma C.4 (a): `F ≤ G`. -/
theorem totLe_iff_trMat : TotLe F G ↔ (trMat (G - F)).PosSemidef := by
  simp only [← posSemidef_iff_trMat, TotLe, le_iff, Matrix.map_sub _ (map_sub _)]

theorem roundTo_eq (ε : ℚ) (x : EN k) : roundTo ε x = ε • roundInt (ε⁻¹ • x) := by
  simp [roundTo, roundCoordinates, roundInt, ofCoord, coord, Finset.smul_sum, mul_smul, div_eq_inv_mul]

theorem tau0_eq (T : Matrix ι ι (EN k)) :
    tau0 T = 2 ^ Int.log 2 ((trMat T).det / (trMat T).trace ^ (Fintype.card (ι × Fin (2 ^ k)) - 1) / 2) := rfl

theorem isPow2_tau0 (T : Matrix ι ι (EN k)) : IsPow2 (tau0 T) := ⟨_, by rw [tau0_eq]; push_cast; rfl⟩

@[sign] theorem tau0_pos (T : Matrix ι ι (EN k)) : 0 < tau0 T := zpow_pos two_pos _

theorem tau0_mul_le (hT : TotPos T) (v : Place (EN k)) (x : ι → ℝ) :
    tau0 T * (x ⬝ᵥ x) ≤ x ⬝ᵥ T.map v *ᵥ x := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · simp
  have hQ := totPos_iff_trMat.1 hT
  have pos := div_pos hQ.det_pos (pow_pos hQ.trace_pos (Fintype.card (ι × Fin (2 ^ k)) - 1))
  have half : tau0 T ≤ _ := Int.zpow_log_le_self (b := 2) one_lt_two (half_pos pos)
  exact (mul_le_mul_of_nonneg_right (mod_cast half) (dotProduct_self_star_nonneg x)).trans
    (half_mul_trMat_le (Rat.cast_nonneg.2 pos.le) (det_div_mul_le hQ) v x)

/-- Lemma C.4 (b): `τ₀` is a lower bound for the eigenvalues of the `T_v`. -/
theorem tau0_le (hT : TotPos T) (v : Place (EN k)) : (tau0 T : ℝ) • (1 : Matrix ι ι ℝ) ≤ T.map v :=
  (le_iff_quad (isSymm_one.smul _) (hT.isSymm.map v)).2 fun x => by
    simpa [quad_apply, smul_mulVec] using tau0_mul_le hT v x

end

omit [Fintype ι] in
theorem isZBasis_zb [Enumeration ι] {E : Type} [Field E] [NumberField E] [QCoord E] {X : Submodule (𝓞 E) (ι → E)}
    (hX : X.FG) : IsZBasis X (zb X) := ⟨(isBasis_zBasis (fg_restrictScalars hX)).indep, span_int_zb hX⟩

section Integral

variable {E : Type} [Field E] {M : HermitianLattice E ι}

theorem mem_dualMod_span {s : Set (ι → E)} {u : ι → E} :
    u ∈ dualModule (Submodule.span (𝓞 E) s) ↔ ∀ x ∈ s, IsIntegral ℤ (u ⬝ᵥ x) := by
  refine ⟨fun h _ hx => h _ (Submodule.subset_span hx), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simpa using isIntegral_zero
  | add x y _ _ hx hy => exact dotProduct_add u x y ▸ hx.add hy
  | smul c x _ hx => rw [dotProduct_smul, Algebra.smul_def]; exact IsIntegral.mul c.2 hx

theorem HermitianLattice.oValued_iff_of_span {s : Set (ι → E)} (hs : Submodule.span (𝓞 E) s = M.carrierModule)
    {F : Matrix ι ι E} :
    M.HasIntegralValues F ↔ ∀ x ∈ s, ∀ y ∈ s, IsIntegral ℤ (x ⬝ᵥ F *ᵥ y) :=
  ⟨fun h x hx y hy => h x (hs ▸ Submodule.subset_span hx) y (hs ▸ Submodule.subset_span hy), oValued_of_span hs.symm⟩

theorem IsZBasis.oValued_iff [NumberField E] {κ : Type} {e : κ → ι → E} (h : IsZBasis M.carrierModule e)
    {F : Matrix ι ι E} : M.HasIntegralValues F ↔ ∀ i j, IsIntegral ℤ (e i ⬝ᵥ F *ᵥ e j) := by
  have span : Submodule.span (𝓞 E) (Set.range e) = M.carrierModule :=
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h.mem)) fun _ hx =>
      Submodule.span_le_restrictScalars ℤ _ _ (h.spannedLattice_eq.ge hx)
  simp only [HermitianLattice.oValued_iff_of_span span, Set.forall_mem_range]

omit [Fintype ι] in
theorem sharpMod_eq [NumberField E] (X : Submodule (𝓞 E) (ι → E)) : sharpMod X = idealSmul (sharp E) X :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, ha, _, hx, e⟩ => e ▸ smul_mem_idealSmul ha hx)
    (idealSmul_le.2 fun a ha x hx => Submodule.subset_span ⟨a, ha, x, hx, rfl⟩)

/-- Proof of C.6 (a): the test `F(e_i, e_l) ∈ (𝔞_i 𝔞_l)⁻¹`. -/
theorem LatData.oValued_iff [NumberField E] [DecidableEq ι] (U : LatData E ι) {F : Matrix ι ι E} :
    U.lat.HasIntegralValues F ↔ ∀ i l, F i l ∈ (U.ideal i * U.ideal l)⁻¹ := by
  simp only [FractionalIdeal.mem_inv_iff (mul_ne_zero (U.ne _) (U.ne _)), ← isIntegral_iff_mem_one]
  refine ⟨fun h i l y hy => FractionalIdeal.mul_induction_on (C := fun y => IsIntegral ℤ (F i l * y)) hy
    (fun a ha b hb => ?_) fun a b ha hb => mul_add (F i l) a b ▸ ha.add hb, fun h x hx y hy => ?_⟩
  · simpa [mul_left_comm, mul_comm b, mul_assoc] using h _ (single_mem_directSumOfIdeals ha) _
      (single_mem_directSumOfIdeals hb)
  · simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm (x _)]
    exact .sum _ fun i _ => .sum _ fun l _ =>
      h i l _ (FractionalIdeal.mul_mem_mul (mem_directSumOfIdeals.1 hx i) (mem_directSumOfIdeals.1 hy l))

/-- The group of the `𝓞`-valued bilinear forms on `M`, as functionals on `M ⊗ M` (Lemma C.6 (a)). -/
theorem HermitianLattice.oValued_iff_mem_dualMod {F : Matrix ι ι E} :
    M.HasIntegralValues F ↔ Function.uncurry F ∈ dualModule (tensorSpan M.carrierModule M.carrierModule) := by
  have e (x y : ι → E) : Function.uncurry F ⬝ᵥ tensorOfTwo x y = x ⬝ᵥ F *ᵥ y := by
    rw [dotProduct_comm, tensorOfTwo_dotProduct_eq]
    rfl
  exact ⟨fun h => mem_dualMod_span.2 fun _ ⟨x, hx, y, hy, e'⟩ => e' ▸ e x y ▸ h x hx y hy,
    fun h x hx y hy => e x y ▸ h _ (mem_tensorBy hx hy)⟩

/-- Proof of C.6 (a): a functional is integral if and only if `χ(e_i) ∈ 𝔞_i⁻¹` for all `i`. -/
theorem LatData.mem_dualMod_iff [NumberField E] [DecidableEq ι] (U : LatData E ι) {χ : ι → E} :
    χ ∈ dualModule U.lat.carrierModule ↔ ∀ i, χ ⬝ᵥ Pi.single i 1 ∈ (U.ideal i)⁻¹ := by
  simp [dualModule_directSumOfIdeals U.ne, mem_directSumOfIdeals]

/-- Proof of C.6 (a): `𝓞^♯ M = ⨁ 𝓞^♯ 𝔞_i e_i`. -/
theorem LatData.sharpMod_lat [NumberField E] (U : LatData E ι) :
    sharpMod U.lat.carrierModule = directSumOfIdeals fun i => sharp E * U.ideal i :=
  (sharpMod_eq _).trans (idealSmul_idealPi ..)

/-- Proof of C.6 (a): the group of the `𝓞`-valued bilinear forms is `⨁ (𝔞_i 𝔞_l)⁻¹`. -/
theorem LatData.forms_lat [NumberField E] [DecidableEq ι] (U : LatData E ι) :
    dualModule (tensorSpan U.lat.carrierModule U.lat.carrierModule) =
      directSumOfIdeals fun p : ι × ι => (U.ideal p.1 * U.ideal p.2)⁻¹ :=
  Submodule.ext fun u =>
    ((HermitianLattice.oValued_iff_mem_dualMod (F := of fun i l => u (i, l))).symm.trans U.oValued_iff).trans
    (by simp [mem_directSumOfIdeals])

/-- The group of the `𝓞`-valued symmetric bilinear forms on `M`, as functions of pairs of indices. -/
@[expose] def HermitianLattice.symForms (M : HermitianLattice E ι) : Submodule (𝓞 E) (ι × ι → E) :=
  dualModule (tensorSpan M.carrierModule M.carrierModule) ⊓
    (LinearMap.ker (LinearMap.id - LinearMap.funLeft E E Prod.swap : (ι × ι → E) →ₗ[E] ι × ι → E)).restrictScalars (𝓞 E)

/-- Lemma C.6 (a): `symForms` is the group of `𝓞`-valued symmetric bilinear forms. -/
theorem HermitianLattice.mem_symForms {F : Matrix ι ι E} :
    Function.uncurry F ∈ M.symForms ↔ M.HasIntegralValues F ∧ F.IsSymm :=
  and_congr oValued_iff_mem_dualMod.symm
    (sub_eq_zero.trans ⟨fun h => IsSymm.ext fun i j => congrFun h (j, i), fun h => funext fun _ => h.apply _ _⟩)

theorem HermitianLattice.denScale_spec [NumberField E] (M : HermitianLattice E ι) (G : Matrix ι ι E) :
    0 < M.denScale G ∧ M.HasIntegralValues ((M.denScale G : E) • G) := by
  classical
  obtain ⟨s, hs⟩ := M.finitelyGenerated
  obtain ⟨d, hd, h⟩ := exists_integral_multiples ℤ ℚ (Finset.image₂ (fun x y => x ⬝ᵥ G *ᵥ y) s s)
  refine Nat.sInf_mem (s := {b | 0 < b ∧ M.HasIntegralValues ((b : E) • G)})
    ⟨(d * d).toNat, by simp [hd], (oValued_iff_of_span hs).2 fun x hx y hy => ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_self_nonneg d)]
  simpa [smul_mulVec, mul_assoc] using (h _ (Finset.mem_image₂_of_mem hx hy)).zsmul d

theorem HermitianLattice.denScale_le {G : Matrix ι ι E} {b : ℕ} (hb : 0 < b) (h : M.HasIntegralValues ((b : E) • G)) :
    M.denScale G ≤ b :=
  Nat.sInf_le ⟨hb, h⟩

/-- The functional with the values of `f` on a basis has the trace `f`. -/
theorem IsZBasis.tr_ofCoordsOn [NumberField E] [IsTotallyReal E] [DecidableEq ι] [M.Full] {D : ℕ}
    {e : Fin D → ι → E} (h : IsZBasis (sharpMod M.carrierModule) e) (f : sharpMod M.carrierModule →+ ℤ)
    (x : sharpMod M.carrierModule) :
    tr (ofCoordsOn e (fun j => f ⟨e j, h.mem j⟩) ⬝ᵥ x) = f x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨w, rfl⟩ : ∃ w : Fin D → ℤ, ∑ j, w j • e j = x := h.mem_iff.1 hx
  have sum : (⟨_, hx⟩ : sharpMod M.carrierModule) = ∑ j, w j • ⟨e j, h.mem j⟩ :=
    Subtype.ext (by simp)
  conv_rhs => rw [sum]
  simp only [dotProduct_sum, dotProduct_smul, map_sum, map_zsmul,
    show ∀ j, tr (_ ⬝ᵥ e j) = _ from congrFun (h.trVal_ofCoordsOn _)]
  simp

end Integral

/-- The number `b` is the least common multiple of the denominators of the coordinates of the values of `G` at the
pairs of vectors of a `ℤ`-basis (proof of Theorem 17.16, Step 2). -/
theorem IsZBasis.denScale_eq_lcm {M : HermitianLattice (EN k) ι} {κ : Type} [Fintype κ] {x : κ → ι → EN k}
    (basis : IsZBasis M.carrierModule x) (G : Matrix ι ι (EN k)) : M.denScale G =
      Finset.univ.lcm fun p : (κ × κ) × Fin (2 ^ k) => (coord (x p.1.1 ⬝ᵥ G *ᵥ x p.1.2) p.2).den := by
  have e (b : ℕ) : M.HasIntegralValues ((b : EN k) • G) ↔ (Finset.univ.lcm fun p : (κ × κ) × Fin (2 ^ k) =>
      (coord (x p.1.1 ⬝ᵥ G *ᵥ x p.1.2) p.2).den) ∣ b := by
    simp [basis.oValued_iff, isIntegral_iff_coord, smul_mulVec, coord_natCast_mul,
      Rat.exists_int_mul_iff, Finset.lcm_dvd_iff]
  have h := M.denScale_spec G
  have h0 := Nat.pos_of_dvd_of_pos ((e _).1 h.2) h.1
  exact (HermitianLattice.denScale_le h0 ((e _).2 dvd_rfl)).antisymm (Nat.le_of_dvd h.1 ((e _).1 h.2))

/-- Proofs of C.3 (b) and C.6 (a): an element is recovered from its traces. -/
theorem eq_sum_tr (x : EN k) : x = ∑ j : Fin (2 ^ k), (tr (theta k j * x) / thetaSq j) • theta k j := by
  simpa only [ofCoord, coord_eq_tr, mul_comm x] using (ofCoord_coord x).symm

/-- Proof of C.6 (a), last sentence: `χ(x) = ∑_j y(θ_j x) θ_j / tr(θ_j²)` for `y = tr ∘ χ`. -/
theorem dotProduct_eq_sum_tr (χ x : ι → EN k) :
    χ ⬝ᵥ x = ∑ j : Fin (2 ^ k), (tr (χ ⬝ᵥ theta k j • x) / thetaSq j) • theta k j := by
  simpa only [dotProduct_smul, smul_eq_mul] using eq_sum_tr (χ ⬝ᵥ x)

variable [DecidableEq ι] [Enumeration ι] [QCoord (EN k)] (M : HermitianLattice (EN k) ι) [M.Full]
  (y : (sharpMod M.carrierModule).restrictScalars ℤ →ₗ[ℤ] ℤ)

/-- The values of `y ∈ Hom(𝓞^♯ M, ℤ)` on the `ℤ`-basis of `𝓞^♯ M`, by which `y` is given. -/
@[expose] noncomputable def HermitianLattice.homValues
    (j : Fin (finrank ℤ ((sharpMod M.carrierModule).restrictScalars ℤ))) : ℤ :=
  y ⟨M.sharpBasis j, M.isZBasis_sharpBasis.mem j⟩

/-- Proof of C.6 (a), last sentence: the formula gives the values of `χ` on the `ℤ`-basis of `𝓞^♯ M`, where `y(θ_j x)`
is read off the coordinates of `θ_j x` and the values `z` of `y` on the basis. -/
theorem HermitianLattice.ofCoords_eq (z : Fin (zrk (sharpMod M.carrierModule)) → ℤ) :
    M.ofCoords z = ofCoordsOn M.sharpBasis z := by
  have h := M.isZBasis_sharpBasis
  have inj : Function.Injective (of M.sharpBasis).mulVec := fun u u' e => h.trVal_injective (funext fun m =>
    congrArg tr ((dotProduct_comm ..).trans ((congrFun e m).trans (dotProduct_comm ..))))
  rw [← one_mulVec (ofCoordsOn _ z), ← pinv_mul_eq_one inj, ← mulVec_mulVec]
  refine congrArg _ (funext fun m => .symm ((dotProduct_comm (M.sharpBasis m) _).trans ?_))
  refine (dotProduct_eq_sum_tr ..).trans (Finset.sum_congr rfl fun j _ => ?_)
  have e := latticePoint_intSolve (h.spannedLattice_eq.ge ((sharpMod M.carrierModule).smul_mem (thetaO k j)
    (h.mem m)))
  conv_lhs => rw [show theta k j • M.sharpBasis m = _ from e.symm]
  simp only [latticePoint_apply, dotProduct_sum, dotProduct_smul, map_sum, map_zsmul,
    show ∀ j, tr (_ ⬝ᵥ M.sharpBasis j) = _ from congrFun (h.trVal_ofCoordsOn z)]
  simp [dotProduct]
  rfl

theorem HermitianLattice.ofCoords_mem (z : Fin (zrk (sharpMod M.carrierModule)) → ℤ) :
    M.ofCoords z ∈ dualModule M.carrierModule :=
  M.ofCoords_eq z ▸ M.isZBasis_sharpBasis.ofCoordsOn_mem z

/-- The discrete Gaussian of the sampling instance is `D_{Σ^∨,√S,c}`, for `Σ = M`. -/
theorem HermitianLattice.pr_law_inst (φ : Matrix ι ι (EN k)) {S : Matrix ι ι (EN k)} (hS : TotPos S) (c : ι → EN k)
    (b : Bool) (A : Set (ι → EN k)) : (M.inst φ S c b).law.prob {y | M.ofCoords y ∈ A} =
      (dualModLaw M.carrierModule (.ofE S hS) fun v => atPlace v c).prob {χ | (χ : ι → EN k) ∈ A} :=
  (funext M.ofCoords_eq : M.ofCoords = _) ▸ M.isZBasis_sharpBasis.pr_law_instOn φ hS c b A

/-- Lemma C.6 (a): `ofCoords` yields the `χ ∈ M^∨` with `tr ∘ χ = y`. -/
theorem HermitianLattice.eq_ofCoords_iff {χ : ι → EN k} : χ = M.ofCoords (M.homValues y) ↔
    χ ∈ dualModule M.carrierModule ∧ ∀ x : (sharpMod M.carrierModule).restrictScalars ℤ, tr (χ ⬝ᵥ x) = y x := by
  have h := M.isZBasis_sharpBasis
  rw [ofCoords_eq]
  refine ⟨?_, fun e => h.trVal_injective ((funext fun j => e.2 ⟨_, _⟩).trans (h.trVal_ofCoordsOn _).symm)⟩
  rintro rfl
  exact ⟨h.ofCoordsOn_mem _, h.tr_ofCoordsOn y.toAddMonoidHom⟩

omit M y in
/-- PAPER. Proof of Lemma C.6 (a), last sentence: `χ(x) = ∑_j y(θ_j x) θ_j / tr(θ_j²)` for the `χ` with `tr ∘ χ = y`. -/
theorem dotProduct_eq_sum_hom {k r : ℕ} {M : Submodule (ON k) (Fin r → EN k)}
    (y : (sharpMod M).restrictScalars ℤ →ₗ[ℤ] ℤ) {χ x : Fin r → EN k}
    (traces : ∀ x : (sharpMod M).restrictScalars ℤ, tr (χ ⬝ᵥ x) = y x) (mem : ∀ j, theta k j • x ∈ sharpMod M) :
    χ ⬝ᵥ x = ∑ j : Fin (2 ^ k), (y ⟨theta k j • x, mem j⟩ / tr (theta k j ^ 2)) • theta k j := by
  refine (dotProduct_eq_sum_tr ..).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← traces, sq, tr_theta_mul, ite_eq_left rfl]

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Haar.Hermite
public import QL.Lattice.Haar.Short
import QL.Lattice.Haar.Siegel
import QL.P02.Haar.Hom
import QL.Lattice.Euclid.Sub.Primitive

/-! # Paper 2, Section 13.3: the space of lattices, unfolding over sublattices

The space `GL_n(ℝ)/GL_n(ℤ)` of the lattices of rank `n` in `ℝ^n` is `Lats n`: a lattice `Y` is the pair
`(det Y, nd(Y)⁻¹ Y)`. -/

public section

namespace QL.P02.Rand

open Euclid Real MeasureTheory Matrix End Haar
open scoped ENNReal

variable {n : ℕ} {A B : RMat n} {Y : Lats n} {τ : ℝ} {f : RMat n → ℝ≥0∞} {μ : Measure (LatticeSpace n)}

/-! ## Matrices and points of the space of lattices -/

/-- The matrix `diag(-1, 1, …, 1)`. -/
@[expose] def negFirst (n : ℕ) : IMat n := diagonal fun i => if i.1 = 0 then -1 else 1

theorem det_negFirst (hn : 1 ≤ n) : (negFirst n).det = -1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [negFirst]

/-- The matrix `A` with the sign of the first column changed. -/
@[expose] noncomputable def negCol (A : RMat n) : RMat n := A * realM (negFirst n)

theorem det_negCol (hn : 1 ≤ n) (A : RMat n) : (negCol A).det = -A.det := by
  simp [negCol, det_map_ringHom, det_negFirst hn]

theorem latM_negCol (hn : 1 ≤ n) (A : RMat n) : latM (negCol A) = latM A :=
  latM_mul_unit _ (det_negFirst hn ▸ isUnit_neg_one)

theorem negCol_negCol (A : RMat n) : negCol (negCol A) = A := by
  have square : negFirst n * negFirst n = 1 := by
    rw [negFirst, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => by split_ifs <;> simp)
  rw [negCol, negCol, Matrix.mul_assoc, ← Matrix.map_mul, square, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one]

@[fun_prop] theorem measurable_negCol : Measurable (negCol : RMat n → RMat n) := by
  unfold negCol
  fun_prop

/-- The matrix `τ^(1/n) g`, of determinant `τ` if `τ > 0`. -/
@[expose] noncomputable def stretch (τ : ℝ) (g : SL n) : RMat n := τ ^ (n : ℝ)⁻¹ • g.1

theorem det_stretch (hn : 1 ≤ n) (h : 0 < τ) (g : SL n) : (stretch τ g).det = τ := by
  rw [stretch, det_smul, g.2, mul_one, Fintype.card_fin, rpow_inv_natCast_pow h.le (by omega)]

theorem stretch_injective (h : 0 < τ) : Function.Injective (stretch τ : SL n → RMat n) :=
  fun _ _ e => Subtype.ext (smul_right_injective _ (rpow_pos_of_pos h _).ne' e)

theorem stretch_normalize (h : 0 < A.det) : stretch A.det (Haar.normalize A) = A := by
  rw [stretch, coe_normalize h, smul_inv_smul₀ (by positivity)]

@[fun_prop] theorem measurable_stretch {α : Type*} [MeasurableSpace α] {τ : α → ℝ} {g : α → SL n} (hτ : Measurable τ)
    (hg : Measurable g) : Measurable fun a => stretch (τ a) (g a) :=
  Measurable.smul (hτ.pow_const _) (measurable_coe.comp hg)

theorem lattice_mk_eq (g : SL n) : lattice (QuotientGroup.mk g) = latM g.1 := lattice_mk g

theorem lat_mk (τ : ℝ) (g : SL n) : Lats.lat ((τ, QuotientGroup.mk g) : Lats n) = latM (stretch τ g) := by
  rw [stretch, latM_smul, Lats.lat, lattice_mk_eq]
  rfl

/-- A basis of `A ℤ^n` with positive determinant, for a nonsingular `A`. -/
@[expose] noncomputable def orient (A : RMat n) : RMat n := if A.det < 0 then negCol A else A

theorem det_orient (hn : 1 ≤ n) (A : RMat n) : (orient A).det = |A.det| := by
  unfold orient
  split_ifs with neg
  · rw [det_negCol hn, abs_of_neg neg]
  · rw [abs_of_nonneg (not_lt.1 neg)]

theorem latM_orient (hn : 1 ≤ n) (A : RMat n) : latM (orient A) = latM A := by
  unfold orient
  split_ifs
  exacts [latM_negCol hn A, rfl]

theorem stretch_orient (hn : 1 ≤ n) (h : A.det ≠ 0) : stretch |A.det| (Haar.normalize (orient A)) = orient A := by
  rw [← det_orient hn, stretch_normalize (det_orient hn A ▸ abs_pos.2 h)]

/-- The point `A ℤ^n` of the space of lattices, for a nonsingular `A`. -/
@[expose] noncomputable def toLats (A : RMat n) : Lats n := (|A.det|, QuotientGroup.mk (Haar.normalize (orient A)))

@[simp] theorem toLats_fst (A : RMat n) : (toLats A).1 = |A.det| := rfl

theorem lat_toLats (hn : 1 ≤ n) (h : A.det ≠ 0) : (toLats A).lat = latM A := by
  rw [toLats, lat_mk, stretch_orient hn h, latM_orient hn]

@[fun_prop] theorem measurable_toLats : Measurable (toLats : RMat n → Lats n) := by
  have oriented : Measurable (orient : RMat n → RMat n) :=
    .ite (measurableSet_lt (by fun_prop) measurable_const) measurable_negCol measurable_id
  exact .prodMk (by fun_prop) (measurable_mk.comp (measurable_normalize.comp oriented))

private theorem measurableSet_det_ne : MeasurableSet {A : RMat n | A.det ≠ 0} :=
  (measurableSet_eq_fun (by fun_prop) measurable_const).compl

/-- A basis of the lattice `Y`, for `0 < Y.1`, that depends measurably on `Y`. -/
@[expose] noncomputable def bas (Y : Lats n) : RMat n := stretch Y.1 ((exists_section n).choose Y.2)

@[fun_prop] theorem measurable_bas : Measurable (bas : Lats n → RMat n) :=
  measurable_stretch measurable_fst ((exists_section n).choose_spec.1.comp measurable_snd)

theorem latM_bas (Y : Lats n) : latM (bas Y) = Y.lat := by
  rw [bas, ← lat_mk, (exists_section n).choose_spec.2]

theorem det_bas (hn : 1 ≤ n) (h : 0 < Y.1) : (bas Y).det = Y.1 := det_stretch hn h _

theorem det_bas_ne (hn : 1 ≤ n) (h : 0 < Y.1) : (bas Y).det ≠ 0 := (det_bas hn h).trans_ne h.ne'

/-- PAPER. P02 Section 13.3, a tie between notions, not printed: if the first coordinate of a point is positive, its
lattice has rank `n` and this coordinate as determinant. -/
theorem full_lat (hn : 1 ≤ n) (h : 0 < Y.1) : IsFullRankLattice Y.lat ∧ covolume Y.lat = Y.1 := by
  rw [← latM_bas, covol_latM (det_bas_ne hn h), det_bas hn h, abs_of_pos h]
  exact ⟨isFullRankLattice_latM (det_bas_ne hn h), rfl⟩

theorem lat_injOn (hn : 1 ≤ n) : Set.InjOn (Lats.lat : Lats n → _) {Y | 0 < Y.1} := by
  rintro ⟨τ, x⟩ h ⟨τ', x'⟩ h' same
  obtain rfl : τ = τ' := (full_lat hn h).2.symm.trans (same ▸ (full_lat hn h').2)
  refine Prod.ext rfl (lattice_injective ?_)
  exact Submodule.map_injective_of_injective (f := (LinearMap.lsmul ℝ _ (τ ^ (n : ℝ)⁻¹)).restrictScalars ℤ)
    (LinearMap.lsmul_injective (rpow_pos_of_pos h _).ne') same

theorem toLats_eq (hn : 1 ≤ n) (h : 0 < Y.1) (hA : A.det ≠ 0) (e : latM A = Y.lat) : toLats A = Y :=
  lat_injOn hn (abs_pos.2 hA) h ((lat_toLats hn hA).trans e)

/-- PAPER. P02 Section 13.3, the space `GL_n(ℝ)/GL_n(ℤ)`: the points `Y` with `0 < Y.1` are the lattices of rank `n`. -/
theorem existsUnique_point (hn : 1 ≤ n) {Λ} (full : IsFullRankLattice Λ) : ∃! Y : Lats n, 0 < Y.1 ∧ Y.lat = Λ := by
  obtain ⟨A, hA, rfl⟩ := full.exists_latM
  exact ⟨toLats A, ⟨abs_pos.2 hA, lat_toLats hn hA⟩, fun _ ⟨pos, same⟩ => (toLats_eq hn pos hA same.symm).symm⟩

/-- PAPER. P02 Section 13.3, a tie between notions, not printed: a set of lattices of rank `n` is measurable if and only
if the set of their bases is. -/
theorem measurableSet_iff_bases (hn : 1 ≤ n) {E : Set (Lats n)} (pos : ∀ Y ∈ E, 0 < Y.1) :
    MeasurableSet E ↔ MeasurableSet {A : RMat n | A.det ≠ 0 ∧ ∃ Y ∈ E, Y.lat = latM A} := by
  have bases : {A : RMat n | A.det ≠ 0 ∧ ∃ Y ∈ E, Y.lat = latM A} = {A | A.det ≠ 0} ∩ toLats ⁻¹' E :=
    Set.ext fun A => and_congr_right fun hA => ⟨fun ⟨Y, mem, e⟩ =>
      Set.mem_of_eq_of_mem (s := E) (toLats_eq hn (pos Y mem) hA e.symm) mem, fun mem => ⟨_, mem, lat_toLats hn hA⟩⟩
  have point {Y : Lats n} (hY : 0 < Y.1) : toLats (bas Y) = Y := toLats_eq hn hY (det_bas_ne hn hY) (latM_bas Y)
  have points : E = {Y | 0 < Y.1} ∩ bas ⁻¹' ({A | A.det ≠ 0} ∩ toLats ⁻¹' E) := Set.ext fun Y =>
    ⟨fun mem => ⟨pos Y mem, det_bas_ne hn (pos Y mem), Set.mem_of_eq_of_mem (s := E) (point (pos Y mem)) mem⟩,
      fun h => Set.mem_of_eq_of_mem (point h.1).symm h.2.2⟩
  rw [bases]
  refine ⟨fun hE => .inter measurableSet_det_ne (measurable_toLats hE), fun h => points ▸ ?_⟩
  exact (measurableSet_lt measurable_const measurable_fst).inter (measurable_bas h)

/-- A map that takes each lattice of full rank to its point. -/
theorem exists_pt (hn : 1 ≤ n) :
    ∃ pt : Submodule ℤ (Vec (Fin n)) → Lats n, ∀ Λ, IsFullRankLattice Λ → 0 < (pt Λ).1 ∧ (pt Λ).lat = Λ := by
  refine Classical.skolem (p := fun Λ (Y : Lats n) => IsFullRankLattice Λ → 0 < Y.1 ∧ Y.lat = Λ) |>.1 fun Λ => ?_
  by_cases full : IsFullRankLattice Λ
  · exact (existsUnique_point hn full).exists.imp fun _ h _ => h
  · exact ⟨toLats 1, fun h => (full h).elim⟩

/-! ## The Haar measure `|det A|^(-n) dA` on `GL_n(ℝ)` -/

@[fun_prop] theorem measurable_glDens : Measurable (glDens : RMat n → _) := by
  unfold glDens
  fun_prop

theorem glDens_mul (A B : RMat n) : glDens (A * B) = glDens A * glDens B := by
  rw [glDens, glDens, glDens, det_mul, abs_mul, mul_inv, mul_pow, ENNReal.ofReal_mul (by positivity)]

theorem glDens_eq_zero (hn : 1 ≤ n) (hA : A.det = 0) : glDens A = 0 := by
  rw [glDens, hA, abs_zero, GroupWithZero.inv_zero, zero_pow (by omega), ENNReal.ofReal_zero]

instance : SigmaFinite (glHaar n) := by
  unfold glHaar glDens
  infer_instance

theorem lintegral_glHaar (hf : Measurable f) : ∫⁻ A, f A ∂glHaar n = ∫⁻ A, glDens A * f A ∂lebesgue n :=
  lintegral_withDensity_eq_lintegral_mul _ measurable_glDens hf

theorem ae_glHaar (hn : 1 ≤ n) : ∀ᵐ A ∂glHaar n, A.det ≠ 0 := by
  rw [glHaar, ae_withDensity_iff measurable_glDens]
  exact .of_forall fun A pos singular => pos (glDens_eq_zero hn singular)

/-- PAPER. P02 Section 13.3: the measure `|det A|^(-n) dA` is invariant under right multiplication. -/
theorem glHaar_mul_right (hB : B.det ≠ 0) (hf : Measurable f) : ∫⁻ A, f (A * B) ∂glHaar n = ∫⁻ A, f A ∂glHaar n := by
  have pos : glDens B ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (ENNReal.mul_right_inj pos ENNReal.ofReal_ne_top).1 ?_
  calc glDens B * ∫⁻ A, f (A * B) ∂glHaar n = ∫⁻ A, glDens (A * B) * f (A * B) ∂lebesgue n := by
        rw [lintegral_glHaar (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        simp only [glDens_mul, mul_left_comm, mul_assoc]
    _ = ∫⁻ A, glDens A * f A ∂(lebesgue n).map (· * B) := by
        rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ = glDens B * ∫⁻ A, f A ∂glHaar n := by
        rw [lebesgue_map_mul_right hB, lintegral_smul_measure, lintegral_glHaar hf]
        rfl

theorem glHaar_transpose (hf : Measurable f) : ∫⁻ A, f Aᵀ ∂glHaar n = ∫⁻ A, f A ∂glHaar n := by
  rw [lintegral_glHaar (by fun_prop), lintegral_glHaar hf,
    ← preserving_transpose.lintegral_comp (f := fun A => glDens A * f A) (by fun_prop)]
  simp only [glDens, det_transpose]

/-- PAPER. P02 Section 13.3: the measure `|det A|^(-n) dA` is invariant under left multiplication. -/
theorem glHaar_mul_left (hB : B.det ≠ 0) (hf : Measurable f) : ∫⁻ A, f (B * A) ∂glHaar n = ∫⁻ A, f A ∂glHaar n := by
  calc ∫⁻ A, f (B * A) ∂glHaar n = ∫⁻ A, f (A * Bᵀ)ᵀ ∂glHaar n := by
        rw [← glHaar_transpose (by fun_prop)]
        simp only [transpose_mul, transpose_transpose]
    _ = ∫⁻ A, f Aᵀ ∂glHaar n := glHaar_mul_right (f := fun A => f Aᵀ) (by rwa [det_transpose]) (by fun_prop)
    _ = ∫⁻ A, f A ∂glHaar n := glHaar_transpose hf

/-- PAPER. P02 Lemma 13.4, proof: the measure is invariant under inversion, as it is invariant under left and right
multiplication. -/
theorem glHaar_inv (hn : 1 ≤ n) (hf : Measurable f) : ∫⁻ A, f A⁻¹ ∂glHaar n = ∫⁻ A, f A ∂glHaar n := by
  rcases eq_or_ne (glHaar n) 0 with zero | nonzero
  · simp [zero]
  obtain ⟨S, hS, -, pos, finite⟩ := Measure.exists_subset_measure_lt_top (μ := glHaar n) (r := 0) .univ
    (Measure.measure_univ_pos.2 nonzero)
  obtain ⟨g, hg, total⟩ : ∃ g : RMat n → ℝ≥0∞, Measurable g ∧ ∫⁻ x, g x ∂glHaar n = glHaar n S :=
    ⟨_, measurable_one.indicator hS, lintegral_indicator_one hS⟩
  refine (ENNReal.mul_right_inj pos.ne' finite.ne).1 ?_
  calc glHaar n S * ∫⁻ x, f x⁻¹ ∂glHaar n = ∫⁻ x, ∫⁻ y, g (y * x) * f x⁻¹ ∂glHaar n ∂glHaar n := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr_ae ((ae_glHaar hn).mono fun x hx => ?_)
        beta_reduce
        rw [lintegral_mul_const _ (by fun_prop), glHaar_mul_right hx hg, total]
    _ = ∫⁻ y, ∫⁻ x, g x * f (x⁻¹ * y) ∂glHaar n ∂glHaar n := by
        rw [lintegral_lintegral_swap (by fun_prop)]
        refine lintegral_congr_ae ((ae_glHaar hn).mono fun y hy => ?_)
        beta_reduce
        rw [← glHaar_mul_left (f := fun x => g x * f (x⁻¹ * y)) hy (by fun_prop)]
        simp only [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul y hy.isUnit, Matrix.mul_one]
    _ = glHaar n S * ∫⁻ x, f x ∂glHaar n := by
        rw [lintegral_lintegral_swap (by fun_prop), ← total, ← lintegral_mul_const _ hg]
        refine lintegral_congr_ae ((ae_glHaar hn).mono fun x hx => ?_)
        beta_reduce
        rw [lintegral_const_mul _ (by fun_prop), glHaar_mul_left (det_inv_ne_zero hx) hf]

/-- The matrices of negative determinant are the `negCol A` with `det A > 0`. -/
private theorem lintegral_glHaar_eq_pos (hn : 1 ≤ n) (hf : Measurable f) :
    ∫⁻ A, f A ∂glHaar n = ∫⁻ A in {A | 0 < A.det}, f A + f (negCol A) ∂glHaar n := by
  have flipped : Measurable ({A : RMat n | 0 < A.det}.indicator fun A => f (negCol A)) :=
    .indicator (by fun_prop) measurableSet_det_pos
  have sign : (realM (negFirst n)).det ≠ 0 := by simp [det_map_ringHom, det_negFirst hn]
  rw [lintegral_add_left hf, ← lintegral_indicator measurableSet_det_pos, ← lintegral_indicator measurableSet_det_pos,
    ← glHaar_mul_right sign flipped, ← lintegral_add_left (hf.indicator measurableSet_det_pos)]
  refine lintegral_congr_ae ((ae_glHaar hn).mono fun A hA => ?_)
  change f A = _ + Set.indicator _ _ (negCol A)
  rcases hA.lt_or_gt with neg | pos
  · simp [det_negCol hn, negCol_negCol, neg, neg.not_gt]
  · simp [det_negCol hn, pos, pos.not_gt]

/-! ## Polar coordinates -/

/-- Polar coordinates on the matrices of positive determinant. -/
theorem lintegral_polar (hn : 1 ≤ n) (hf : Measurable f) : ∫⁻ A in {A | 0 < A.det}, f A ∂glHaar n =
    n * ∫⁻ τ in Set.Ioi (0 : ℝ), .ofReal τ⁻¹ * ∫⁻ g, f (stretch τ g) ∂coneMeasure n := by
  have polar : Measurable fun p : ℝ × SL n => ENNReal.ofReal (p.1⁻¹ ^ n) * f (stretch p.1 p.2) := by fun_prop
  have weight {τ : ℝ} (hτ : 0 < τ) :
      ENNReal.ofReal (n * τ ^ (n - 1)) * .ofReal (τ⁻¹ ^ n) = n * .ofReal τ⁻¹ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Nat.add_sub_cancel, pow_succ, inv_pow, mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  calc ∫⁻ A in {A | 0 < A.det}, f A ∂glHaar n
      = ∫⁻ A in {A | 0 < A.det}, .ofReal (A.det⁻¹ ^ n) * f (stretch A.det (Haar.normalize A)) ∂lebesgue n := by
        rw [glHaar, setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_glDens hf measurableSet_det_pos]
        refine setLIntegral_congr_fun measurableSet_det_pos fun A hA => ?_
        rw [stretch_normalize hA, Pi.mul_apply, glDens, abs_of_pos hA]
    _ = ∫⁻ τ, ∫⁻ g, .ofReal (τ⁻¹ ^ n) * f (stretch τ g) ∂coneMeasure n ∂radial n := by
        rw [← lintegral_prod _ polar.aemeasurable, map_polar hn, lintegral_map polar measurable_polar]
    _ = _ := by
        rw [radial, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) polar.lintegral_prod_right',
          ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
        rw [Pi.mul_apply]
        dsimp only
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, weight hτ, mul_assoc]

/-! ## The measure `𝔪` on the space of lattices -/

theorem ae_latMeasure [SFinite μ] : ∀ᵐ Y ∂latMeasure μ, 0 < Y.1 := by
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun τ => 0 < τ) ?_
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem lintegral_latMeasure [SFinite μ] {Φ : Lats n → ℝ≥0∞} (h : Measurable Φ) :
    ∫⁻ Y, Φ Y ∂latMeasure μ = ∫⁻ τ in Set.Ioi (0 : ℝ), .ofReal τ⁻¹ * ∫⁻ x, Φ (τ, x) ∂μ := by
  rw [latMeasure, lintegral_prod _ h.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h.lintegral_prod_right']
  rfl

/-- The bases of a lattice, by the sign of the determinant. -/
private theorem tsum_bases (hn : 1 ≤ n) (hY : 0 < Y.1) (f : RMat n → ℝ≥0∞) : ∑' A : Bases Y, f A =
    ∑' γ : integerSubgroup n, (f (stretch Y.1 (Y.2.out * γ.1)) + f (negCol (stretch Y.1 (Y.2.out * γ.1)))) := by
  have det (γ : integerSubgroup n) : (stretch Y.1 (Y.2.out * γ.1)).det = Y.1 := det_stretch hn hY _
  have lat (γ : integerSubgroup n) : latM (stretch Y.1 (Y.2.out * γ.1)) = Y.lat := by
    rw [← lat_mk, QuotientGroup.mk_mul_of_mem _ γ.2, QuotientGroup.out_eq']
  let pos (γ : integerSubgroup n) : Bases Y := ⟨_, (det γ).trans_ne hY.ne', lat γ⟩
  let neg (A : Bases Y) : Bases Y :=
    ⟨negCol A, det_negCol hn _ ▸ neg_ne_zero.2 A.2.1, (latM_negCol hn _).trans A.2.2⟩
  have neg_neg : neg.Involutive := fun A => Subtype.ext (negCol_negCol _)
  have injective : pos.Injective := fun _ _ e =>
    Subtype.ext (mul_left_cancel (stretch_injective hY (congrArg Subtype.val e)))
  have signs (γ γ' : integerSubgroup n) : pos γ ≠ neg (pos γ') := fun e => by
    have dets : Y.1 = -Y.1 := by simpa only [pos, neg, det_negCol hn, det] using congrArg (·.1.det) e
    linarith
  have surjective : (Sum.elim pos (neg ∘ pos)).Surjective := by
    rintro ⟨A, hA, e⟩
    obtain rfl := toLats_eq hn hY hA e
    let γ : integerSubgroup n :=
      ⟨(toLats A).2.out⁻¹ * Haar.normalize (orient A), QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩
    have oriented : (pos γ).1 = orient A := by
      simp only [pos, γ, mul_inv_cancel_left, toLats_fst, stretch_orient hn hA]
    by_cases sign : A.det < 0
    · exact ⟨.inr γ, Subtype.ext ((congrArg negCol (oriented.trans (ite_eq_left sign))).trans (negCol_negCol A))⟩
    · exact ⟨.inl γ, Subtype.ext (oriented.trans (ite_eq_right sign))⟩
  rw [← (Equiv.ofBijective _ ⟨injective.sumElim (neg_neg.injective.comp injective) signs, surjective⟩).tsum_eq,
    ENNReal.tsum_add]
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

private theorem measurable_tsum_stretch (hf : Measurable f) :
    Measurable fun Y : Lats n => ∑' γ : integerSubgroup n, f (stretch Y.1 (Y.2.out * γ.1)) := by
  obtain ⟨s, hs, mk_s⟩ := exists_section n
  have shift (Y : Lats n) : ∑' γ : integerSubgroup n, f (stretch Y.1 (Y.2.out * γ.1)) = ∑' γ : integerSubgroup n,
      f (stretch Y.1 (s Y.2 * γ.1)) := by
    rw [← tsum_out_mk (fun g => f (stretch Y.1 g)) (s Y.2), mk_s]
  simp only [shift]
  exact .tsum fun γ => by fun_prop

/-- In polar coordinates, an integral over the group is the integral over the lattices of the sum over their bases, up
to the volume of a fundamental domain. -/
private theorem lintegral_unfold (hn : 1 ≤ n) (hμ : IsHaarRandom μ) {F : Set (SL n)} (hF : IsDomain F)
    (hf : Measurable f) : ∫⁻ A, f A ∂glHaar n = n * coneMeasure n F * ∫⁻ Y, ∑' A : Bases Y, f A ∂latMeasure μ := by
  have prob := hμ.isProbability
  have both : Measurable fun A => f A + f (negCol A) := by fun_prop
  rw [lintegral_congr_ae (ae_latMeasure.mono fun Y hY => tsum_bases hn hY f),
    lintegral_latMeasure (measurable_tsum_stretch both), lintegral_glHaar_eq_pos hn hf, lintegral_polar hn both,
    mul_assoc, ← lintegral_const_mul' _ _ (hμ.coneMeasure_ne_top hF)]
  refine congrArg _ (lintegral_congr fun τ => ?_)
  rw [mul_left_comm, hμ.unfold hF (f := fun g => f (stretch τ g) + f (negCol (stretch τ g))) (by fun_prop)]

/-- A fundamental domain contains one basis of each lattice of determinant at most `τ`. -/
private theorem tsum_bases_domain (hn : 1 ≤ n) {D : Set (RMat n)} (sub : ∀ A ∈ D, A.det ∈ Set.Ioc 0 τ)
    (once : ∀ A : RMat n, A.det ∈ Set.Ioc 0 τ → ∃! R : IMat n, R.det = 1 ∧ A * realM R ∈ D) (hY : 0 < Y.1)
    (g : ℝ → ℝ≥0∞) : ∑' A : Bases Y, D.indicator (fun A => g A.det) A = (Set.Iic τ).indicator g Y.1 := by
  have det (A : Bases Y) (hA : A.1 ∈ D) : A.1.det = Y.1 := by
    rw [← abs_of_pos (sub A hA).1, ← covol_latM A.2.1, A.2.2, (full_lat hn hY).2]
  by_cases le : Y.1 ≤ τ
  · obtain ⟨R, ⟨unit, mem⟩, unique⟩ := once (bas Y) (det_bas hn hY ▸ ⟨hY, le⟩)
    let A₀ : Bases Y := ⟨bas Y * realM R, (sub _ mem).1.ne', (latM_mul_unit _ (unit ▸ isUnit_one)).trans (latM_bas Y)⟩
    rw [tsum_eq_single A₀ fun A ne => Set.indicator_of_notMem (fun hA => ne ?_) _, Set.indicator_of_mem mem,
      Set.indicator_of_mem (by exact le), det A₀ mem]
    obtain ⟨R', -, e⟩ := (latM_eq_iff (det_bas_ne hn hY) A.2.1).1 (A.2.2.trans (latM_bas Y).symm)
    have dets : Y.1 = Y.1 * R'.det := by
      rw [← eq_intCast (Int.castRingHom ℝ), ← det_map_ringHom, ← det_bas hn hY, ← det_mul, ← e, det A hA, det_bas hn hY]
    have unit' : R'.det = 1 := mod_cast (mul_eq_left₀ hY.ne').1 dets.symm
    exact Subtype.ext (e.trans (congrArg _ (congrArg _ (unique R' ⟨unit', e ▸ hA⟩))))
  · rw [Set.indicator_of_notMem (by exact le)]
    exact ENNReal.tsum_eq_zero.2 fun A => Set.indicator_of_notMem (fun hA => le (det A hA ▸ (sub A hA).2)) _

/-- The volume formula for the cone over a fundamental domain in `SL_n(ℝ)`. -/
private theorem mul_nu_eq (hn : 2 ≤ n) {F : Set (SL n)} (hF : IsDomain F) : n * coneMeasure n F = .ofReal (Zn n) := by
  rw [coneMeasure_apply hF.1, Haar.siegelVolume n hn F hF, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← mul_assoc, mul_one_div_cancel (by positivity), one_mul, Zn]

/-- PAPER. P02 Section 13.3, Siegel's volume formula [Sie45, (24)]: a fundamental domain for the action of `SL_n(ℤ)` on
the matrices with `0 < det A ≤ τ` has Lebesgue measure `Z_n τ^n / n`. -/
theorem lebesgue_domain (hn : 2 ≤ n) (hτ : 0 < τ) {D : Set (RMat n)} (hD : MeasurableSet D)
    (sub : ∀ A ∈ D, A.det ∈ Set.Ioc 0 τ)
    (once : ∀ A : RMat n, A.det ∈ Set.Ioc 0 τ → ∃! R : IMat n, R.det = 1 ∧ A * realM R ∈ D) :
    lebesgue n D = .ofReal (Zn n * τ ^ n / n) := by
  have one : 1 ≤ n := by omega
  obtain ⟨μ, hμ⟩ := exists_isHaarRandom n
  have prob := hμ.isProbability
  have measurable : Measurable (D.indicator fun A => ENNReal.ofReal (A.det ^ n)) := .indicator (by fun_prop) hD
  have volume : ∫⁻ A, D.indicator (fun A => .ofReal (A.det ^ n)) A ∂glHaar n = lebesgue n D := by
    rw [lintegral_glHaar measurable, ← lintegral_indicator_one hD]
    refine lintegral_congr fun A => ?_
    by_cases hA : A ∈ D
    · have pos := (sub A hA).1
      rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, glDens, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        abs_of_pos pos, inv_mul_cancel₀ pos.ne', one_pow, ENNReal.ofReal_one, Pi.one_apply]
    · simp [hA]
  have radius : n * ∫⁻ t in Set.Ioi (0 : ℝ), .ofReal t⁻¹ * (Set.Iic τ).indicator (fun t => .ofReal (t ^ n)) t =
      .ofReal (τ ^ n) := by
    rw [← max_eq_left hτ.le, ← radial_Iic one, radial, withDensity_apply _ measurableSet_Iic, max_eq_left hτ.le,
      ← lintegral_indicator measurableSet_Iic, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    by_cases le : t ∈ Set.Iic τ
    · simp only [Set.indicator_of_mem le]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        pow_sub₀ t ht.ne' one, pow_one, mul_comm (t ^ n)]
    · simp [le]
  obtain ⟨F, hF⟩ := exists_isDomain n
  have unfolded := mul_nu_eq hn hF ▸ lintegral_unfold one hμ hF measurable
  rw [volume, lintegral_congr_ae (ae_latMeasure.mono fun Y hY => tsum_bases_domain one sub once hY fun t =>
    .ofReal (t ^ n)), lintegral_latMeasure ((Measurable.indicator (by fun_prop) measurableSet_Iic).fun_comp
      measurable_fst)] at unfolded
  simp only [lintegral_const, measure_univ, mul_one] at unfolded
  rw [mul_div_assoc, ENNReal.ofReal_mul (Zn_pos n).le, ENNReal.ofReal_div_of_pos (by positivity), ← radius, unfolded,
    ENNReal.ofReal_natCast, mul_comm (n : ℝ≥0∞), ENNReal.mul_div_cancel_right (by positivity) (by simp)]

/-- PAPER. P02 Section 13.3: by the volume formula, `dτ/τ ⊗ μ_n` is induced by the Haar measure `Z_n⁻¹ |det A|^(-n) dA`
on `GL_n(ℝ)`: an integral over the group is the integral over the lattices of the sum over their bases. -/
theorem lintegral_haar (hn : 2 ≤ n) (hμ : IsHaarRandom μ) (hf : Measurable f) :
    (ENNReal.ofReal (Zn n))⁻¹ * ∫⁻ A, f A ∂glHaar n = ∫⁻ Y, ∑' A : Bases Y, f A ∂latMeasure μ := by
  obtain ⟨F, hF⟩ := exists_isDomain n
  rw [lintegral_unfold (by omega) hμ hF hf, mul_nu_eq hn hF,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 (Zn_pos n)).ne' ENNReal.ofReal_ne_top]

/-- PAPER. P02 Section 13.3: the measure `𝔪` that this Haar measure induces on the space of lattices is the product of
`dτ/τ` and `μ_n`. -/
theorem eq_latMeasure (hn : 2 ≤ n) (hμ : IsHaarRandom μ) {𝔪 : Measure (Lats n)} (pos : ∀ᵐ Y ∂𝔪, 0 < Y.1)
    (induced : ∀ f : RMat n → ℝ≥0∞, Measurable f →
      (ENNReal.ofReal (Zn n))⁻¹ * ∫⁻ A, f A ∂glHaar n = ∫⁻ Y, ∑' A : Bases Y, f A ∂𝔪) : 𝔪 = latMeasure μ := by
  have one : 1 ≤ n := by omega
  have prob := hμ.isProbability
  ext E hE
  let D : Set (RMat n) := {A | A = bas (toLats A)} ∩ toLats ⁻¹' E
  have hD : MeasurableSet D := (measurableSet_eq_fun measurable_id (by fun_prop)).inter (measurable_toLats hE)
  have once (Y : Lats n) (hY : 0 < Y.1) : ∑' A : Bases Y, D.indicator (1 : RMat n → ℝ≥0∞) A = E.indicator 1 Y := by
    have point (A : Bases Y) : toLats A.1 = Y := toLats_eq one hY A.2.1 A.2.2
    let A₀ : Bases Y := ⟨bas Y, det_bas_ne one hY, latM_bas Y⟩
    have other (A : Bases Y) (ne : A ≠ A₀) : A.1 ∉ D := fun h => ne (Subtype.ext (h.1.trans (congrArg bas (point A))))
    rw [tsum_eq_single A₀ fun A ne => Set.indicator_of_notMem (other A ne) _]
    have chosen : A₀.1 ∈ D ↔ Y ∈ E := by
      rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, point A₀, and_iff_right rfl]
    by_cases mem : Y ∈ E <;> simp [mem, chosen]
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE, ← lintegral_congr_ae (pos.mono once),
    ← lintegral_congr_ae (ae_latMeasure.mono once), ← induced _ (measurable_one.indicator hD),
    lintegral_haar hn hμ (measurable_one.indicator hD)]

/-! ## Lemma 13.4 -/

/-- The matrices in Hermite normal form. -/
abbrev Hnfs (n : ℕ) : Type := {H : IMat n // IsHermiteForm H}

/-- Every nonsingular integer matrix is `H R⁻¹` for exactly one pair `(H, R)`, and `Hom(Y, Γ) = B ℤ^(n×n) A⁻¹`. -/
private theorem tsum_homs (hn : 1 ≤ n) (hY : 0 < Y.1) (hB : B.det ≠ 0) (f : RMat n → ℝ≥0∞) :
    ∑' U : Homs Y.lat (latM B), f U = ∑' (A : Bases Y) (H : Hnfs n), f (B * realM H * A.1⁻¹) := by
  have unit {X : RMat n} (h : X.det ≠ 0) : IsUnit X := (isUnit_iff_isUnit_det X).2 h.isUnit
  let hom (p : Bases Y × Hnfs n) : Homs Y.lat (latM B) := ⟨B * realM p.2 * p.1.1⁻¹,
    by simp [hB, det_realM_ne p.2.2.det_ne_zero, p.1.2.1], p.1.2.2 ▸ (mem_homLat (B := B) p.1.2.1).2 ⟨_, rfl⟩⟩
  have basis := det_bas_ne hn hY
  have inverse {R : IMat n} (hR : IsUnit R.det) : (realM R)⁻¹ = realM R⁻¹ :=
    inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul R hR, Matrix.map_one _ (map_zero _) (map_one _)])
  have injective : hom.Injective := by
    rintro ⟨⟨A, hA, lat⟩, H, hH⟩ ⟨⟨A', hA', lat'⟩, H', hH'⟩ same
    obtain ⟨R, hR, rfl⟩ := (latM_eq_iff basis hA).1 (lat.trans (latM_bas Y).symm)
    obtain ⟨R', hR', rfl⟩ := (latM_eq_iff basis hA').1 (lat'.trans (latM_bas Y).symm)
    have cancel : H * R⁻¹ = H' * R'⁻¹ := by
      refine Matrix.map_injective (Int.castRingHom ℝ).injective_int
        ((unit hB).mul_left_cancel ((unit (det_inv_ne_zero basis)).mul_right_cancel ?_))
      simpa only [hom, Matrix.mul_inv_rev, inverse hR, inverse hR', Matrix.map_mul, Matrix.mul_assoc]
        using congrArg Subtype.val same
    have nonsingular : (H * R⁻¹).det ≠ 0 :=
      det_mul H _ ▸ mul_ne_zero hH.det_ne_zero (isUnit_nonsing_inv_det R hR).ne_zero
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      ((existsUnique_mul nonsingular).unique (y₁ := (H, R)) (y₂ := (H', R')) ⟨hH, hR, rfl⟩ ⟨hH', hR', cancel⟩)
    rfl
  have surjective : hom.Surjective := by
    rintro ⟨U, hU, mem⟩
    obtain ⟨N, rfl⟩ := (mem_homLat basis).1 (latM_bas Y ▸ mem)
    have hN : N.det ≠ 0 := fun singular => hU (by simp [det_map_ringHom, singular])
    obtain ⟨⟨H, R⟩, hH, hR, rfl⟩ := (existsUnique_mul hN).exists
    refine ⟨(⟨bas Y * realM R, ?_, (latM_mul_unit _ hR).trans (latM_bas Y)⟩, ⟨H, hH⟩), Subtype.ext ?_⟩
    · simp [basis, det_realM_ne hR.ne_zero]
    · simp only [hom, Matrix.mul_inv_rev, inverse hR, Matrix.map_mul, Matrix.mul_assoc]
  rw [← (Equiv.ofBijective hom ⟨injective, surjective⟩).tsum_eq, ← ENNReal.tsum_prod]
  rfl

variable {F : Lats n × RMat n → ℝ≥0∞}

/-- The integrand of (13.3) in the variable `A = U⁻¹ B H`. -/
private noncomputable def integrand (B : RMat n) (F : Lats n × RMat n → ℝ≥0∞) (H : IMat n) (A : RMat n) : ℝ≥0∞ :=
  .ofReal ((|B.det| / |A.det|) ^ n) * F (toLats A, B * realM H * A⁻¹)

private theorem measurable_integrand (hF : Measurable F) (H : IMat n) : Measurable (integrand B F H) := by
  unfold integrand
  fun_prop

/-- The substitution `A = U⁻¹ B H`: `dU = |det U|^n |det A|^(-n) dA` and `(det H)^(-n) |det U|^n = (|det B| / |det
A|)^n`. -/
private theorem lintegral_integrand (hn : 1 ≤ n) (hB : B.det ≠ 0) (hF : Measurable F) {H : IMat n} (hH :
    IsHermiteForm H) :
    ∫⁻ A, integrand B F H A ∂glHaar n =
      (H.det.natAbs : ℝ≥0∞)⁻¹ ^ n * ∫⁻ U in {U | U.det ≠ 0}, F (toLats (U⁻¹ * B * realM H), U) ∂lebesgue n := by
  have index : (0 : ℝ) < H.det := hH.det_cast_pos
  have sublattice : (B * realM H).det ≠ 0 := by simp [hB, det_realM_ne hH.det_ne_zero]
  have measurable := measurable_integrand (B := B) hF H
  rw [← glHaar_mul_right sublattice measurable, ← glHaar_inv hn (by fun_prop), lintegral_glHaar (by fun_prop),
    hH.inv_natAbs_pow, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_det_ne]
  refine lintegral_congr fun U => ?_
  by_cases hU : U.det = 0
  · rw [Set.indicator_of_notMem (not_not.2 hU), glDens_eq_zero hn hU, zero_mul]
  have dets : |U.det|⁻¹ * (|B.det| / |(U⁻¹ * (B * realM H)).det|) = (H.det : ℝ)⁻¹ := by
    simp only [det_mul, det_map_ringHom, eq_intCast, det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv,
      abs_of_pos index]
    field_simp
  rw [Set.indicator_of_mem (by exact hU), integrand, glDens, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow, dets, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv U (Ne.isUnit hU),
    mul_nonsing_inv_cancel_left _ _ sublattice.isUnit, Matrix.mul_assoc]

/-- Lemma 13.4 for `Γ = B ℤ^n`, whose sublattices of finite index are the `B H ℤ^n`. -/
private theorem unfold (hn : 2 ≤ n) (hμ : IsHaarRandom μ) (hB : B.det ≠ 0) (hF : Measurable F) :
    (ENNReal.ofReal (Zn n))⁻¹ * ∑' H : Hnfs n, (H.1.det.natAbs : ℝ≥0∞)⁻¹ ^ n *
        ∫⁻ U in {U | U.det ≠ 0}, F (toLats (U⁻¹ * B * realM H), U) ∂lebesgue n =
      ∫⁻ Y, ENNReal.ofReal (covolume (homLat Y.lat (latM B))) * ∑' U : Homs Y.lat (latM B), F (Y, U) ∂latMeasure μ := by
  have one : 1 ≤ n := by omega
  have prob := hμ.isProbability
  calc _ = (ENNReal.ofReal (Zn n))⁻¹ * ∫⁻ A, ∑' H : Hnfs n, integrand B F H A ∂glHaar n := by
        rw [← tsum_congr fun H : Hnfs n => lintegral_integrand one hB hF H.2,
          lintegral_tsum fun _ => (measurable_integrand hF _).aemeasurable]
    _ = ∫⁻ Y, ∑' (A : Bases Y) (H : Hnfs n), integrand B F H A ∂latMeasure μ :=
        lintegral_haar hn hμ (.tsum fun _ => measurable_integrand hF _)
    _ = ∫⁻ Y, ENNReal.ofReal (covolume (homLat Y.lat (latM B))) *
          ∑' (A : Bases Y) (H : Hnfs n), F (Y, B * realM H * A.1⁻¹) ∂latMeasure μ := by
        refine lintegral_congr_ae (ae_latMeasure.mono fun Y hY => ?_)
        obtain ⟨full, volume⟩ := full_lat one hY
        obtain ⟨-, -, -, -, homs⟩ := homLat_eq full (isFullRankLattice_latM hB)
        beta_reduce
        rw [homs, volume, covol_latM hB, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun A => ?_
        have point : toLats A.1 = Y := toLats_eq one hY A.2.1 A.2.2
        simp only [integrand, ← toLats_fst, point, ENNReal.tsum_mul_left]
    _ = _ := lintegral_congr_ae (ae_latMeasure.mono fun Y hY =>
        congrArg _ (tsum_homs one hY hB fun U => F (Y, U)).symm)

variable {pt : Submodule ℤ (Vec (Fin n)) → Lats n}

/-- The left side of (13.3) for `Γ = B ℤ^n`, with the sublattices written as `B H ℤ^n`. -/
theorem tsum_subs_pt (hn : 1 ≤ n) (hB : B.det ≠ 0) (hpt : ∀ Λ, IsFullRankLattice Λ → 0 < (pt Λ).1 ∧ (pt Λ).lat = Λ)
    (F : Lats n × RMat n → ℝ≥0∞) :
    ∑' Γ' : Subs (latM B), (Γ'.index : ℝ≥0∞)⁻¹ ^ n *
        ∫⁻ U in {U | U.det ≠ 0}, F (pt (linearImage (lin U⁻¹) Γ'.1), U) ∂lebesgue n =
      ∑' H : Hnfs n, (H.1.det.natAbs : ℝ≥0∞)⁻¹ ^ n *
        ∫⁻ U in {U | U.det ≠ 0}, F (toLats (U⁻¹ * B * realM H), U) ∂lebesgue n := by
  rw [tsum_subs hB fun Γ' m =>
    (m : ℝ≥0∞)⁻¹ ^ n * ∫⁻ U in {U | U.det ≠ 0}, F (pt (linearImage (lin U⁻¹) Γ'), U) ∂lebesgue n]
  refine tsum_congr fun H => congrArg _ (setLIntegral_congr_fun measurableSet_det_ne fun U (hU : U.det ≠ 0) => ?_)
  have det : (U⁻¹ * B * realM H).det ≠ 0 := by simp [det_map_ringHom, hB, H.2.det_ne_zero, hU]
  obtain ⟨pos, lat⟩ := hpt _ (isFullRankLattice_latM det)
  rw [← latM_mul, ← Matrix.mul_assoc, toLats_eq hn pos det lat.symm]

/-- PAPER. P02 Lemma 13.4, (13.3); `pt Λ` is the point of the space of lattices that is the lattice `Λ`. -/
theorem unfold_subs (hn : 2 ≤ n) (hμ : IsHaarRandom μ) {Γ : Submodule ℤ (Vec (Fin n))} (hΓ : IsFullRankLattice Γ)
    (hpt : ∀ Λ, IsFullRankLattice Λ → 0 < (pt Λ).1 ∧ (pt Λ).lat = Λ) (hF : Measurable F) :
    (ENNReal.ofReal (Zn n))⁻¹ * ∑' Γ' : Subs Γ, (Γ'.index : ℝ≥0∞)⁻¹ ^ n *
        ∫⁻ U in {U | U.det ≠ 0}, F (pt (linearImage (lin U⁻¹) Γ'.1), U) ∂lebesgue n =
      ∫⁻ Y, ENNReal.ofReal (covolume (homLat Y.lat Γ)) * ∑' U : Homs Y.lat Γ, F (Y, U) ∂latMeasure μ := by
  obtain ⟨B, hB, rfl⟩ := hΓ.exists_latM
  rw [tsum_subs_pt (by omega) hB hpt, unfold hn hμ hB hF]

end QL.P02.Rand

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.State.Regress
import QL.P04.Printed.Scale
import QL.P04.Prelim.Reverse
import QL.Lattice.Smoothing.Smooth
import Mathlib.MeasureTheory.Function.Floor
import QL.Lattice.Filtration.Polygon
import QL.Prob.Measure.Kernel
import QL.P04.Prelim.Lattice
import QL.P04.Prelim.Wishart
import QL.Prob.Measure.Bounded
import QL.Analysis.Matrix.Functions
import QL.Analysis.Matrix.Projector
import QL.Prob.Measure.Interval

/-! # Paper 4, Lemmas 4.6, 4.7 -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Proof of Lemma 4.6: convolutions of periodic functions with a Gaussian -/

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {ε : ℝ} {f : (ι → ℝ) → ℝ}

/-- The average of a function that is invariant under `ℤ^ι` depends only slightly on the center (Fact 2.1). -/
private theorem periodic_near {S : Matrix ι ι ℝ} (hS : S.PosDef) (h : formMass S 0 - 1 ≤ ε) (hf : Measurable f)
    (mem : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (per : ∀ (z : ι → ℤ) y, f (y + fun i => (z i : ℝ)) = f y) (c : ι → ℝ) :
    |∫ g, f (c + g) ∂normalVec S - ∫ g, f g ∂normalVec S| ≤ ε := by
  let mean := ∫ x, f x ∂.pi fun _ => volume.restrict (.Ico 0 1)
  have near_mean (c : ι → ℝ) : |∫ g, f (c + g) ∂normalVec S - mean| ≤ ε / 2 := by
    have fract : Measurable fun (y : ι → ℝ) i => Int.fract ((c + y) i) :=
      .of_eval fun i => measurable_fract.comp (by fun_prop)
    have reduce (y : ι → ℝ) : f y = f fun i => Int.fract (y i) := by
      rw [← per (fun i => ⌊y i⌋) fun i => Int.fract (y i)]
      exact congrArg f (funext fun i => (Int.fract_add_floor _).symm)
    have close := (Measure.abs_integral_sub_le_tv _ _ hf (fun _ => (mem _).1) fun _ => (mem _).2).trans
      (close_fract hS h c)
    rwa [integral_map fract.aemeasurable hf.aestronglyMeasurable, ← funext fun y => reduce (c + y)] at close
  calc _ ≤ |∫ g, f (c + g) ∂normalVec S - mean| + |mean - ∫ g, f g ∂normalVec S| := abs_sub_le ..
    _ ≤ ε / 2 + ε / 2 := add_le_add (near_mean c) (by simpa [abs_sub_comm] using near_mean 0)
    _ = ε := add_halves ε

/-- A Gaussian vector of squared width `S` is the sum of independent ones of squared widths `S - S'` and `S'`; the first
is given. -/
private theorem near_split (hε : 0 ≤ ε) {S S' : Matrix ι ι ℝ} (le : S' ≤ S) (hS' : S'.PosSemidef) (hf : Measurable f)
    (mem : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {v : ι → ℝ}
    (h : ∀ a, |∫ g, f (a + (v + g)) ∂normalVec S' - ∫ g, f (a + g) ∂normalVec S'| ≤ ε) :
    |∫ g, f (v + g) ∂normalVec S - ∫ g, f g ∂normalVec S| ≤ ε := by
  have split (x : ι → ℝ) :
      ∫ g, f (x + g) ∂normalVec S = ∫ y, f (y.1 + (x + y.2)) ∂(normalVec (S - S')).prod (normalVec S') := by
    simp only [add_left_comm _ x]
    rw [← integral_map (f := fun g => f (x + g)) (φ := fun y : (ι → ℝ) × (ι → ℝ) => y.1 + y.2) (by fun_prop)
      (Measurable.aestronglyMeasurable (by fun_prop)), normalVec_add (le_iff.1 le) hS', sub_add_cancel]
  have centered : ∫ g, f g ∂normalVec S = ∫ y, f (y.1 + y.2) ∂(normalVec (S - S')).prod (normalVec S') := by
    simpa using split 0
  rw [split, centered]
  simpa using Measure.abs_integral_prod_sub_le (by fun_prop) (by fun_prop) (fun _ => mem _) (fun _ => mem _) hε ∅
    (.of_forall fun a _ => h a)

/-- For `η_ε(Γ) ≤ 1` and `Σ ⪰ I`, the average of a `Γ`-invariant function over `D_√Σ` is almost constant along
`span Γ`. First a Gaussian of width 1 is split off, then its component in the span of `Γ`. -/
private theorem flat_normal {Γ : Submodule ℤ (EuclideanSpace ℝ ι)} (h : IsDiscreteLattice Γ) (hε : 0 < ε)
    (hs : smoothingParameter ε Γ ≤ 1) {S : Matrix ι ι ℝ} (hS : 1 ≤ S) (hf : Measurable f)
    (mem : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (per : ∀ w ∈ Γ, ∀ y, f (y + w.ofLp) = f y) {v} (hv : v ∈ linearSpan Γ) :
    |∫ g, f (v.ofLp + g) ∂normalVec S - ∫ g, f g ∂normalVec S| ≤ ε := by
  let b : Module.Basis (Fin (latticeRank Γ)) ℤ Γ := Module.finBasis ℤ Γ
  let W : Matrix ι (Fin (latticeRank Γ)) ℝ := .of fun i j => (b j).1 i
  have gram_eq : Wᵀ * W = gram ℝ fun j => (b j).1 := (gram_rows Wᵀ).symm
  have hG : (Wᵀ * W).PosDef := gram_eq ▸ (h.isBasis b).posDef_gram
  have smooth : formMass (Wᵀ * W)⁻¹ 0 - 1 ≤ ε := by
    have small := (flatness_le_iff h one_pos hε).2 hs
    rw [flatness, gaussianMass_diff_zero h.isLat_dual (by norm_num), one_div,
      (h.isBasis b).gaussianMass_dual_eq_formMass one_pos] at small
    simpa [gramWidth, gram_eq] using small
  have comb (c : Fin (latticeRank Γ) → ℝ) : W *ᵥ c = (∑ j, c j • (b j).1).ofLp := by
    ext i
    simp [W, mulVec, dotProduct, mul_comm]
  have proj_le : W * (Wᵀ * W)⁻¹ * Wᵀ ≤ 1 := projOn_span hG.det_pos.ne' ▸ projOn_le_one _
  refine near_split hε.le hS .one hf mem fun a₁ => near_split hε.le proj_le (hG.inv.posSemidef.conj W)
    (f := fun g => f (a₁ + g)) (by fun_prop) (fun _ => mem _) fun a₂ => ?_
  simp only [← add_assoc a₁]
  generalize a₁ + a₂ = a
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((h.isBasis b).linearSpan_eq ▸ hv)
  have invariant (z : Fin (latticeRank Γ) → ℤ) (y) : f (a + W *ᵥ (y + fun j => (z j : ℝ))) = f (a + W *ᵥ y) := by
    rw [mulVec_add, ← add_assoc, comb fun j => z j]
    exact per _ (Submodule.sum_mem _ fun j _ => Int.cast_smul_eq_zsmul ℝ (z j) (b j).1 ▸ Γ.smul_mem (z j) (b j).2) _
  rw [← normalVec_map hG.inv.posSemidef, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simpa only [mulVec_add, ← comb] using
    periodic_near hG.inv smooth (f := fun g => f (a + W *ᵥ g)) (by fun_prop) (fun _ => mem _) invariant c

/-- PAPER. P04, after Lemma 4.5 and in the proof of Lemma 4.6: given `A`, the summand `σ A^(-1/2) G` is Gaussian of
squared width `σ² A⁻¹ ⊗ I`, which is at least `I` if `A ⪯ σ² I`. -/
theorem summand_law {A : Matrix ι ι ℝ} (hA : A.PosDef) (σ : ℝ) :
    (gaussMat ι κ).map (fun G => σ • ((CFC.sqrt A)⁻¹ * G)) =
      ((normal (op (kroneckerMap (· * ·) (σ ^ 2 • A⁻¹) (1 : Matrix κ κ ℝ)))).map WithLp.ofLp).map Matrix.ofPairs ∧
    (A ≤ σ ^ 2 • 1 → 1 ≤ kroneckerMap (· * ·) (σ ^ 2 • A⁻¹) (1 : Matrix κ κ ℝ)) := by
  have square := inv_sqrt_mul_transpose hA.posSemidef
  have whiten := inv_sqrt_conj hA
  set M := (CFC.sqrt A)⁻¹
  let E : Matrix (ι × κ) (ι × κ) ℝ := kroneckerMap (· * ·) (σ • M) 1
  have coords (g : ι × κ → ℝ) : σ • (M * Matrix.ofPairs g) = Matrix.ofPairs (E *ᵥ g) := by
    simp [E, ofPairs_kronecker_mulVec]
  refine ⟨?_, fun hσ => ?_⟩
  · have parameter : kroneckerMap (· * ·) (σ ^ 2 • A⁻¹) 1 = E * Eᵀ := by
      simp [E, ← kroneckerMap_transpose, ← mul_kronecker_mul, smul_smul, sq, square]
    rw [parameter, gaussMat, ← normalVec, ← pi_realGaussian_map_mulVec, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · _) (funext coords)
  · calc (1 : Matrix (ι × κ) (ι × κ) ℝ) = kroneckerMap (· * ·) (M * A * Mᵀ) 1 := by rw [whiten, one_kronecker_one]
      _ ≤ kroneckerMap (· * ·) (M * (σ ^ 2 • 1) * Mᵀ) 1 :=
        kronecker_mono (whiten ▸ .one) .one (conj_mono hσ M) le_rfl
      _ = _ := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, square]

/-- The same as `flat_normal` for the matrix `σ A^(-1/2) G` with `A ⪯ σ² I`. -/
private theorem flat_gaussMat {Γ : Submodule ℤ (EuclideanSpace ℝ (ι × κ))} (h : IsDiscreteLattice Γ) (hε : 0 < ε)
    (hs : smoothingParameter ε Γ ≤ 1) {A : Matrix ι ι ℝ} (hA : A.PosDef) {σ : ℝ} (hσ : A ≤ σ ^ 2 • 1)
    {f : Matrix ι κ ℝ → ℝ} (hf : Measurable f) (mem : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (per : ∀ w ∈ Γ, ∀ y, f (y + Matrix.ofPairs w.ofLp) = f y) {v} (hv : v ∈ linearSpan Γ) (x : Matrix ι κ ℝ) :
    |∫ G, f (x + Matrix.ofPairs v.ofLp + σ • ((CFC.sqrt A)⁻¹ * G)) ∂gaussMat ι κ -
      ∫ G, f (x + σ • ((CFC.sqrt A)⁻¹ * G)) ∂gaussMat ι κ| ≤ ε := by
  obtain ⟨summand, wide⟩ := summand_law (κ := κ) hA σ
  rw [← normalVec] at summand
  have law (x : Matrix ι κ ℝ) : ∫ G, f (x + σ • ((CFC.sqrt A)⁻¹ * G)) ∂gaussMat ι κ =
      ∫ g, f (x + Matrix.ofPairs g) ∂normalVec (kroneckerMap (· * ·) (σ ^ 2 • A⁻¹) 1) := by
    rw [← integral_map (f := fun y => f (x + y)) (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), summand,
      integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  have periodic (w) (hw : w ∈ Γ) (y) : f (x + Matrix.ofPairs (y + w.ofLp)) = f (x + Matrix.ofPairs y) := by
    rw [← per w hw (x + Matrix.ofPairs y), add_assoc]
    rfl
  rw [law, law]
  simpa only [add_assoc] using!
    flat_normal h hε hs (wide hσ) (f := fun g => f (x + Matrix.ofPairs g)) (by fun_prop) (fun _ => mem _) periodic hv

end

/-! ## Lemmas 4.6 and 4.7 -/

private theorem tens_ne_bot {ι κ : Type} [Fintype ι] [Fintype κ] {X : Submodule ℤ (EuclideanSpace ℝ ι)}
    {Y : Submodule ℤ (EuclideanSpace ℝ κ)} (hX : IsDiscreteLattice X) (hY : IsDiscreteLattice Y) (neX : X ≠ ⊥)
    (neY : Y ≠ ⊥) :
    tensorProduct X Y ≠ ⊥ := by
  obtain ⟨lat, rank⟩ := isLat_tens hX hY
  exact lat.one_le_rk_iff.1 (rank ▸ Nat.mul_pos (hX.one_le_rk_iff.2 neX) (hY.one_le_rk_iff.2 neY))

/-- The end of the first part of the proof of Lemma 4.6. -/
private theorem Par.Ok.flat_error_le {P : Par} (hP : P.Ok) : P.eps / (8 * P.ms) + exp (-P.n / 2) ≤ P.eps := by
  have le_one : (P.eps : ℝ) ≤ 1 := mod_cast Par.eps_le_one
  have one_le : (1 : ℝ) ≤ P.ms := mod_cast Par.ms_pos
  have square : (P.eps : ℝ) ^ 2 ≤ P.eps := pow_le_of_le_one (by positivity) le_one two_ne_zero
  calc _ ≤ (P.eps / (8 * P.ms) + P.eps ^ 2 / (8 * P.ms) : ℝ) := add_le_add_right hP.exp_le _
    _ ≤ P.eps / (8 * 1) + P.eps / (8 * 1) := by gcongr
    _ ≤ _ := by linarith [show (0 : ℝ) < P.eps by positivity]

namespace Printed.IsState

variable {P : Par} (O : Oracle P.Query) {B : Matrix (Fin P.n) (Fin P.n) ℝ} {L : ℕ → Submodule ℤ (Amb P.k P.n)}
  {l f : ℕ} {H : Space L →L[ℝ] Space L} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)} (c : IsState B H Φ)
include c

/-- A basis of `Λ_l`. -/
theorem exists_basis : Nonempty (Fin f) ∧ f ≤ P.n ∧ ∃ b : Module.Basis (Fin f) ℝ (linearSpan (L l)),
    inside (L l) = .span ℤ (Set.range b) ∧ IsDiscreteLattice (L l) ∧ normalizedDet (L l) = ndG (gramOp b 1) := by
  obtain ⟨r, u, up, out, G, S, h⟩ := c.exists_coords
  obtain ⟨b, eb⟩ := h.bases.frames_lists h.lists
  have span := h.bases.span_lists h.lists
  obtain ⟨pos, le⟩ := (h.valid_iff.2 c).f_pos
  refine ⟨⟨⟨0, pos⟩⟩, le, b, eb ▸ inside_span span,
    span ▸ isLat_span (h.bases.linearIndependent.comp _ h.lists.inj), ?_⟩
  rw [eb, h.bases.gramOp_one_lists h.lists]
  exact h.nd_eq

theorem posDef_carry : IsPosDef (carry Φ 1) := ((c.posDef.schur (le_space l)).smul (by norm_num)).of_le c.root.1

/-- `Φ⁻¹` carries the form `(Φ Φᵀ)⁻¹` to the inner product. -/
theorem inner_symm (x y) : inner ℝ (Φ.symm.toLinearEquiv.toLinearMap x) (Φ.symm.toLinearEquiv.toLinearMap y) =
    inner ℝ x (Ring.inverse (carry Φ 1) y) := by
  conv_lhs => rw [← c.posDef_carry.apply_inv y]
  simp [carry, op_one, ContinuousLinearMap.adjoint_inner_right, Operator.inv]

/-- The lattice `Φ⁻¹ K_l`; by (Schur bound), `nd(Φ⁻¹ K_l) ≤ 1.43 / (e_l γ_l)` if `nd(Λ_l) ≥
γ_l` (proofs of Lemmas 4.6 and 7.2). -/
theorem isLat_dual {K} (e : K = linearImage Φ.symm.toLinearEquiv.toLinearMap (dual (inside (L l)))) :
    IsDiscreteLattice K ∧ K ≠ ⊥ ∧ latticeRank K = f ∧
      (P.γi l ≤ normalizedDet (L l) → normalizedDet K ≤ 1.43 / (P.e l * P.γi l)) := by
  obtain ⟨_, -, b, span, -, nd_eq⟩ := c.exists_basis
  obtain ⟨lat, rank, nd_dual, -⟩ := root_dual b c.posDef_carry c.inner_symm (span ▸ e)
  refine ⟨lat, lat.one_le_rk_iff.1 (Fin.pos'.trans_eq rank.symm), rank, fun hγ => ?_⟩
  have he : (0 : ℝ) < P.e l := by positivity
  have hγ' : (0 : ℝ) < P.γi l := Nat.cast_pos.2 (Par.γi_pos _)
  have hG := (posDef_gramOp b).2 Operator.pos_one
  have lower : (0.7 * P.e l : ℝ) ^ 2 • gramOp b 1 ≤ gramOp b (carry Φ 1) := by
    rw [← map_smul, gramOp_le_iff]
    refine le_trans ?_ ((smul_le_smul_of_nonneg_left (c.inv l le_rfl c.le_k) (by norm_num)).trans c.root.1)
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right (by nlinarith) Operator.pos_one.nonneg
  -- `det(Φ Φᵀ)^(1/(2f)) ≥ 0.7 e_l`, multiplied by `nd(Λ_l)`
  have large := ndG_mono (hG.smul (by positivity)).posSemidef lower
  rw [ndG_smul hG (by positivity), ← nd_eq] at large
  calc normalizedDet K = (ndG (gramOp b (carry Φ 1)))⁻¹ := nd_dual
    _ ≤ (0.7 * P.e l * normalizedDet (L l))⁻¹ := inv_anti₀ (by have := hγ'.trans_le hγ; positivity) large
    _ ≤ (0.7 * P.e l * P.γi l : ℝ)⁻¹ := by gcongr
    _ = 1 / 0.7 / (P.e l * P.γi l) := by field
    _ ≤ _ := by
      gcongr
      norm_num

/-- The lattice `σ Λ`. -/
private theorem isLat_scaled {Λ} (e : Λ = linearImage (K := ℝ) ((P.σ (l - 1) : ℝ) • .id) (rowLat B)) :
    IsDiscreteLattice Λ ∧ Λ ≠ ⊥ ∧ latticeRank Λ = P.n ∧ minNormalizedDet Λ =
      P.σ (l - 1) * minNormalizedDet (rowLat B) := by
  obtain ⟨unit, scaled⟩ := dmin_rowLat_smul c.unit (c := P.σ (l - 1)) (by positivity)
  have hG := posDef_mul_transpose unit
  rw [e, ← rowLat_smul]
  exact ⟨(isLat_rowLat hG).1, rowLat_ne_bot hG, (isLat_rowLat hG).2.1.trans (Fintype.card_fin _), scaled⟩

/-- `ℳ` is a lattice of rank at most `n²`. -/
theorem isLat_periods : IsDiscreteLattice (periods B Φ) ∧ periods B Φ ≠ ⊥ ∧ latticeRank (periods B Φ) ≤ P.n ^ 2 := by
  obtain ⟨latΛ, neΛ, rankΛ, -⟩ := c.isLat_scaled rfl
  obtain ⟨latK, neK, rankK, -⟩ := c.isLat_dual rfl
  obtain ⟨lat, rank⟩ := isLat_tens latΛ latK
  exact ⟨lat, tens_ne_bot latΛ latK neΛ neK,
    rank.trans_le ((Nat.mul_le_mul rankΛ.le (rankK.trans_le c.exists_basis.2.1)).trans_eq (sq _).symm)⟩

omit c in
/-- PAPER. P04 Lemma 4.6, first assertion. -/
theorem flat (c : IsState B H Φ) (hP : P.Ok) {Γ : Submodule ℤ _} (h0 : Γ ≠ ⊥) (hΓ : Γ ≤ periods B Φ)
    (hT : P.T ≤ minNormalizedDet (dual Γ)) (x) :
    ∀ v ∈ linearSpan Γ, |aG O B H Φ (x + Matrix.ofPairs v.ofLp) - aG O B H Φ x| ≤ P.eps := by
  intro v hv
  obtain ⟨lat, -, rank⟩ := c.isLat_periods
  have hL := lat.mono hΓ
  have hs : smoothingParameter (P.eps / (8 * P.ms)) Γ ≤ 1 := Par.smoothing_le hL h0 ((lat.rk_mono hΓ).trans rank) hT
  obtain ⟨Z, _, μ, _, φ, -, ⟨hφ, hφ', e⟩, -, per⟩ := c.regress O
  have hH : ((P.e (l - 1) : ℝ) ^ 2 • (1 : Matrix (Fin P.n) (Fin P.n) ℝ)).PosDef := PosDef.one.smul (by positivity)
  have hR : Fintype.card (Fin P.n) ≤ P.R := (Fintype.card_fin _).trans_le Par.n_le_R
  have hbad := Par.wishart_le (P := P) (Fintype.card_fin _).le (l - 1)
  rw [e, e]
  refine (Measure.abs_integral_prod_sub_le (by fun_prop) (by fun_prop) (fun _ => hφ' _) (fun _ => hφ' _)
    (ε := P.eps / (8 * P.ms)) (by positivity) _ ((ae_posDef_wishart hR hH).mono fun A hA hA' => ?_)).trans
    ((add_le_add_right hbad _).trans hP.flat_error_le)
  rw [← integral_prod_swap, ← integral_prod_swap (μ := gaussMat _ _)]
  refine (Measure.abs_integral_prod_sub_le (by fun_prop) (by fun_prop) (fun _ => hφ' _) (fun _ => hφ' _)
    (ε := P.eps / (8 * P.ms)) (by positivity) ∅ (.of_forall fun ζ _ => ?_)).trans_eq (by simp)
  exact flat_gaussMat hL (by positivity) hs hA (not_not.1 hA') (f := fun y => φ (y, A, ζ)) (by fun_prop)
    (fun _ => hφ' _) (fun w hw y => per w (hΓ hw) y A ζ) hv x

omit c in
/-- PAPER. P04 Lemma 4.6, second assertion. -/
theorem flat_exists (c : IsState B H Φ) (hP : P.Ok) (hyes : minNormalizedDet (rowLat B) ≤ 1)
    (hγ : P.γi l ≤ normalizedDet (L l)) :
    ∃ Γ ≠ ⊥, Γ ≤ periods B Φ ∧ P.T ≤ minNormalizedDet (dual Γ) := by
  have hσ : (0 : ℝ) < P.σ (l - 1) := Rat.cast_pos.2 (Par.σ_pos _)
  have hT : (0 : ℝ) < P.T := Nat.cast_pos.2 Par.T_pos
  have widths : (P.e l * P.γi l : ℝ) = 8 * P.T * P.σ (l - 1) := mod_cast hP.widths.1 l c.one_le c.le_k
  obtain ⟨latΛ, neΛ, -, dminΛ⟩ := c.isLat_scaled rfl
  obtain ⟨latK, neK, -, ndK⟩ := c.isLat_dual rfl
  obtain ⟨latM, neM, -⟩ := c.isLat_periods
  obtain ⟨Γ₀, ⟨le₀, -⟩, ne₀, dense₀⟩ := latΛ.exists_nd_eq_dmin neΛ
  obtain ⟨Γ, ⟨le, -⟩, ne, dense⟩ := latM.exists_nd_eq_dmin neM
  have small : normalizedDet Γ < 1 / P.T :=
    calc normalizedDet Γ = minNormalizedDet (periods B Φ) := dense
      _ ≤ _ := latM.minNormalizedDet_le (tens_mono le₀ le_rfl) (tens_ne_bot (latΛ.mono le₀) latK ne₀ neK)
      _ = P.σ (l - 1) * minNormalizedDet (rowLat B) * _ := by rw [nd_tensor (latΛ.mono le₀) ne₀ latK neK, dense₀, dminΛ]
      _ ≤ P.σ (l - 1) * (1.43 / (P.e l * P.γi l)) :=
        mul_le_mul (mul_le_of_le_one_right hσ.le hyes) (ndK hγ) latK.nd_pos.le hσ.le
      _ = 1.43 / (8 * P.T) := by
        rw [widths]
        field
      _ < 1 / P.T := by
        field_simp
        norm_num
  refine ⟨Γ, ne, le, le_of_lt ?_⟩
  calc (P.T : ℝ) < 1 / normalizedDet Γ := (lt_one_div hT (latM.mono le).nd_pos).2 small
    _ ≤ minNormalizedDet (dual Γ) := latM.one_div_nd_le_dmin_dual le ne dense

omit c in
/-- PAPER. P04 Lemma 4.7. -/
theorem zero (c : IsState B H Φ) (hP : P.Ok) (hno : P.γ < minNormalizedDet (rowLat B)) (hl : l = 1) {x}
    (hx : P.κ * ‖x‖ ^ 2 ≤ 1) :
    |aG O B H Φ x - aU O B H Φ x| ≤ P.eps := by
  subst hl
  have hw : 0 < P.e 0 / √2 := by positivity
  have pd := c.posDef_ext x
  have none : IsSaturated ⊥ (below B L 1 0) := isSaturated_bot _
  have inBlock := sp_along_le none.le
  have hN := pd.schur (le_space 0)
  have same : aU O B H Φ x = accept O B (L := Function.update (below B L 1) 0 ⊥) (compress _ (ext B H Φ x)) :=
    congrArg (fun L' => accept O B (L := L') (compress _ (ext B H Φ x))) c.update_below.symm
  rw [same]
  refine (forget_scale (j := 0) O hP c.unit P.k.zero_le c.isFamily_below pd none (fun e => ?_) ?_).1
  · exact lt_irrefl 0 ((c.isFamily_below.eq_bot 0 P.k.zero_le).1 e.symm)
  have lower : (P.e 0 / √2) ^ 2 • 1 ≤
      schur (linearSpan (quotientLattice ⊥ (below B L 1 0))) (schur (linearSpan (below B L 1 0)) (ext B H Φ x)) := by
    rw [← schur_one inBlock, ← IsPosDef.schur_smul Operator.pos_one inBlock (by positivity)]
    refine schur_mono inBlock (Operator.pos_smul_one (by positivity))
      (le_trans (smul_le_smul_of_nonneg_right ?_ Operator.pos_one.nonneg) (c.le_schur_ext x))
    rw [div_pow, sq_sqrt zero_le_two]
    gcongr
    linarith
  have whole : quotientLattice ⊥ (below B L 1 0) = linearImage (place 0).toLinearMap (rowLat B) := by
    rw [along_bot, below, Function.update_self, full, ite_eq_left (by exact P.one_le_k)]
  have lat := (isLat_rowLat (posDef_mul_transpose c.unit)).1
  have stretched :
      P.e 0 / √2 * minNormalizedDet (rowLat B) ≤
        minNormalizedDet (linearImage (CFC.sqrt (schur _ (schur (linearSpan (below B L 1 0)) (ext B H Φ x))) :
          Operator.Op (linearSpan (quotientLattice ⊥ (below B L 1 0)))).toLinearMap
          (inside (quotientLattice ⊥ (below B L 1 0)))) := by
    have isometry (u) (_ : u ∈ linearSpan (rowLat B)) : ‖(place (k := P.k) 0).toLinearMap u‖ = 1 * ‖u‖ :=
      (norm_place P.one_le_k u).trans (one_mul _).symm
    rw [← one_mul (minNormalizedDet (rowLat B)), ← (lat.similar_linearImage one_pos isometry).minNormalizedDet_eq,
      ← whole]
    exact mul_dmin_le (whole ▸ (lat.similar_linearImage one_pos isometry).isLat) hw lower
      (hN.schur inBlock).inner_sqrt
  have root_le : √2 ≤ 8 / 3 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc P.F = 8 * P.q * P.T / √P.n / (8 / 3) := by
        rw [Par.F]
        ring
    _ ≤ P.e 0 * P.γ / √2 := by
      gcongr
      exact hP.widths.2.1
    _ = P.e 0 / √2 * P.γ := by ring
    _ ≤ P.e 0 / √2 * minNormalizedDet (rowLat B) := by gcongr
    _ ≤ _ := stretched

end Printed.IsState

namespace State

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- Lemma 4.6 for the state that `s` represents: on a YES instance `a^G` is almost constant along a line through `0`. -/
theorem lem_flat (hP : P.Ok) (h : s.Valid B) (hyes : minNormalizedDet (rowLat B) ≤ 1) (hγ : P.γi s.l ≤ s.ndl B) :
    ∃ v, frob v = 1 ∧ ∀ c : ℝ, |s.aG O B (c • v) - s.aG O B 0| ≤ P.eps := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  obtain ⟨Γ, ne, periods, dual_le⟩ := c.flat_exists hP hyes (hγ.trans_eq coords.nd_eq.symm)
  obtain ⟨w, hw, w_ne⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨u, mem, unit⟩ : ∃ u ∈ linearSpan Γ, ‖u‖ = 1 :=
    ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ (Submodule.subset_span hw), norm_smul_inv_norm w_ne⟩
  refine ⟨Matrix.ofPairs u.ofLp, unit, fun a => ?_⟩
  simpa only [zero_add, coords.aG_eq c] using! c.flat O hP ne periods dual_le 0 _ (Submodule.smul_mem _ a mem)

/-- Lemma 4.7 for the state that `s` represents. -/
theorem lem_zero (hP : P.Ok) (h : s.Valid B) (hno : P.γ < minNormalizedDet (rowLat B)) (hl : s.l = 1) {x}
    (hx : P.κ * ‖x‖ ^ 2 ≤ 1) :
    |s.aG O B x - s.aU O x| ≤ P.eps := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  rw [← coords.aG_eq c, ← coords.aU_eq c]
  exact c.zero O hP hno hl hx

end State

end QL.P04

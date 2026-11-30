/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Smoothing.Smooth
import Mathlib.MeasureTheory.Function.Floor
import QL.Lattice.Filtration.Polygon
import QL.Prob.Measure.Kernel
public import QL.Lattice.Euclid.Tensor
import QL.P04.Prelim.Lattice
public import QL.P04.Printed.State
import QL.P04.Prelim.Wishart
import QL.Prob.Measure.Bounded
import QL.Analysis.Matrix.Functions
import QL.Analysis.Matrix.Projector
import QL.Analysis.Operator.DetTrace
import QL.Prob.Measure.Interval

/-! # Paper 4, Lemma 4.5

The random matrices of the proof are written on bases of `ℝ^n`, `V_l` and `𝒱_(>l)`. -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Lemma 2.8 (b), read backward: `Ω = S_X (A ⊕ Ω♭) S_Xᵀ` with `X = β + A^(-1/2) Ξ`. -/
theorem wishart_ldl {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {R : ℕ}
    (hR : Fintype.card ι + Fintype.card κ ≤ R) (β : Matrix ι κ ℝ) {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef)
    (hD : D.PosDef) : ((wishartLaw R A).prod ((rows ι D).prod (wishartLaw (R - Fintype.card ι) D))).map
      (fun y => shear (β + (CFC.sqrt y.1)⁻¹ * y.2.1) * fromBlocks y.1 0 0 y.2.2 *
        (shear (β + (CFC.sqrt y.1)⁻¹ * y.2.1))ᵀ) =
      wishartLaw R (shear β * fromBlocks A 0 0 D * (shear β)ᵀ) := by
  have hH := posDef_shear_conj β (hA.fromBlocks hD)
  obtain ⟨coefficients, first, second⟩ := (ldl hH).2 β A D rfl
  have law := wi_regression hR hH
  rw [← coefficients, ← first, ← second, ← rows_eq_map_sqrt hD.posSemidef] at law
  rw [← law, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_posDef_wishart (by simpa) hH] with Ω hΩ
  simp only [Function.comp, nonsing_inv_mul_cancel_left _ _ (posDef_blocks hΩ).1.isUnit_det_sqrt, add_sub_cancel]
  exact (ldl hΩ).1.symm

namespace State

variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- The values of `ζ = (Ξ_>, G', Ω♭)`. -/
private abbrev Zeta (s : State ℝ P.n) : Type :=
  Matrix (Fin P.n) (Fin s.r) ℝ × Matrix (Fin P.n) (Fin s.f) ℝ × Matrix (Fin s.f ⊕ Fin s.r) (Fin s.f ⊕ Fin s.r) ℝ

/-- The distribution of `ζ`. -/
private noncomputable abbrev zeta (s : State ℝ P.n) : Measure s.Zeta :=
  (rows (Fin P.n) s.H.toBlocks₂₂).prod ((rows (Fin P.n) (s.N - s.S * s.Sᵀ)).prod (wishartLaw (P.R - P.n) s.H))

/-- `Ξ_>` -/
private abbrev Zeta.upper (ζ : s.Zeta) := ζ.1

/-- `G'` -/
private abbrev Zeta.rest (ζ : s.Zeta) := ζ.2.1

/-- `Ω♭` -/
private abbrev Zeta.flat (ζ : s.Zeta) := ζ.2.2

/-- The matrix `X` of regression coefficients, as a function of `x + σ A^(-1/2) G`, of `A` and of `ζ`. -/
private noncomputable def coef (s : State ℝ P.n) (x : Matrix (Fin P.n) (Fin s.f) ℝ) (A : Matrix (Fin P.n) (Fin P.n) ℝ)
    (ζ : s.Zeta) : Matrix (Fin P.n) (Fin s.f ⊕ Fin s.r) ℝ :=
  s.hat x + (CFC.sqrt A)⁻¹ * fromCols (ζ.upper * (s.H.toBlocks₂₂⁻¹ * s.H.toBlocks₂₁) + ζ.rest) ζ.upper

/-- `Ω = S_X (A ⊕ Ω♭) S_Xᵀ` -/
private noncomputable def omega
    (s : State ℝ P.n) (y : Matrix (Fin P.n) (Fin s.f) ℝ × Matrix (Fin P.n) (Fin P.n) ℝ × s.Zeta) :
    Matrix (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) ℝ :=
  let (x, A, ζ) := y
  shear (s.coef x A ζ) * fromBlocks A 0 0 ζ.flat * (shear (s.coef x A ζ))ᵀ

private theorem measurable_omega : Measurable s.omega := by
  unfold omega coef hat
  fun_prop

private theorem hat_add (x v : Matrix (Fin P.n) (Fin s.f) ℝ) : s.hat (x + v) = s.hat v + s.hat x := by
  ext i (j | j) <;> simp [hat, Matrix.add_mul, add_comm]

private theorem posDef_ext₀ (h : s.Valid B) (x) : (s.ext₀ x).PosDef :=
  posDef_shear_conj _ ((PosDef.one.smul (Rat.cast_pos.2 (pow_pos (Par.e_pos _) 2))).fromBlocks h.posDef)

/-- `Ξ_l = Ξ_> β + G Φᵀ + G'` -/
private theorem split_xi (h : s.Valid B) : MeasurePreserving
    (fun y : Matrix (Fin P.n) (Fin s.f) ℝ × s.Zeta =>
      (fromCols (y.2.upper * (s.H.toBlocks₂₂⁻¹ * s.H.toBlocks₂₁) + (y.1 * s.Sᵀ + y.2.rest)) y.2.upper, y.2.flat))
    ((gaussMat (Fin P.n) (Fin s.f)).prod s.zeta) ((rows (Fin P.n) s.H).prod (wishartLaw (P.R - P.n) s.H)) := by
  have root : MeasurePreserving (· * s.Sᵀ) (gaussMat (Fin P.n) (Fin s.f)) (rows (Fin P.n) (s.S * s.Sᵀ)) :=
    ⟨by fun_prop, by rw [gaussMat_eq_rows, rows_map PosSemidef.one, Matrix.mul_one]⟩
  have sum : MeasurePreserving (fun p => p.1 + p.2)
      ((rows (Fin P.n) (s.S * s.Sᵀ)).prod (rows (Fin P.n) (s.N - s.S * s.Sᵀ)))
      (rows (Fin P.n) s.N) :=
    ⟨by fun_prop, by rw [rows_add (S₁ := s.S * s.Sᵀ) (posSemidef_self_mul_conjTranspose s.S) h.root.2, add_sub_cancel]⟩
  have regression : MeasurePreserving _ _ _ := ⟨by fun_prop, rows_regress_sch (ρ := Fin P.n) h.posDef⟩
  have block := sum.comp (root.prod (.id _))
  have rows := regression.comp (((MeasurePreserving.id _).prod block).comp (measurePreserving_prodAssoc ..))
  have joint := (rows.prod (.id (wishartLaw (P.R - P.n) s.H))).comp ((measurePreserving_prodAssoc ..).symm.comp
    ((Measure.measurePreserving_swap.prod (.id _)).comp (measurePreserving_prodAssoc ..).symm))
  exact joint

private theorem law_omega (h : s.Valid B) (x) : MeasurePreserving
    (fun y : _ × _ × s.Zeta => s.omega (x + (P.σ (s.l - 1) : ℝ) • ((CFC.sqrt y.1)⁻¹ * y.2.1), y.1, y.2.2))
    ((wishartLaw P.R ((P.e (s.l - 1) : ℝ) ^ 2 • 1)).prod ((gaussMat (Fin P.n) (Fin s.f)).prod s.zeta))
    (wishartLaw P.R (s.ext₀ x)) := by
  have hσ : (P.σ (s.l - 1) : ℝ) ≠ 0 := (Rat.cast_pos.2 (Par.σ_pos _)).ne'
  have ldl := wishart_ldl (R := P.R) (by simpa [add_comm] using Par.card_le_R h.fam.toValid) (s.hat x)
    (A := (P.e (s.l - 1) : ℝ) ^ 2 • 1) (PosDef.one.smul (pow_pos (Rat.cast_pos.2 (Par.e_pos _)) 2)) h.posDef
  rw [Fintype.card_fin] at ldl
  have assembled : MeasurePreserving _ _ _ := ⟨by fun_prop, ldl⟩
  convert assembled.comp ((MeasurePreserving.id _).prod (split_xi h)) using 1
  · funext ⟨A, G, ζ⟩
    have regression : s.coef (x + (P.σ (s.l - 1) : ℝ) • ((CFC.sqrt A)⁻¹ * G)) A ζ = s.hat x + (CFC.sqrt A)⁻¹ *
        fromCols (ζ.upper * (s.H.toBlocks₂₂⁻¹ * s.H.toBlocks₂₁) + (G * s.Sᵀ + ζ.rest)) ζ.upper := by
      simp only [coef, hat, mul_fromCols, Matrix.add_mul, Matrix.mul_add, smul_add, Matrix.smul_mul, Rat.cast_inv,
        inv_smul_smul₀ hσ, Matrix.mul_assoc]
      ext i (j | j) <;> simp
      ring
    simp only [omega, regression]
    rfl
  · simp [ext₀]

/-- A translation by `v` adds `v̂` to `X`; it replaces `Ω` by its image under the shear. -/
private theorem omega_add (x v A ζ) :
    s.omega (x + v, A, ζ) = shear (s.hat v) * s.omega (x, A, ζ) * (shear (s.hat v))ᵀ := by
  have moved : s.coef (x + v) A ζ = s.hat v + s.coef x A ζ := by rw [coef, coef, hat_add, add_assoc]
  simp only [omega, moved, ← shear_mul, transpose_mul, Matrix.mul_assoc]

private theorem posDef_omega_add (x v A ζ) : (s.omega (x + v, A, ζ)).PosDef ↔ (s.omega (x, A, ζ)).PosDef := by
  refine ⟨fun h => ?_, fun h => omega_add x v A ζ ▸ posDef_shear_conj _ h⟩
  rw [← add_neg_cancel_right x v, omega_add]
  exact posDef_shear_conj _ h

end State

namespace Printed

open Module

variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {L : ℕ → Submodule ℤ (Amb P.k P.n)} {l f : ℕ}
  {H : Space L →L[ℝ] Space L} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)}

/-- `(Λ, 𝚲)` is a family as in Definition 3.1. -/
theorem IsState.isFamily_below (c : IsState B H Φ) : IsFamily B (below B L l) (l - 1) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩ <;> obtain rfl | ne := eq_or_ne i (l - 1)
  · rw [below, Function.update_self]
    exact isSaturated_self _
  · rw [below, Function.update_of_ne ne]
    exact c.fam.fam i
  · refine iff_of_false (fun e => rowLat_ne_bot (posDef_mul_transpose c.unit) (eq_bot_iff.2 fun u hu => ?_))
      (lt_irrefl _)
    rw [below, Function.update_self, full, ite_eq_left c.pred_lt_k] at e
    have zero : place (l - 1) u = 0 := e.le ⟨u, hu, rfl⟩
    exact norm_eq_zero.1 (by rw [← norm_place c.pred_lt_k, zero, norm_zero])
  · rw [below, Function.update_of_ne ne, c.fam.eq_bot i hi]
    omega

private theorem op_tensor (w : EuclideanSpace ℝ (Fin P.n)) (χ : EuclideanSpace ℝ (Fin f)) :
    op (Matrix.ofPairs (vecTensor _ _ w χ).ofLp) = InnerProductSpace.rankOne ℝ w χ := by
  ext u r
  simp [op, vecTensor, ofPairs_apply, tensorOfTwo_apply, mulVec, dotProduct, PiLp.inner_apply, Finset.mul_sum, mul_comm,
    mul_assoc]

/-- Two spans of products have the same image if their generators do. -/
private theorem map_span_products {A A' C W W' U U' : Type} [AddCommMonoid A] [AddCommMonoid A'] [AddCommMonoid C]
    [Module ℤ A] [Module ℤ A'] [Module ℤ C] {F : A →ₗ[ℤ] C} {F' : A' →ₗ[ℤ] C} {t : W → U → A} {t' : W' → U' → A'}
    {p : W → W'} {q : U → U'} (generator : ∀ w χ, F (t w χ) = F' (t' (p w) (q χ))) (Λ : Set W) (K : Set U) :
    (Submodule.span ℤ {z | ∃ x ∈ p '' Λ, ∃ y ∈ q '' K, z = t' x y}).map F' =
      (Submodule.span ℤ {z | ∃ w ∈ Λ, ∃ χ ∈ K, z = t w χ}).map F := by
  rw [Submodule.map_span, Submodule.map_span]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, _, ⟨χ, hχ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, χ, hχ, rfl⟩, generator w χ⟩
  · rintro _ ⟨_, ⟨w, hw, χ, hχ, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, _, ⟨χ, hχ, rfl⟩, rfl⟩, (generator w χ).symm⟩

/-- PAPER. P04, the display in Lemma 4.5: `σ Λ ⊗ Φ⁻¹ K_l = {σ z (Φᵀ)⁻¹ : z ∈ Λ ⊗ K_l}`. -/
theorem mem_periods_iff {v} : v ∈ periods B Φ ↔ ∃ z ∈ tensOp (rowLat B) (dual (inside (L l))),
    (P.σ (l - 1) : ℝ) • z ∘L Φ.symm.toContinuousLinearMap.adjoint = op (Matrix.ofPairs v.ofLp) := by
  let asOp : EuclideanSpace ℝ (Fin P.n × Fin f) →ₗ[ℝ] _ →L[ℝ] _ :=
    ⟨⟨fun v => op (Matrix.ofPairs v.ofLp), fun x y => by simp⟩, fun c x => by simp⟩
  let pull : (linearSpan (L l) →L[ℝ] EuclideanSpace ℝ (Fin P.n)) →ₗ[ℝ] _ →L[ℝ] _ :=
    ⟨⟨fun z => (P.σ (l - 1) : ℝ) • z ∘L Φ.symm.toContinuousLinearMap.adjoint,
      fun x y => by rw [ContinuousLinearMap.add_comp, smul_add]⟩, fun c x => smul_comm _ c (x ∘L _)⟩
  have inj : Function.Injective (asOp.restrictScalars ℤ) := fun x y e => by
    ext ⟨r, c⟩
    simpa [asOp, op, Matrix.ofPairs] using congrArg (· (.single c 1) r) e
  have generator (w χ) :
      pull (InnerProductSpace.rankOne ℝ w χ) = asOp (vecTensor _ _ ((P.σ (l - 1) : ℝ) • w) (Φ.symm χ)) := by
    refine .trans ?_ (op_tensor ..).symm
    ext1 u
    change ((P.σ (l - 1) : ℝ) • InnerProductSpace.rankOne ℝ w χ ∘L Φ.symm.toContinuousLinearMap.adjoint) u = _
    simp [ContinuousLinearMap.adjoint_inner_right, smul_comm (P.σ (l - 1) : ℝ)]
  have image : (periods B Φ).map (asOp.restrictScalars ℤ) =
      (tensOp (rowLat B) (dual (inside (L l)))).map (pull.restrictScalars ℤ) :=
    map_span_products (t' := fun x y => vecTensor _ _ x y) (p := ((P.σ (l - 1) : ℝ) • ·)) (q := Φ.symm) generator _ _
  rw [← Submodule.comap_map_eq_of_injective inj (periods B Φ), image]
  rfl

/-- For `v ∈ ℳ`, `v̂` is an element of `Λ ⊗ K_l`, with `Λ` in block `l - 1`. -/
private theorem exists_of_mem_periods {v} (hv : v ∈ periods B Φ) (hl : l - 1 < P.k) :
    ∃ z ∈ tensOp (inside (full (k := P.k) B (l - 1))) (dual (inside (L l))),
      ∀ u, (z u).1 = place (l - 1) (hat Φ (Matrix.ofPairs v.ofLp) u) := by
  have hσ : (P.σ (l - 1) : ℝ) ≠ 0 := (Rat.cast_pos.2 (Par.σ_pos _)).ne'
  obtain ⟨z, hz, ez⟩ := mem_periods_iff.1 hv
  have back (u) : Φ.symm.toContinuousLinearMap.adjoint (Φ.toContinuousLinearMap.adjoint u) = u :=
    ext_inner_left ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_right]
  have value : hat Φ (Matrix.ofPairs v.ofLp) = z := by
    ext1 u
    simp [hat, ← ez, back, hσ]
  rw [value]
  clear ez value
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, χ, hχ, rfl⟩ := hz
    have mem : place (l - 1) w ∈ full (k := P.k) B (l - 1) := by
      rw [full, ite_eq_left hl]
      exact ⟨w, hw, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨⟨_, Submodule.subset_span mem⟩, mem, χ, hχ, rfl⟩, fun u => by simp⟩
  | zero => exact ⟨0, zero_mem _, fun u => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, e⟩ := hx
    obtain ⟨z', hz', e'⟩ := hy
    exact ⟨z + z', add_mem hz hz', fun u => by simp [e, e']⟩
  | smul c x _ hx =>
    obtain ⟨z, hz, e⟩ := hx
    exact ⟨c • z, Submodule.smul_mem _ _ hz, fun u => by simp [e]⟩

/-- The shear by `v̂` is the shear `S_z` of Lemma 3.3. -/
private theorem shearOp_eq {X : linearSpan (L l) →L[ℝ] EuclideanSpace ℝ (Fin P.n)}
    {z : linearSpan (L l) →L[ℝ] linearSpan (full B (l - 1))} (e : ∀ u, (z u).1 = place (l - 1) (X u)) :
    shearOp (low B L l) X = shearOp (tr _ _) z := by
  have adj : X.adjoint ∘L low B L l = z.adjoint ∘L tr _ _ := by
    ext1 y
    refine ext_inner_left ℝ fun u => ?_
    simp only [low, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ← e]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ..).symm
  rw [shearOp, shearOp, adj]

variable {O : Oracle P.Query}

section
variable {s : State ℝ P.n} {Φ : EuclideanSpace ℝ (Fin s.f) ≃L[ℝ] linearSpan (L s.l)} (h : Coords B H s Φ)
  (c : IsState B H Φ) {b : Basis _ ℝ (Space (below B L s.l))} (eb : ⇑b = proj _ (vec P.k B s.famExt))

/-- The operator with the Gram matrix `M`, if `ℝ^n` is given by its standard basis. -/
private noncomputable def lift (b : Basis _ ℝ (Space (below B L s.l)))
    (M : Matrix (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) ℝ) :=
  (gramOpEquiv b).symm (fromBlocks B 0 0 1 * M * (fromBlocks B 0 0 1)ᵀ)

private theorem measurable_lift : Measurable (lift b) := (measurable_gramOpEquiv_symm b).comp (by fun_prop)

private theorem posDef_lift (c : IsState B H Φ) {M} (hM : M.PosDef) : IsPosDef (lift b M) := by
  rw [IsPosDef, ← posDef_gramOp b, lift, ← coe_gramOpEquiv, ContinuousLinearEquiv.apply_symm_apply]
  exact hM.conj (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simpa using c.unit)))

include h c eb

private theorem lift_shear (v M) : lift b (shear (s.hat v) * M * (shear (s.hat v))ᵀ) =
    shearOp (low B L s.l) (hat Φ v) ∘L lift b M ∘L (shearOp (low B L s.l) (hat Φ v)).adjoint := by
  refine (gramOpEquiv b).symm_apply_eq.2 ?_
  have gram : gramOp b (lift b M) = _ := (gramOpEquiv b).apply_symm_apply _
  rw [coe_gramOpEquiv, eb, h.gramOp_shear c v (eb ▸ gram)]

/-- The distribution `𝒲_R(H[x])` in these coordinates. -/
private theorem map_lift (x) : (wishartLaw P.R (s.ext₀ x)).map (lift b) = wishart P.R (ext B H Φ x) := by
  have pd := State.posDef_ext₀ (h.valid_iff.2 c) x
  have gram : gramOp b (ext B H Φ x) = s.ext B x := eb ▸ h.gramOp_ext c x
  have law := wishart_map b P.R (c.posDef_ext x)
  rw [gram, State.ext, ← wi_image _ pd.posSemidef] at law
  rw [show lift b = (gramOpEquiv b).symm ∘ _ from rfl,
    ← Measure.map_map (measurable_gramOpEquiv_symm b) (by fun_prop), ← law,
    Measure.map_map (measurable_gramOpEquiv_symm b) (measurable_gramOp _), ← coe_gramOpEquiv,
    ContinuousLinearEquiv.symm_comp_self, Measure.map_id]

open Classical in
/-- A function of `Ω ∼ 𝒲_R(H[x])` as a function of `x + σ A^(-1/2) G`, of `A` and of `ζ`. -/
private theorem represents {ψ : _ → ℝ} (hψ : Measurable ψ) (mem : ∀ Ω, IsPosDef Ω → ψ Ω ∈ Set.Icc (0 : ℝ) 1) {a}
    (ha : ∀ x, a x = ∫ Ω, ψ Ω ∂wishart P.R (ext B H Φ x)) :
    P.Represents s.l a s.zeta fun y => if (s.omega y).PosDef then ψ (lift b (s.omega y)) else 0 := by
  have valid := h.valid_iff.2 c
  have cut : Measurable fun M => if M.PosDef then ψ (lift b M) else 0 :=
    .ite (measurableSet_posDef measurable_id) (hψ.comp measurable_lift) measurable_const
  refine ⟨cut.comp State.measurable_omega, fun y => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs with pd
    exacts [mem _ (posDef_lift c pd), by simp]
  · have law := State.law_omega valid x
    rw [← integral_map law.aemeasurable cut.aestronglyMeasurable, law.map_eq, ha, ← map_lift h c eb,
      integral_map measurable_lift.aemeasurable hψ.aestronglyMeasurable]
    refine integral_congr_ae ((ae_posDef_wishart ?_ (State.posDef_ext₀ valid x)).mono fun M hM => (ite_eq_left hM).symm)
    simpa [add_comm] using Par.card_le_R valid.fam.toValid

/-- A translation by `σ z (Φᵀ)⁻¹` replaces `Ω` by `S_z Ω S_zᵀ`; apply (3.2). -/
private theorem acc_translate {v} (hv : v ∈ periods B Φ) (x A ζ) (pd : (s.omega (x, A, ζ)).PosDef) :
    P.acc O (hybrid P.q B (lift b (s.omega (x + Matrix.ofPairs v.ofLp, A, ζ)))) =
      P.acc O (hybrid P.q B (lift b (s.omega (x, A, ζ)))) := by
  obtain ⟨z, hz, ez⟩ := exists_of_mem_periods hv c.pred_lt_k
  have level : below B L s.l s.l = L s.l := Function.update_of_ne c.pred_lt.ne' ..
  rw [State.omega_add, lift_shear h c eb, shearOp_eq ez]
  exact acc_shear O c.unit c.isFamily_below le_rfl c.pred_lt c.le_k (Function.update_self ..) level hz
    (posDef_lift c pd)

end

namespace IsState

variable (O) (c : IsState B H Φ)
include c

omit c in
open Classical in
/-- PAPER. P04 Lemma 4.5. -/
theorem regress (c : IsState B H Φ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (μ : Measure Z) (_ : IsProbabilityMeasure μ) (φG φU : _),
    P.Represents l (aG O B H Φ) μ φG ∧ P.Represents l (aU O B H Φ) μ φU ∧
      ∀ v ∈ periods B Φ, ∀ x A ζ, φG (x + Matrix.ofPairs v.ofLp, A, ζ) = φG (x, A, ζ) := by
  obtain ⟨r, u, up, out, G, S, h⟩ := c.exists_coords
  obtain ⟨b, eb⟩ := (h.bases_ext c).frames
  have family := c.isFamily_below.fam
  refine ⟨_, _, _, inferInstance, _, _,
    represents h c eb (family.measurable_acc c.unit O) (fun _ => family.acc_mem c.unit O) fun _ => rfl,
    represents h c eb ((c.fam.fam.measurable_acc c.unit O).comp measurable_compress)
      (fun _ hΩ => c.fam.fam.acc_mem c.unit O (hΩ.compress c.space_le)) fun x => ?_, fun v hv x A ζ => ?_⟩
  · rw [aU, accept, ← wishart_compress _ c.space_le (c.posDef_ext x),
      integral_map measurable_compress.aemeasurable (c.fam.fam.measurable_acc c.unit O).aestronglyMeasurable]
    rfl
  · exact if_ctx_congr (State.posDef_omega_add ..) (acc_translate h c eb hv x A ζ) fun _ => rfl

end IsState

end Printed

end QL.P04

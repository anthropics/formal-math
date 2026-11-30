/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Printed.Operator
import QL.P04.Prelim.Lattice
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 4, Lemma 2.6 as printed: Schur complements of operators -/

public section

namespace QL.P04.Printed

open Matrix Euclid Module ContinuousLinearMap
open scoped MatrixOrder InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type}
  {T U V V' W : Submodule ℝ E} {Ω Ω' : V →L[ℝ] V}

theorem tr_tr (le : W ≤ V) (w : W) : tr V W (tr W V w) = w :=
  Subtype.ext ((coe_tr ((coe_tr (le w.2)).symm ▸ w.2)).trans (coe_tr (le w.2)))

theorem tr_self (w : W) : tr W W w = w := Subtype.ext (coe_tr w.2)

theorem tr_down (le : U ≤ W) (y : V) : tr W U (tr V W y) = tr V U y :=
  Submodule.orthogonalProjectionOnto_starProjection_of_le le _

theorem tr_up (le : U ≤ W) (u : U) : tr W V (tr U W u) = tr U V u :=
  congrArg V.orthogonalProjectionOnto (coe_tr (le u.2))

theorem tr_tr_eq_zero (le : T ≤ V) (ortho : T ⟂ W) (u : T) : tr V W (tr T V u) = 0 :=
  W.orthogonalProjectionOnto_eq_zero_iff.2 ((coe_tr (le u.2)).symm.subst (motive := (· ∈ Wᗮ)) (ortho u.2))

/-- An operator that is added to the block `W` does not change the compression to a subspace orthogonal to `W`. -/
theorem compress_add (le : T ≤ V) (ortho : T ⟂ W) (D : W →L[ℝ] W) :
    compress T (Ω + tr W V ∘L D ∘L tr V W) = compress T Ω := by
  ext1 u
  simp [compress, tr_tr_eq_zero le ortho]

theorem IsPosDef.schur (h : IsPosDef Ω) (le : W ≤ V) : IsPosDef (schur W Ω) := (IsPosDef.compress h.inv le).inv

/-- The Schur complement of a Schur complement. -/
theorem schur_schur (h : IsPosDef Ω) (h₁ : U ≤ W) (h₂ : W ≤ V) : schur U (schur W Ω) = schur U Ω := by
  rw [schur, schur, schur, Ring.inverse_inverse (IsPosDef.compress h.inv h₂).isUnit]
  congr 1
  ext1 u
  simp only [compress, ContinuousLinearMap.comp_apply, tr_up h₁]
  exact tr_down h₁ _

theorem compress_smul (c : ℝ) : compress W (c • Ω) = c • compress W Ω := by
  rw [compress, smul_comp, comp_smul, compress]

theorem IsPosDef.schur_smul (h : IsPosDef Ω) (le : W ≤ V) {c : ℝ} (hc : c ≠ 0) :
    Printed.schur W (c • Ω) = c • Printed.schur W Ω := by
  have inv : Ring.inverse (c • Ω) = c⁻¹ • Ring.inverse Ω := Operator.inv_smul h.isUnit hc
  rw [Printed.schur, inv, compress_smul]
  exact (Operator.inv_smul (IsPosDef.compress h.inv le).isUnit (inv_ne_zero hc)).trans (by rw [inv_inv, Printed.schur])

theorem schur_one (le : W ≤ V) : schur W (1 : V →L[ℝ] V) = 1 := by
  have : compress W (1 : V →L[ℝ] V) = 1 := by
    ext1 u
    exact tr_tr le u
  rw [schur, Ring.inverse_one, this, Ring.inverse_one]

/-- If `N ⪰ c² I` on the span of `X`, then `nd_min` of `X` with the norm given by `N` is at least `c nd_min(X)`. -/
theorem mul_dmin_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Submodule ℤ E} (hX : IsDiscreteLattice X) {N : linearSpan X →L[ℝ] linearSpan X} {c : ℝ} (hc : 0 < c)
    (lower : c ^ 2 • 1 ≤ N) {S : linearSpan X →ₗ[ℝ] F} (hS : ∀ x y, ⟪S x, S y⟫_ℝ = ⟪x, N y⟫_ℝ) :
    c * minNormalizedDet X ≤ minNormalizedDet (linearImage S (inside X)) := by
  obtain ⟨g, hg⟩ := exists_isBasis hX
  obtain ⟨b, eb⟩ := frames_span hg.indep hg.linearSpan_eq
  have hG := posDef_gram_of_linearIndependent hg.indep
  have one : gramOp b 1 = gram ℝ g := Matrix.ext fun a d => by
    rw [gramOp_apply, eb, inner_proj, one_apply_eq_self, coe_proj
      (hg.linearSpan_eq.ge (Submodule.subset_span ⟨d, rfl⟩))]
    rfl
  have le : c ^ 2 • gram ℝ g ≤ gramOp b N := by rwa [← one, ← map_smul, gramOp_le_iff]
  rw [inside_span hg.spannedLattice_eq.symm, ← eb, dmin_gramOp b ((hG.smul (by positivity)).of_le le) hS,
    ← congrArg minNormalizedDet hg.spannedLattice_eq, spannedLattice, dmin_span hg.indep, ← dminG_smul hG hc]
  exact dminG_mono (hG.smul (by positivity)) le

section
variable {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Gram matrix of the dual basis for `N⁻¹`. -/
theorem gramOp_dual [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ U) {d : ι → U}
    (dual : ∀ a c, ⟪b a, d c⟫_ℝ = if a = c then 1 else 0) (N : U →L[ℝ] U) :
    gramOp d (Ring.inverse N) = (gramOp b N)⁻¹ := by
  have unit (a) : dualCoords (innerₗ U) b (d a) = Pi.single a 1 := funext fun c =>
    (dual c a).trans (Pi.single_apply ..).symm
  ext a c
  rw [gramOp_apply, inner_inverse b, unit, unit]
  simp

/-- `N^(-1/2) K` for the dual `K` of the lattice with the basis `b`: the dual basis has the Gram matrix `𝖭⁻¹`. -/
theorem root_dual {m : ℕ} (b : Basis (Fin m) ℝ U) {N : U →L[ℝ] U} (hN : IsPosDef N) {R : U →ₗ[ℝ] F}
    (hR : ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, Ring.inverse N y⟫_ℝ) {K} (e : K = linearImage R (dual (.span ℤ (Set.range b)))) :
    IsDiscreteLattice K ∧ latticeRank K = m ∧ normalizedDet K = (ndG (gramOp b N))⁻¹ ∧
      minNormalizedDet K = dminG (gramOp b N)⁻¹ := by
  have basis : IsBasis b (.span ℤ (Set.range b)) := ⟨b.linearIndependent, rfl⟩
  have gram_eq : gram ℝ (R ∘ dualFamily b) = (gramOp b N)⁻¹ := (Matrix.ext fun a c => hR ..).trans
    (gramOp_dual b (fun a c => by rw [real_inner_comm, inner_dualFamily b.linearIndependent]) N)
  have indep := linearIndependent_of_posDef_gram (gram_eq ▸ ((posDef_gramOp b).2 hN).inv)
  rw [e, ← basis.dual.spannedLattice_eq, linearImage, spannedLattice, Submodule.map_span, ← Set.range_comp,
    ← ndG_inv ((posDef_gramOp b).2 hN), ← gram_eq]
  exact ⟨isLat_span indep, (isBasis_spannedLattice indep).latticeRank_eq, nd_span indep, dmin_span indep⟩

theorem root_dual_dmin {m : ℕ} (b : Basis (Fin m) ℝ U) {N : U →L[ℝ] U} (hN : IsPosDef N) {R : U →ₗ[ℝ] F}
    (hR : ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, Ring.inverse N y⟫_ℝ) :
    minNormalizedDet (linearImage R (dual (.span ℤ (Set.range b)))) = dminG (gramOp b N)⁻¹ :=
  have ⟨_, _, _, minNormalizedDet_eq⟩ := root_dual b hN hR rfl
  minNormalizedDet_eq

end

/-! ## The formula (2.3), parts (a) and (b) -/

section
open Operator (qf)

/-- PAPER. P04 (2.3): the minimum over the vectors `v = w + u` whose component in the block `W` is `w`. -/
theorem isLeast_schur (hΩ : IsPosDef Ω) (le : W ≤ V) (w : W) :
    IsLeast {x | ∃ v, tr V W v = w ∧ x = qf Ω v} (qf (schur W Ω) w) := by
  have block := IsPosDef.compress hΩ.inv le
  have value : qf (Operator.inv Ω) (tr W V (schur W Ω w)) = qf (schur W Ω) w :=
    (inner_tr ..).trans (block.qf_inv_apply w)
  refine ⟨⟨_, block.apply_inv w, value.symm.trans (hΩ.qf_inv_apply _).symm⟩, ?_⟩
  rintro _ ⟨v, rfl, rfl⟩
  have square := hΩ.two_inner_le (tr W V (schur W Ω (tr V W v))) v
  rw [value, inner_tr, real_inner_comm, ← Operator.qf_eq] at square
  linarith

theorem qf_schur_le (hΩ : IsPosDef Ω) (le : W ≤ V) (v : V) : qf (schur W Ω) (tr V W v) ≤ qf Ω v :=
  (isLeast_schur hΩ le _).2 ⟨v, rfl, rfl⟩

theorem le_schur (hΩ : IsPosDef Ω) (le : W ≤ V) {N : W →L[ℝ] W} (hN : N.IsSymmetric)
    (h : ∀ v, qf N (tr V W v) ≤ qf Ω v) : N ≤ schur W Ω := by
  refine (Operator.le_iff_of_symm hN (hΩ.schur le).symm).2 fun w => ?_
  obtain ⟨v, rfl, least⟩ := (isLeast_schur hΩ le w).1
  exact least ▸ h v

/-- PAPER. P04 Lemma 2.6, part (a), for the block `W`. -/
theorem schur_mono (le : W ≤ V) (hΩ : IsPosDef Ω) (h : Ω ≤ Ω') : schur W Ω ≤ schur W Ω' :=
  le_schur (hΩ.of_le h) le (hΩ.schur le).symm fun v => (qf_schur_le hΩ le v).trans (Operator.qf_mono h v)

theorem qf_compress (v : V') : qf (compress V' Ω) v = qf Ω (tr V' V v) := (inner_tr ..).symm

/-- PAPER. P04 Lemma 2.6, part (b), for `𝒱_i = W`, `𝒱'_i = W'`, `⨁_(j ≠ i) 𝒱_j = V ⊓ Wᗮ` and `⨁_(j ≠ i) 𝒱'_j = U'`. -/
theorem schur_compress {W' U' : Submodule ℝ E} (le : W ≤ V) (hW : W' ≤ W) (hU : U' ≤ V ⊓ Wᗮ) (hΩ : IsPosDef Ω) :
    compress W' (schur W Ω) ≤ schur W' (compress (W' ⊔ U') Ω) ∧
      (U' = V ⊓ Wᗮ → compress W' (schur W Ω) = schur W' (compress (W' ⊔ U') Ω)) := by
  have pos := hΩ.compress (sup_le (hW.trans le) (hU.trans inf_le_left))
  have symm := ((hΩ.schur le).compress hW).symm
  have component (v : ↥(W' ⊔ U')) : tr W' W (tr _ W' v) = tr V W (tr _ V v) := by
    obtain ⟨w, hw, u, hu, sum⟩ := Submodule.mem_sup.1 v.2
    have split : v = tr W' _ ⟨w, hw⟩ + tr U' _ ⟨u, hu⟩ := Subtype.ext (by
      rw [Submodule.coe_add, coe_tr (Submodule.mem_sup_left hw), coe_tr (Submodule.mem_sup_right hu), sum])
    have ortho : U' ⟂ W := hU.trans inf_le_right
    rw [split, map_add, map_add (tr _ V), tr_tr le_sup_left, tr_tr_eq_zero le_sup_right (ortho.mono_right hW), add_zero,
      tr_up le_sup_left, tr_up le_sup_right, map_add, tr_tr_eq_zero (hU.trans inf_le_left) ortho, add_zero,
      ← tr_up (V := V) hW, tr_tr le]
  have lower : compress W' (schur W Ω) ≤ schur W' (compress (W' ⊔ U') Ω) :=
    le_schur pos le_sup_left symm fun v => by
      rw [qf_compress, qf_compress, component]
      exact qf_schur_le hΩ le _
  refine ⟨lower, fun kept => lower.antisymm ((Operator.le_iff_of_symm (pos.schur le_sup_left).symm symm).2 fun w => ?_)⟩
  obtain ⟨u, same, least⟩ := (isLeast_schur hΩ le (tr W' W w)).1
  have rest : u.1 - w.1 ∈ U' := by
    refine kept ▸ ⟨sub_mem u.2 (le (hW w.2)), ?_⟩
    rw [← coe_tr (hW w.2), ← same]
    exact W.sub_starProjection_mem_orthogonal u.1
  obtain ⟨v, up⟩ : ∃ v : ↥(W' ⊔ U'), tr _ V v = u :=
    ⟨⟨u.1, by simpa using Submodule.add_mem_sup w.2 rest⟩, Subtype.ext (coe_tr u.2)⟩
  have down : tr _ W' v = w := by rw [← tr_tr hW w, ← same, ← up, ← component, tr_tr hW]
  rw [qf_compress, least, ← up, ← qf_compress, ← down]
  exact qf_schur_le pos le_sup_left _

/-- Lemma 2.6 (b), if the block `W` is kept. -/
theorem schur_le_compress (h₁ : W ≤ V') (h₂ : V' ≤ V) (hΩ : IsPosDef Ω) : schur W Ω ≤ schur W (compress V' Ω) := by
  have kept : compress W (schur W Ω) = schur W Ω := by
    ext1 w
    simp only [compress, ContinuousLinearMap.comp_apply, tr_self]
  have lower := (schur_compress (h₁.trans h₂) le_rfl (inf_le_inf_right Wᗮ h₂) hΩ).1
  rwa [kept, inf_comm, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h₁] at lower

/-- A positive semidefinite operator that is added to a block is added to the Schur complement onto this block. -/
theorem schur_add (le : W ≤ V) (hΩ : IsPosDef Ω) {D : W →L[ℝ] W} (hD : 0 ≤ D) :
    schur W (Ω + tr W V ∘L D ∘L tr V W) = schur W Ω + D := by
  have form (v) : qf (Ω + tr W V ∘L D ∘L tr V W) v = qf Ω v + qf D (tr V W v) := by
    rw [Operator.qf_add, ← conj_tr, Operator.qf_conj]
  have pos := hΩ.add (Y := tr W V ∘L D ∘L tr V W) (conj_tr (W := V) D ▸ Operator.conj_nonneg (tr V W) hD)
  have symm := ((hΩ.schur le).add hD).symm
  refine le_antisymm ((Operator.le_iff_of_symm (IsPosDef.schur pos le).symm symm).2 fun w => ?_)
    (le_schur pos le symm fun v => ?_)
  · obtain ⟨v, rfl, least⟩ := (isLeast_schur hΩ le w).1
    rw [Operator.qf_add, least, ← form]
    exact qf_schur_le pos le v
  · rw [Operator.qf_add, form]
    exact add_le_add_left (qf_schur_le hΩ le v) _

end

/-! ## Part (c) -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {p : V →L[ℝ] F}

/-- `V` is the orthogonal sum of `F` and `W`, and `p` is the projection to `F`. -/
structure Splits (W : Submodule ℝ E) (p : V →L[ℝ] F) : Prop where
  le : W ≤ V
  low_low : ∀ u, p (p.adjoint u) = u
  low_up : ∀ w, p (tr W V w) = 0
  span : ∀ y, ∃ u w, y = p.adjoint u + tr W V w

theorem Splits.up_low (h : Splits W p) (u : F) : tr V W (p.adjoint u) = 0 := ext_inner_left ℝ fun w => by
  rw [← inner_tr, adjoint_inner_right, h.low_up, inner_zero_left, inner_zero_right]

theorem Splits.sum (h : Splits W p) (y : V) : p.adjoint (p y) + tr W V (tr V W y) = y := by
  obtain ⟨u, w, rfl⟩ := h.span y
  simp [h.low_low, h.low_up, h.up_low, tr_tr h.le]

theorem Splits.norm_low_le (h : Splits W p) (y : V) : ‖p y‖ ≤ ‖y‖ := by
  have split : ⟪y, y⟫_ℝ = ⟪p y, p y⟫_ℝ + ⟪tr V W y, tr V W y⟫_ℝ := by
    rw [← adjoint_inner_right, ← inner_tr, real_inner_comm y (tr W V _), ← inner_add_right, h.sum]
  refine le_of_sq_le_sq ?_ (norm_nonneg y)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, split]
  exact le_add_of_nonneg_right real_inner_self_nonneg

theorem shearOp_apply (x : U →L[ℝ] F) (y : V) : shearOp p x y = y + tr U V (x.adjoint (p y)) := rfl

variable (h : Splits W p) (le : U ≤ W) {Ω₀ : W →L[ℝ] W} (h₀ : IsPosDef Ω₀)
include h le

/-- `S_X S_X' = S_(X + X')` -/
theorem Splits.shear_comp (x x' : U →L[ℝ] F) : shearOp p x ∘L shearOp p x' = shearOp p (x + x') := by
  ext1 y
  simp [shearOp_apply, ← tr_up (V := V) le, h.low_up]
  abel

private theorem Splits.shear_neg (x : U →L[ℝ] F) : shearOp p x ∘L shearOp p (-x) = 1 := by
  rw [h.shear_comp le, add_neg_cancel]
  simp [shearOp]

private theorem Splits.adjoint_shear_neg (x : U →L[ℝ] F) :
    (shearOp p (-x)).adjoint ∘L (shearOp p x).adjoint = 1 := by
  rw [← adjoint_comp, h.shear_neg le, one_def, adjoint_id]

/-- P04 Lemma 2.6, part (c), for a block `𝒱₁ = F` that is given by its projection `p`, and `𝒱₂ = U`, `𝒱_(≥2) = W`,
`c = e²`: the compression. As printed: `schur_shear`. -/
theorem Splits.compress_sheared (c : ℝ) (x : U →L[ℝ] F) :
    compress W (sheared p x c Ω₀) = Ω₀ + c • (tr U W ∘L (x.adjoint ∘L x) ∘L tr W U) := by
  rw [add_comm]
  ext1 w
  simp [sheared, compress, diag, shearOp_apply, adjoint_shearOp, ← tr_down (V := V) le, ← tr_up (V := V) le, h.low_low,
    h.low_up, h.up_low, tr_tr h.le]

include h₀

omit le in
private theorem Splits.posDef_diag {c : ℝ} (hc : 0 < c) : IsPosDef (diag p c Ω₀) := by
  have form (y z) : ⟪y, diag p c Ω₀ z⟫_ℝ = c * ⟪p y, p z⟫_ℝ + ⟪tr V W y, Ω₀ (tr V W z)⟫_ℝ := by
    rw [← adjoint_inner_right, ← real_inner_smul_right, real_inner_comm _ (tr V W y), ← inner_tr, real_inner_comm y,
      ← inner_add_right]
    rfl
  refine .of_qf (fun y z => ?_) fun y hy => ?_
  · rw [ContinuousLinearMap.coe_coe, real_inner_comm, form, form, real_inner_comm (p y), ← real_inner_comm (tr V W z)]
    exact congrArg _ (h₀.symm ..)
  rw [Operator.qf_eq, form]
  by_cases up : tr V W y = 0
  · have low : p y ≠ 0 := fun low => hy (by simpa [low, up] using (h.sum y).symm)
    simpa [up] using mul_pos hc (real_inner_self_pos.2 low)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le real_inner_self_nonneg) (h₀.qf_pos up)

/-- `Ω⁻¹ = S_(-X)ᵀ (c⁻¹ I ⊕ Ω₀⁻¹) S_(-X)` -/
private theorem Splits.inverse_sheared {c : ℝ} (hc : c ≠ 0) (x : U →L[ℝ] F) : Ring.inverse (sheared p x c Ω₀) =
    (shearOp p (-x)).adjoint ∘L diag p c⁻¹ (Ring.inverse Ω₀) ∘L shearOp p (-x) := by
  have back : (shearOp p x).adjoint ∘L (shearOp p (-x)).adjoint = 1 := by
    simpa only [neg_neg] using h.adjoint_shear_neg le (-x)
  have blocks : diag p c Ω₀ ∘L diag p c⁻¹ (Ring.inverse Ω₀) = 1 := by
    ext1 y
    simp [diag, h.low_low, h.low_up, h.up_low, tr_tr h.le, h₀.apply_inv, smul_smul, hc, h.sum]
  refine Ring.inverse_eq_of_mul_eq_one ?_
  simp only [sheared, mul_def, comp_assoc]
  rw [← comp_assoc _ (shearOp p (-x)).adjoint, back, one_def, id_comp, ← comp_assoc (diag ..), blocks, one_def,
    id_comp, h.shear_neg le, one_def]

theorem Splits.posDef_sheared {c : ℝ} (hc : 0 < c) (x : U →L[ℝ] F) : IsPosDef (sheared p x c Ω₀) := by
  rw [sheared, ← Operator.conj_adjoint]
  exact (h.posDef_diag h₀ hc).conj (Function.LeftInverse.injective (DFunLike.congr_fun (h.adjoint_shear_neg le x)))

/-- P04 Lemma 2.6, part (c): the Schur complements at the blocks `i ≥ 2`. -/
theorem Splits.schur_sheared {c : ℝ} (hc : c ≠ 0) (x : U →L[ℝ] F) (hT : T ≤ W) :
    schur T (sheared p x c Ω₀) = schur T Ω₀ := by
  rw [schur, h.inverse_sheared le h₀ hc, schur]
  congr 1
  ext1 u
  simp [compress, diag, shearOp_apply, adjoint_shearOp, ← tr_up (V := V) hT, ← tr_down (V := V) hT, h.low_up, h.up_low,
    tr_tr h.le]

/-- P04 Lemma 2.6, part (c): the Schur complement onto the first block; `T` is `𝒱₁` as a subspace of `𝒱`. -/
theorem Splits.schur_low_sheared {c : ℝ} (hc : c ≠ 0) (x : U →L[ℝ] F) (hT : T ≤ V) (ortho : T ⟂ W) :
    schur T (sheared p x c Ω₀) = Ring.inverse (c⁻¹ • 1 +
      (x.adjoint ∘L p ∘L tr T V).adjoint ∘L Ring.inverse (schur U Ω₀) ∘L x.adjoint ∘L p ∘L tr T V) := by
  have up := tr_tr_eq_zero hT ortho
  have none (w : W) : tr V T (tr W V w) = 0 := ext_inner_left ℝ fun u => by
    rw [← inner_tr, real_inner_comm, inner_tr, up, inner_zero_right, inner_zero_right]
  have low (u : T) : p.adjoint (p (tr T V u)) = tr T V u := by simpa [up] using h.sum (tr T V u)
  rw [schur, h.inverse_sheared le h₀ hc, schur, Ring.inverse_inverse (IsPosDef.compress h₀.inv le).isUnit]
  congr 1
  ext1 u
  simp [compress, diag, shearOp_apply, adjoint_shearOp, adjoint_comp, adjoint_tr, ← tr_down (V := V) le,
    ← tr_up (V := V) le, h.low_up, tr_tr h.le, tr_tr hT, up, none, low]

omit h le h₀ in
/-- PAPER. P04 Lemma 2.6, part (c), for `𝒱 = V`, `𝒱₁ = T`, `𝒱₂ = U`, `𝒱_(≥2) = W`; `U'` is one of the blocks `𝒱_i`,
`i ≥ 2`. -/
theorem schur_shear (sum : V = T ⊔ W) (ortho : T ⟂ W) (le : U ≤ W) (h₀ : IsPosDef Ω₀) {e : ℝ} (he : 0 < e)
    (x : U →L[ℝ] T) :
    let X := x ∘L tr W U
    let Ω := sheared (tr V T) x (e ^ 2) Ω₀
    compress W Ω = Ω₀ + e ^ 2 • (X.adjoint ∘L X) ∧ (∀ U' ≤ W, schur U' Ω = schur U' Ω₀) ∧
      schur T Ω = Ring.inverse ((e ^ 2)⁻¹ • 1 + x ∘L Ring.inverse (schur U Ω₀) ∘L x.adjoint) := by
  have hT : T ≤ V := sum ▸ le_sup_left
  have hW : W ≤ V := sum ▸ le_sup_right
  have hc : e ^ 2 ≠ 0 := by positivity
  have split : Splits W (tr V T) := by
    refine ⟨hW, fun u => by rw [adjoint_tr, tr_tr hT], tr_tr_eq_zero hW ortho.symm, fun y => ?_⟩
    obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 (sum.le y.2)
    refine ⟨⟨u, hu⟩, ⟨w, hw⟩, Subtype.ext ?_⟩
    rw [adjoint_tr, Submodule.coe_add, coe_tr (hT hu), coe_tr (hW hw), e]
  have back : tr V T ∘L tr T V = .id ℝ T := ContinuousLinearMap.ext (tr_tr hT)
  refine ⟨?_, fun _ => split.schur_sheared le h₀ hc x, ?_⟩
  · rw [split.compress_sheared le, adjoint_comp, adjoint_tr]
    rfl
  · rw [split.schur_low_sheared le h₀ hc x hT ortho, back, comp_id, adjoint_adjoint]

/-- If `x Sch₂(Ω₀)⁻¹ xᵀ ⪯ a I`, the Schur complement onto the first block is at least `(c⁻¹ + a)⁻¹ I`. -/
theorem Splits.le_schur_low {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) {x : U →L[ℝ] F} (hT : T ≤ V) (ortho : T ⟂ W)
    (hx : ∀ w, Operator.qf (Ring.inverse (schur U Ω₀)) (x.adjoint w) ≤ a * ‖w‖ ^ 2) :
    (c⁻¹ + a)⁻¹ • 1 ≤ schur T (sheared p x c Ω₀) := by
  have psd := Operator.conj_nonneg (x.adjoint ∘L p ∘L tr T V) (h₀.schur le).inv.nonneg
  have pos := (Operator.pos_smul_one (inv_pos.2 hc)).add psd
  rw [h.schur_low_sheared le h₀ hc.ne' x hT ortho]
  refine Operator.smul_one_le_inv pos (by positivity)
    ((Operator.le_iff_of_symm pos.symm (Operator.smul_one_symm _)).2 fun u => ?_)
  have short : ‖p (tr T V u)‖ ≤ ‖u‖ := (h.norm_low_le _).trans_eq (congrArg norm (coe_tr (hT u.2)))
  rw [Operator.qf_add, Operator.qf_conj, Operator.qf_smul, Operator.qf_smul, Operator.qf_one, add_mul]
  exact add_le_add_right ((hx (p (tr T V u))).trans (by gcongr)) _

end QL.P04.Printed

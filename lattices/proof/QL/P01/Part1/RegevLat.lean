/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Regev
public import QL.Quantum.Built.Prepare.Regev.Step
import QL.Lattice.Gauss.Mass.Basic
import QL.Algo.Lattice.Rat.Frame
import QL.Quantum.Staged.Written.Applied
public import PaperDefs.Common.Lattices

/-! # Construction B.1 and Proposition B.2: a Euclidean lattice `Λ` and the coordinates in its basis `(e_i)` -/

public section

namespace QL.Regev.StepInput

open InnerProductSpace (gramSchmidt)
open Crypto Matrix Ket Real Euclid Module Part1
open scoped InnerProductSpace

variable {s : Size} (x : StepInput s)

theorem valid (pos : 1 ≤ s.m) (ε_pos : 0 < s.ε) (ε_le : s.ε ≤ 1 / 2) : x.step.Valid :=
  ⟨⟨x.posDef, ε_pos, ε_le, x.bits⟩, pos⟩

/-- All data come from a lattice. -/
theorem nonempty_lattice : Nonempty (x.Lattice (EuclideanSpace ℝ (Fin s.m))) := by
  have vectors := isGram_vecsOf x.posDef
  have indep := vectors.linearIndependent
  let c := ∑ i, (x.c i : ℝ) • dualFamily (vecsOf x.gram) i
  refine ⟨⟨_, isLat_span indep, .span (indep.restrict_scalars' ℤ), c, ?_, fun i j => ?_, fun i => ?_⟩⟩
  · rw [linearSpan, Submodule.span_span_of_tower]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearMap.BilinForm.dualFamily_mem _ _ i)
  · simpa using (congrFun₂ vectors.gram_eq i j).symm
  · simp [c, sum_inner, real_inner_smul_left, inner_dualFamily indep]

namespace Lattice

variable {x} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (E : x.Lattice F)

private theorem modulus_ne : (s.modulus : ℝ) ≠ 0 := NeZero.ne _

private theorem gramR_eq : x.step.gramR = Matrix.gram ℝ fun i => (E.e i : F) := Matrix.ext E.gram

/-! ## The lattice `L` -/

/-- The basis `(e_i/M)` of `L = Λ/M`. -/
private noncomputable def fineBasis : Basis (Fin s.m) ℤ E.fine :=
  E.e.map (E.Λ.equivMapOfInjective _ (smul_right_injective F (inv_ne_zero modulus_ne)))

private theorem coe_fineBasis (i : Fin s.m) : (E.fineBasis i : F) = (s.modulus : ℝ)⁻¹ • (E.e i : F) := rfl

private theorem sum_coords (z : E.fine) : ∑ i, (E.coords z i : ℝ) • (E.e i : F) = (s.modulus : ℝ) • (z : F) := by
  rw [← coe_equivFun_symm, coords, LinearEquiv.symm_apply_apply]

private theorem coords_eq : E.coords = E.fineBasis.equivFun := by
  funext z
  rw [← LinearEquiv.symm_apply_eq, Subtype.ext_iff, coe_equivFun_symm]
  simp only [coe_fineBasis, smul_comm _ (s.modulus : ℝ)⁻¹, ← Finset.smul_sum, sum_coords, inv_smul_smul₀ modulus_ne]

/-- PAPER. Construction B.1, operation 2: the cosets of `Λ` in `L` are the strings of coordinates modulo `M`. -/
theorem cosets : (fun z => residueOf s.modulus (E.coords z)).Surjective ∧
    ∀ z z' : E.fine, residueOf s.modulus (E.coords z) = residueOf s.modulus (E.coords z') ↔ (z : F) - z' ∈ E.Λ := by
  rw [coords_eq]
  refine ⟨fun t => ⟨E.fineBasis.equivFun.symm (rep _ 0 t),
    (congrArg _ (LinearEquiv.apply_symm_apply ..)).trans (red_rep _ _ t)⟩, fun z z' => ?_⟩
  have multiple (w : Fin s.m → ℤ) :
      ((E.fineBasis.equivFun.symm (s.modulus • w) : E.fine) : F) = E.e.equivFun.symm w := by
    rw [coe_equivFun_symm, coe_equivFun_symm]
    exact Finset.sum_congr rfl fun i _ => by simp [coe_fineBasis, smul_smul, mul_comm (2 ^ s.log : ℝ)]
  have shifted (w : Fin s.m → ℤ) : E.fineBasis.equivFun z = E.fineBasis.equivFun z' + s.modulus • w ↔
      (z : F) - z' = E.e.equivFun.symm w := by
    rw [← multiple, ← Submodule.coe_sub, Subtype.coe_inj, LinearEquiv.eq_symm_apply, map_sub, sub_eq_iff_eq_add']
  simp only [red_eq_iff, shifted]
  exact ⟨fun ⟨w, h⟩ => h ▸ Subtype.prop _, fun h => ⟨E.e.equivFun ⟨_, h⟩, by simp⟩⟩

/-- PAPER. Construction B.1, operation 1: the angle of the phase is `⟨c, z⟩`. -/
theorem angle_eq (z : E.fine) (k : Words s.m s.width) (spells : k.val = E.coords z) :
    (x.step.angle k : ℝ) = ⟪E.c, (z : F)⟫_ℝ := by
  have scaled := congrArg (⟪E.c, ·⟫_ℝ) (E.sum_coords z)
  simp only [inner_sum, real_inner_smul_right, ← E.center] at scaled
  rw [← mul_div_cancel_left₀ ⟪E.c, (z : F)⟫_ℝ (modulus_ne (s := s)), ← scaled, Step.angle, spells]
  simp [mul_comm]

/-- PAPER. The text after Construction B.1: for the phase shift in operation 1, `⟨c, z⟩` is computed modulo `1` within
`ε/2⁸`. -/
theorem angle_near (ε_pos : 0 < s.ε) (ε_le : s.ε ≤ 1 / 2) (z : E.fine) (k : Words s.m s.width)
    (spells : k.val = E.coords z) : ∃ n : ℤ,
    |((ByBits.turnDigits (s.acc + 1) (x.step.angle k)).val / 2 ^ (s.acc + 1) : ℝ) + n - ⟪E.c, (z : F)⟫_ℝ| ≤
      s.ε / 2 ^ 8 :=
  have input : x.step.Input := ⟨x.posDef, ε_pos, ε_le, x.bits⟩
  E.angle_eq z k spells ▸ ByBits.turnDigits_error (β := s.bits) (by unfold Size.acc; omega) input.sizes.le_eps _

variable [FiniteDimensional ℝ F]

private theorem isLat_fine : IsDiscreteLattice E.fine :=
  E.isLat.isLat_linearImage (by rw [LinearMap.ker_eq_bot.2 (smul_right_injective F (inv_ne_zero modulus_ne))]; simp)

private theorem map_coords : (latticeGaussian E.fine (1 / 2) 0).map E.coords = fineLaw s.modulus x.step.gramR := by
  have gram_fine : (Matrix.gram ℝ fun i => (E.fineBasis i : F)) = ((s.modulus : ℝ) ^ 2)⁻¹ • x.step.gramR := by
    ext i j
    simp [E.gramR_eq, coe_fineBasis, gram_apply, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
  have basis := E.isLat_fine.isBasis E.fineBasis
  have inverse : E.coords ∘ basis.point = id := funext fun z => by
    rw [coords_eq, Function.comp, id, ← LinearEquiv.eq_symm_apply, Subtype.ext_iff, basis.coe_point]
    simp [latticePoint_apply]
  have law := basis.coordLaw_eq_formLaw (1 / 2) 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, gramWidth, gram_fine, smul_smul] at law
  rw [← basis.map_coordLaw one_half_pos, PMF.map_comp, inverse, PMF.map_id]
  exact law.trans (congrArg (formLaw · 0) (congrArg (· • _) (by ring)))

private theorem real_fineLaw (z : E.fine) : (fineLaw s.modulus x.step.gramR).real (E.coords z) =
    gaussianWeight (1 / 2) (z : F) / gaussianMass (1 / 2) (E.fine : Set F) := by
  rw [← E.map_coords, PMF.real_map_of_injective _ (E.coords_eq ▸ E.fineBasis.equivFun.injective),
    latticeGaussian_real E.isLat_fine one_half_pos]
  simp

omit [FiniteDimensional ℝ F] in
/-- PAPER. The text after Construction B.1, first sentence: `m ≤ β` and `‖e_i‖² ≤ 2^β`; the hypotheses of Lemma A.11
hold for the basis `(e_i/M)`, the width `1/2` and `a² = β + 1`; and `5 m e^(-π(β+1)) ≤ 2^(-β)/2⁵ ≤ ε/2⁵`. -/
theorem applies (pos : 1 ≤ s.m) (ε_pos : 0 < s.ε) (ε_le : s.ε ≤ 1 / 2) :
    s.m ≤ s.bits ∧ (∀ i, ‖(E.e i : F)‖ ^ 2 ≤ 2 ^ s.bits) ∧ exp (-π * (s.bits + 1)) ≤ 1 / (24 * s.m) ∧
      (∀ i, √(s.bits + 1) * ‖gramSchmidt ℝ (fun i => (s.modulus : ℝ)⁻¹ • (E.e i : F)) i‖ ≤ 1 / 2) ∧
      5 * s.m * exp (-π * (s.bits + 1)) ≤ (2 ^ s.bits)⁻¹ / 2 ^ 5 ∧ ((2 ^ s.bits)⁻¹ / 2 ^ 5 : ℝ) ≤ s.ε / 2 ^ 5 := by
  have input := (x.valid pos ε_pos ε_le).toInput
  have applies := input.applies pos
  have norm_sq (i) : x.step.gramR i i = ‖(E.e i : F)‖ ^ 2 := (E.gram i i).trans (real_inner_self_eq_norm_sq _)
  refine ⟨applies.rank_le, fun i => norm_sq i ▸ applies.diag_le i, by simpa using applies.superposition.a_large,
    fun i => le_of_sq_le_sq ?_ one_half_pos.le, applies.error_le, applies.le_eps⟩
  calc _ ≤ (√(s.bits + 1) * ‖(s.modulus : ℝ)⁻¹ • (E.e i : F)‖) ^ 2 := by
        gcongr
        exact norm_gramSchmidtVector_le _ i
    _ = (s.bits + 1) * (x.step.gramR i i / s.modulus ^ 2) := by
        rw [mul_pow, sq_sqrt (by positivity), norm_smul, mul_pow, norm_sq, norm_inv, Real.norm_natCast, inv_pow,
          inv_mul_eq_div]
    _ ≤ (1 / 2) ^ 2 := input.sizes.superposition.2 i

/-- Construction B.1, the errors in the operations 1 and 4. -/
theorem operations (ε_pos : 0 < s.ε) (ε_le : s.ε ≤ 1 / 2) : E.Operations := by
  have input : x.step.Input := ⟨x.posDef, ε_pos, ε_le, x.bits⟩
  refine ⟨⟨squareRootState (fineLaw s.modulus x.step.gramR), fun z => ?_, ?_⟩,
    ⟨fun k => x.step.angle k, E.angle_eq, input.approximates_phase⟩, input.approximates_fourier⟩
  · rw [squareRootState, E.real_fineLaw, sqrt_div (gaussianWeight_pos ..).le, div_eq_inv_mul]
    congr 2
    rw [sqrt_eq_iff_mul_self_eq (gaussianWeight_pos ..).le (gaussianWeight_pos ..).le, gaussianWeight, gaussianWeight,
      ← exp_add]
    congr 1
    simp
    ring
  · simpa only [mat_superposition, mulVec_single_one] using!
      StateNear.of_gap_prod input.superposition.2 Words.val_injective (hasSum_norm_root_sq _).summable

/-! ## The dual lattice -/

/-- The basis of `Λ*` that is dual to `(e_i)`. -/
private noncomputable def dualBasis : Basis (Fin s.m) ℤ (dual E.Λ) :=
  (E.isLat.isBasis E.e).dual.toBasis

private theorem coe_dualBasis (i : Fin s.m) : (E.dualBasis i : F) = dualFamily (fun i => (E.e i : F)) i := by
  simp [dualBasis]

omit [FiniteDimensional ℝ F] in
private theorem cast_ints (y : dual E.Λ) (i : Fin s.m) : (E.ints y i : ℝ) = ⟪(y : F), E.e i⟫_ℝ := by
  obtain ⟨n, hn⟩ := (mem_dual.1 y.2).2 _ (E.e i).2
  rw [ints, hn, Int.floor_intCast]

private theorem ints_eq : E.ints = E.dualBasis.equivFun := by
  funext y
  rw [← LinearEquiv.symm_apply_eq, Subtype.ext_iff, coe_equivFun_symm]
  simp only [coe_dualBasis, cast_ints]
  have basis := E.isLat.isBasis E.e
  exact (eq_sum_inner_smul_dualFamily basis.indep (basis.linearSpan_eq ▸ y.2.1 : (y : F) ∈ _)).symm

/-- PAPER. Construction B.1, operation 5: a point `y ∈ Λ*` is represented by the integers `⟨y, e_i⟩`. -/
theorem ints_spec : E.ints.Bijective ∧ ∀ y i, (E.ints y i : ℝ) = ⟪(y : F), E.e i⟫_ℝ :=
  ⟨E.ints_eq ▸ E.dualBasis.equivFun.bijective, E.cast_ints⟩

omit [FiniteDimensional ℝ F] in
private theorem mem_window (y : dual E.Λ) : y ∈ E.window ↔ E.ints y ∈ Regev.window s.modulus fun i => x.c i := by
  simp only [window, Regev.window, Set.mem_ofPred_eq, cast_ints, inner_sub_left, E.center]

omit [FiniteDimensional ℝ F] in
/-- PAPER. Construction B.1, operation 5: what the circuit computes from `j` represents the `y ∈ 𝒬` with
`⟨y, e_i⟩ ≡ j_i`. -/
theorem ints_eq_repQ_iff (j : Words s.m s.log) (y : dual E.Λ) :
    E.ints y = rep s.modulus x.c j ↔ y ∈ E.window ∧ residueOf s.modulus (E.ints y) = j := by
  rw [mem_window, ← rep_red_eq_iff, rep_cast]
  exact ⟨fun e => by simp [e, red_rep], fun ⟨a, b⟩ => b ▸ a.symm⟩

/-- PAPER. Construction B.1: `𝒬` is a complete set of representatives of `Λ*/MΛ*`. -/
theorem existsUnique_window (y : dual E.Λ) : ∃! q, q ∈ E.window ∧ ∃ u, y - q = s.modulus • u := by
  have congruent (q : dual E.Λ) :
      (∃ u, y - q = s.modulus • u) ↔ residueOf s.modulus (E.ints q) = residueOf s.modulus (E.ints y) := by
    rw [eq_comm (b := residueOf _ _), red_eq_iff, ints_eq, E.dualBasis.equivFun.surjective.exists]
    simp only [← map_nsmul, ← map_add, E.dualBasis.equivFun.injective.eq_iff, sub_eq_iff_eq_add']
  simp only [congruent, ← ints_eq_repQ_iff]
  exact E.ints_spec.1.existsUnique _

/-! ## The quantities of Proposition B.2 -/

theorem law_eq : E.law = x.step.law := by
  have indep := (E.isLat.isBasis E.e).indep
  have basis := (E.isLat.isBasis E.e).dual
  have law := basis.coordLaw_eq_formLaw 1 fun i => ⟪E.c, E.e i⟫_ℝ
  rw [← eq_sum_inner_smul_dualFamily indep ((E.isLat.isBasis E.e).linearSpan_eq ▸ E.mem), gramWidth,
    gram_dualFamily indep] at law
  rw [Lattice.law, ← basis.map_coordLaw one_pos, PMF.map_comp, ints_eq,
    show E.dualBasis.equivFun ∘ basis.point = id from funext basis.point.symm_apply_apply, PMF.map_id]
  simpa [Step.law, E.gramR_eq, E.center, dualLaw] using law

theorem mass_eq : E.mass = x.step.mass := by
  rw [mass, Step.mass, gaussianMass_diff_zero E.isLat one_pos, (E.isLat.isBasis E.e).gaussianMass_eq_formMass,
    E.gramR_eq]
  simp [gramWidth]

/-- `δ_𝒞`, if `K t` is the distribution of the output on the coset `t`. -/
theorem tsum_eq_miss (K : s.Kernel) : ∑' z : E.fine, (1 - s.success K (E.coords z)) * gaussianWeight (1 / 2) z.1 /
    gaussianMass (1 / 2) (E.fine : Set F) = x.step.miss K := by
  simp only [Step.miss, Regev.miss, mul_div_assoc, ← E.real_fineLaw, coords_eq]
  exact E.fineBasis.equivFun.toEquiv.tsum_eq fun k => (1 - s.success K k) * (fineLaw _ x.step.gramR).real k

end Lattice

end QL.Regev.StepInput

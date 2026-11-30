/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Sis.SSTX09
import QL.P02.Q.Draw
import QL.P02.Q.Step
public import QL.Prob.Measure.DensityMod
import QL.P02.Q.Theta
import QL.Cited.Reg09.Classical.Boot
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Flag.Basic
import QL.Gauss.Int.Floor
public import QL.Prob.Pmf.Bdd
import QL.Gauss.Int.Circle
public import PaperDetails.Common.Mixtures

/-! # [SSTX09] Lemma 4.2: from Gaussian errors to errors on a fine grid -/

public section

namespace QL.SSTX09

open Common P02 Euclid Real MeasureTheory Module

/-! ## The discrete Gaussian on a fine lattice and `ν_s - (ν_s mod L)` -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ} (g : Basis (Fin k) ℝ F) {s δ : ℝ}

/-- The coefficients of `x - (x mod L)`. -/
private noncomputable def corner (x : F) : Coefficients k := fun j => ⌊g.repr x j⌋

private theorem norm_sub_corner_le (x : F) : ‖x - latticePoint g (corner g x)‖ ≤ ∑ j, ‖g j‖ := by
  simpa [ZSpan.fract_apply, ZSpan.floor, latticePoint_apply, corner] using ZSpan.norm_fract_le g x

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace F] [BorelSpace F] in
/-- [SSTX09] Lemma 2.2 ([MR07, Lemma 2.10]). -/
theorem pr_xLaw_long_le {b : Fin k → F} {X n} (hb : IsBasis b X) (rank : k ≤ n) (hs : 0 < s) :
    (pointGaussian b s).prob {y | s * √n < ‖latticePoint b y‖} ≤ 2⁻¹ ^ n :=
  calc _ ≤ (pointGaussian b s).prob {y | 1 * √n * s ≤ ‖latticePoint b y‖} :=
    PMF.pr_mono _ fun y long => le_of_eq_of_le (by ring) long.le
    _ ≤ tailFn 1 ^ n := hb.pr_xLaw_tail hs rank (by linarith [inv_sqrt_two_pi_lt])
    _ ≤ _ := tailFn_one_pow_le n

@[fun_prop] private theorem measurable_corner : Measurable (corner g) :=
  .of_eval fun j => (g.coord j).continuous_of_finiteDimensional.measurable.floor

/-- The law of `ν_s - (ν_s mod L)`. -/
private noncomputable def cornerLaw (s : ℝ) : PMF (Coefficients k) := ((gaussianMeasure F s).map (corner g)).toPMF

variable {g} in
/-- The estimate in the proof of [Reg09, Lemma 3.2]. -/
private theorem tv_cornerLaw_le (hs : 0 < s) (diam : ∑ j, ‖g j‖ ≤ δ * s) (hk : 1 ≤ k) :
    (pointGaussian g s).totalVariation (cornerLaw g s) ≤ 2⁻¹ ^ k + π * (2 * √k * δ + δ ^ 2) := by
  have basis : IsBasis g (spannedLattice g) := isBasis_spannedLattice g.linearIndependent
  have shift (c y) : corner g (latticePoint g c + y) = c + corner g y := by
    funext j
    simp [corner, latticePoint_apply, Finsupp.single_apply]
  have near (x) : ‖latticePoint g (corner g x) - x‖ ≤ δ * s :=
    (norm_sub_rev _ x).trans_le ((norm_sub_corner_le g x).trans diam)
  have close := Reg09.tv_round_le basis.isLat (by simp [basis.latticeRank_eq,
    finrank_eq_card_basis g]) basis.latticePoint_mem
    hs (basis.xLaw_real hs) (measurable_corner g) shift near (μ := cornerLaw g s) (Measure.toPMF_toMeasure _)
    (t := s * √k) (by positivity)
  have error : π * (2 * (δ * s) * (s * √k) + (δ * s) ^ 2) / s ^ 2 = π * (2 * √k * δ + δ ^ 2) := by field_simp
  linarith [pr_xLaw_long_le basis le_rfl hs]

end

/-! ## Rounding to `M⁻¹ ℤ^d` -/

variable {d k l M : ℕ} {s δ : ℝ} {B : List (QVec d)}

/-- `⌊M x⌋` -/
private noncomputable def cellOf (M : ℕ) (x : P02.Vec (Fin d)) : Fin d → ℤ := fun i => ⌊M * x i⌋

@[fun_prop] private theorem measurable_cellOf : Measurable (cellOf (d := d) M) :=
  .of_eval fun i => Measurable.floor (by fun_prop)

private theorem map_cellOf : (gaussianMeasure _ s).map (cellOf M) = (iid (floorLaw (M * s) 0) d).toMeasure := by
  rw [toMeasure_pi_floorLaw_mul (fun _ => M) fun _ => s, gaussianMeasure_eq_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [zero_add]
  rfl

/-- A point that is moved by at most `δ s` changes its cell only if it is close to the boundary of the cell. -/
private theorem real_cellOf_ne_le (hM : 0 < M) (hs : 0 < s) (hδ : 0 ≤ δ) {f : P02.Vec (Fin d) → P02.Vec (Fin d)}
    (near : ∀ x, ‖x - f x‖ ≤ δ * s) :
    (gaussianMeasure _ s).real {x | cellOf M (f x) ≠ cellOf M x} ≤ d * ((M * s + 1) * (2 * δ)) := by
  have M_pos : (0 : ℝ) < M := mod_cast hM
  have density (i) : DensityMod (gaussianMeasure (P02.Vec (Fin d)) s) (fun x => (M * x i : ℝ)) (1 + 1 / (s * M)) := by
    simpa [EuclideanSpace.inner_single_left] using
      densityMod_inner (s := s) (v := EuclideanSpace.single i (M : ℝ)) (by simpa using mul_pos hs M_pos)
  have moved (x i) : |M * f x i - M * x i| ≤ M * (δ * s) := by
    grw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos M_pos, ← PiLp.sub_apply, ← norm_eq_abs, PiLp.norm_apply_le, near]
  refine (DensityMod.real_floor_ne_le density (by positivity) (bad := ∅) fun x _ => moved x).trans_eq ?_
  rw [measureReal_empty, zero_add, Fintype.card_fin]
  field_simp

/-- `Δ(D₁, D₂) ≤ Δ(D₂, D₃) + Δ(D₃, D₁)` -/
private theorem tv_cellOf_le (g : Basis (Fin k) ℝ (P02.Vec (Fin d))) (hd : 1 ≤ d) (hM : 0 < M) (hs : 0 < s)
    (hs' : s ≤ 1) (hδ : 0 ≤ δ) (diam : ∑ j, ‖g j‖ ≤ δ * s) (small : 20 * M * d ^ 2 * δ ≤ 2⁻¹ ^ d) :
    ((pointGaussian g s).map fun y => cellOf M (latticePoint g y)).totalVariation (iid (floorLaw (M * s) 0) d) ≤
      2 * 2⁻¹ ^ d := by
  obtain rfl : k = d := by simpa using (finrank_eq_card_basis g).symm
  have rounding :
      ((cornerLaw g s).map fun y => cellOf M (latticePoint g y)).totalVariation (iid (floorLaw (M * s) 0) k) ≤
      (gaussianMeasure _ s).real {x | cellOf M (latticePoint g (corner g x)) ≠ cellOf M x} := by
    rw [← PMF.tv_toMeasure, ← map_cellOf, ← PMF.toMeasure_map _ _ .of_discrete, cornerLaw, Measure.toPMF_toMeasure,
      Measure.map_map .of_discrete (measurable_corner g)]
    exact Measure.tv_map_map_le _ (Measurable.of_discrete.comp (measurable_corner g)) measurable_cellOf
  have k_ge : (1 : ℝ) ≤ k := mod_cast hd
  have M_ge : (1 : ℝ) ≤ M := mod_cast hM
  have δ_le : δ ≤ 1 :=
    calc δ = 1 * 1 * 1 ^ 2 * δ := by ring
      _ ≤ 20 * M * k ^ 2 * δ := by gcongr; norm_num
      _ ≤ 1 := small.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have density : π * (2 * √k * δ + δ ^ 2) ≤ 10 * M * k ^ 2 * δ :=
    calc π * (2 * √k * δ + δ ^ 2) = π * 1 * ((2 * √k + 1 * δ) * 1) * δ := by ring
      _ ≤ 10 / 3 * M * ((2 * k + k * 1) * k) * δ := by
          gcongr
          exacts [pi_lt_d2.le.trans (by norm_num), sqrt_natCast_le k]
      _ = _ := by ring
  have boundary : k * ((M * s + 1) * (2 * δ)) ≤ 10 * M * k ^ 2 * δ :=
    calc k * ((M * s + 1) * (2 * δ)) = k * 1 * ((M * s + 1) * (2 * δ)) := by ring
      _ ≤ k * k * ((M * 1 + 4 * M) * (2 * δ)) := by gcongr; linarith
      _ = _ := by ring
  have discrete := (PMF.tv_map_le _ _ fun y => cellOf M (latticePoint g y)).trans (tv_cornerLaw_le hs diam hd)
  have continuous := rounding.trans (real_cellOf_ne_le hM hs hδ fun x => (norm_sub_corner_le g x).trans diam)
  linarith [PMF.tv_triangle ((pointGaussian g s).map fun y => cellOf M (latticePoint g y))
    ((cornerLaw g s).map fun y => cellOf M (latticePoint g y)) (iid (floorLaw (M * s) 0) k)]

/-! ## Definition 4.1 and Lemma 4.2 -/

section
variable (𝒜 : QVec d → PMF (QVec d)) (L : Submodule ℤ (P02.Vec (Fin d)))

/-- The probability that `𝒜` finds `b` on `b + e`, for the worst `b ∈ L`. -/
@[expose] noncomputable def worst (e : QVec d) : ℝ := ⨅ b : {b : QVec d // toSpace b ∈ L}, (𝒜 (b + e)).real b

/-- [SSTX09] Definition 4.1: the probability with which `𝒜` solves `CVP_χ` for `L`. -/
@[expose] noncomputable def cvpSuccess (χ : PMF (QVec d)) : ℝ := χ.expectation (worst 𝒜 L)

variable {𝒜 L} {b e : QVec d}

theorem worst_le (hb : toSpace b ∈ L) : worst 𝒜 L e ≤ (𝒜 (b + e)).real b :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => PMF.real_nonneg ..⟩ (⟨b, hb⟩ : {b // toSpace b ∈ L})

theorem le_worst {x : ℝ} (h : ∀ b, toSpace b ∈ L → x ≤ (𝒜 (b + e)).real b) : x ≤ worst 𝒜 L e :=
  have : Nonempty {b : QVec d // toSpace b ∈ L} := ⟨⟨0, by simp⟩⟩
  le_ciInf fun b => h b b.2

theorem worst_mem (e : QVec d) : worst 𝒜 L e ∈ Set.Icc 0 1 :=
  ⟨le_worst fun _ _ => PMF.real_nonneg .., (worst_le (b := 0) (by simp)).trans (PMF.real_le_one ..)⟩

@[fun_prop] theorem bdd_worst : PMF.Bdd (worst 𝒜 L) := .of_mem_Icc worst_mem

end

/-- `D₁ = M⁻¹ ⌊M ν_s⌋` -/
@[expose] noncomputable def roundedGauss (d M : ℕ) (s : ℝ) : PMF (QVec d) :=
  (iid (floorLaw (M * s) 0) d).map fun z i => z i / M

private theorem roundDown_add (hM : 0 < M) {b : QVec d} (integral : ∀ i, ∃ z : ℤ, M * b i = z) (e : QVec d) :
    roundDown M (b + e) = b + roundDown M e := by
  funext i
  obtain ⟨z, hz⟩ := integral i
  simp only [roundDown, Pi.add_apply, mul_add, hz, Int.floor_intCast_add, Int.cast_add, add_div]
  rw [← hz, mul_div_cancel_left₀ _ (by positivity)]

/-- `Δ(D₁, D₂) = 2^(-Ω(n))` for `D₂ = M⁻¹ ⌊M D_(L/R,s)⌋`, `L = X^*` and `R = 2^l`. -/
private theorem tv_roundDown_le (hB : Indep B) (full : B.length = d) (hd : 1 ≤ d) (hM : 0 < M) (hs : 0 < s)
    (hs' : s ≤ 1) (fine : 20 * M * d ^ 2 * 2 ^ d * ∑ j, ‖dualFamily (fam B) j‖ ≤ 2 ^ l * s) :
    ((gridGaussian (fam B) l s).map fun y => roundDown M (gptQ B l y)).totalVariation (roundedGauss d M s) ≤
      2 * 2⁻¹ ^ d := by
  have R_pos : (0 : ℝ) < 2 ^ l := by positivity
  have grid := (hB.isBasis.dual.smul (inv_ne_zero R_pos.ne')).indep
  obtain ⟨g, hg⟩ : ∃ g : Basis _ ℝ _, ⇑g = fun j => (2 ^ l : ℝ)⁻¹ • dualFamily (fam B) j :=
    ⟨.mk grid (grid.span_eq_top_of_card_eq_finrank' (by simp [full])).ge, Basis.coe_mk ..⟩
  have diam : ∑ j, ‖g j‖ ≤ (20 * M * d ^ 2 * 2 ^ d : ℝ)⁻¹ * s := by
    simp only [hg, norm_smul, ← Finset.mul_sum, norm_inv, norm_of_nonneg R_pos.le]
    rwa [inv_mul_le_iff₀ R_pos, mul_left_comm, le_inv_mul_iff₀ (by positivity)]
  have close := tv_cellOf_le g hd hM hs hs' (by positivity) diam (le_of_eq (by rw [inv_pow]; field_simp))
  have rounded (y) : roundDown M (gptQ B l y) = fun i => (cellOf M (latticePoint g y) i / M : ℚ) := by
    funext i
    rw [hg, latPoint_smul, ← gpt_eq, ← vecR_gptQ hB, roundDown, cellOf, ← Rat.floor_cast (α := ℝ)]
    simp
  refine le_trans (le_of_eq ?_) ((PMF.tv_map_le _ _ fun (z : Fin d → ℤ) i => (z i / M : ℚ)).trans close)
  same_draws [rounded, ← xLaw_grid, ← hg]

/-- [SSTX09] Lemma 4.2, for `L = X^*` and `R = 2^l`: the target is rounded and handed to `𝒜`. -/
theorem cvpSuccess_sub_le (𝒜 : QVec d → PMF (QVec d)) (hB : Indep B) (full : B.length = d) (hd : 1 ≤ d) (hM : 0 < M)
    (hs : 0 < s) (hs' : s ≤ 1) (integral : ∀ b : QVec d, toSpace b ∈ Euclid.dual (latL B) → ∀ i, ∃ z : ℤ, M * b i = z)
    (fine : 20 * M * d ^ 2 * 2 ^ d * ∑ j, ‖dualFamily (fam B) j‖ ≤ 2 ^ l * s) :
    cvpSuccess 𝒜 (Euclid.dual (latL B)) (roundedGauss d M s) - 2 * 2⁻¹ ^ d ≤
      cvpSuccess (𝒜 ∘ roundDown M) (Euclid.dual (latL B)) ((gridGaussian (fam B) l s).map (gptQ B l)) := by
  have on_grid : cvpSuccess (𝒜 ∘ roundDown M) (Euclid.dual (latL B)) ((gridGaussian (fam B) l s).map (gptQ B l)) =
      cvpSuccess 𝒜 (Euclid.dual (latL B)) ((gridGaussian (fam B) l s).map fun y => roundDown M (gptQ B l y)) := by
    simp only [cvpSuccess, PMF.ex_map_eq]
    refine congrArg _ (funext fun y => iInf_congr fun b => ?_)
    rw [Function.comp, roundDown_add hM (integral _ b.2)]
  have close := (PMF.abs_ex_sub_le_tv _ _ (worst_mem (𝒜 := 𝒜) (L := Euclid.dual (latL B)))).trans
    (tv_roundDown_le hB full hd hM hs hs' fine)
  rw [on_grid, cvpSuccess, cvpSuccess]
  linarith [(abs_le.1 close).1]

end QL.SSTX09

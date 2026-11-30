/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.Reg09.Classical.Boot
public import QL.Cited.Reg09.States.Line
import QL.Quantum.Built.Prepare.Regev.Circuit
import QL.Algo.Lattice.Basis.Babai
import QL.Algo.Lattice.Basis.Poly
import QL.Quantum.Built.Prepare.Regev.Window
import QL.LinAlg.Matrix.Denominator
import QL.Quantum.Stages.Rules.Forms
public import QL.Cited.Reg09.Classical.Basic
import QL.Algo.Lattice.Rat.Sizes
import QL.Quantum.Listing.Trusted.Block
import QL.Lattice.Gauss.Law.Basic
import QL.Gauss.Int.Law
import QL.Lattice.Euclid.Minkowski
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Matrix.Inverse

/-! # Reg09, Lemma 3.12 -/

public section

namespace QL.Reg09

open Common Crypto Crypto.Quantum Matrix Real Ket Regev Euclid

variable {n k β : ℕ} {A B : RatMatrix n n} {w : ℚ} {r : ℝ}

/-! ## The circuit -/

/-- What the circuit leaves behind. -/
abbrev Junk (n β : ℕ) : Type := Rest n β Spare

/-- `𝐲 = 𝐱 mod 𝒫(L)`, for the basis that the LLL algorithm computes. -/
@[expose] noncomputable def rest (B : RatMatrix n n) (x : Coef n) : Coef n := latCoef 1 (modCell (lllOf B) (point 1 x))

private theorem reduceBy_lllOf {J : Type} (z : Lines n β J) :
    reduceBy (lllOf B) w z = (z, residueOf _ (rest B (z.val w))) := rfl

/-- The state of `gaussCircuit`, the measurement deferred; coefficients with respect to `A`. -/
@[expose] noncomputable def gaussState (β : ℕ) (A B : RatMatrix n n) (w : ℚ) : Words n (coefBits n β) × Junk n β → ℂ :=
  funMatrix (takeOff A w) *ᵥ funMatrix (reduceBy (lllOf B) w) *ᵥ tensorOfFamily fun _ => line n β (2 * β + n + 5) w

theorem mat_gaussCircuit (A B : RatMatrix n n) (w : ℚ) :
    (gaussCircuit (lineCircuit n β (lineSum n β w)) A (lllOf B) w).mat = replicateCol Unit (gaussState β A B w) := by
  simp only [gaussCircuit, gaussState, ↓Staged.mat_seq_clean, Staged.mat_seq, Staged.mat_tidy, Staged.mat_writes,
    Staged.mat_each, mat_lineCircuit, Staged.mat_map, replicateCol_mulVec, Matrix.mul_assoc]
  congr 2
  ext
  simp [piKron, tensorOfFamily_apply, mul_apply, funMatrix_apply]

/-- The hypotheses of Lemma 3.12 (for `k = 0`). -/
structure Wide (k : ℕ) (A B : RatMatrix n n) (w : ℚ) : Prop where
  pos : 1 ≤ n
  outer : HasIndependentColumns A
  basis : HasIndependentColumns B
  le : latticeOf B ≤ latticeOf A
  integral : latticeOf B ≤ latticeOf (1 : RatMatrix n n)
  lt : 2 ^ (2 * n + k) * successiveMinimum (latticeOf B) n < √w

/-- `β` bits hold the data that are computed from the input. -/
@[expose] def Fits (β : ℕ) (A B : RatMatrix n n) (w : ℚ) : Prop := leafCount (w, lllOf B, A⁻¹) ≤ β

/-- The distance in Lemma 3.12. -/
@[expose] noncomputable def stateErr (n k : ℕ) : ℝ := 3 / 2 ^ n + 15 * n / √2 ^ (n + k)

/-! ## The distributions -/

theorem isBasis_one : HasIndependentColumns (1 : RatMatrix n n) := isBasis_iff_injective.2 fun _ _ e => by simpa using e

theorem point_one_sub (x y : Coef n) : point 1 (x - y) = point 1 x - point 1 y := by ext; simp [point]

/-- The tensor product of the states (14) is close to the state (15). -/
private theorem tv_pi_lineLaw_le (hr : 0 < r) :
    (PMF.pi fun _ : Fin n => lineLaw n r).totalVariation (gauss 1 r) ≤ 1 / 4 ^ n := by
  classical
  have product : gauss 1 r = PMF.pi fun _ : Fin n => integerGaussian r := by
    rw [← integerGaussianAt_zero, integerGaussianAt_eq hr, ← (gaussianLaw_sum fun _ => gaussSummable_int hr 0).2.2]
    exact congrArg gaussianLaw (funext fun a => by rw [norm_pt_two_sq]; simp [point, dotProduct, Finset.sum_div, sq])
  have pos := pr_window_pos (n := n) hr
  have given : (PMF.pi fun _ : Fin n => lineLaw n r) =
      (gauss 1 r).given (Set.univ.pi fun _ => {x | |(x : ℝ)| ≤ √n * r}) := PMF.ext_real fun a => by
    refine mul_left_cancel₀ (a := (gauss 1 r).prob _) ?_ (.trans ?_ PMF.pr_mul_real_given.symm)
    · rw [product, PMF.pr_pi_univ_pi]
      exact (Finset.prod_pos fun _ _ => pos).ne'
    · simp only [product, PMF.pr_pi_univ_pi, PMF.real_pi, ← Finset.prod_mul_distrib, lineLaw, PMF.pr_mul_real_given,
        Finset.prod_ite_zero]
      simp
  rw [given]
  refine (PMF.tv_given ..).trans ((PMF.pr_mono _ fun a ha => ?_).trans (pr_gauss_tail isBasis_one hr))
  obtain ⟨i, hi⟩ : ∃ i, √n * r < |(a i : ℝ)| := by simpa using ha
  exact hi.trans_le (by simpa [point] using PiLp.norm_apply_le (toSpace (point 1 a)) i)

section Shift
variable (h : HasIndependentColumns B) (hn : 1 ≤ n) (lt : 2 ^ (2 * n + k) * successiveMinimum (latticeOf B) n < r)
  {y : EuclideanSpace ℝ (Fin n)}
include h hn lt

private theorem width_pos : 0 < r := lt.trans' (mul_pos (by positivity) (h.lam_pos hn le_rfl))

/-- The denominators, by the Poisson summation formula. -/
private theorem rhoCoset_le_mul :
    rhoCoset r (latticeOf B) y ≤ (1 + 2 / 4 ^ n) * gaussianMass r (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) := by
  have hL := isLat_latP B
  have hr := width_pos h hn lt
  have rank : √n ≤ 2 ^ (2 * n + k) :=
    (sqrt_natCast_le n).trans (n.cast_le_two_pow.trans (pow_le_pow_right₀ one_le_two (by omega)))
  have dual : 1 ≤ successiveMinimum (latticeOf B) n * successiveMinimum (latticeOf (dualB B)) 1 := by
    rw [dualB, h.lat_inv_transpose]
    exact one_le_lam_mul_lam_dual hL h.rk_latP.ge (hn.trans h.rk_latP.ge) (by rw [h.rk_latP]; omega)
  have smooth : flatness (latticeOf B) r ≤ 2 / 4 ^ n := flat_le_of_lam h hn hr <|
    calc √n ≤ 2 ^ (2 * n + k) * (successiveMinimum (latticeOf B) n * successiveMinimum (latticeOf (dualB B)) 1) :=
          rank.trans (le_mul_of_one_le_right (by positivity) dual)
      _ < _ := by
        rw [← mul_assoc]
        gcongr
        exact (isBasis_dualB h).lam_pos le_rfl hn
  refine (rhoCoset_mem_Icc hL hr smooth (h.span_latP_eq_top.ge trivial)).2.trans ?_
  gcongr
  exact (rhoSet_mul_le hL hr le_rfl).1

variable (hy : ‖y‖ ≤ n * (2 ^ n * successiveMinimum (latticeOf B) n))
include hy

/-- The numerators, by Claim 2.1. -/
private theorem mul_gaussianWeight_le_gaussianWeight_add {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ √n * r) :
    (1 - 12 * n ^ 2 / 2 ^ (n + k)) * QL.gaussianWeight r x ≤ QL.gaussianWeight r (x + y) := by
  have hr := width_pos h hn lt
  have root_le : √n ≤ n := sqrt_natCast_le n
  obtain ⟨l, hl⟩ : ∃ l, l = n * (2 ^ n * successiveMinimum (latticeOf B) n) := ⟨_, rfl⟩
  have short : l / r ≤ n / 2 ^ (n + k) := by
    rw [hl, div_le_div_iff₀ hr (by positivity), mul_assoc, mul_right_comm, ← pow_add]
    gcongr
    exact le_of_eq_of_le (by congr 2; omega) lt.le
  have nonneg : 0 ≤ l / r := div_nonneg ((norm_nonneg y).trans (hl ▸ hy)) hr.le
  refine le_trans ?_ (mul_gaussianWeight_le hr hx (l := l) (by simpa [hl] using hy))
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) (gaussianWeight_pos ..).le
  calc _ = π * ((2 * √n + l / r) * (l / r)) := by field_simp
    _ ≤ 4 * ((2 * n + n) * (n / 2 ^ (n + k))) := by
        gcongr
        exacts [pi_le_four, short.trans (div_le_self n.cast_nonneg (one_le_pow₀ one_le_two))]
    _ = _ := by ring

/-- The state after the measurement and the subtraction is close to the state (13). -/
private theorem tv_shifted_le {κ : PMF (Coef n)} {c : ℝ}
    (hκ : ∀ a, κ.real a = c * QL.gaussianWeight r (toSpace (point B a) + y)) :
    (gauss B r).totalVariation κ ≤ 3 / 4 ^ n + 12 * n ^ 2 / 2 ^ (n + k) := by
  have hL := isLat_latP B
  have hr := width_pos h hn lt
  have coset := rhoCoset_pos hL hr y
  have normed : c * rhoCoset r (latticeOf B) y = 1 := by
    rw [← κ.hasSum_real.tsum_eq, tsum_congr hκ, tsum_mul_left, rhoCoset, ←
      (h.isBasis).toBasis.equivFun.symm.toEquiv.tsum_eq]
    simp only [LinearEquiv.coe_toEquiv, h.coe_basis_symm]
    rfl
  have amplitude (a) (ha : ‖toSpace (point B a)‖ ≤ √n * r) :
      (1 - 12 * n ^ 2 / 2 ^ (n + k)) * (gauss B r).real a ≤ (1 + 2 / 4 ^ n) * κ.real a := by
    rw [real_gauss h hr, hκ, eq_div_of_mul_eq coset.ne' normed, one_div_mul_eq_div, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (gaussianMass_pos hL hr) coset, mul_right_comm (1 + _), mul_comm (_ * gaussianMass ..)]
    exact mul_le_mul (mul_gaussianWeight_le_gaussianWeight_add h hn lt hy ha) (rhoCoset_le_mul h hn lt) coset.le
      (gaussianWeight_pos ..).le
  refine (PMF.tv_le_add_pr_of_mul_le (A := {a | √n * r < ‖toSpace (point B a)‖}) (by positivity)
    (by positivity)
    fun a ha => amplitude a (not_lt.1 ha)).trans ?_
  grw [pr_gauss_tail h hr]
  exact le_of_eq (by ring)

end Shift

/-- The errors add up. -/
private theorem errors_le (hn : 1 ≤ n) (large : 2 ^ (2 * n + k) < √w) (hβ : w < 2 ^ β) :
    n * (lineBits n β * (16 / 2 ^ (2 * β + n + 5))) + √(2 * (n * (78 * n / ⌊w⌋₊.sqrt) + 1 / 4 ^ n +
      (3 / 4 ^ n + 12 * n ^ 2 / 2 ^ (n + k)))) ≤ stateErr n k := by
  have square : (2 ^ (2 * n + k)) ^ 2 < w := by
    rw [lt_sqrt (by positivity)] at large
    exact_mod_cast large
  have bits : 2 * (2 * n + k) < β := by
    rw [← pow_lt_pow_iff_right₀ (one_lt_two (α := ℚ)), pow_mul']
    exact square.trans hβ
  have floor : (2 : ℝ) ^ (n + k) ≤ ⌊w⌋₊.sqrt := mod_cast (Nat.pow_le_pow_right two_pos (by omega)).trans
    (Nat.le_sqrt'.2 (Nat.le_floor (mod_cast square.le)))
  have root : √2 ^ (n + k) ≤ 2 ^ (n + k) := sqrt_two_pow_le le_rfl
  have rotations : (lineBits n β * (16 / 2 ^ (2 * β + n + 5)) : ℝ) ≤ 1 / √2 ^ (n + k) := by
    have : (lineBits n β : ℝ) ≤ 2 ^ (β + n + 1) := mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ 2 ^ (β + n + 1) * (16 / 2 ^ (β + n + 1 + 4 + (n + k)) : ℝ) := by
          gcongr ?_ * (_ / 2 ^ ?_)
          exacts [one_le_two, by omega]
      _ = 1 / 2 ^ (n + k) := by
        rw [pow_add _ _ (n + k), pow_add _ _ 4]
        field_simp
        norm_num
      _ ≤ _ := by gcongr
  have laws : 2 * (n * (78 * n / ⌊w⌋₊.sqrt) + 1 / 4 ^ n + (3 / 4 ^ n + 12 * n ^ 2 / 2 ^ (n + k))) ≤
      (3 / 2 ^ n) ^ 2 + (14 * n / √2 ^ (n + k)) ^ 2 := by
    rw [div_pow, div_pow, pow_right_comm, pow_right_comm _ (n + k), sq_sqrt zero_le_two,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    grw [← floor]
    have : (0 : ℝ) ≤ n ^ 2 / 2 ^ (n + k) := by positivity
    have : (0 : ℝ) ≤ 1 / 4 ^ n := by positivity
    ring_nf at *
    linarith
  rw [stateErr]
  grw [rotations, laws, Crypto.sqrt_add_le, sqrt_sq (by positivity), sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

variable (h : Wide k A B w)
include h

private theorem Wide.reduced : HasIndependentColumns (lllOf B) := h.basis.isBasis_lllOf

private theorem Wide.lat_reduced : latticeOf (lllOf B) = latticeOf B := h.basis.latP_lllOf

/-- `𝐱 - 𝐲` is a point of the lattice. -/
private theorem Wide.sub_mem (x : RatVector n) : toSpace (x - modCell (lllOf B) x) ∈ latticeOf B :=
  sub_modCell h.reduced x ▸ h.lat_reduced.le (point_mem _ _)

private theorem Wide.point_rest (x : Coef n) : point 1 (rest B x) = modCell (lllOf B) (point 1 x) :=
  point_latCoef isBasis_one <| by
    simpa [map_sub toSpace] using Submodule.sub_mem _ (point_mem 1 x) (h.integral (h.sub_mem (point 1 x)))

private theorem Wide.point_sub_mem (x : Coef n) : toSpace (point 1 (x - rest B x)) ∈ latticeOf B := by
  rw [point_one_sub, h.point_rest]
  exact h.sub_mem _

theorem Wide.two_pow_lt : 2 ^ (2 * n + k) < √w := by
  have integral : LinearMap.BilinForm.IsIntegralOn (innerₗ _) (latticeOf (1 : RatMatrix n n)) := fun x hx y hy => by
    obtain ⟨a, rfl⟩ := mem_latP_iff.1 hx
    obtain ⟨b, rfl⟩ := mem_latP_iff.1 hy
    exact ⟨b ⬝ᵥ a, by simp [PiLp.inner_apply, dotProduct]⟩
  exact h.lt.trans_le' (le_mul_of_one_le_right (by positivity)
    ((integral.mono h.integral).one_le_lam (isLat_latP B) h.pos h.basis.rk_latP.ge))

/-- The pairs `(𝐱 - 𝐲, 𝐲)` in the state (15). -/
private theorem Wide.tv_split_le :
    ((gauss 1 √w).map fun x => (latCoef B (point 1 (x - rest B x)), rest B x)).totalVariation
      (((gauss 1 √w).map (rest B)).bind fun y => (gauss B √w).map (·, y)) ≤ 3 / 4 ^ n + 12 * n ^ 2 / 2 ^ (n + k) := by
  have hr : 0 < √w := h.two_pow_lt.trans' (by positivity)
  rw [← PMF.bind_pure_comp, Function.comp_def,
    ← PMF.bind_given _ (rest B) fun y x => .pure (latCoef B (point 1 (x - y)), y)]
  refine PMF.tv_bind_le_of_forall fun y hy => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have pos := (PMF.pr_pos (A := {x | rest B x = rest B x₀}) _ ⟨x₀, rfl, hx₀⟩).ne'
  rw [show (fun x => PMF.pure (latCoef B (point 1 (x - rest B x₀)), rest B x₀)) =
      PMF.pure ∘ (·, rest B x₀) ∘ fun x => latCoef B (point 1 (x - rest B x₀)) from rfl, PMF.bind_pure_comp,
        ← PMF.map_comp]
  refine (PMF.tv_map_le ..).trans ((PMF.tv_comm ..).trans_le (tv_shifted_le h.basis h.pos h.lt
    (h.point_rest x₀ ▸ norm_modCell_le h.basis _)
      (c := (gaussianMass √w (latticeOf (1 : RatMatrix n n) : Set (EuclideanSpace ℝ (Fin n))))⁻¹ /
      (gauss 1 √w).prob {x | rest B x = rest B x₀}) fun a => ?_))
  obtain ⟨x, hx⟩ : ∃ x, point 1 x = point B a + point 1 (rest B x₀) :=
    ⟨_, point_latCoef isBasis_one (map_add toSpace .. ▸ add_mem (h.integral (point_mem B a)) (point_mem 1 _))⟩
  have same : rest B x = rest B x₀ := by
    rw [rest, hx, ← point_latCoef h.reduced (h.lat_reduced.ge (point_mem B a)), modCell_add h.reduced, h.point_rest,
      modCell_modCell h.reduced, rest]
  have only : ((gauss 1 √w).given {x | rest B x = rest B x₀}).prob {x' | latCoef B (point 1 (x' - rest B x₀)) = a} =
      ((gauss 1 √w).given {x | rest B x = rest B x₀}).prob {x} := PMF.pr_congr_support fun x' hx' => by
    have lattice := point_latCoef h.basis (PMF.mem_of_given pos hx' ▸ h.point_sub_mem x')
    refine ⟨fun e => point_injective isBasis_one ?_, fun e => ?_⟩
    · rw [hx, ← e, lattice, point_one_sub, sub_add_cancel]
    · rw [Set.mem_ofPred_eq, e, point_one_sub, hx, add_sub_cancel_right, latCoef_point h.basis]
  rw [PMF.real_map, only, PMF.pr_singleton, div_mul_eq_mul_div, eq_div_iff pos, mul_comm, PMF.pr_mul_real_given,
    ite_eq_left (show x ∈ {x | rest B x = rest B x₀} from same), real_gauss isBasis_one hr, hx, map_add toSpace,
      inv_mul_eq_div]

/-! ## The registers -/

omit h in
theorem abs_mulVec_lt {T : RatMatrix n n} (hT : leafCount T ≤ β) {v : RatVector n} {c : ℕ}
    (hv : ∀ j, |v j| ≤ 2 ^ c) (i) :
    |(T *ᵥ v) i| < 2 ^ (c + β + n) :=
  calc _ ≤ ∑ _j : Fin n, (2 ^ β * 2 ^ c : ℚ) := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        gcongr
        exacts [rat_abs_le_of_leafCount ((leafCount_entry_le ..).trans hT), hv j])
    _ = 2 ^ (c + β) * n := by simp [pow_add]; ring
    _ < _ := by
        rw [pow_add _ _ n]
        gcongr
        exact_mod_cast n.lt_two_pow_self

variable (fits : Fits β A B w)
include fits

omit h in
theorem Fits.lt : w < 2 ^ β := (le_abs_self w).trans_lt ((rat_abs_lt_two_pow_leafCount w).trans_le
  (pow_le_pow_right₀ one_le_two (le_trans (Nat.le_add_right ..) fits)))

/-- The sums from which the state (14) is prepared. -/
theorem Wide.isSums {j : ℕ} (hj : 6 + j ≤ n + k) : IsSums n β w (lineSum n β w) (1 / 2 ^ j) := by
  have large := h.two_pow_lt
  rw [lt_sqrt (by positivity)] at large
  have floor : 2 ^ (2 * n + k) ≤ ⌊w⌋₊.sqrt := Nat.le_sqrt'.2 (Nat.le_floor (mod_cast large.le))
  have many : 39 * n * 2 ^ j ≤ ⌊w⌋₊.sqrt :=
    calc _ ≤ 2 ^ 6 * 2 ^ n * 2 ^ j := by gcongr; exacts [by norm_num, n.lt_two_pow_self.le]
      _ = 2 ^ (6 + j + n) := by ring
      _ ≤ _ := (Nat.pow_le_pow_right two_pos (by omega)).trans floor
  obtain ⟨c, pos, close⟩ := isSums_lineSum h.pos (le_trans (by nlinarith [Nat.two_pow_pos j]) many) fits.lt
  refine ⟨c, pos, fun x => (close x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [div_le_div_iff₀ (mod_cast (Nat.two_pow_pos _).trans_le floor) (by positivity), one_mul]
  exact_mod_cast many

private theorem Wide.abs_rest_lt (x : Coef n) (i) : |rest B x i| < 2 ^ (β + n) := by
  have := abs_mulVec_lt (T := lllOf B) (β := β) (c := 0) (le_trans (by simp [leafCount]; omega) fits)
    (fun j => Int.abs_fract.trans_le (Int.fract_lt_one (((lllOf B)⁻¹ *ᵥ point 1 x) j)).le) i
  rw [← modCell, ← h.point_rest, zero_add] at this
  rw [point, one_mulVec] at this
  exact_mod_cast this

private theorem Wide.val_rest (x : Coef n) : Words.val (residueOf (2 ^ lineBits n β) (rest B x)) = rest B x :=
  Words.val_red fun i => by rw [lineBits, pow_succ]; linarith [h.abs_rest_lt fits x i]

private theorem Wide.val_coef (z : Lines n β Spare) {c : Coef n}
    (hc : c = latCoef A (point 1 (z.val w - rest B (z.val w)))) :
    Words.val (residueOf (2 ^ coefBits n β) c) = c := Words.val_red fun i => by
  have := abs_mulVec_lt (T := A⁻¹) (β := β) (c := lineBits n β + 1) (le_trans (by simp [leafCount]; omega) fits)
    (v := point A c) (fun j => by
      have one := abs_lineVal_le (two_mul_reach_lt fits.lt) (z j).1
      have two := h.abs_rest_lt fits (z.val w) j
      rw [hc, point_latCoef h.outer (h.le (h.point_sub_mem _))]
      have : |z.val w j - rest B (z.val w) j| ≤ 2 ^ (lineBits n β + 1) := by
        rw [show (2 : ℤ) ^ lineBits n β = 2 ^ (β + n) * 2 from pow_succ ..] at one
        rw [pow_succ, show (2 : ℤ) ^ lineBits n β = 2 ^ (β + n) * 2 from pow_succ ..]
        exact (abs_sub ..).trans (by rw [Lines.val]; linarith [abs_nonneg (rest B (z.val w) j)])
      rw [point, one_mulVec]
      exact_mod_cast this) i
  rw [point, inv_mulVec_cancel _ h.outer.det_ne_zero.isUnit] at this
  rw [coefBits, show lineBits n β + β + n + 2 = lineBits n β + 1 + β + n + 1 by omega, pow_succ]
  exact mul_lt_mul_of_pos_right (mod_cast this) two_pos

/-- The registers before the subtraction are restored. -/
@[expose] noncomputable def putBack (A : RatMatrix n n) (w : ℚ) (p : Words n (coefBits n β) × Junk n β) :
    Lines n β Spare × Words n (lineBits n β) :=
  (fun i => (.ofNat _ (latCoef 1 (point A p.1.val) i + p.2.1.val i + reach n w).toNat, p.2.2 i), p.2.1)

private theorem Wide.putBack_takeOff (z : Lines n β Spare) :
    putBack A w (takeOff A w (reduceBy (lllOf B) w z)) = reduceBy (lllOf B) w z := by
  simp only [putBack, takeOff, reduceBy_lllOf, h.val_rest fits, h.val_coef fits z rfl,
    point_latCoef h.outer (h.le (h.point_sub_mem _)), latCoef_point isBasis_one]
  simp [Lines.val, lineVal]

/-- Reg09 Lemma 3.12, the state: the outcome `𝐲` of the measurement has the distribution `ν`. -/
theorem Wide.gap_gaussState_le : nsq (gaussState β A B w) = 1 ∧ ∃ ν : PMF (Junk n β),
    Ket.gap id (Prod.map Words.val id) (gaussState β A B w)
    (tensorOfTwo (squareRootState ((gauss B √w).map fun a => latCoef A (point B a))) (squareRootState ν)) ≤
      stateErr n k := by
  have large := h.two_pow_lt
  have hw : 1 ≤ w := mod_cast one_le_sqrt.1 (large.le.trans' (one_le_pow₀ one_le_two))
  obtain ⟨μ, rotations, sums⟩ := exists_line (q := 2 * β + n + 5) h.pos hw fits.lt
  have inj : (takeOff (β := β) (A := Spare) A w ∘ reduceBy (lllOf B) w).Injective := fun z z' e =>
    congrArg Prod.fst ((h.putBack_takeOff fits z).symm.trans ((congrArg _ e).trans (h.putBack_takeOff fits z')))
  have unit : nsq (line n β (2 * β + n + 5) w) = 1 :=
    (nsq_mulVec_of_isometry _ (good_bisection ..).op _).trans (nsq_ket 0)
  have prepared : knorm (gaussState β A B w -
      squareRootState ((PMF.pi fun _ => μ.map (·, 0)).map (takeOff A w ∘ reduceBy (lllOf B) w))) ≤
      n * (lineBits n β * (16 / 2 ^ (2 * β + n + 5))) := by
    rw [← funMatrix_mulVec_root inj, gaussState, mulVec_mulVec, funMatrix_mul, ← Function.comp_def (takeOff A w),
      ← mulVec_sub, knorm_mulVec_of_isometry _ (funMatrix_isometry inj), ← tensorOfFamily_root]
    exact (knorm_tensorOfFamily_sub_le (fun _ => unit.le) fun _ => (nsq_root _).le).trans (by simpa using by gcongr)
  let pair (x : Coef n) : Coef n × Junk n β := (latCoef A (point 1 (x - rest B x)), residueOf _ (rest B x), 0)
  have held : (((PMF.pi fun _ => μ.map (·, 0)).map (takeOff A w ∘ reduceBy (lllOf B) w)).map (Prod.map Words.val id)) =
      (PMF.pi fun _ => μ.map (lineVal n β w)).map pair := by
    simp only [← PMF.map_pi, PMF.map_comp]
    congr 1
    funext z
    simp only [Function.comp, takeOff, reduceBy_lllOf, Prod.map, h.val_rest fits, h.val_coef fits _ rfl]
    rfl
  let ν : PMF (Junk n β) := ((gauss 1 √w).map (rest B)).map fun y => (residueOf _ y, 0)
  have split : ((gauss 1 √w).map pair).totalVariation
      (((gauss B √w).map fun a => latCoef A (point B a)).bind fun a => ν.map (a, ·)) ≤
        3 / 4 ^ n + 12 * n ^ 2 / 2 ^ (n + k) := by
    refine le_of_eq_of_le ?_ ((PMF.tv_map_le _ _ fun p =>
      ((latCoef A (point B p.1), residueOf _ p.2, 0) : _ × Junk n β)).trans h.tv_split_le)
    congr 1
    · simp only [PMF.map_comp, Function.comp_def, point_latCoef h.basis (h.point_sub_mem _), pair]
    · simp only [ν, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm ..
  have box : (PMF.pi fun _ => μ.map (lineVal n β w)).totalVariation (gauss 1 √w) ≤
      n * (78 * n / ⌊w⌋₊.sqrt) + 1 / 4 ^ n :=
    (PMF.tv_triangle ..).trans (add_le_add ((PMF.tv_pi_le_card_mul fun _ => sums).trans_eq (by rw [Fintype.card_fin]))
      (tv_pi_lineLaw_le (large.trans' (by positivity))))
  refine ⟨by simp [gaussState, ← Function.comp_def (takeOff A w),
    nsq_mulVec_of_isometry _ (funMatrix_isometry inj), unit], ν, ?_⟩
  have ideal := gap_root_le (Words.val_injective.prodMap Function.injective_id)
    ((PMF.pi fun _ => μ.map (·, 0)).map (takeOff A w ∘ reduceBy (lllOf B) w))
    (((gauss B √w).map fun a => latCoef A (point B a)).bind fun a => ν.map (a, ·))
  rw [held, ← tensorOfTwo_root] at ideal
  refine (gap_le_knorm_add _).trans ((add_le_add prepared (ideal.trans ?_)).trans (errors_le h.pos large fits.lt))
  gcongr
  exact (PMF.tv_triangle ..).trans (add_le_add ((PMF.tv_map_le _ _ pair).trans box) split)

omit h fits

variable {Q : QCtx} {n β : Q.par.ι → ℕ} {k : Q.all.ι → ℕ} {A B : ∀ j, RatMatrix (n (Q.π j)) (n (Q.π j))}
  {w : Q.all.ι → ℚ}

private theorem latCoef_one {n : ℕ} (v : RatVector n) : latCoef 1 v = fun i => (v i).num :=
  funext fun i => by rw [latCoef, inv_one, one_mulVec]

private theorem poly_latCoef_one {Γ : Ctx} {n : Γ.ι → ℕ} {v : ∀ i, RatVector (n i)} (hv : Poly Γ v) :
    Poly Γ fun i => latCoef 1 (v i) :=
  (hv.fun_map (φ := fun _ => Rat.num) Poly.var.rat_num).congr fun _ => (latCoef_one _).symm

/-- Reg09 Lemma 3.12, the running time, given the reduced basis and both inverses. -/
theorem qStg_gaussCircuit (hQ : Q.Ok) (hn : PolyU Q.par n) (hβ : PolyU Q.par β) (hA : Poly Q.all A)
    (inverse : Poly Q.all fun j => (A j)⁻¹) (hC : Poly Q.all fun j => lllOf (B j))
    (reducedInverse : Poly Q.all fun j => (lllOf (B j))⁻¹) (hw : Poly Q.all w) (h : ∀ j, Wide (k j) (A j) (B j) (w j))
    (fits : ∀ j, Fits (β (Q.π j)) (A j) (B j) (w j)) :
    QStg Q False ⊤ ⊤ fun j =>
      gaussCircuit (lineCircuit _ (β (Q.π j)) (lineSum (n (Q.π j)) (β (Q.π j)) (w j))) (A j) (lllOf (B j)) (w j) := by
  have hg := hQ.poly (show PolyU Q.par fun i => lineBits (n i) (β i) by poly [lineBits])
  have hn' := hQ.poly hn
  have modulusY := hQ.poly ((Poly.const 2).nat_pow (show PolyU Q.par fun i => lineBits (n i) (β i) by poly [lineBits]))
  have modulusC := hQ.poly ((Poly.const 2).nat_pow
    (show PolyU Q.par fun i => coefBits (n i) (β i) by poly [coefBits, lineBits]))
  have state := qStg_lineCircuit hQ hn hβ hw
  have copies := QStg.eachFin_all hQ hn .unit state.tgt
    (E := fun j _ => lineCircuit _ (β (Q.π j)) (lineSum (n (Q.π j)) (β (Q.π j)) (w j))) state.weakenPar
  have pairs : Q.Occ _ fun j p => ∃ z, reduceBy (β := β (Q.π j)) (A := Spare) (lllOf (B j)) (w j) z = p := by
    staged
  have reduced := QStg.map hQ copies.tgt pairs (fun _ => Prod.fst)
    (Poly.var.mk (modulusY.weaken.red (poly_latCoef_one
      (poly_modCell hC.weaken reducedInverse.weaken (by poly [point, Lines.val])))))
    Poly.var.fst (fun _ _ _ => rfl) (fun _ z _ => ⟨z, rfl⟩) (rev := False) nofun
  let R j := Words (n (Q.π j)) (coefBits (n (Q.π j)) (β (Q.π j))) × Junk (n (Q.π j)) (β (Q.π j))
  have difference {P} : Poly (Q.all.ext R P) fun p => latCoef 1 (point (A p.1) p.2.1.1.val) :=
    poly_latCoef_one (by poly [point])
  have restored {P} : Poly (Q.all.ext R P) fun p => putBack (A p.1) (w p.1) p.2.1 :=
    difference.share fun difference => by poly [putBack]
  have subtracted := QStg.map (P' := ⊤) hQ pairs (by staged) (f := fun j => takeOff (A j) (w j))
    (fun j => putBack (A j) (w j))
    ((modulusC.weaken.red (poly_latCoef inverse.weaken (by poly [point, Lines.val]))).mk (by poly)) restored
    (fun j _ ⟨z, e⟩ => e ▸ (h j).putBack_takeOff (fits j) z) (fun _ _ _ => trivial) (rev := False) nofun
  exact .seq (.injection fun _ _ => ()) (copies.seq ((reduced.writesCopy Poly.var.snd).tidy.seq
    (subtracted.writes [false] fun _ _ _ => rfl).cleaned))

/-! ## Lattices with a rational basis

The lattice is scaled by the common denominator of the entries, and points are given by their coefficients. -/

section
variable {n k β : ℕ} {D : RatMatrix n n} {w : ℚ}

/-- The state that `coordCircuit` creates for the lattice `L(D)`. -/
@[expose] noncomputable def coordState (β : ℕ) (D : RatMatrix n n) (w : ℚ) : Words n (coefBits n β) × Junk n β → ℂ :=
  gaussState β ((D.den : ℚ) • D) ((D.den : ℚ) • D) (D.den ^ 2 * w)

/-- `β` bits hold the data. -/
@[expose]
def CoordFits (β : ℕ) (D : RatMatrix n n) (w : ℚ) : Prop := Fits β ((D.den : ℚ) • D) ((D.den : ℚ) • D) (D.den ^ 2 * w)

theorem coordFits_coordBits (D : RatMatrix n n) (w : ℚ) : CoordFits (coordBits D w) D w := le_rfl

theorem gauss_smul {c : ℚ} (hc : c ≠ 0) (D : RatMatrix n n) (r : ℝ) : gauss (c • D) (c * r) = gauss D r :=
  congrArg gaussianLaw (funext fun a => by
    rw [point, smul_mulVec, toSpace_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs,
      mul_div_mul_left _ _ (pow_ne_zero 2 (mod_cast hc)), point])

private theorem sqrt_den_sq_mul (D : RatMatrix n n) (w : ℚ) : √(D.den ^ 2 * w : ℚ) = (D.den : ℚ) * √w := by
  push_cast
  rw [sqrt_mul (sq_nonneg _), sqrt_sq D.den.cast_nonneg]

theorem wide_scaled (hn : 1 ≤ n) (hD : HasIndependentColumns D)
    (lt : 2 ^ (2 * n + k) * successiveMinimum (latticeOf D) n < √w) :
    Wide k ((D.den : ℚ) • D) ((D.den : ℚ) • D) (D.den ^ 2 * w) := by
  have pos : (0 : ℚ) < D.den := mod_cast D.den_pos
  refine ⟨hn, hD.smul pos.ne', hD.smul pos.ne', le_rfl, fun y hy => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := mem_latP_iff.1 hy
    refine mem_latP.2 ⟨D.num *ᵥ z, funext fun i => ?_⟩
    simp [D.cast_num, mulVec, dotProduct, ratV, one_apply]
  · rw [sqrt_den_sq_mul, latP_smul, Euclid.lam_smul (isLat_latP D), abs_of_pos (mod_cast pos), mul_left_comm]
    gcongr

/-- The first register holds the points of norm at most `2 √n r`. -/
theorem CoordFits.val_red (fits : CoordFits β D w) (hD : HasIndependentColumns D) {a : Coef n}
    (ha : ‖toSpace (point D a)‖ ≤ 2 * √n * √w) : Words.val (residueOf (2 ^ coefBits n β) a) = a := by
  have pos : (0 : ℚ) < D.den := mod_cast D.den_pos
  have width : √(D.den ^ 2 * w : ℚ) ≤ 2 ^ β := sqrt_le_iff.2 ⟨by positivity,
    le_trans (mod_cast (Fits.lt fits).le) (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)⟩
  have rank : √n ≤ 2 ^ n := (sqrt_natCast_le n).trans n.cast_le_two_pow
  have short : ‖toSpace (point ((D.den : ℚ) • D) a)‖ ≤ 2 ^ lineBits n β := by
    rw [point, smul_mulVec, toSpace_smul, norm_smul, norm_of_nonneg (mod_cast pos.le), ← point, lineBits]
    calc _ ≤ 2 * √n * √(D.den ^ 2 * w : ℚ) := by rw [sqrt_den_sq_mul, mul_left_comm]; gcongr
      _ ≤ 2 * 2 ^ n * 2 ^ β := by gcongr
      _ = _ := by ring
  have entries (j) : |point ((D.den : ℚ) • D) a j| ≤ 2 ^ lineBits n β := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_abs]
    exact ((PiLp.norm_apply_le (toSpace _) j).trans short).trans_eq (by simp)
  refine Words.val_red fun i => ?_
  have coordinate := abs_mulVec_lt (T := ((D.den : ℚ) • D)⁻¹) (le_trans (by simp [leafCount]; omega) fits) entries i
  rw [point, inv_mulVec_cancel _ (hD.smul pos.ne').det_ne_zero.isUnit] at coordinate
  have lt : |a i| < 2 ^ (lineBits n β + β + n) := mod_cast coordinate
  rw [coefBits, pow_add _ _ 2]
  linarith [abs_nonneg (a i)]

theorem gap_coordState_le (hn : 1 ≤ n) (hD : HasIndependentColumns D)
    (lt : 2 ^ (2 * n + k) * successiveMinimum (latticeOf D) n < √w) (fits : CoordFits β D w) :
    nsq (coordState β D w) = 1 ∧ ∃ ν : PMF (Junk n β), Ket.gap id (Prod.map Words.val id) (coordState β D w)
      (tensorOfTwo (squareRootState (gauss D √w)) (squareRootState ν)) ≤ stateErr n k := by
  have h := wide_scaled hn hD lt
  simpa only [coordState, latCoef_point h.basis, PMF.map_id', sqrt_den_sq_mul,
    gauss_smul (mod_cast D.den_pos.ne' : (D.den : ℚ) ≠ 0)]
    using h.gap_gaussState_le fits

end

end QL.Reg09

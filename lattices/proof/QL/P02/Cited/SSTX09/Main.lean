/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Cited.SSTX09.Decoder
public import QL.P02.QFinite.Sample
public import QL.P02.Q.Step
public import QL.Quantum.Texts.Close.Written
import QL.Algo.Lattice.Qary
import QL.P02.Q.Theta
import QL.Num.Logs.Basic
import QL.Cited.Reg09.Quantum.Follows
import QL.Cited.Reg09.Classical.Routines
import QL.P02.Decoding
import QL.Quantum.Texts.Calls.Obeys
import QL.P02.Prelim
import QL.Prob.Test.Solvers
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Lattice.Euclid.Flag.DualBasis
import QL.Prob.Uniform.Residues

/-! # [SSTX09] Theorem 4.1: from LWE to SIS -/

public section

namespace QL.SSTX09

open Euclid Real Matrix P02 Common Alg
open Ket (L2)
open Reg09 (Secret)

/-! ## [SSTX09], Sections 2.1, 2.3, 4.2: Regev's quantum reduction with a decoder that succeeds with small probability
The lattice `L` of the text is `X^*`. Steps 1 to 3 of Regev's algorithm at the width `s` are those of QSample of paper 2
for `r = 1/(2s)`, where the shift vanishes; Babai's algorithm of step 4 is in `recover`. -/

/-! ### Section 2 -/

section Gauss

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ} {b : Fin k → F}
  {X : Submodule ℤ F} {s ε : ℝ}

/-- [SSTX09] Lemma 2.1 ([PR06, Lemma 2.11]). -/
theorem real_xLaw_le (hb : IsBasis b X) (hs : 0 < s) (hε : ε ∈ Set.Ioo 0 (1 / 3))
    (smooth : 2 * smoothingParameter ε X ≤ s) (y) :
    (pointGaussian b s).real y ≤ 2 * 2⁻¹ ^ k := by
  have half_pos : 0 < s / 2 := half_pos hs
  have flat_le : flatness X (s / 2) ≤ 1 :=
    ((flatness_le_iff hb.isLat half_pos hε.1).2 (by linarith)).trans (by linarith [hε.2])
  have one_le : 1 ≤ 2 * ((s / 2) ^ k / covolume X) :=
    calc 1 ≤ rhoCoset (s / 2) X 0 := by
          simpa [gaussianWeight, rhoCoset_zero] using
            gaussianWeight_le_gaussianMass hb.isLat half_pos subset_rfl X.zero_mem
      _ ≤ (1 + 1) * ((s / 2) ^ latticeRank X / covolume X) :=
        (rhoCoset_mem_Icc hb.isLat half_pos flat_le (zero_mem _)).2
      _ = _ := by rw [hb.latticeRank_eq, one_add_one_eq_two]
  rw [hb.xLaw_real hs, div_le_iff₀ (gaussianMass_pos hb.isLat hs)]
  calc gaussianWeight s (latticePoint b y) ≤ 2 * ((s / 2) ^ k / covolume X) := (gaussianWeight_le_one ..).trans one_le
    _ = 2 * 2⁻¹ ^ k * (s ^ latticeRank X / covolume X) := by rw [hb.latticeRank_eq]; ring
    _ ≤ _ := by grw [pow_div_covol_le_gaussianMass hb.isLat hs]

/-- Without nonzero vectors of norm below `√k s`, the mass outside the origin is small. -/
private theorem gaussianMass_le (h : IsDiscreteLattice X) (hk : 1 ≤ k) (rank : latticeRank X ≤ k) (hs : 0 < s)
    (far : ∀ y ∈ X, y ≠ 0 → √k * s ≤ ‖y‖) : gaussianMass s ((X : Set F) \ {0}) ≤ 2⁻¹ ^ k / 2 := by
  refine (gaussianMass_diff_le_inv_pow h hs hk rank (by simpa only [mul_comm] using far)).trans ?_
  rw [inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_succ]
  gcongr
  exacts [one_le_two, by omega]

end Gauss

section Qary

variable {n m q : ℕ}

variable [NeZero q]

/-- At most `2 ⌊(q - 1)/4⌋ + 1` residues have a representative of absolute value below `q/4`. -/
private theorem pr_small_le :
    (uniformLaw (ZMod q)).prob {t | 4 * |t.valMinAbs| < q} ≤ (2 * ((q - 1) / 4 : ℕ) + 1) / q := by
  refine le_trans (PMF.pr_mono _ fun t small => ?_) (pr_uniformLaw_abs_valMinAbs_le _)
  have := abs_nonneg t.valMinAbs
  rw [Set.mem_ofPred_eq] at small ⊢
  omega

omit [NeZero q] in
/-- `q^n x^m ≤ (q^(1 + 2 lg x))^n` for `m ≥ 2 n lg q`. -/
private theorem pow_mul_pow_le {x : ℝ} (hq : 2 ≤ q) (hm : 2 * n * logb 2 q ≤ m) (pos : 0 < x) (le : x ≤ 1)
    (base : (q : ℝ) ^ (1 + 2 * logb 2 x) ≤ 2⁻¹) : (q : ℝ) ^ n * x ^ m ≤ 2⁻¹ ^ n :=
  calc (q : ℝ) ^ n * x ^ m ≤ q ^ n * x ^ (2 * n * logb 2 q) := by
        rw [← rpow_natCast x]
        gcongr _ * ?_
        exact rpow_le_rpow_of_exponent_ge pos le hm
    _ = ((q : ℝ) ^ (1 + 2 * logb 2 x)) ^ n := by logs
    _ ≤ 2⁻¹ ^ n := by gcongr

/-- One of `q^n` uniform vectors lies in the cube of radius `q/4` with probability at most `2^(-n)`. -/
theorem pow_mul_pr_small_le (hq : 2 ≤ q) (hm : 2 * n * logb 2 q ≤ m) :
    (q : ℝ) ^ n * (uniformLaw (Fin m → ZMod q)).prob {v | ∀ j, 4 * |(v j).valMinAbs| < q} ≤ 2⁻¹ ^ n := by
  have q_pos : (0 : ℝ) < q := by num
  have cube : (uniformLaw (Fin m → ZMod q)).prob {v | ∀ j, v j ∈ {t : ZMod q | 4 * |t.valMinAbs| < q}} =
      (uniformLaw (ZMod q)).prob {t | 4 * |t.valMinAbs| < q} ^ m := by
    rw [← PMF.pi_uniform, PMF.pr_pi_forall, Finset.prod_const, Finset.card_fin]
  refine (congrArg _ cube).trans_le ?_
  rcases le_or_gt 5 q with five | five
  · have ratio : (uniformLaw (ZMod q)).prob {t | 4 * |t.valMinAbs| < q} ≤ 3 / 5 := by
      refine pr_small_le.trans ((div_le_div_iff₀ q_pos (by norm_num)).2 ?_)
      exact_mod_cast (by omega)
    have base : (q : ℝ) ^ (1 + 2 * logb 2 (3 / 5)) ≤ 2⁻¹ :=
      calc (q : ℝ) ^ (1 + 2 * logb 2 (3 / 5)) ≤ 5 ^ (1 + 2 * logb 2 (3 / 5)) :=
            rpow_le_rpow_of_nonpos (by norm_num) (mod_cast five) (by interval)
        _ ≤ 2⁻¹ := by interval
    grw [ratio, pow_mul_pow_le hq hm (by norm_num) (by norm_num) base]
  · have ratio : (uniformLaw (ZMod q)).prob {t | 4 * |t.valMinAbs| < q} ≤ 2⁻¹ := by
      grw [pr_small_le, show (q - 1) / 4 = 0 by omega]
      num
    have base : (q : ℝ) ^ (1 + 2 * logb 2 2⁻¹) ≤ 2⁻¹ := by logs
    grw [ratio, pow_mul_pow_le hq hm (by norm_num) (by norm_num) base]

/-- [SSTX09] Lemma 2.4 ([GPV08, Lemma 5.3]), in the form with the fraction `2^(-n)`. -/
theorem pr_exists_short_dual_le (hq : q.Prime) (hm : 2 * n * logb 2 q ≤ m) :
    (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).prob {A | ∃ y ∈ Euclid.dual (kernelLattice A), y ≠ 0 ∧
      ∀ j, |y j| < 1 / 4} ≤
      2⁻¹ ^ n := by
  have := Fact.mk hq
  have q_pos : (0 : ℝ) < q := by num
  have fixed (s : Fin n → ZMod q) (hs : s ∈ Finset.univ.erase 0) :
      (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).prob {A | ∀ j, 4 * |((s ᵥ* A) j).valMinAbs| < q} ≤
        (uniformLaw (Fin m → ZMod q)).prob {v | ∀ j, 4 * |(v j).valMinAbs| < q} := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase hs)
    rw [← uniformLaw_matrix_map_vecMul (κ := Fin m) (Ne.isUnit hi), PMF.pr_map]
    rfl
  refine (PMF.pr_mono _ ?_).trans ((PMF.pr_exists_le _ _ fixed).trans (le_trans ?_ (pow_mul_pr_small_le hq.two_le hm)))
  · rintro A ⟨y, hy, ne, short⟩
    obtain ⟨z, ⟨s, hs⟩, hz⟩ := mem_qspan.1 (mem_dual_qperp.1 hy)
    have small (j) : 4 * |z j| < q := by
      have : |(z j : ℝ)| < q / 4 := by
        rw [← hz, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos q_pos, div_eq_mul_one_div]
        exact mul_lt_mul_of_pos_left (short j) q_pos
      exact_mod_cast (show 4 * |(z j : ℝ)| < q by linarith)
    have centered (j) : ((s ᵥ* A) j).valMinAbs = z j := by
      rw [← mulVec_transpose, hs, ZMod.valMinAbs_spec]
      have bounds : -q < 4 * z j ∧ 4 * z j < q := abs_lt.1 (by simpa [abs_mul] using small j)
      exact ⟨rfl, by omega, by omega⟩
    refine ⟨s, Finset.mem_erase.2 ⟨?_, Finset.mem_univ s⟩, fun j => centered j ▸ small j⟩
    rintro rfl
    refine ne (PiLp.ext fun j => mul_left_cancel₀ q_pos.ne' ?_)
    simpa [← centered j] using hz j
  · gcongr
    exact_mod_cast (Finset.card_erase_le).trans_eq (by simp)

end Qary

/-! ### Section 4.2 -/

section Step

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l n : ℕ} {b : Fin k → F} {X : Submodule ℤ F}
  {s : ℝ} {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z) {μ : PMF (Coefficients k)}

private theorem shiftLaw_eq (b : Fin k → F) (l : ℕ) (hs : 0 < s) : shiftLaw b l s (1 / (2 * s)) = .pure 0 := by
  rw [shiftLaw, show 1 / (2 * (1 / (2 * s))) = s by field_simp, sub_self, sqrt_zero, ite_eq_left rfl]

variable [FiniteDimensional ℝ F]

/-- `|⟨t₁|t₂⟩|² ≥ ε² / ρ_(2s)(L)` for the ideal and the actual state at the end of Step 2. -/
private theorem le_fidelity (hb : IsBasis b X) (hl : 1 ≤ l) (hs : 0 < s) (h) :
    D.success b s ^ 2 / gaussianMass (2 * s) (Euclid.dual X : Set F) ≤
    L2.fidelity (shiftLaw b l s (1 / (2 * s))) (D.omega b (1 / (2 * s)))
      (D.clean (fun c => unitTheta b l (1 / (2 * (1 / (2 * s)))) c) h) := by
  rw [shiftLaw_eq b l hs, L2.fidelity, PMF.ex_pure, Decoder.omega]
  generalize e : 1 / (2 * (1 / (2 * s))) = τ at h ⊢
  obtain rfl : τ = s := by rw [← e]; field_simp
  have inner := D.le_norm_inner hb hs hl h 0
  simp only [add_zero, hb.sum_theta_sq hs hl] at inner
  have success_nonneg := (succProb_mem b τ D.law).1
  calc _ = ((√(gaussianMass (2 * τ) (Euclid.dual X : Set F)))⁻¹ * D.success b τ) ^ 2 := by
        rw [mul_pow, inv_pow, sq_sqrt (gaussianMass_nonneg ..), div_eq_inv_mul]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) success_nonneg) inner 2

/-- [SSTX09] Lemma 4.3, with the bound `√(1 - ε² + 2^(-Ω(n)))` at the end of its proof. -/
theorem tv_xLaw_le (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n) (hl : 1 ≤ l) (hs : 0 < s)
    (far : ∀ y ∈ Euclid.dual X, y ≠ 0 → 2 * √(2 * k) * s ≤ ‖y‖) (fine : Fine b l n (1 / (2 * s)))
    (hμ : D.NearQ b n s (1 / (2 * s)) μ) :
    μ.totalVariation (pointGaussian b (1 / (2 * s))) ≤ √(1 - D.success b s ^ 2 + 2⁻¹ ^ k) + 2⁻¹ ^ n := by
  set r := 1 / (2 * s)
  have r_pos : 0 < r := by positivity
  have unit := hb.nsq_unitTheta (l := l) (τ := 1 / (2 * r)) (by positivity) hl
  let ideal := Decoder.fourier k l Z (D.clean _ unit)
  have norm_ideal : ‖ideal‖ = 1 := (LinearIsometry.norm_map ..).trans (D.norm_clean ..)
  set rest := gaussianMass (2 * s) ((Euclid.dual X : Set F) \ {0})
  have rest_nonneg : 0 ≤ rest := gaussianMass_nonneg ..
  have rest_le : rest ≤ 2⁻¹ ^ k / 2 := by
    refine gaussianMass_le hb.dual.isLat hk hb.dual.latticeRank_eq.le
      (by positivity) fun y hy ne => le_trans ?_ (far y hy ne)
    calc √k * (2 * s) = 2 * √k * s := by ring
      _ ≤ 2 * √(2 * k) * s := by gcongr; num
  have overlap : D.success b s ^ 2 - 2⁻¹ ^ k ≤ D.success b s ^ 2 / gaussianMass (2 * s) (Euclid.dual X : Set F) := by
    have sq_le : D.success b s ^ 2 ≤ 1 := pow_le_one₀ (succProb_mem b s D.law).1 (succProb_mem b s D.law).2
    rw [← sub_add_cancel (gaussianMass ..) 1, ← gaussianMass_diff_zero hb.dual.isLat (by positivity),
      le_div_iff₀ (by positivity)]
    calc (D.success b s ^ 2 - 2⁻¹ ^ k) * (rest + 1)
        = D.success b s ^ 2 + (D.success b s ^ 2 * rest - 2⁻¹ ^ k * (rest + 1)) := by ring
      _ ≤ D.success b s ^ 2 + (1 * (2⁻¹ ^ k / 2) - 2⁻¹ ^ k * (0 + 1)) := by gcongr
      _ ≤ _ := by num
  have measured : (D.qsample b s r).totalVariation ((L2.law ideal norm_ideal).map Decoder.read) ≤
      √(1 - D.success b s ^ 2 + 2⁻¹ ^ k) := by
    rw [D.qsample_eq]
    refine (PMF.tv_map_le ..).trans ((L2.tv_le_sqrt_fidelity ..).trans (sqrt_le_sqrt ?_))
    rw [L2.fidelity_map]
    linarith [le_fidelity D hb hl hs unit]
  calc μ.totalVariation (pointGaussian b r) ≤ μ.totalVariation (D.qsample b s r) +
    ((D.qsample b s r).totalVariation ((L2.law ideal norm_ideal).map Decoder.read) +
        ((L2.law ideal norm_ideal).map Decoder.read).totalVariation (pointGaussian b r)) :=
        (PMF.tv_triangle ..).trans (add_le_add_right (PMF.tv_triangle ..) _)
    _ ≤ (exp (-n) + 4 * 2⁻¹ ^ (2 * n)) + (√(1 - D.success b s ^ 2 + 2⁻¹ ^ k) + exp (-2 * n)) :=
        add_le_add hμ (add_le_add measured (D.tv_clean_le fine hb hk hn hn' hl r_pos unit norm_ideal))
    _ ≤ _ := by linarith [Step.errors_le hn', exp_pos (-2 * n : ℝ)]

/-- The end of the proof of [SSTX09] Theorem 4.1: the output is nonzero and short. -/
theorem le_pr_nonzero_short (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n) (hl : 1 ≤ l) (hs : 0 < s)
    (far : ∀ y ∈ Euclid.dual X, y ≠ 0 → 4 * s * √k ≤ ‖y‖) (fine : Fine b l n (1 / (2 * s)))
    (hμ : D.NearQ b n s (1 / (2 * s)) μ) :
    D.success b s ^ 2 / 2 - 5 * 2⁻¹ ^ k ≤ μ.prob {y | y ≠ 0 ∧ ‖latticePoint b y‖ ≤ √k / (2 * s)} := by
  set r := 1 / (2 * s) with hr
  have r_pos : 0 < r := by positivity
  have rank_le : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have near : (pointGaussian b r).totalVariation μ ≤ √(1 - D.success b s ^ 2 + 2⁻¹ ^ k) + 2⁻¹ ^ n := by
    refine (PMF.tv_comm ..).trans_le (tv_xLaw_le D hb hk hn hn' hl hs (fun y hy ne => le_trans ?_ (far y hy ne))
      fine hμ)
    calc 2 * √(2 * k) * s ≤ 2 * √(2 ^ 2 * k) * s := by gcongr; norm_num
      _ = 4 * s * √k := by rw [sqrt_mul (by positivity), sqrt_sq zero_le_two]; ring
  have root_le : √(1 - D.success b s ^ 2 + 2⁻¹ ^ k) ≤ 1 + (2⁻¹ ^ k - D.success b s ^ 2) / 2 := by
    have sq_le : D.success b s ^ 2 ≤ 1 := pow_le_one₀ (succProb_mem b s D.law).1 (succProb_mem b s D.law).2
    rw [sub_add, sub_eq_add_neg, neg_sub]
    exact sqrt_one_add_le (by num)
  have smooth : smoothingParameter (1 / 4) X ≤ r / 2 := by
    refine eta_le_of_flatness_le (half_pos r_pos) ?_
    rw [flatness_eq, show (r / 2)⁻¹ = 4 * s by rw [hr]; field_simp; norm_num]
    refine (gaussianMass_le hb.dual.isLat hk hb.dual.latticeRank_eq.le (by positivity) fun y hy ne =>
      (mul_comm ..).trans_le (far y hy ne)).trans ?_
    linarith [pow_le_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (Nat.ne_zero_of_lt hk)]
  have zero : (pointGaussian b r).real 0 ≤ 2 * 2⁻¹ ^ k :=
    real_xLaw_le hb r_pos (ε := 1 / 4) (by norm_num) (by linarith) 0
  have long : (pointGaussian b r).prob {y | r * √k < ‖latticePoint b y‖} ≤ 2⁻¹ ^ k := pr_xLaw_long_le hb le_rfl r_pos
  have bad : (pointGaussian b r).prob {y | y ≠ 0 ∧ ‖latticePoint b y‖ ≤ √k / (2 * s)}ᶜ ≤
      (pointGaussian b r).prob {0} + (pointGaussian b r).prob {y | r * √k < ‖latticePoint b y‖} := by
    refine (PMF.pr_mono _ fun y hy => ?_).trans (PMF.pr_union_le ..)
    simpa [hr, not_and_or, div_eq_inv_mul, -not_and] using hy
  rw [PMF.pr_compl, PMF.pr_singleton] at bad
  have error_pos : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  linarith [(pointGaussian b r).pr_le_add_tv μ {y | y ≠ 0 ∧ ‖latticePoint b y‖ ≤ √k / (2 * s)}]

end Step

/-- Regev's algorithm (steps 1 to 3 of [SSTX09], Section 4.2, and the measurement) for `s² = sq`,
with a box in place of the oracle. -/
theorem does_unshifted [HMode] [Phase] [Among] [Turns] [Turns.Built] {Γ : Ctx} {d n l w : Γ.ι → ℕ}
    {B : ∀ i, List (QVec (d i))} {sq : Γ.ι → ℚ}
    (hΓ : (QCtx.of Γ).Ok) (hd : PolyU Γ d) (hB : Poly Γ B) (hD : Poly Γ fun i => dualL (B i)) (hs : Poly Γ sq)
    (hn : PolyU Γ n) (hl : PolyU Γ l) (hw : PolyU Γ w) (indep : ∀ i, Indep (B i))
    (rank : ∀ i, (B i).length ≤ n i) (n8 : ∀ i, 8 ≤ n i) (pos : ∀ i, 0 < sq i)
    (fine : ∀ i, Fine (fam (B i)) (l i) (n i) (1 / (2 * √(sq i)))) :
    HDoes Γ (fun i => (B i).length * l i) (fun i => (B i).length * w i) (fun _ => 1) (fun _ => 2)
      (fun i _ => stepsP (B i) (n i) (l i) (sq i) 0)
      fun i β => (boxDecoder β).NearQ (fam (B i)) (n i) √(sq i) (1 / (2 * √(sq i))) := by
  have root_pos (i) : 0 < √(sq i : ℝ) := sqrt_pos.2 (mod_cast pos i)
  have width (i) : √(sq i : ℝ) = 1 / (2 * (1 / (2 * √(sq i : ℝ)))) := by simp [mul_right_comm]
  have no_shift : Poly Γ fun i => (0 : Coefficients (B i).length) := by poly
  have frame := poly_dualFrame (poly_inv_of_dual hd hB hD indep) indep
  obtain ⟨t, steps⟩ := (does_steps (w := w) (P := fun _ => Eq 0) hΓ hB frame hs hn hl hw
    ⟨_, no_shift.leafCount, fun _ _ e => e ▸ le_rfl⟩ indep rank n8
    (fun i => one_div_pos.2 (mul_pos two_pos (root_pos i))) width).le (Ctx.Le.refl.cut no_shift fun _ => rfl)
  refine ⟨t, { steps with kind _ _ _ := trivial, sure _ _ _ := trivial, goal i β env μ hμ := ?_ }⟩
  change PMF.totalVariation _ ((shiftLaw ..).bind _) ≤ _
  rw [shiftLaw_eq _ _ (root_pos i), PMF.pure_bind]
  exact (steps.goal i β env μ hμ (fine i)).trans (by gcongr; norm_num)

/-! ## The theorem -/

/-- The hypotheses of Theorem 4.1, for `α² = α2`. -/
@[sign] structure Params (n m q : ℕ) (α2 : ℚ) : Prop where
  one_le : 1 ≤ n
  prime : q.Prime
  samples : 2 * n * logb 2 q ≤ m
  pos : 0 < α2
  small : √α2 < 1 / (16 * √m)

/-- The constant in the term `2^(-Ω(n))`. -/
@[expose] def cLoss : ℕ := 10

variable {n m q N : ℕ} {c α2 : ℚ} {A : Matrix (Fin n) (Fin m) (ZMod q)}

/-- The basis of `G^⊥`. -/
noncomputable abbrev basis (A : Matrix (Fin n) (Fin m) (ZMod q)) : List (QVec m) := cols (Common.kernelBasis A)

/-- The vector with the coefficients `y`. -/
@[expose] noncomputable def vector (A : Matrix (Fin n) (Fin m) (ZMod q)) (y : Coefficients (basis A).length) :
    Fin m → ℤ :=
  fun j => (xptQ (basis A) y j).num

/-- A witness: the hypotheses hold of numbers for which the bound of the theorem can be positive. -/
theorem params_inhabited : Params 8 16 2 (1 / 65 ^ 2) := by
  refine ⟨by norm_num, Nat.prime_two, by norm_num, by norm_num, ?_⟩
  rw [sqrt_lt' (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
  norm_num

theorem length_basis : (basis A).length = m := List.length_ofFn

theorem Params.le (h : Params n m q α2) : n ≤ m := by
  have one_le_log : 1 ≤ logb 2 q := by num [h.prime.two_le]
  have : (n : ℝ) ≤ m := le_trans (by nlinarith [n.cast_nonneg (α := ℝ)]) h.samples
  exact_mod_cast this

private theorem Params.sq_le (h : Params n m q α2) : q ^ 2 ≤ 2 ^ m := by
  have log_le : logb 2 (q ^ (2 * n)) ≤ m := by simpa [logb_pow] using h.samples
  have pow_le : q ^ (2 * n) ≤ 2 ^ m := mod_cast (logb_le_iff_le_rpow one_lt_two (by num [h.prime.pos])).1 log_le
  exact (Nat.pow_le_pow_right h.prime.pos (by linarith [h.one_le])).trans pow_le

private theorem Params.two_le (h : Params n m q α2) : 2 ≤ m :=
  (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left h.prime.two_le 2).trans h.sq_le)

variable [NeZero q]

theorem indep_basis : Indep (basis A) := indep_cols.2 (isBasis_relBasis A.col)

theorem latL_basis : latL (basis A) = kernelLattice A := (lat_eq_latL _).symm.trans (lat_relBasis A.col)

private theorem vecR_vector (y : Coefficients (basis A).length) :
    toSpace (fun j => vector A y j) = latticePoint (fam (basis A)) y := by
  obtain ⟨z, -, coords⟩ := mem_qperp.1 (latL_basis (A := A) ▸ indep_basis.isBasis.latticePoint_mem y)
  rw [← vecR_xptQ] at coords ⊢
  ext j
  have integral : xptQ (basis A) y j = z j := Rat.cast_injective (α := ℝ) (by simpa using coords j)
  simp [vector, integral]

private theorem sol_vector {β : ℝ} {y : Coefficients (basis A).length} (ne : y ≠ 0)
    (short : ‖latticePoint (fam (basis A)) y‖ ≤ β) :
    (SIS n m q β).IsSolution A (vector A y) := by
  have basis := (indep_basis (A := A)).isBasis
  rw [Prelim.sis_sol_iff, vecR_vector, ← latL_basis]
  exact ⟨basis.latticePoint_mem y, (map_ne_zero_iff _ basis.latticePoint_injective).2 ne, short⟩

private theorem basis_entry (i j) : ∃ z ≤ q, rowsOf (basis A) i j = (z : ℕ) := by
  simpa [rowsOf, cols] using kernelBasis_entry A j _

/-- The number `R` in the proof of Lemma 4.2 is large enough for the basis in Hermite normal form. -/
private theorem Params.large (h : Params n m q α2) (hN : Reads q N c) :
    20 * mesh q N * m ^ 2 * 2 ^ m * ∑ j, ‖dualFamily (fam (basis A)) j‖ ≤ 2 ^ lgR (dualL (basis A)) q N α2 * √α2 :=
  mul_sum_norm_le indep_basis length_basis basis_entry h.two_le h.sq_le hN h.pos

private theorem Params.one_le_lgR (h : Params n m q α2) (hN : Reads q N c) : 1 ≤ lgR (dualL (basis A)) q N α2 :=
  SSTX09.one_le_lgR indep_basis length_basis basis_entry h.two_le h.sq_le hN h.pos
    (h.small.le.trans (by num [one_le_sqrt.2 (Nat.one_le_cast.2 (one_le_two.trans h.two_le))]))

/-- The number `R` satisfies (Discretization) of paper 2. -/
theorem Params.fine (h : Params n m q α2) (hN : Reads q N c) :
    Fine (fam (basis A)) (lgR (dualL (basis A)) q N α2) (m + 8) (1 / (2 * √α2)) := fun j => by
  have hm : (1 : ℝ) ≤ m := mod_cast h.one_le.trans h.le
  have hM : (1 : ℝ) ≤ mesh q N := mod_cast mesh_pos
  have root_le : √(m + 8 : ℕ) ≤ 10 * m := sqrt_le_iff.2 ⟨by positivity, by push_cast; nlinarith⟩
  rw [mul_right_comm, mul_one_div, div_le_iff₀ (by positivity)]
  calc _ ≤ 4 * (10 * m) * ∑ j, ‖dualFamily (fam (basis A)) j‖ := by
        gcongr
        exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ = 2 * (20 * 1 * (m * 1) * 1 * ∑ j, ‖dualFamily (fam (basis A)) j‖) := by ring
    _ ≤ 2 * (20 * mesh q N * (m * m) * 2 ^ m * ∑ j, ‖dualFamily (fam (basis A)) j‖) := by
        gcongr
        exact one_le_pow₀ one_le_two
    _ ≤ 2 * (2 ^ lgR (dualL (basis A)) q N α2 * √α2) := by
        rw [← sq]
        gcongr 2 * ?_
        exact h.large hN
    _ = _ := by ring

/-- The output of step 4. -/
private noncomputable def recovered (B : RatMatrix m m) (l : ℕ) (y : Coefficients (cols B).length) : Fin m → ℤ :=
  fun j => ((xptQ (cols B) y - Reg09.point ((2 ^ l : ℚ) • B) (Reg09.nearest ((2 ^ l : ℚ) • B) (xptQ (cols B) y))) j).num

private theorem meets_recover {B : RatMatrix m m} (hB : Common.HasIndependentColumns B) (l y) {ans} :
    ∃ e, Meets ans ⊥ (recover B l y) 0 e (· = some (recovered B l y)) :=
  ⟨_, .step_bind (.step_bind ((Reg09.meets_babaiText (hB.smul (by positivity)) _).bind (c' := 0) (e' := 0) fun _ e =>
    .step (e ▸ rfl)))⟩

private theorem one_le_lam_mul (hm : 1 ≤ m) :
    1 ≤ (∑ j, ‖dualFamily (fam (basis A)) j‖) * successiveMinimum (Common.latticeOf (Common.kernelBasis A)) 1 := by
  have isBasis := (indep_basis (A := A)).isBasis
  obtain ⟨j, le⟩ := isBasis.exists_inv_dual_le (hm.trans length_basis.ge)
  rw [inv_le_iff_one_le_mul₀' (norm_pos_iff.2 (isBasis.dual.indep.ne_zero j)), ← lat_eq_latL] at le
  exact le.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (lam_nonneg ..))

/-- As `λ₁(R G^⊥)` is large, Babai's algorithm recovers the short vectors. -/
private theorem Params.recovered_eq (h : Params n m q α2) (hN : Reads q N c) {y : Coefficients (basis A).length}
    (short : ‖latticePoint (fam (basis A)) y‖ ≤ √m / (2 * √α2)) :
    recovered (Common.kernelBasis A) (lgR (dualL (basis A)) q N α2) y = vector A y := by
  have α_pos : 0 < √(α2 : ℝ) := sqrt_pos.2 (mod_cast h.pos)
  have hm : 1 ≤ m := h.one_le.trans h.le
  have hm' : (1 : ℝ) ≤ m := mod_cast hm
  have hM : (1 : ℝ) ≤ mesh q N := mod_cast mesh_pos
  have origin (B : RatMatrix m m) : Reg09.point B 0 = 0 := by simp [Reg09.point, ← Pi.zero_def]
  unfold recovered
  rw [Reg09.nearest_eq (c := 0) ((isBasis_relBasis A.col).smul (by positivity)), origin, sub_zero]
  · rfl
  rw [Reg09.gap, origin, latP_smul, Euclid.lam_smul (isLat_latP _), ← map_sub toSpace, sub_zero]
  push_cast
  rw [abs_of_pos (by positivity), ← mul_lt_mul_iff_left₀ α_pos]
  calc _ ≤ 2 ^ (m + 1) * (m / (2 * √α2)) * √α2 := by
        gcongr
        · exact sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
        · exact (vecR_xptQ _ y ▸ short).trans (by gcongr; exact sqrt_natCast_le m)
    _ = 1 * (m * 2 ^ m) := by field_simp; ring
    _ < 20 * (m * 2 ^ m) := by gcongr; norm_num
    _ = 20 * 1 * (m * 1) * 2 ^ m * 1 := by ring
    _ ≤ 20 * mesh q N * (m * m) * 2 ^ m *
      ((∑ j, ‖dualFamily (fam (basis A)) j‖) * successiveMinimum (latticeOf (relBasis A.col)) 1) := by
        gcongr
        exact one_le_lam_mul hm
    _ ≤ 2 ^ lgR (dualL (basis A)) q N α2 * √α2 * successiveMinimum (latticeOf (relBasis A.col)) 1 := by
        rw [← sq, ← mul_assoc]
        gcongr ?_ * _
        exact h.large hN
    _ = _ := by ring

/-- `λ₁^∞(L(G)) ≥ q/4` -/
@[expose] def Far (A : Matrix (Fin n) (Fin m) (ZMod q)) : Prop :=
  ¬∃ y ∈ Euclid.dual (kernelLattice A), y ≠ 0 ∧ ∀ j, |y j| < 1 / 4

/-- What the proof shows of the law `μ` of the output for the matrices `G = Aᵀ` of `𝒮'`. -/
private def WinsOn (𝒪 : Solver n m q N) (c α2 : ℚ) (A : Matrix (Fin n) (Fin m) (ZMod q))
    (μ : PMF (Option (Fin m → ℤ))) :
    Prop :=
  Far A → rate 𝒪 c √α2 Aᵀ ^ 2 / 2 - 9 * 2⁻¹ ^ n ≤ (SIS n m q (√m / (2 * √α2))).wins A μ

/-- Lemma 4.3 is applied to the lattice `L(G)`, with the algorithm `ℬ`. -/
private theorem Params.winsOn (h : Params n m q α2) (hN : Reads q N c) {𝒪 : Solver n m q N} {Z : Type} [Fintype Z]
    [DecidableEq Z] {D : Decoder (basis A).length (lgR (dualL (basis A)) q N α2) Z}
    (hD : ∀ x, (decode c Aᵀ (basis A) (dualL (basis A)) N (2 * n) _ x).Dist
      (askLaws (fun _ => secretBd n q) 𝒪.spec) (D.law x)) {μ}
    (near : D.NearQ (fam (basis A)) (m + 8) √α2 (1 / (2 * √α2)) μ) :
    WinsOn 𝒪 c α2 A (μ.map fun y => some (recovered (Common.kernelBasis A) (lgR (dualL (basis A)) q N α2) y)) := by
  intro far
  have α_pos : 0 < √(α2 : ℝ) := sqrt_pos.2 (mod_cast h.pos)
  have hm : 1 ≤ m := h.one_le.trans h.le
  have long (y) (hy : y ∈ Euclid.dual (latL (basis A))) (ne : y ≠ 0) : 4 * √α2 * √(basis A).length ≤ ‖y‖ := by
    obtain ⟨j, large⟩ := not_forall.1 fun short => far ⟨y, latL_basis (A := A) ▸ hy, ne, short⟩
    have small := h.small
    rw [lt_div_iff₀ (by positivity)] at small
    rw [length_basis]
    linarith [PiLp.norm_apply_le y j, norm_eq_abs (y j)]
  have found := le_pr_nonzero_short D indep_basis.isBasis (hm.trans length_basis.ge)
    (length_basis.trans_le (m.le_add_right 8)) (Nat.le_add_left ..) (h.one_le_lgR hN) α_pos long (h.fine hN) near
  have decoded : rate 𝒪 c √α2 Aᵀ - 3 * 2⁻¹ ^ m - n * 2⁻¹ ^ (2 * n) ≤ D.success (fam (basis A)) √α2 :=
    rate_sub_le_succProb indep_basis latL_basis hN h.pos h.small (h.large hN) hD
  have by_n : (2⁻¹ : ℝ) ^ m ≤ 2⁻¹ ^ n := half_pow_le h.le
  have seed : (n * 2⁻¹ ^ (2 * n) : ℝ) ≤ 2⁻¹ ^ n := mul_half_pow_le n.cast_le_two_pow (by omega)
  obtain ⟨rate_nonneg, rate_le⟩ := rate_mem 𝒪 c √α2 Aᵀ
  have squared : rate 𝒪 c √α2 Aᵀ ^ 2 - 8 * 2⁻¹ ^ n ≤ D.success (fam (basis A)) √α2 ^ 2 := by
    have η_pos : (0 : ℝ) < 2⁻¹ ^ n := by positivity
    rcases le_total (rate 𝒪 c √α2 Aᵀ) (4 * 2⁻¹ ^ n) with tiny | large
    · nlinarith
    · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 large) (show _ ≤ D.success (fam (basis A)) √α2 by linarith) 2]
  simp only [length_basis] at found
  rw [Search.wins, PMF.pr_map]
  refine le_trans (by linarith) (found.trans (PMF.pr_mono _ fun y hy => ⟨_, rfl, ?_⟩))
  exact h.recovered_eq hN hy.2 ▸ sol_vector hy.1 hy.2

/-- The success probability is at least `ε³/16 - 2^(-Ω(n))`, as the set `𝒮'` has the proportion `ε/2 - 2^(-Ω(n))`. -/
private theorem Params.le_success (h : Params n m q α2) {𝒪 : Solver n m q N} {𝒮 : RandomFunction _ fun _ => Fin m → ℤ}
    (wins : ∀ A, WinsOn 𝒪 c α2 A (𝒮 A)) : 𝒪.finds (uniformLaw _) (readAt m q N c √α2) ^ 3 / 16 - cLoss * 2⁻¹ ^ n ≤
      𝒮.success (SIS n m q (√m / (2 * √α2))) (uniformLaw _) := by
  set ε := 𝒪.finds (uniformLaw _) (readAt m q N c √α2) with hε
  have ε_nonneg : 0 ≤ ε := 𝒪.finds_nonneg ..
  have ε_le : ε ≤ 1 := 𝒪.finds_le_one ..
  let 𝒮' : Set (Matrix (Fin n) (Fin m) (ZMod q)) := {A | ε / 2 ≤ rate 𝒪 c √α2 Aᵀ ∧ Far A}
  have proportion : ε / 2 - 2⁻¹ ^ n ≤ (uniformLaw _).prob 𝒮' := by
    have good := half_le_pr_rate 𝒪 c √α2 hε
    rw [← uniformLaw_map_transpose, PMF.pr_map] at good
    have cover := (good.trans (PMF.pr_mono (B := 𝒮' ∪ {A | ¬Far A}) _ fun A hA =>
      (em (Far A)).imp_left (And.intro hA))).trans (PMF.pr_union_le ..)
    simp only [Far, not_not] at cover
    linarith [pr_exists_short_dual_le h.prime h.samples]
  have conditional : ((ε / 2) ^ 2 / 2 - 9 * 2⁻¹ ^ n) * (uniformLaw _).prob 𝒮' ≤
      𝒮.success (SIS n m q (√m / (2 * √α2))) (uniformLaw _) := by
    rw [RandomFunction.success_eq_ex]
    refine PMF.mul_pr_le_ex (fun _ _ => PMF.pr_nonneg ..) fun A _ ⟨good, far⟩ => le_trans ?_ (wins A far)
    gcongr
  calc _ = (ε / 2) ^ 2 / 2 * (ε / 2) - 1 * 2⁻¹ ^ n - 9 * 2⁻¹ ^ n * 1 := by
        push_cast [cLoss]
        ring
    _ ≤ (ε / 2) ^ 2 / 2 * (ε / 2) - (ε / 2) ^ 2 / 2 * 2⁻¹ ^ n - 9 * 2⁻¹ ^ n * (uniformLaw _).prob 𝒮' := by
        gcongr
        · nlinarith
        · exact PMF.pr_le_one ..
    _ ≤ (ε / 2) ^ 2 / 2 * (uniformLaw _).prob 𝒮' - 9 * 2⁻¹ ^ n * (uniformLaw _).prob 𝒮' := by
        rw [← mul_sub]
        gcongr
    _ ≤ _ := (sub_mul ..).ge.trans conditional

section
variable [HMode] [Phase] [Among] [Turns] [Turns.Built] [Alphabet] [Alphabet.Built] [HSlot.Listed]
  [tests : Fact HMode.allow]
  {Γ : Ctx} {n m q N a o : Γ.ι → ℕ} [∀ i, NeZero (q i)] {c α2 : Γ.ι → ℚ} (hΓ : (QCtx.of Γ).Ok)
  (hn : PolyU Γ n) (hm : PolyU Γ m) (ha : PolyU Γ a) (ho : PolyU Γ o) (hq : Poly Γ q) (hN : Poly Γ N) (hc : Poly Γ c)
  (hα : Poly Γ α2) (reads : ∀ i, Reads (q i) (N i) (c i)) (h : ∀ i, Params (n i) (m i) (q i) (α2 i))
include hΓ hn hm ha ho hq hN hc hα reads h

/-- Regev's algorithm, with the circuit `ℬ_Q` of the algorithm `ℬ` as its oracle; the bases and `lg R` are known. -/
private theorem does_regev {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))} (hA : Poly Γ A)
    {B : ∀ i, RatMatrix (m i) (m i)} {D : ∀ i, List (QVec (m i))} {l : Γ.ι → ℕ} (hB : Poly Γ B) (hD : Poly Γ D)
    (hl : PolyU Γ l) (eB : ∀ i, B i = Common.kernelBasis (A i)) (eD : ∀ i, D i = dualL (cols (B i)))
    (el : ∀ i, l i = lgR (D i) (q i) (N i) (α2 i)) :
    HDoes Γ a o (fun _ => 1) (fun _ => 4) (fun i _ => regev (N i) (c i) (α2 i) (A i) (B i) (D i) (l i))
      fun i β => WinsOn (N := N i) (β.orc _ _) (c i) (α2 i) (A i) := by
  obtain rfl := funext el
  obtain rfl := funext eD
  obtain rfl := funext eB
  have columns : Poly Γ fun i => basis (A i) := by poly [cols]
  have fast :=
    fast_decode (Γ := Γ.all fun i => Coset (basis (A i)).length (lgR (dualL (basis (A i))) (q i) (N i) (α2 i)))
    (G := fun x => (A x.1)ᵀ) (p := fun x => 2 * n x.1) hn.weaken hm.weaken hq.weaken hN.weaken hc.weaken (by poly)
    columns.weaken hD.weaken (by poly) hl.weaken .var
  have runs := fast.hole ha.weaken ho.weaken fun _ => total_decode _
  let runs' i x := (decode (c i) (A i)ᵀ (basis (A i)) (dualL (basis (A i))) (N i) (2 * n i)
    (lgR (dualL (basis (A i))) (q i) (N i) (α2 i)) x).subst (Hole.query (a i) (o i) fun _ => secretBd (n i) (q i))
  obtain ⟨w, hw, fits⟩ := exists_width hΓ columns.un_length hl runs.feas.small
  obtain ⟨T, hT, cost, unit⟩ :=
    exists_decoding (t := runs') (j := fun _ => 1) runs hΓ ha ho (.const _) columns.un_length hl hw
      (fun i x y out => coefOf_coefBits (fits ⟨i, x, trivial⟩ y out)) tests.out
  have sample := does_unshifted (n := fun i => m i + 8) hΓ hm columns hD hα (by poly) hl hw
    (fun _ => indep_basis) (fun _ => length_basis.trans_le (Nat.le_add_right ..)) (fun _ => Nat.le_add_left ..)
    (fun i => (h i).pos) fun i => (h i).fine (reads i)
  have units : HUnits Γ a o (fun _ => 2) _
      (fun i β β' => ∀ x, (runs' i x).Dist (holeLaws β) ((boxDecoder β').law x)) T :=
    ⟨hT, cost, fun i => (unit i).1, fun i => (unit i).2.1.1, fun i => (unit i).2.2.2 _ fun _ => .asking _ _,
      fun i β _ => (unit i).2.2.1 _ β⟩
  obtain ⟨r, filled⟩ := sample.afterWriting [285, 4, 3, 2, 1] units fun i β β' β'' e law emb x => by
    simpa only [law_boxDecoder, emb.law] using law x
  let last i := recover (Common.kernelBasis (A i)) (lgR (dualL (basis (A i))) (q i) (N i) (α2 i))
  have babai {P} : Brisk (Γ.ext (fun i => Coefficients (basis (A i)).length) P) (fun _ => ⊤) fun x => last x.1 x.2.1 :=
    .bind (.step _ (by poly)) (.bind (.step _ (by poly)) (.bind (Reg09.brisk_babaiText .var
      (fun x => out_step.1 x.2.2 ▸ (isBasis_relBasis _).smul (by positivity)) (by poly))
      (.step _ (by poly [Reg09.point]))))
  refine .of_dist (filled.fast.bind (N' := fun _ => 0) (c' := fun _ => 0) (k := fun i y => (last i y).compute)
    (.silent babai)) (fun i => Follows.within (filled.follows i) fun serves =>
      serves.bind fun _ _ => .under (ans := ⊤) nofun nofun) fun i β μ env hμ => ?_
  obtain ⟨ν, hν, β', -, law, near⟩ := filled.exists_law i β env
  have output y : ((last i y).compute).Dist (holeLaws β) (.pure _) :=
    have ⟨_, meets⟩ := meets_recover (isBasis_relBasis _) _ y
    (meets.dist (O := fun e : Empty => e.elim)).subst fun e : Empty => e.elim
  rw [hμ.unique (hν.bind fun y _ => output y)]
  refine (h i).winsOn (reads i) (fun x => ?_) near
  obtain ⟨E, -, events⟩ := fast.events
  obtain ⟨κ, hκ⟩ := exists_dist_ask (events ⟨i, x, trivial⟩) (β.orc _ _)
  exact hκ.congr ((hκ.hole_query β).unique (law x))

/-- The algorithm in the proof of Theorem 4.1 for one matrix: the bases and `lg R` are computed first. -/
private theorem does_solve {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))} (hA : Poly Γ A) :
    HDoes Γ a o (fun _ => 1) (fun _ => 4) (fun i _ => solve (N i) (c i) (α2 i) (A i))
      fun i β => WinsOn (N := N i) (β.orc _ _) (c i) (α2 i) (A i) := by
  let S i : Interface := ⟨RatMatrix (m i) (m i) × List (QVec (m i)) × UnaryNumber, fun _ => Option (Fin (m i) → ℤ)⟩
  let lg i (D : List (QVec (m i))) := UnaryNumber.mk (lgR D (q i) (N i) (α2 i))
  let Known i (y : (S i).Query) := y.1 = Common.kernelBasis (A i) ∧ y.2.1 = dualL (cols y.1) ∧ y.2.2 = lg i y.2.1
  have ψ : (Γ.query S Known).Le Γ (·.1) := Ctx.Le.refl.ext
  have regev := does_regev (Γ := Γ.query S Known) hΓ.ofExt (hn.le ψ) (hm.le ψ) (ha.le ψ) (ho.le ψ) (hq.le ψ) (hN.le ψ)
    (hc.le ψ) (hα.le ψ) (fun _ => reads _) (fun _ => h _) (hA.le ψ) Poly.var.fst
    Poly.var.snd.fst Poly.var.snd.snd (·.2.2.1) (·.2.2.2.1) fun x => congrArg UnaryNumber.n x.2.2.2.2
  have entries : Small Γ (fun _ => ℚ) fun i x => ∃ z ≤ q i, x = (z : ℕ) :=
    (Small.nat_le_two_pow hq.leafCount).image (f := fun _ (z : ℕ) => (z : ℚ)) (by poly) |>.mono fun i _ ⟨z, le, e⟩ =>
      ⟨z, le.trans (lt_two_pow_leafCount (q i)).le, e⟩
  have first : Poly Γ fun i => Common.kernelBasis (A i) :=
    .resize_small (by poly) (.matrix (.fin hm) (.fin hm) entries) fun i => kernelBasis_entry (A i)
  let u i : Alg (S i) _ := (Alg.step [285, 4, 3, 1] (Common.kernelBasis (A i))).bind fun B =>
    (Alg.step [285, 4, 3, 1, 1] (dualL (cols B))).bind fun D =>
      (Alg.step [285, 4, 3, 2] (lg i D)).bind fun l => ask (S := S i) (B, D, l)
  have start i : Known i (Common.kernelBasis (A i), dualL (basis (A i)), lg i (dualL (basis (A i)))) := ⟨rfl, rfl, rfl⟩
  refine (HDoes.calling (u := u) (ok := Known) (p := fun _ _ => 4) (ans := fun _ => ⊤)
    (Q := fun i _ y => SSTX09.regev (N i) (c i) (α2 i) (A i) y.1 y.2.1 y.2.2.n)
    (L := fun i β _ => WinsOn (N := N i) (β.orc _ _) (c i) (α2 i) (A i)) regev
    (fun _ short => .bind (.step _ first) (.bind (.step _ ?dual) (.bind (.step _ ?digits)
      ((short.le Ctx.Le.refl.ext⁺).ask ?triple))))
    (fun _ => .step_bind (.step_bind (.step_bind (.ask (start _))))) fun i => total_ask_le (S := S i) _).imp' ?_
    fun _ _ _ => trivial
  case dual => poly
  case digits =>
    exact polyU_lgR hm.weaken⁺ hq.weaken⁺ hN.weaken⁺ hα.weaken⁺ .var
      fun x => out_step.1 x.2.2 ▸ out_step.1 x.1.2.2 ▸ indep_basis.latL_dualL.1
  case triple => exact Poly.var.weaken.weaken.mk (Poly.var.weaken.mk .var)
  intro i β μ env _ law
  obtain ⟨O, wins, dist⟩ := law fun _ _ => regev.exists_law ⟨i, _, start i⟩ β env
  exact dist.unique (.step_bind (.step_bind (.step_bind (.ask rfl)))) ▸ wins _

omit hΓ hn hm ha ho hq hN hc hα reads h in
/-- [SSTX09] Theorem 4.1, for boxes: the algorithm is an oracle `𝒮` for SIS that succeeds with probability
`ε³/16 - 2^(-Ω(n))`, where `ε` is the success probability of the box. -/
theorem exists_does_solve (hΓ : (QCtx.of Γ).Ok) (hn : PolyU Γ n) (hm : PolyU Γ m) (ha : PolyU Γ a) (ho : PolyU Γ o)
    (hq : Poly Γ q) (hN : Poly Γ N) (hc : Poly Γ c) (hα : Poly Γ α2) (reads : ∀ i, Reads (q i) (N i) (c i))
    (h : ∀ i, Params (n i) (m i) (q i) (α2 i)) :
    ∃ 𝒮 : ∀ i, HBox (a i) (o i) → RandomFunction (Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))) fun _ => Fin (m i) → ℤ,
    HDoes (Γ.all fun i => Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))) (a ·.1) (o ·.1) (fun _ => 1) (fun _ => 4)
      (fun x _ => solve (N x.1) (c x.1) (α2 x.1) x.2.1) (fun x β μ => μ = 𝒮 x.1 β x.2.1) ∧
    ∀ i β, Among.ok β.env →
      (β.orc _ fun _ => Secret (n i) (q i)).finds (uniformLaw _) (readAt (m i) (q i) (N i) (c i) √(α2 i)) ^ 3 / 16 -
        cLoss * 2⁻¹ ^ n i ≤ (𝒮 i β).success (SIS (n i) (m i) (q i) (√(m i) / (2 * √(α2 i)))) (uniformLaw _) := by
  obtain ⟨L, wins, does⟩ := (does_solve (Γ := Γ.all fun i => Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i)))
    (hΓ.extPar ..) hn.weaken hm.weaken ha.weaken ho.weaken hq.weaken hN.weaken hc.weaken hα.weaken (fun _ => reads _)
    (fun _ => h _) .var).exists_laws
  exact ⟨fun i β A => L ⟨i, A, trivial⟩ β, does,
    fun i β env => (h i).le_success fun A => (wins ⟨i, A, trivial⟩ β env).1⟩

/-- The algorithm answers the queries of `t`. -/
theorem does_via_solve {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {bd : Γ.ι → ℕ}
    {t : ∀ i, Alg (Ask (Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))) fun _ => Fin (m i) → ℤ) (γ i)}
    (ht : Fast Γ (fun i _ => bd i) t) :
    ∃ calls, HDoes Γ a o (fun _ => 1) calls (fun i _ => .via (fun _ => bd i) (t i) (solve (N i) (c i) (α2 i)))
      fun i β μ => ∃ 𝒮 : RandomFunction _ _,
        (β.orc _ fun _ => Secret (n i) (q i)).finds (uniformLaw _) (readAt (m i) (q i) (N i) (c i) √(α2 i)) ^ 3 / 16 -
          cLoss * 2⁻¹ ^ n i ≤ 𝒮.success (SIS (n i) (m i) (q i) (√(m i) / (2 * √(α2 i)))) (uniformLaw _) ∧
        (t i).Dist (askLaws (fun _ => bd i) 𝒮.spec) μ := by
  obtain ⟨𝒮, answers, success⟩ := exists_does_solve hΓ hn hm ha ho hq hN hc hα reads h
  obtain ⟨E, -, events⟩ := ht.events
  refine ⟨_, (HDoes.via (c := fun _ => 4) (Q := fun i _ => solve (N i) (c i) (α2 i))
    (L := fun i β A μ => μ = 𝒮 i β A) answers ht (fun _ q _ => by cases q <;> trivial)
    fun i => (count_le_events fun q => by cases q <;> simp).trans (events i)).imp' fun i β μ env _ law => ?_⟩
  obtain ⟨𝒪, same, dist⟩ := law fun _ no => (no trivial).elim
  exact ⟨𝒮 i β, success i β env, funext same ▸ dist⟩

end

end QL.SSTX09

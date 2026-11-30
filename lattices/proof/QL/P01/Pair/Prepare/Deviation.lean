/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.Estimates
import QL.LinAlg.Positive.Factor
import QL.Num.Logs.Basic
import QL.P01.Pair.Prepare.Gradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import QL.Prob.Pmf.TwoSteps
import QL.P01.Pair.Prepare.Law
import QL.LinAlg.Form.Rational
import QL.Prob.Tail.Chernoff
import QL.LinAlg.Matrix.Inverse

/-! # The probability of recovery (Section 34.3)

Lemma 34.7 (the mean), Lemma 34.8 (the tail), and the error of the preparation (Section 34.4, Step 2). -/

public section

namespace QL.Pair

open Real

variable {ι : Type} [Fintype ι] {r ν d : ℕ}

/-! ## Lemma 34.7, Step 1 -/

section Identity

variable {S : Matrix ι ι ℚ} {L : Submodule ℤ (ι → ℚ)} {sSq : ℚ} (hS : S.PosDef)
include hS

/-- `X̄` in the coordinates of a basis. -/
private theorem ex_law_mul_sin_eq {e : Fin r → ι → ℚ} (he : IsBasis e L ℚ) (hs : 0 < sSq) (χ u : ι → ℚ) :
    (law S L sSq).expectation (fun y => (S.bilin y u : ℚ) * sin (2 * π * (S.bilin y χ : ℚ))) =
      (formLaw (coordForm S e sSq) 0).expectation fun z =>
        (fun k => (z k : ℝ)) ⬝ᵥ co S e u * sin (2 * π * ((fun k => (z k : ℝ)) ⬝ᵥ co S e χ)) := by
  simp only [law_eq_map hS he hs, PMF.ex_map_eq, he.coe_point, dotProduct_co]

variable [L.IsLattice ℚ]

/-- `ρ_{1/s}(L^♯)` in the coordinates of the dual basis. -/
private theorem gaussianSum_sharp_eq {e : Fin r → ι → ℚ} (he : IsBasis e L ℚ) (hs : 0 < sSq) :
    gaussianSum (fun ξ : sharp S L => (quad S ξ : ℚ) * sSq) = formMass (coordForm S e sSq)⁻¹ 0 := by
  have dual : IsBasis (S.bilin.dualFamily e) (sharp S L) ℚ := isBasis_sharp_dualFam hS he
  have co_dual (z : Fin _ → ℤ) (k) : (z k : ℝ) = co S e (dual.point z) k :=
    dual.coe_point z ▸ congrFun (co_latPoint_dualFam hS he z).symm k
  rw [← gaussianSum_equiv dual.point.toEquiv]
  simp only [formMass_zero, co_dual, quad_coordForm_inv hS he hs, mul_comm (sSq : ℝ), LinearEquiv.coe_toEquiv]

/-- The sum over `L^♯` in the same coordinates. -/
private theorem tsum_sharp_eq {e : Fin r → ι → ℚ} (he : IsBasis e L ℚ) (hs : 0 < sSq) (χ u : ι → ℚ) :
    sSq * ∑' ξ : sharp S L, (S.bilin (χ - ξ) u : ℚ) * exp (-π * ((quad S (ξ - χ) : ℚ) * sSq)) =
      ∑' w : Fin r → ℤ, exp (-π * quad (coordForm S e sSq)⁻¹ fun k => w k - co S e χ k) *
        (coordForm S e sSq)⁻¹.bilin (fun k => co S e χ k - w k) (co S e u) := by
  have dual : IsBasis (S.bilin.dualFamily e) (sharp S L) ℚ := isBasis_sharp_dualFam hS he
  have co_dual (z : Fin _ → ℤ) (k) : (z k : ℝ) = co S e (dual.point z) k :=
    dual.coe_point z ▸ congrFun (co_latPoint_dualFam hS he z).symm k
  rw [← dual.point.toEquiv.tsum_eq, ← tsum_mul_left]
  simp only [co_dual, ← Pi.sub_def, ← co_sub, pair_coordForm_inv hS he hs, quad_coordForm_inv hS he hs,
    mul_comm (sSq : ℝ), LinearEquiv.coe_toEquiv]
  exact tsum_congr fun _ => by ring

/-- Step 1 in the proof of Lemma 34.7: the identity for `X̄`. -/
theorem ex_law_mul_sin (hs : 0 < sSq) (χ u : ι → ℚ) :
    (law S L sSq).expectation (fun y => (S.bilin y u : ℚ) * sin (2 * π * (S.bilin y χ : ℚ))) =
      sSq / gaussianSum (fun ξ : sharp S L => (quad S ξ : ℚ) * sSq) *
        ∑' ξ : sharp S L, (S.bilin (χ - ξ) u : ℚ) * exp (-π * ((quad S (ξ - χ) : ℚ) * sSq)) := by
  obtain ⟨e, he⟩ := exists_isBasis (L := L) rfl
  rw [ex_law_mul_sin_eq hS he hs, ex_mul_sin (posDef_coordForm hS he hs), div_mul_eq_mul_div, tsum_sharp_eq hS he hs,
    gaussianSum_sharp_eq hS he hs]

end Identity

/-! ## Lemma 34.7, Step 2 -/

/-- Proof of 34.7, Step 2, the display; `m = ρ_{1/s}(L^♯)`, and `η` bounds the terms for `ξ ≠ 0`, divided by `ϖ`. -/
private theorem abs_weight_mul_sub_le {x b m δ η ν : ℝ} (hν : 1 ≤ ν) (hm : 1 ≤ m) (le : m ≤ 1 + δ)
    (near : |x * m - b| ≤ η) : |(ν - 1) / ν * x - b| ≤ |b| * (1 / ν + δ) + η := by
  have weight_nonneg : 0 ≤ (ν - 1) / (ν * m) := by num
  have weight_le : (ν - 1) / (ν * m) ≤ 1 := (div_le_one (by num)).2 (by nlinarith)
  have le_inv : 1 - δ ≤ 1 / m := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (m - 1)]
  have defect_le : 1 - (ν - 1) / (ν * m) ≤ 1 / ν + δ :=
    calc 1 - (ν - 1) / (ν * m) = 1 - (ν - 1) / ν * (1 / m) := by field_simp
      _ ≤ 1 - (ν - 1) / ν * (1 - δ) := by gcongr
      _ = 1 / ν + δ - δ / ν := by field_simp; ring
      _ ≤ 1 / ν + δ := sub_le_self _ (div_nonneg (by linarith) (by linarith))
  calc |(ν - 1) / ν * x - b| = |(ν - 1) / (ν * m) * (x * m - b) - (1 - (ν - 1) / (ν * m)) * b| := by
        congr 1
        field
    _ ≤ (ν - 1) / (ν * m) * |x * m - b| + (1 - (ν - 1) / (ν * m)) * |b| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg weight_nonneg, abs_of_nonneg (sub_nonneg.2 weight_le)]
    _ ≤ 1 * η + (1 / ν + δ) * |b| := by gcongr ?_ * ?_ + ?_ * _
    _ = |b| * (1 / ν + δ) + η := by ring

variable {D : Input ι r} {RM : ℝ} {aSq R₁Sq : ℚ}

namespace Input

/-- `X = b(y, u) sin(2π b(y, ẽ'_i))` -/
private noncomputable def sinTerm (D : Input ι r) (i : Fin r) (u : ι → ℚ) (y : D.L) : ℝ :=
  (D.S.bilin y u : ℚ) * sin (2 * π * (D.S.bilin y (D.S.bilin.gramSchmidt D.e' i) : ℚ))

/-- `X̄`, the expectation of `X` for `y ∼ 𝒟_{L,s}`. -/
private noncomputable def sinMean (D : Input ι r) (sSq : ℚ) (i : Fin r) (u : ι → ℚ) : ℝ :=
  (law D.S D.L sSq).expectation (D.sinTerm i u)

namespace Data

variable (h : D.Data RM d ν aSq R₁Sq) (i : Fin r)
include h

/-- Proof of 34.7, Step 2: `‖ξ‖ ≥ 1 / R₁ ≥ 8 ‖χ‖` for `ξ ∈ L^♯ ∖ 0` with the coordinates `w`. -/
private theorem mul_quad_co_le {w : Fin r → ℤ} (hw : w ≠ 0) :
    64 * quad (coordForm D.S D.e (aSq * R₁Sq))⁻¹ (co D.S D.e (D.S.bilin.gramSchmidt D.e' i)) ≤
      quad (coordForm D.S D.e (aSq * R₁Sq))⁻¹ fun k => w k := by
  have := h.latL
  have s_pos : (0 : ℝ) < (aSq * R₁Sq : ℚ) := mod_cast h.sSq_pos
  have le_one : R₁Sq * (64 * (quad D.S (D.S.bilin.gramSchmidt D.e' i) : ℚ) : ℝ) ≤ 1 :=
    calc R₁Sq * (64 * (quad D.S (D.S.bilin.gramSchmidt D.e' i) : ℚ) : ℝ)
        = (8 * √R₁Sq * len D.S (D.S.bilin.gramSchmidt D.e' i)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_sqrt (mod_cast h.R₁_pos.le), sq_sqrt (mod_cast h.posDef.quad_nonneg _)]
          ring
      _ ≤ (8 * √R₁Sq * RM) ^ 2 := by gcongr; exact h.len_gs_le i
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) h.RM_nonneg) h.modulus
  have one_le : (1 : ℝ) ≤ R₁Sq * quad ((gramOn D.S.bilin D.e).map (Rat.cast : ℚ → ℝ))⁻¹ fun k => w k :=
    one_le_mul_quad_inv (Matrix.posDef_map_ratCast_iff.2 (h.posDef.isInner.posDef h.isBasis_e.indep))
      (fun k => (gsSq_map (Rat.castHom ℝ) _ k).trans_le (Rat.cast_le.2 (h.gsSq_le k))) hw
  rw [quad_coordForm_inv h.posDef h.isBasis_e h.sSq_pos, Matrix.inv_smul_of_ne (inv_pos.2 s_pos).ne', inv_inv,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  gcongr
  exact le_of_mul_le_mul_left (le_one.trans one_le) (mod_cast h.R₁_pos)

@[sign] private theorem one_le_number : (1 : ℝ) ≤ ν := mod_cast h.one_le.trans h.classData.le_ν

variable [DecidableEq ι] in
/-- Proof of 34.7, Step 2, the display: the term for `ξ = 0` is `b(χ, u) ϱ`, and `1 ≤ ρ_{1/s}(L^♯) ≤ 1 + δ`. -/
private theorem mean_display (u : ι → ℚ) :
    |(ν - 1) * D.sinMean (aSq * R₁Sq) i u / (ν * D.varpi (aSq * R₁Sq) i) -
      (D.S.bilin (D.S.bilin.gramSchmidt D.e' i) u : ℚ)| ≤
      |((D.S.bilin (D.S.bilin.gramSchmidt D.e' i) u : ℚ) : ℝ)| * (1 / ν + D.delta (aSq * R₁Sq)) +
        0.35 * (√(aSq * R₁Sq : ℚ) * len D.S u) * D.delta (aSq * R₁Sq) / D.varpi (aSq * R₁Sq) i := by
  have := h.latL
  have varpi_pos := h.varpi_pos i
  have posDef := posDef_coordForm h.posDef h.isBasis_e h.sSq_pos
  have delta_eq := dualMass_eq h.posDef h.isBasis_e h.sSq_pos
  have mass_le : formMass (coordForm D.S D.e (aSq * R₁Sq))⁻¹ 0 ≤ 1 + D.delta (aSq * R₁Sq) := by
    rw [delta, delta_eq, add_sub_cancel]
    refine formMass_anti (posDef.inv.smul (by norm_num)) (fun x => ?_) 0
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left (posDef.inv.quad_nonneg x) (by norm_num)
  have identity := ex_law_mul_sin (L := D.L) h.posDef h.sSq_pos (D.S.bilin.gramSchmidt D.e' i) u
  rw [div_mul_eq_mul_div, gaussianSum_sharp_eq h.posDef h.isBasis_e h.sSq_pos,
    eq_div_iff (formMass_pos posDef.inv 0).ne'] at identity
  have terms_le := abs_tsum_pair_sub_le posDef.inv (fun _ => h.mul_quad_co_le i) (co D.S D.e u)
  rw [← tsum_sharp_eq h.posDef h.isBasis_e h.sSq_pos, ← identity] at terms_le
  simp only [← delta_eq, ← rho_eq,
    pair_coordForm_inv h.posDef h.isBasis_e h.sSq_pos, quad_coordForm_inv h.posDef h.isBasis_e h.sSq_pos] at terms_le
  rw [sqrt_mul (mod_cast h.sSq_pos.le), ← mul_assoc, mul_comm (D.rho _ i)] at terms_le
  rw [mul_div_mul_comm]
  refine abs_weight_mul_sub_le h.one_le_number (one_le_formMass posDef.inv) mass_le ?_
  rw [div_mul_eq_mul_div, div_sub' varpi_pos.ne', abs_div, abs_of_pos varpi_pos]
  gcongr
  exact terms_le

/-- Proof of 34.7, Step 2: `|b(χ, u)| ≤ ‖χ‖ s_* = s ‖χ‖ Q ≤ Q / (4 ϱ)`. -/
private theorem abs_pair_gs_le {u : ι → ℚ} (short : len D.S u ≤ radius r d (aSq * R₁Sq)) :
    |((D.S.bilin (D.S.bilin.gramSchmidt D.e' i) u : ℚ) : ℝ)| ≤ ratio r d / (4 * D.rho (aSq * R₁Sq) i) := by
  have s_nonneg : (0 : ℝ) ≤ (aSq * R₁Sq : ℚ) := mod_cast h.sSq_pos.le
  have quarter : √(aSq * R₁Sq : ℚ) * len D.S (D.S.bilin.gramSchmidt D.e' i) * D.rho (aSq * R₁Sq) i ≤ 1 / 4 := by
    rw [← sqrt_mul s_nonneg, rho_eq]
    exact sqrt_mul_exp_le_quarter (mul_nonneg s_nonneg (mod_cast h.posDef.quad_nonneg _))
  calc |((D.S.bilin (D.S.bilin.gramSchmidt D.e' i) u : ℚ) : ℝ)|
      ≤ len D.S (D.S.bilin.gramSchmidt D.e' i) * len D.S u := by
        rw [← sqrt_mul (mod_cast h.posDef.quad_nonneg _)]
        exact abs_le_sqrt (mod_cast bilin_sq_le h.posDef.posSemidef _ u)
    _ ≤ len D.S (D.S.bilin.gramSchmidt D.e' i) * radius r d (aSq * R₁Sq) := by gcongr
    _ = √(aSq * R₁Sq : ℚ) * len D.S (D.S.bilin.gramSchmidt D.e' i) * ratio r d := by rw [radius_eq h.sSq_pos.le]; ring
    _ ≤ ratio r d / (4 * D.rho (aSq * R₁Sq) i) := by logs

variable [DecidableEq ι]

/-- `24 d Q² ≤ ν ϱ`, by (34.1) and `ϱ ≤ 1`. -/
private theorem le_mul_rho : 24 * d * ratio r d ^ 2 ≤ ν * D.rho (aSq * R₁Sq) i := by
  logs [h.estimates.le_mul_rho_sq i, h.rho_le_one i]

/-- Proof of 34.7, last sentence: `(Q / ϱ) (1 / (4ν) + 0.6 δ) ≤ 1 / (96 d) + 0.056`, by (34.1). -/
private theorem mean_numbers : ratio r d / D.rho (aSq * R₁Sq) i * (1 / (4 * ν) + 0.6 * D.delta (aSq * R₁Sq)) ≤
    1 / (96 * d) + 0.056 := by
  have samples : ratio r d / D.rho (aSq * R₁Sq) i * (1 / (4 * ν)) ≤ 1 / (96 * d) := by
    logs [h.le_mul_rho i, h.nine_le]
  have mass : ratio r d / D.rho (aSq * R₁Sq) i * D.delta (aSq * R₁Sq) ≤ 0.093 := by logs [h.estimates.delta_le i]
  linarith

omit h in
/-- PAPER. Lemma 34.7, in the situation of Theorem 34.3. -/
theorem mean (h : D.Data RM d ν aSq R₁Sq) (i : Fin r) {u : ι → ℚ} (_hu : u ∈ D.L)
    (short : len D.S u ≤ radius r d (aSq * R₁Sq)) :
    |(ν - 1) * (law D.S D.L (aSq * R₁Sq)).expectation
        (fun y => (D.S.bilin y u : ℚ) * sin (2 * π * (D.S.bilin y (D.S.bilin.gramSchmidt D.e' i) : ℚ))) /
      (ν * D.varpi (aSq * R₁Sq) i) - (D.S.bilin (D.S.bilin.gramSchmidt D.e' i) u : ℚ)| ≤ 1 / (96 * d) + 0.056 := by
  have delta_nonneg : 0 ≤ D.delta (aSq * R₁Sq) := gaussianSum_nonneg _
  have s_pos : (0 : ℝ) < (aSq * R₁Sq : ℚ) := mod_cast h.sSq_pos
  have radius_div : √(aSq * R₁Sq : ℚ) * radius r d (aSq * R₁Sq) / D.varpi (aSq * R₁Sq) i =
      ratio r d / D.rho (aSq * R₁Sq) i := by
    rw [radius_eq h.sSq_pos.le, ← mul_assoc, mul_self_sqrt s_pos.le, varpi, mul_div_mul_left _ _ s_pos.ne']
  refine (h.mean_display i u).trans ?_
  calc _ ≤ ratio r d / (4 * D.rho (aSq * R₁Sq) i) * (1 / ν + D.delta (aSq * R₁Sq)) +
        0.35 * (√(aSq * R₁Sq : ℚ) * radius r d (aSq * R₁Sq)) * D.delta (aSq * R₁Sq) / D.varpi (aSq * R₁Sq) i := by
        gcongr ?_ * _ + _ * (_ * ?_) * _ / _
        exact h.abs_pair_gs_le i short
    _ = ratio r d / (4 * D.rho (aSq * R₁Sq) i) * (1 / ν + D.delta (aSq * R₁Sq)) +
        0.35 * D.delta (aSq * R₁Sq) * (ratio r d / D.rho (aSq * R₁Sq) i) := by rw [← radius_div]; ring
    _ = ratio r d / D.rho (aSq * R₁Sq) i * (1 / (4 * ν) + 0.6 * D.delta (aSq * R₁Sq)) := by ring
    _ ≤ 1 / (96 * d) + 0.056 := h.mean_numbers i

end Data

end Input

/-! ## Lemma 34.8: exponential moments (second paragraph of the proof) -/

section Moments

variable {α κ : Type} {μ : PMF α} {X t : α → ℝ} {σSq : ℝ}

/-- `𝔼 cosh ϑX` is the mean of `𝔼 e^(ϑX)` and `𝔼 e^(-ϑX)`. -/
private theorem ex_cosh (hX : ∀ θ, μ.HasEx fun a => exp (θ * X a)) (θ : ℝ) : (μ.expectation fun a => cosh (θ * X a)) =
    ((μ.expectation fun a => exp (θ * X a)) + μ.expectation fun a => exp (-θ * X a)) / 2 := by
  simp only [cosh_eq, ← neg_mul, PMF.ex_div_const, (hX θ).ex_add (hX (-θ))]

/-- What the proof of 34.8 uses of `X` and `t`: `|X| ≤ |t|`, `t` and `-t` have the same distribution, and Lemma A.4. -/
structure SymmMajorant (μ : PMF α) (X t : α → ℝ) (σSq : ℝ) : Prop where
  abs_le (a) : |X a| ≤ |t a|
  symm : μ.map (fun a => -t a) = μ.map t
  hasEx (θ) : μ.HasEx fun a => exp (θ * t a)
  ex_le (θ) : (μ.expectation fun a => exp (θ * t a)) ≤ exp (θ ^ 2 * σSq / (4 * π))

namespace SymmMajorant

variable (h : SymmMajorant μ X t σSq) (θ : ℝ)
include h

private theorem cosh_le (a : α) : cosh (θ * X a) ≤ cosh (θ * t a) := by
  rw [cosh_le_cosh, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.abs_le a) (abs_nonneg θ)

private theorem hasEx_cosh_right : μ.HasEx fun a => cosh (θ * t a) := by
  simpa only [cosh_eq, ← neg_mul] using ((h.hasEx θ).add (h.hasEx (-θ))).div_const 2

private theorem hasEx_of_le {f : α → ℝ} (le : ∀ a, |f a| ≤ 2 * cosh (θ * X a)) : μ.HasEx f :=
  (PMF.HasEx.bdd_mul (.const 2) (h.hasEx_cosh_right θ)).of_le fun a _ => (le a).trans (by linarith [h.cosh_le θ a])

private theorem hasEx_exp : μ.HasEx fun a => exp (θ * X a) :=
  h.hasEx_of_le θ fun a => by linarith [abs_exp (θ * X a), cosh_eq (θ * X a), exp_pos (-(θ * X a))]

/-- The display in the proof of Lemma 34.8. -/
private theorem ex_exp_sub_le :
    (μ.expectation fun a => exp (θ * (X a - μ.expectation X))) ≤ exp (θ ^ 2 * σSq / (2 * π)) := by
  have nonneg (η : ℝ) (f : α → ℝ) : 0 ≤ μ.expectation fun a => exp (η * f a) := PMF.ex_nonneg fun _ => (exp_pos _).le
  have hasEx_mul : μ.HasEx fun a => -θ * X a := h.hasEx_of_le (-θ) fun a => by
    linarith [add_one_le_exp |-θ * X a|, cosh_abs (-θ * X a), cosh_eq |-θ * X a|, exp_pos (-|-θ * X a|)]
  have hasEx_cosh : μ.HasEx fun a => cosh (θ * X a) :=
    h.hasEx_of_le θ fun a => by linarith [abs_of_pos (cosh_pos (θ * X a)), cosh_pos (θ * X a)]
  have jensen : exp (-θ * μ.expectation X) ≤ μ.expectation fun a => exp (-θ * X a) :=
    μ.ex_const_mul (-θ) X ▸ PMF.exp_ex_le hasEx_mul (h.hasEx_exp (-θ))
  have reflect : (μ.expectation fun a => exp (-θ * t a)) = μ.expectation fun a => exp (θ * t a) := by
    rw [← μ.ex_map_eq t fun x => exp (θ * x), ← h.symm, PMF.ex_map_eq]
    simp only [neg_mul, mul_neg]
  have am_gm (x y : ℝ) : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  calc (μ.expectation fun a => exp (θ * (X a - μ.expectation X)))
      = (μ.expectation fun a => exp (θ * X a)) * exp (-θ * μ.expectation X) := by
        simp only [sub_eq_add_neg, mul_add, exp_add, PMF.ex_mul_const, mul_neg, neg_mul]
    _ ≤ (μ.expectation fun a => exp (θ * X a)) * μ.expectation fun a => exp (-θ * X a) := by gcongr; exact nonneg θ X
    _ ≤ (μ.expectation fun a => cosh (θ * X a)) ^ 2 := ex_cosh h.hasEx_exp θ ▸ am_gm _ _
    _ ≤ (μ.expectation fun a => cosh (θ * t a)) ^ 2 := by
        gcongr
        · exact PMF.ex_nonneg fun _ => (cosh_pos _).le
        · exact PMF.ex_le_ex (fun a _ => h.cosh_le θ a) hasEx_cosh (h.hasEx_cosh_right θ)
    _ = (μ.expectation fun a => exp (θ * t a)) ^ 2 := by rw [ex_cosh h.hasEx, reflect, add_self_div_two]
    _ ≤ exp (θ ^ 2 * σSq / (4 * π)) ^ 2 := by
        gcongr
        · exact nonneg θ t
        · exact h.ex_le θ
    _ = exp (θ ^ 2 * σSq / (2 * π)) := by rw [sq (exp _), ← exp_add]; ring_nf

variable [Fintype κ] [DecidableEq κ] (hσ : 0 ≤ σSq) (j : κ)
include hσ

/-- Proof of 34.8: Markov's inequality for `exp (ϑ ∑_{j' ≠ j} (X_{j'} - X̄))`. -/
private theorem pr_le_mul_sum (τ : ℝ) :
    (PMF.pi fun _ : κ => μ).prob {Y | τ ≤ θ * ∑ i ∈ Finset.univ.erase j, (X (Y i) - μ.expectation X)} ≤
      exp (Fintype.card κ * (θ ^ 2 * σSq / (2 * π)) - τ) := by
  let term (i : κ) (a : α) : ℝ := if i = j then 0 else θ * (X a - μ.expectation X)
  have sum_term (Y : κ → α) : ∑ i, term i (Y i) = θ * ∑ i ∈ Finset.univ.erase j, (X (Y i) - μ.expectation X) := by
    simp only [term, Finset.sum_ite, Finset.filter_ne', Finset.sum_const_zero, zero_add, Finset.mul_sum]
  have hasEx (i : κ) : μ.HasEx fun a => exp (term i a) := by
    unfold term
    split
    · exact .const _
    · simpa only [mul_sub, exp_sub] using (h.hasEx_exp θ).div_const _
  have ex_le (i : κ) : (μ.expectation fun a => exp (term i a)) ≤ exp (θ ^ 2 * σSq / (2 * π)) := by
    unfold term
    split
    · rw [PMF.ex_const]
      gcongr
      positivity
    · exact h.ex_exp_sub_le θ
  simpa only [sum_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    PMF.pr_pi_le_sum_of_ex_exp (fun _ : κ => μ) ex_le τ hasEx

/-- Proof of 34.8: Markov's inequality for `ϑ` and `-ϑ`. -/
private theorem pr_le_abs_sum {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) :
    (PMF.pi fun _ : κ => μ).prob {Y | b ≤ |∑ i ∈ Finset.univ.erase j, (X (Y i) - μ.expectation X)|} ≤
      2 * exp (Fintype.card κ * (θ ^ 2 * σSq / (2 * π)) - θ * b) := by
  have split {x : ℝ} (hx : b ≤ |x|) : θ * b ≤ θ * x ∨ θ * b ≤ -θ * x := by
    rw [neg_mul, ← mul_neg]
    exact (le_abs.1 hx).imp (mul_le_mul_of_nonneg_left · hθ) (mul_le_mul_of_nonneg_left · hθ)
  refine (PMF.pr_mono _ fun Y hY => split hY).trans ((PMF.pr_union_le ..).trans ?_)
  rw [two_mul]
  exact add_le_add (h.pr_le_mul_sum θ hσ j _) (neg_sq θ ▸ h.pr_le_mul_sum (-θ) hσ j _)

end SymmMajorant

end Moments

/-! ## Lemma 34.8 -/

namespace Input

/-- `S = |∑_{j' ≠ j} (X_{j'} - X̄)| / (ν ϖ_i)` -/
private noncomputable def spread (D : Input ι r) (sSq : ℚ) (i : Fin r) (j : Fin ν) (u : D.L) (Y : Fin ν → D.L) : ℝ :=
  |∑ j' ∈ Finset.univ.erase j, (D.sinTerm i u (Y j') - D.sinMean sSq i u)| / (ν * D.varpi sSq i)

/-- The sum in (Approximation), for `y_j = u`. -/
private theorem sum_update (D : Input ι r) (i : Fin r) (j : Fin ν) (u : D.L) (Y : Fin ν → D.L) :
    ∑ j', sin (2 * π * (D.S.bilin (Function.update Y j u j') (D.S.bilin.gramSchmidt D.e' i) : ℚ)) *
        (D.S.bilin (Function.update Y j u j') (Function.update Y j u j) : ℚ) =
      D.sinTerm i u u + ∑ j' ∈ Finset.univ.erase j, D.sinTerm i u (Y j') := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, mul_comm]
  refine congrArg _ (Finset.sum_congr rfl fun j' hj' => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj'), mul_comm, sinTerm]

namespace Data

variable [DecidableEq ι] (h : D.Data RM d ν aSq R₁Sq)
include h

section Deviation

variable (i : Fin r) (j : Fin ν) {u : D.L} (hu : len D.S u ≤ radius r d (aSq * R₁Sq))
include hu

omit [DecidableEq ι] in
private theorem quad_le_radius_sq : ((quad D.S u : ℚ) : ℝ) ≤ (aSq * R₁Sq : ℚ) * ratio r d ^ 2 :=
  calc ((quad D.S u : ℚ) : ℝ) ≤ radius r d (aSq * R₁Sq) ^ 2 := (sqrt_le_iff.1 hu).2
    _ = (aSq * R₁Sq : ℚ) * ratio r d ^ 2 := by rw [radius_eq h.sSq_pos.le, mul_pow, sq_sqrt (mod_cast h.sSq_pos.le)]

/-- Proof of 34.8: the term for `j' = j` is at most `s_*²/(νϖ) = Q²/(νϱ) ≤ 1/(24d) ≤ 1/216`. -/
private theorem abs_term_div_le : |D.sinTerm i u u| / (ν * D.varpi (aSq * R₁Sq) i) ≤ 1 / 216 := by
  have quad_nonneg : (0 : ℝ) ≤ (quad D.S u : ℚ) := mod_cast h.posDef.quad_nonneg _
  have term_le : |D.sinTerm i u u| ≤ (aSq * R₁Sq : ℚ) * ratio r d ^ 2 := by
    rw [sinTerm, abs_mul, bilin_self, abs_of_nonneg quad_nonneg]
    exact (mul_le_of_le_one_right quad_nonneg (abs_sin_le_one _)).trans (h.quad_le_radius_sq hu)
  calc |D.sinTerm i u u| / (ν * D.varpi (aSq * R₁Sq) i)
      ≤ (aSq * R₁Sq : ℚ) * ratio r d ^ 2 / (ν * ((aSq * R₁Sq : ℚ) * D.rho (aSq * R₁Sq) i)) := by
        rw [varpi]
        gcongr
    _ = ratio r d ^ 2 / (ν * D.rho (aSq * R₁Sq) i) := by field_simp
    _ ≤ 1 / (24 * d) := by logs [h.le_mul_rho i, h.nine_le]
    _ ≤ 1 / 216 := by logs [h.nine_le]

/-- Proof of 34.8: the left-hand side of (Approximation) is at most `1/216 + S + 0.06`, by Lemma 34.7; so the inequality
holds if `S < 1/4`. -/
private theorem approx_of_spread_lt {Y : Fin ν → D.L} (small : D.spread (aSq * R₁Sq) i j u Y < 1 / 4) :
    D.Approx (aSq * R₁Sq) (Function.update Y j u) i j := by
  have scale_pos : 0 < ν * D.varpi (aSq * R₁Sq) i := mul_pos (mod_cast j.pos) (h.varpi_pos i)
  set scale : ℝ := ν * D.varpi (aSq * R₁Sq) i
  set mean : ℝ := D.sinMean (aSq * R₁Sq) i u
  set target : ℝ := ((D.S.bilin (D.S.bilin.gramSchmidt D.e' i) u : ℚ) : ℝ)
  set centered : ℝ := ∑ j' ∈ Finset.univ.erase j, (D.sinTerm i u (Y j') - mean)
  have bias_le : |(ν - 1) * mean / scale - target| ≤ 0.06 := (h.mean i u.2 hu).trans (by logs [h.nine_le])
  have sum_eq : ∑ j' ∈ Finset.univ.erase j, D.sinTerm i u (Y j') = centered + (ν - 1) * mean := by
    simp [centered, Nat.cast_pred j.pos]
  rw [Approx, sum_update, sum_eq, Function.update_self]
  calc |1 / scale * (D.sinTerm i u u + (centered + (ν - 1) * mean)) - target|
      = |D.sinTerm i u u / scale + centered / scale + ((ν - 1) * mean / scale - target)| := by ring_nf
    _ ≤ |D.sinTerm i u u / scale| + |centered / scale| + |(ν - 1) * mean / scale - target| := abs_add_three ..
    _ = |D.sinTerm i u u| / scale + D.spread (aSq * R₁Sq) i j u Y + |(ν - 1) * mean / scale - target| := by
        rw [abs_div, abs_div, abs_of_pos scale_pos, spread]
    _ ≤ 1 / 216 + D.spread (aSq * R₁Sq) i j u Y + 0.06 := by
        gcongr ?_ + _ + ?_
        exact h.abs_term_div_le i hu
    _ < 3 / 8 := by linarith

omit [DecidableEq ι] in
/-- Proof of 34.8: `X` and `t = b(y, u)`, with `σ² = s² s_*²`; the moments of `t` by Lemma A.4 for `v = ϑ u`. -/
private theorem symmMajorant : SymmMajorant (law D.S D.L (aSq * R₁Sq)) (D.sinTerm i u) (fun y => (D.S.bilin y u : ℚ))
    ((aSq * R₁Sq : ℚ) * ((aSq * R₁Sq : ℚ) * ratio r d ^ 2)) :=
  have := h.latL
  { abs_le y := (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    symm := by
      conv_rhs => rw [← map_neg_law h.posDef h.isBasis_e h.sSq_pos, PMF.map_comp]
      simp [Function.comp_def]
    hasEx θ := (law_ex_exp h.posDef h.isBasis_e h.sSq_pos u θ).1
    ex_le θ := by
      refine (law_ex_exp h.posDef h.isBasis_e h.sSq_pos u θ).2.trans ?_
      gcongr
      exact h.quad_le_radius_sq hu }

/-- Proof of 34.8, last sentence: Markov's inequality for `ϑ = ± π ϖ / (4 σ²)`. -/
private theorem pr_le_spread : (PMF.pi fun _ : Fin ν => law D.S D.L (aSq * R₁Sq)).prob
    {Y | 1 / 4 ≤ D.spread (aSq * R₁Sq) i j u Y} ≤ 2 * exp (-d) := by
  have varpi_pos : 0 < D.varpi (aSq * R₁Sq) i := h.varpi_pos i
  have ν_pos : (0 : ℝ) < ν := mod_cast j.pos
  simp only [spread, le_div_iff₀ (mul_pos ν_pos varpi_pos)]
  set σSq : ℝ := (aSq * R₁Sq : ℚ) * ((aSq * R₁Sq : ℚ) * ratio r d ^ 2) with hσ
  set ϖ : ℝ := D.varpi (aSq * R₁Sq) i with hϖ
  have exponent_le : 3 * π * d / 4 ≤ π * ν * D.rho (aSq * R₁Sq) i ^ 2 / (32 * ratio r d ^ 2) := by
    logs [h.estimates.le_mul_rho_sq i]
  calc _ ≤ 2 * exp (Fintype.card (Fin ν) * ((π * ϖ / (4 * σSq)) ^ 2 * σSq / (2 * π)) -
          π * ϖ / (4 * σSq) * (1 / 4 * (ν * ϖ))) :=
        (h.symmMajorant i hu).pr_le_abs_sum (by positivity) j (by positivity) _
    _ = 2 * exp (-(π * ν * ϖ ^ 2 / (32 * σSq))) := by
        rw [Fintype.card_fin]
        congr 2
        field
    _ = 2 * exp (-(π * ν * D.rho (aSq * R₁Sq) i ^ 2 / (32 * ratio r d ^ 2))) := by
        rw [hσ, hϖ, varpi]
        congr 3
        field_simp
    _ ≤ 2 * exp (-(3 * π * d / 4)) := by gcongr
    _ ≤ 2 * exp (-d) := by gcongr; nlinarith [pi_gt_three]

omit h hu in
/-- PAPER. Lemma 34.8, in the situation of Theorem 34.3. -/
theorem deviation (h : D.Data RM d ν aSq R₁Sq) (i : Fin r) (j : Fin ν) {u : D.L}
    (hu : len D.S u ≤ radius r d (aSq * R₁Sq)) : (PMF.pi fun _ : Fin ν => law D.S D.L (aSq * R₁Sq)).prob
    {Y | ¬ D.Approx (aSq * R₁Sq) (Function.update Y j u) i j} ≤ 2 * exp (-d) :=
  (PMF.pr_mono _ fun _ fails => le_of_not_gt (mt (h.approx_of_spread_lt i j hu) fails)).trans (h.pr_le_spread i j hu)

end Deviation

/-! ## The error of the preparation (Section 34.4, Step 2) -/

/-- Proof of 34.3, Step 2: if `‖y_j‖ ≤ s_*`, then Lemma 34.8 applies conditionally on `y_j`. -/
private theorem pr_short_and_not_approx (i : Fin r) (j : Fin ν) :
    (PMF.pi fun _ : Fin ν => law D.S D.L (aSq * R₁Sq)).prob
    {Y | len D.S (Y j) ≤ radius r d (aSq * R₁Sq) ∧ ¬ D.Approx (aSq * R₁Sq) Y i j} ≤ 2 * exp (-d) := by
  rw [PMF.pi_eq_bind_update _ j]
  refine PMF.pr_bind_le_of_forall fun u _ => ?_
  simp only [PMF.pr_map, Set.preimage_ofPred_eq, Function.update_self]
  by_cases short : len D.S u ≤ radius r d (aSq * R₁Sq)
  · simpa only [short, true_and] using h.deviation i j short
  · simp only [short, false_and, Set.ofPred_false, PMF.pr_empty]
    positivity

/-- Proof of 34.3, Step 2: `δ_𝒴 = 1 - 𝒟(𝒴 ∩ 𝒴') ≤ (ν + r + 2 r ν) e^(-d) ≤ 4 r ν e^(-d)`, as `ν ≥ 4 r d`, `δ ≤ 1/2`. -/
theorem one_sub_pr_le : 1 - (PMF.pi fun _ : Fin ν => law D.S D.L (aSq * R₁Sq)).prob
    (tuples D.L D.S (radius r d (aSq * R₁Sq)) ν ∩ {Y | ∀ i j, D.Approx (aSq * R₁Sq) Y i j}) ≤ 4 * r * ν * exp (-d) := by
  have := h.latL
  have delta_le : D.delta (aSq * R₁Sq) ≤ 1 / 2 := (h.estimates.delta_le ⟨0, h.one_le⟩).trans (h.estimates.le_half _)
  have enough : r * (4 * d) ≤ ν := h.four_mul_le_number.trans_eq' (by ring)
  set 𝒟 := PMF.pi fun _ : Fin ν => law D.S D.L (aSq * R₁Sq)
  let deviating : Set (Fin ν → D.L) := {Y | ∃ p ∈ (Finset.univ : Finset (Fin r × Fin ν)),
    len D.S (Y p.2) ≤ radius r d (aSq * R₁Sq) ∧ ¬ D.Approx (aSq * R₁Sq) Y p.1 p.2}
  have pr_deviating : 𝒟.prob deviating ≤ r * ν * (2 * exp (-d)) := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      𝒟.pr_exists_le Finset.univ fun (p : Fin r × Fin ν) _ => h.pr_short_and_not_approx p.1 p.2
  calc _ ≤ ν * exp (-d) + r * exp (-d) + 𝒟.prob deviating :=
        one_sub_pr_tuples_le h.posDef h.isBasis_e h.sSq_pos h.frame.card delta_le enough
          fun Y good short i j => by_contra fun far => good ⟨(i, j), Finset.mem_univ _, short j, far⟩
    _ ≤ ν * exp (-d) + r * exp (-d) + r * ν * (2 * exp (-d)) := by gcongr
    _ = (ν + r + 2 * r * ν) * exp (-d) := by ring
    _ ≤ 4 * r * ν * exp (-d) := by logs [h.one_le, h.one_le_number]

end Data

end Input

end QL.Pair

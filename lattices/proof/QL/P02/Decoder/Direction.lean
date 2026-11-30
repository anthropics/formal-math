/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Decoder.Decode
import QL.P02.Sis.Core
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Analysis.Matrix.OpNorm
import QL.Lattice.Smoothing.Closure
import QL.P02.Decoder.Estimate
public import QLStatement.P02.Lemmas.Notions
import QL.Num.Logs.Basic
import QL.Comb.List.Basic
import QL.Comb.List.Fold
import QL.Lattice.Filtration.Canonical

/-! # Paper 2, Proposition 21.12, for exact (`η = 0`) and for rounded numbers -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory Matrix Alg

variable {n k m q p : ℕ} {X : Submodule ℤ (Vec (Fin n))} {O : Over X k q} {ε η H : ℝ}

/-! ## The two cases of the proof, for real matrices -/

/-- The margins in the proof of Proposition 21.12 (proof of Proposition B.2). -/
theorem direction_margins : ((1 / 700 : ℝ) < 1 / 416 ∧ (1 / 416 : ℝ) = 1 / (8 * 52)) ∧ (0.24 : ℝ) < 0.249 ∧
    (0.011 : ℝ) < 0.03 ∧ (0.03 : ℝ) = 0.24 / 8 := by
  norm_num

/-- The inner product of a column of `A` with `w` is a coordinate of `Aᵀ w`. -/
theorem abs_inner_col_le {c : Type} [Fintype c] [DecidableEq c] (A A' : Matrix (Fin n) c ℝ) (j) (w : Vec (Fin n)) :
    |inner ℝ (WithLp.toLp 2 (A'.col j) : Vec (Fin n)) w| ≤ ‖lin Aᵀ w‖ + frob (A' - A) * ‖w‖ := by
  have split : inner ℝ (WithLp.toLp 2 (A'.col j) : Vec (Fin n)) w =
      lin Aᵀ w j + inner ℝ (WithLp.toLp 2 ((A' - A).col j) : Vec (Fin n)) w := by
    simp [lin, PiLp.inner_apply, mulVec, dotProduct, mul_comm, sub_mul]
  have error : |inner ℝ (WithLp.toLp 2 ((A' - A).col j) : Vec (Fin n)) w| ≤ frob (A' - A) * ‖w‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (norm_col_le_frob _ j) (norm_nonneg _))
  rw [split]
  exact (abs_add_le ..).trans (add_le_add (PiLp.norm_apply_le (lin Aᵀ w) j) error)

section
variable [NeZero q] {T : Test k m q p} {α δ χ₀ h σ : ℝ} {v : Vec (Fin n)} (hX : IsDiscreteLattice X) (seg : IsSeg X σ v)
  (hc : Conv n m α δ ε η χ₀ h)

private theorem abs_trace_sub_le (A B : EMat n) : |A.trace - B.trace| ≤ √(n + 1) * frob (A - B) := by
  simpa using abs_trace_le_frob (A - B)

section
include hc

private theorem Conv.sqrt_succ_le : √(n + 1) ≤ 1.04 * √n := by logs [hc.n_real]

/-- Case 1: the bound of Lemma 21.3 (d) in terms of `Θ'`, as `√Θ' ≥ ϖ / (2 √2 h)`. -/
private theorem Conv.blind_le {Θ Θ' : ℝ} (large : theta0 δ h / 2 ≤ Θ') (le : Θ ≤ 1.01 * Θ') :
    30 * m * ((1 + ε) ^ n - 1) * √Θ ≤ 90 * m * ((1 + ε) ^ n - 1) * h / varpi δ * Θ' := by
  have hε : 0 < (1 + ε) ^ n - 1 := hc.eps'_pos
  have pos : 0 < Θ' := by linarith [hc.theta0_pos]
  have root : varpi δ / (2 * √2 * h) ≤ √Θ' := by
    grw [← large, sqrt_div hc.theta0_pos.le, hc.sqrt_theta0]
    exact le_of_eq (by field)
  have roots : √Θ ≤ 3 * h / varpi δ * Θ' :=
    calc √Θ ≤ √1.01 * √Θ' := (sqrt_le_sqrt le).trans_eq (sqrt_mul (by norm_num) _)
      _ = √1.01 * Θ' / √Θ' := by rw [mul_div_assoc, div_sqrt]
      _ ≤ √1.01 * Θ' / (varpi δ / (2 * √2 * h)) := by gcongr
      _ = √1.01 * (2 * √2) * h / varpi δ * Θ' := by field
      _ ≤ _ := by grw [show √1.01 * (2 * √2) ≤ 3 by interval]
  grw [roots]
  exact le_of_eq (by ring)

/-- Case 1: the factor of `Θ'` in the displayed inequality. -/
private theorem Conv.factor_le :
    90 * m * ((1 + ε) ^ n - 1) * h / varpi δ + √2 / (4000 * n ^ 2) ≤ 1 / (700 * n ^ 2) := by
  have first : 90 * m * ((1 + ε) ^ n - 1) * h / varpi δ ≤ 0.00091 / n ^ 2 := by
    logs [hc.h_le_mul, hc.eps'_mul_le, hc.eps'_pos, hc.one_le_lenH]
  grw [first, show √2 ≤ 1.42 by interval]
  field_simp
  norm_num

end

include hX seg

omit hX in
/-- The trace of `G_μ` is the change of `ln F` along the path. -/
theorem trace_pathG {σ₁ χ H : ℝ} (hσ : 0 < σ₁) (hχ : 0 < χ) : (pathG O T v σ₁ χ H).trace =
    log (accProb O T ⟨exp H * σ₁, v, χ⟩) - log (accProb O T ⟨σ₁, v, χ⟩) := by
  have valid : Conf.Valid ⟨σ₁, v, χ⟩ X := ⟨hσ, seg.mem, hχ⟩
  have cont : Continuous fun l => (matJ v.ofLp)ᵀ * gam O T ⟨exp l * σ₁, v, χ⟩ * (matK n : Matrix _ _ ℝ) :=
    (continuous_const.matrix_mul (continuous_gam_path T valid)).matrix_mul continuous_const
  have change := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := H)
    (fun l _ => hasDerivAt_log_accProb_path (O := O) T valid l)
    ((continuous_trace_gam_path T valid).intervalIntegrable ..)
  rw [exp_zero, one_mul] at change
  exact (map_of_intervalIntegral (traceLinearMap _ ℝ ℝ) cont 0 H).trans change

include hc

/-- Case 1 of the proof of Proposition 21.12. -/
theorem direction_one {Q : EMat n} (near : frob (Q - segQ χ₀ h O T σ v) ≤ theta0 δ h / (8000 * n ^ 2))
    (large : theta0 δ h / 2 ≤ Q.trace) (steep : Q.trace / (50 * √n) ≤ frob ((matJ v.ofLp)ᵀ * Q)) {j}
    (best : ∀ i, ‖(WithLp.toLp 2 (((matJ v.ofLp)ᵀ * Q).col i) : Vec (Fin n))‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (((matJ v.ofLp)ᵀ * Q).col j) : Vec (Fin n))‖ ^ 2) :
    0 < ‖(WithLp.toLp 2 (((matJ v.ofLp)ᵀ * Q).col j) : Vec (Fin n))‖ ∧
      NearOrth (WithLp.toLp 2 (((matJ v.ofLp)ᵀ * Q).col j)) (linearSpan (smoothTerm ε X (σ / 2))) := by
  set a : Vec (Fin n) := WithLp.toLp 2 (((matJ v.ofLp)ᵀ * Q).col j)
  set Q₀ := segQ χ₀ h O T σ v
  have hn : (16 : ℝ) ≤ n := hc.n_real
  have pos : 0 < Q.trace := by linarith [hc.theta0_pos]
  have err0 : 0 ≤ frob (Q - Q₀) := norm_nonneg _
  have err : frob (Q - Q₀) ≤ Q.trace / (4000 * n ^ 2) := near.trans (by logs)
  have trace_le : Q₀.trace ≤ 1.01 * Q.trace :=
    calc Q₀.trace ≤ Q.trace + √(n + 1) * frob (Q - Q₀) := by linarith [(abs_le.1 (abs_trace_sub_le Q Q₀)).1]
      _ ≤ Q.trace + √(n + 1) * (Q.trace / (4000 * n ^ 2)) := by gcongr
      _ ≤ Q.trace + 0.01 * Q.trace := add_le_add_right (by logs [hc.sqrt_succ_le]) _
      _ = _ := by ring
  have cols : frob ((matJ v.ofLp)ᵀ * Q) ^ 2 ≤ (n + 1) * ‖a‖ ^ 2 := by
    rw [frob_sq_eq_col]
    simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => best i
  have long : Q.trace / (52 * n) ≤ ‖a‖ :=
    calc Q.trace / (52 * n) ≤ Q.trace / (50 * √n) / √(n + 1) := by logs [hc.sqrt_succ_le]
      _ ≤ frob ((matJ v.ofLp)ᵀ * Q) / √(n + 1) := by grw [steep]
      _ ≤ ‖a‖ := by
        rw [div_le_iff₀' (by positivity)]
        exact le_of_sq_le_sq (by rwa [mul_pow, sq_sqrt (by positivity)]) (by positivity)
  refine ⟨lt_of_lt_of_le (by positivity) long, fun w hw => ?_⟩
  have symm : lin ((matJ v.ofLp)ᵀ * Q₀)ᵀ w = lin Q₀ (lin (matJ v.ofLp) w) := by
    rw [transpose_mul, transpose_transpose, (isSymm_segQ T seg hc.χ_pos).eq, lin_mul]
  have total : 30 * m * ((1 + ε) ^ n - 1) * √Q₀.trace + √2 * frob (Q - Q₀) ≤ Q.trace / (700 * n ^ 2) :=
    calc _ ≤ (90 * m * ((1 + ε) ^ n - 1) * h / varpi δ + √2 / (4000 * n ^ 2)) * Q.trace := by
          grw [hc.blind_le large trace_le, err]
          exact le_of_eq (by ring)
      _ ≤ 1 / (700 * n ^ 2) * Q.trace := by grw [hc.factor_le]
      _ = _ := by ring
  obtain ⟨⟨lt, eq⟩, -⟩ := direction_margins
  have margin : Q.trace / (700 * n ^ 2) ≤ 1 / (8 * n) * ‖a‖ :=
    calc _ = 1 / 700 * (Q.trace / n ^ 2) := by ring
      _ ≤ 1 / (8 * 52) * (Q.trace / n ^ 2) := mul_le_mul_of_nonneg_right (lt.trans_eq eq).le (by positivity)
      _ ≤ _ := by grw [← long]; exact le_of_eq (by field)
  calc _ ≤ ‖lin Q₀ (lin (matJ v.ofLp) w)‖ + frob ((matJ v.ofLp)ᵀ * (Q - Q₀)) * ‖w‖ := by
        rw [← symm, Matrix.mul_sub]
        exact abs_inner_col_le ..
    _ ≤ 30 * m * ((1 + ε) ^ n - 1) * √Q₀.trace * ‖w‖ + √2 * frob (Q - Q₀) * ‖w‖ := by
        gcongr
        exacts [norm_segQ_matJ_le T hX seg hc hw, seg.frob_matJ_le _]
    _ ≤ Q.trace / (700 * n ^ 2) * ‖w‖ := by rw [← add_mul]; gcongr
    _ ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := by gcongr

/-- Case 2 of the proof of Proposition 21.12: `Θ < θ₀`. -/
theorem trace_lt_of_not (stuck : ¬Decodable χ₀ h O T σ v δ) {Q : EMat n}
    (near : frob (Q - segQ χ₀ h O T σ v) ≤ theta0 δ h / (8000 * n ^ 2))
    (no : ¬(theta0 δ h / 2 ≤ Q.trace ∧ Q.trace / (50 * √n) ≤ frob ((matJ v.ofLp)ᵀ * Q))) :
    (segQ χ₀ h O T σ v).trace < theta0 δ h := by
  by_contra! large
  have steep := ((decodable_or T hX seg hc).resolve_left stuck).resolve_left large.not_gt
  set Q₀ := segQ χ₀ h O T σ v
  set ε₂ := theta0 δ h / (8000 * n ^ 2) with hε₂
  have hθ : 0 < theta0 δ h := hc.theta0_pos
  have trace_near : |Q.trace - Q₀.trace| ≤ √(n + 1) * ε₂ := by grw [abs_trace_sub_le, near]
  obtain ⟨lower, upper⟩ := abs_le.1 trace_near
  have half : theta0 δ h / 2 ≤ Q₀.trace - √(n + 1) * ε₂ := by
    have small : √(n + 1) * ε₂ ≤ theta0 δ h / 2 := hε₂ ▸ by logs [hc.sqrt_succ_le]
    linarith
  have room : 2 * ε₂ ≤ Q₀.trace / (200 * √n) := hε₂ ▸ by logs
  have tail : √(n + 1) * ε₂ / (50 * √n) ≤ (2 - √2) * ε₂ := by logs [hc.sqrt_succ_le, 0.5 ≤ 2 - √2]
  refine no ⟨by linarith, ?_⟩
  calc Q.trace / (50 * √n) ≤ (Q₀.trace + √(n + 1) * ε₂) / (50 * √n) := by gcongr; linarith
    _ ≤ Q₀.trace / (40 * √n) - √2 * ε₂ := by
        have split : Q₀.trace / (40 * √n) = Q₀.trace / (50 * √n) + Q₀.trace / (200 * √n) := by ring
        linarith [add_div Q₀.trace (√(n + 1) * ε₂) (50 * √n)]
    _ ≤ frob ((matJ v.ofLp)ᵀ * Q₀) - frob ((matJ v.ofLp)ᵀ * (Q₀ - Q)) := by
        grw [steep, seg.frob_matJ_le (Q₀ - Q), frob_sub_comm, near]
    _ ≤ frob ((matJ v.ofLp)ᵀ * Q) := by
        simpa [Matrix.mul_sub] using frob_add_le ((matJ v.ofLp)ᵀ * Q) ((matJ v.ofLp)ᵀ * (Q₀ - Q))

/-- Proposition 20.9 (b) for the triple that corresponds to `λ`, with `κ = e^λ` and `s = σ₀/2`. -/
private theorem norm_path_le {φ χ l : ℝ} (hφ : 1 ≤ φ) (hχ : 0 < χ) (hl : 0 ≤ l) {w}
    (hw : w ∈ linearSpan (smoothTerm ε X (σ / 2))) :
    ‖lin ((matJ v.ofLp)ᵀ * gam O T ⟨exp l * (φ * σ), v, χ⟩ * matK n)ᵀ w‖ ≤
      30 * m * ‖w‖ * ((1 + ε) ^ n - 1) ^ exp l ^ 2 := by
  have valid : Conf.Valid ⟨exp l * (φ * σ), v, χ⟩ X := ⟨by positivity [seg.pos], seg.mem, hχ⟩
  have drop (y : Vec (Fin (n + 1))) : ‖lin (matK n)ᵀ y‖ ≤ ‖y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    refine sqrt_le_sqrt (le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => le_of_eq ?_) (sq_nonneg _))
    simp [lin_apply, mulVec, dotProduct, matK, matJ, Fin.sum_univ_castSucc, Pi.single_apply]
  rw [transpose_mul, transpose_mul, transpose_transpose, (isSymm_gam T valid).eq, lin_mul, lin_mul, ← mul_assoc]
  exact (drop _).trans
    (norm_gam_matJ_le_of_seg T hX seg hc (one_le_exp hl) (le_mul_of_one_le_right (exp_nonneg l) hφ) hχ hw)

/-- The columns of `G_μ` have small components in the span of `X_(σ₀/2)`. -/
theorem norm_pathG_le {φ χ H : ℝ} (hφ : 1 ≤ φ) (hχ : 0 < χ) (hH : 0 ≤ H) {w}
    (hw : w ∈ linearSpan (smoothTerm ε X (σ / 2))) :
    ‖lin (pathG O T v (φ * σ) χ H)ᵀ w‖ ≤ 30 * m * ((1 + ε) ^ n - 1) * ‖w‖ := by
  have hε : 0 < (1 + ε) ^ n - 1 := hc.eps'_pos
  let M (l : ℝ) : Matrix (Fin n) (Fin n) ℝ := (matJ v.ofLp)ᵀ * gam O T ⟨exp l * (φ * σ), v, χ⟩ * matK n
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Vec (Fin n) :=
    LinearMap.applyₗ w ∘ₗ toEuclideanLin.toLinearMap ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap
  have apply (A) : L A = lin Aᵀ w := rfl
  have valid : Conf.Valid ⟨φ * σ, v, χ⟩ X := ⟨by positivity, seg.mem, hχ⟩
  have cont : Continuous M := (continuous_const.matrix_mul (continuous_gam_path T valid)).matrix_mul continuous_const
  have pointwise (l) (hl : l ∈ Set.Ioc 0 H) : ‖L (M l)‖ ≤ 30 * m * ‖w‖ * ((1 + ε) ^ n - 1) ^ exp l ^ 2 := by
    rw [apply]
    exact norm_path_le hX seg hc hφ hχ hl.1.le hw
  rw [← apply, pathG, map_of_intervalIntegral L cont]
  calc _ ≤ ∫ l in (0 : ℝ)..H, 30 * m * ‖w‖ * ((1 + ε) ^ n - 1) ^ exp l ^ 2 :=
        intervalIntegral.norm_integral_le_of_norm_le hH (.of_forall pointwise)
          (((continuous_const.rpow (by fun_prop) fun _ => .inl hε.ne').const_mul _).intervalIntegrable ..)
    _ ≤ 30 * m * ‖w‖ * ((1 + ε) ^ n - 1) := by
        grw [intervalIntegral.integral_const_mul, integral_rpow_exp_le hε (hc.eps'_le_small.trans (by norm_num)) hH]
    _ = _ := by ring

/-- Case 2: the trace of the estimate is large for a factor `φ = e^μ` at which `F` and `F₀` differ; the constant is that
of the proof of Proposition B.2. -/
theorem le_abs_trace {φ H s : ℝ} (hφ : 0 < φ) (sm : ∀ t, s ≤ √2 * t → 0 < t → IsSmooth ε t X)
    (top : s ≤ exp H * (φ * σ))
    (far : varpi δ / 4 ≤ |log (accProb O T ⟨φ * σ, v, φ * χ₀⟩) - log (F0 T (φ * χ₀ * cOf v))|)
    {G : Matrix (Fin n) (Fin n) ℝ} (near : frob (G - pathG O T v (φ * σ) (φ * χ₀) H) ≤ varpi δ / (100 * n ^ 2)) :
    0.249 * varpi δ ≤ |G.trace| := by
  have hn : (16 : ℝ) ≤ n := hc.n_real
  have hv := one_pos.trans_le (one_le_cOf v)
  have smooth : IsSmooth ε (exp H * (φ * σ) / cOf v) X := by
    refine sm _ ?_ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hv, mul_comm √2]
    exact mul_le_mul top (cOf_le seg.le) hv.le (by positivity)
  have close : |log (accProb O T ⟨exp H * (φ * σ), v, φ * χ₀⟩) - log (F0 T (φ * χ₀ * cOf v))| ≤
      3 * m * ((1 + ε) ^ n - 1) :=
    abs_log_accProb_sub_le T hX (c := ⟨exp H * (φ * σ), v, φ * χ₀⟩) ⟨by positivity, seg.mem, by positivity⟩ hc.ε_pos
      (by linarith [hc.eps'_le_small]) (by positivity) le_rfl smooth
  have exact : varpi δ / 4 - 3 * m * ((1 + ε) ^ n - 1) ≤ |(pathG O T v (φ * σ) (φ * χ₀) H).trace| := by
    rw [trace_pathG seg (by positivity) (by positivity), abs_sub_comm]
    linarith [abs_sub_le (log (accProb O T ⟨φ * σ, v, φ * χ₀⟩)) (log (accProb O T ⟨exp H * (φ * σ), v, φ * χ₀⟩))
      (log (F0 T (φ * χ₀ * cOf v)))]
  have err : |(pathG O T v (φ * σ) (φ * χ₀) H).trace - G.trace| ≤ √n * (varpi δ / (100 * n ^ 2)) := by
    grw [← near, abs_sub_comm]
    simpa using abs_trace_le_frob (G - pathG O T v (φ * σ) (φ * χ₀) H)
  have err_le : √n * (varpi δ / (100 * n ^ 2)) ≤ varpi δ / 1600 := by logs
  calc 0.249 * varpi δ ≤ varpi δ / 4 - 3 * m * ((1 + ε) ^ n - 1) - √n * (varpi δ / (100 * n ^ 2)) := by
        linarith [hc.mul_eps'_le, hc.varpi_pos]
    _ ≤ |G.trace| := by linarith [abs_sub_abs_le_abs_sub (pathG O T v (φ * σ) (φ * χ₀) H).trace G.trace]

/-- Case 2 of the proof of Proposition 21.12. -/
theorem direction_two (hT : IsDist T α δ) (lt : (segQ χ₀ h O T σ v).trace < theta0 δ h) {s : ℝ}
    (sm : ∀ t, s ≤ √2 * t → 0 < t → IsSmooth ε t X) {φ H : Bool → ℝ} (φ₁ : ∀ b, 1 ≤ φ b)
    (h₁ : |log (φ false) - log (√2 / cOf v)| ≤ η) (h₂ : |log (φ true) - h| ≤ η)
    (H0 : ∀ b, 0 ≤ H b) (top : ∀ b, s ≤ exp (H b) * (φ b * σ)) {G : Bool → Matrix (Fin n) (Fin n) ℝ}
    (near : ∀ b, frob (G b - pathG O T v (φ b * σ) (φ b * χ₀) (H b)) ≤ varpi δ / (100 * n ^ 2)) {b j}
    (best : ∀ b', |(G b').trace| ≤ |(G b).trace|) (diag : ∀ i, |G b i i| ≤ |G b j j|) :
    0 < ‖(WithLp.toLp 2 ((G b).col j) : Vec (Fin n))‖ ∧
      NearOrth (WithLp.toLp 2 ((G b).col j)) (linearSpan (smoothTerm ε X (σ / 2))) := by
  set a : Vec (Fin n) := WithLp.toLp 2 ((G b).col j)
  have hϖ : 0 < varpi δ := hc.varpi_pos
  have pos (b) : 0 < φ b := one_pos.trans_le (φ₁ b)
  obtain ⟨c, far⟩ : ∃ c, varpi δ / 4 ≤ |log (accProb O T ⟨φ c * σ, v, φ c * χ₀⟩) - log (F0 T (φ c * χ₀ * cOf v))| := by
    obtain ⟨μ, rfl | rfl, far⟩ := flat_segment T hX seg hc (O := O) hT lt (log_nonneg (φ₁ _)) h₁ h₂
    · exact ⟨false, by simpa [segConf, Conf.rate, exp_log (pos _)] using far⟩
    · exact ⟨true, by simpa [segConf, Conf.rate, exp_log (pos _)] using far⟩
  obtain ⟨-, margin, margin', eq⟩ := direction_margins
  rw [eq] at margin'
  have long : 0.24 * varpi δ ≤ n * ‖a‖ :=
    calc 0.24 * varpi δ ≤ 0.249 * varpi δ := mul_le_mul_of_nonneg_right margin.le hϖ.le
      _ ≤ |(G b).trace| := (le_abs_trace hX seg hc (pos c) sm (top c) far (near c)).trans (best c)
      _ ≤ ∑ i, |G b i i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ n * ‖a‖ := by
        simpa using Finset.sum_le_card_nsmul .univ _ _ fun i _ => (diag i).trans (PiLp.norm_apply_le a j)
  refine ⟨pos_of_mul_pos_right ((by positivity : 0 < 0.24 * varpi δ).trans_le long) n.cast_nonneg, fun w hw => ?_⟩
  have total : 30 * m * ((1 + ε) ^ n - 1) + varpi δ / (100 * n ^ 2) ≤ 0.011 * varpi δ / n ^ 2 := by
    rw [le_div_iff₀ (by positivity), add_mul, show varpi δ / (100 * n ^ 2) * n ^ 2 = varpi δ / 100 by field_simp]
    linarith [hc.eps'_mul_sq_le]
  calc _ ≤ ‖lin (pathG O T v (φ b * σ) (φ b * χ₀) (H b))ᵀ w‖ +
        frob (G b - pathG O T v (φ b * σ) (φ b * χ₀) (H b)) * ‖w‖ := abs_inner_col_le ..
    _ ≤ 30 * m * ((1 + ε) ^ n - 1) * ‖w‖ + varpi δ / (100 * n ^ 2) * ‖w‖ := by
        gcongr
        exacts [norm_pathG_le hX seg hc (φ₁ b) (mul_pos (pos b) hc.χ_pos) (H0 b) hw, near b]
    _ ≤ 0.011 * varpi δ / n ^ 2 * ‖w‖ := by rw [← add_mul]; gcongr
    _ ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := by
        gcongr
        rw [div_le_iff₀ (by positivity), show 1 / (8 * n) * ‖a‖ * n ^ 2 = n * ‖a‖ / 8 by field_simp]
        linarith [mul_lt_mul_of_pos_right margin' hϖ]

end

/-! ## The computations of NearOrthogonal -/

variable {K : Type} [Field K] [LinearOrder K] {u : Fin n → K}

theorem bestCol_spec {c : ℕ} (hc : 0 < c) (M : Matrix (Fin n) (Fin c) K) (f : Fin c → K) :
    ∃ j, bestCol M f = M.col j ∧ ∀ i, f i ≤ f j := by
  obtain ⟨j, -, e, max⟩ := List.exists_argmax f (l := .finRange c) (by simpa using hc.ne')
  exact ⟨j, by rw [bestCol, e]; rfl, fun i => max i (List.mem_finRange i)⟩

variable [Emb K]

theorem map_matJ_mul {b : Type} (u : Fin n → K) (M : Matrix (Fin (n + 1)) b K) :
    ((matJ u)ᵀ * M).map re = (matJ (vecK u).ofLp)ᵀ * M.map re := by
  ext i j
  simp [mul_apply, matJ, Fin.sum_univ_castSucc, Pi.single_apply]

/-- All columns lie in `V`, as `Jᵀ 𝔈 ⊆ V`. -/
theorem matJ_mul_mem {V : Submodule ℝ (Vec (Fin n))} {b : Type} {M : Matrix (Fin (n + 1)) b K}
    (h : M ∈ colsIn V .castSucc) (hu : vecK u ∈ V) (j) : vecK (((matJ u)ᵀ * M).col j) ∈ V := by
  convert V.sub_mem (h j) (V.smul_mem (re (M (.last n) j)) hu) using 1
  ext i
  simpa using (congrFun₂ (map_matJ_mul u M) i j).trans (matJ_transpose_mul_apply _ _ i j)

variable {S : Interface} {P : Setup K n O.k' q} {D : Draws S K k m q p} {E : Fn S} {ans : AllowedAnswers S}
  {samp : K → Alg S (QVec n)} {law : K → PMF (QVec n)} {σ₀ σ' ε₀ : K}

theorem sure_estimateNow [Enc K] [FloorRing K] (hs : IsSampler E ans O.Y samp law) {a b : Type} [Fintype a]
    [Fintype b] [Enumeration a]
    [Enumeration b] [Enc a] [Enc b] {W : Submodule K (Matrix a b K)} {stat : List (KMat K n) → Matrix a b K}
    (h : ∀ l, (∀ A ∈ l, A ∈ colsIn (linearSpan X) .castSucc) → stat l ∈ W) (F c v e p₀) :
    (P.estimateNow D samp F c stat v e p₀).Sure ans (· ∈ W) := by
  have scores (N t) :
      (runBatch D samp P.lab P.τ N c t F).Sure ans fun l => ∀ x ∈ l, ∀ A ∈ x, A ∈ colsIn (linearSpan X) .castSucc := by
    refine Sure.bind (P := ⊤) (fun _ _ => trivial) fun _ _ => (Sure.mapA_forall fun φ _ => ?_).mono fun _ h => h.2
    exact (sure_rep (sure_acceptedScore O.le_sp D hs.mem _ _ _ _ _ _) c).mono fun _ h => h.2
  exact (sure_rep ((scores _ _).bind fun _ hl => .step (meanOf_mem h hl)) _).bind fun _ hl =>
    .step (medianOf_mem e hl.2)

theorem sure_pathEstimate [Enc K] [FloorRing K] (hs : IsSampler E ans O.Y samp law) (hu : vecK u ∈ linearSpan X)
    (φ : K) :
    (P.pathEstimate D samp σ₀ u σ' ε₀ φ).Sure ans (· ∈ colsIn (linearSpan X) id) := by
  unfold Setup.pathEstimate
  split
  · exact .pure (zero_mem _)
  refine sure_estimateNow hs (fun l hl => smul_mem _ _ ?_) _ _ _ _ _
  intro j
  convert matJ_mul_mem (List.getD_of_forall hl (zero_mem _) 0) hu j.castSucc using 2
  ext i
  rw [col_apply, mul_apply]
  generalize (matJ u)ᵀ * l.getD 0 0 = M
  simp [matK, matJ, Fin.sum_univ_castSucc, Pi.single_apply]

/-- The number `h_μ` for the factor `φ = e^μ`. -/
@[expose] def Setup.pathLen {k' : ℕ} (P : Setup K n k' q) (σ₀ σ' φ : K) : K :=
  if σ' / (φ * σ₀) ≤ 1 then 0 else P.A.path (σ' / (φ * σ₀))

/-- If `h_μ` is not `0`, it is positive, and the path ends at a width between `σ⁺` and `e^(η h_μ) σ⁺`. -/
private theorem Setup.Good.path_spec (hP : P.Good O m ε η) {τ : K} (pos : 0 < τ) (lt : 1 < σ' / τ) :
    0 < re (P.A.path (σ' / τ)) ∧
      exp (re (P.A.path (σ' / τ))) * re τ ∈ Set.Icc (re σ') (exp (η * re (P.A.path (σ' / τ))) * re σ') := by
  obtain ⟨lower, upper⟩ := hP.arith.path _ lt
  have one : 1 < re (σ' / τ) := by simpa only [map_one] using re_lt_re.2 lt
  have hτ : 0 < re τ := re_pos.2 pos
  have exact : exp (log (re (σ' / τ))) * re τ = re σ' := by
    rw [exp_log (by linarith), ← map_mul, div_mul_cancel₀ _ pos.ne']
  refine ⟨(log_pos one).trans_le lower, exact.ge.trans (by gcongr), ?_⟩
  rw [← exact, ← mul_assoc, ← exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_left lower hP.η_nonneg]

private theorem Setup.Good.pathLen_spec (hP : P.Good O m ε η) {φ : K} (pos : 0 < φ * σ₀) :
    0 ≤ re (P.pathLen σ₀ σ' φ) ∧ re σ' ≤ exp (re (P.pathLen σ₀ σ' φ)) * (re φ * re σ₀) := by
  rw [Setup.pathLen, ← map_mul]
  split_ifs with le
  · simpa only [map_zero, exp_zero, one_mul, le_refl, true_and] using re_le_re.2 ((div_le_one pos).1 le)
  · exact (hP.path_spec pos (not_le.1 le)).imp le_of_lt And.left

/-- The numbers `μ₀` and `h` of step 2. -/
private noncomputable def Setup.start {k' : ℕ} (P : Setup K n k' q) (u : Fin n → K) (b : Bool) : ℝ :=
  bif b then re P.h else log (√2 / cOf (vecK u))

/-- The output of NearOrthogonal is as Proposition 21.12 says. -/
private def GoodDirection (X : Submodule ℤ (Vec (Fin n))) (ε : ℝ) (σ₀ : K) (a : Fin n → K) : Prop :=
  a ≠ 0 ∧ vecK a ∈ linearSpan X ∧ NearOrth (vecK a) (linearSpan (smoothTerm ε X (re σ₀ / 2)))

private theorem GoodDirection.of_pos {a : Fin n → K} (mem : vecK a ∈ linearSpan X)
    (h : 0 < ‖vecK a‖ ∧ NearOrth (vecK a) (linearSpan (smoothTerm ε X (re σ₀ / 2)))) : GoodDirection X ε σ₀ a :=
  ⟨fun zero => h.1.ne' (by rw [zero, vecK_zero, norm_zero]), mem, h.2⟩

section
variable (hP : P.Good O m ε η) (seg : IsSeg X (re σ₀) (vecK u))
include hP seg

private theorem start_mem (b) : P.start u b ∈ Set.Icc 0 (re P.h) := by
  have len := hP.conv.one_le_h
  cases b
  · exact ⟨seg.start_mem.1, seg.start_le_half.trans (by linarith)⟩
  · exact ⟨hP.conv.h_pos.le, le_rfl⟩

private theorem factor_spec (b) : 1 ≤ re (P.factor u b) ∧ |log (re (P.factor u b)) - P.start u b| ≤ η := by
  cases b
  · have norm_sq : re (u ⬝ᵥ u) = ‖vecK u‖ ^ 2 := (norm_vecK_sq u).symm
    have root := hP.arith.start (u ⬝ᵥ u) ⟨re_nonneg.1 (norm_sq ▸ sq_nonneg _),
      re_le_re.1 (by rw [norm_sq, map_one]; exact pow_le_one₀ (norm_nonneg _) seg.le)⟩
    rwa [norm_sq, sqrt_div zero_le_two, ← cOf] at root
  · exact hP.arith.top

theorem Setup.Good.one_le_factor (b) : 1 ≤ re (P.factor u b) := (factor_spec hP seg b).1

private theorem factor_mul_pos (b) : 0 < P.factor u b * σ₀ :=
  mul_pos (re_pos.1 (one_pos.trans_le (hP.one_le_factor seg b))) (re_pos.1 seg.pos)

private theorem factor_mul_le (b) : re (P.factor u b * P.χ₀) ≤ 2 * alphaUp m (re P.δ) (re P.α) := by
  have range : log (re (P.factor u b)) ∈ Set.Icc 0 (re P.h + η) :=
    ⟨log_nonneg (hP.one_le_factor seg b), by linarith [(abs_le.1 (factor_spec hP seg b).2).2, (start_mem hP seg b).2]⟩
  rw [map_mul, ← exp_log (one_pos.trans_le (hP.one_le_factor seg b))]
  exact (hP.conv.width_mem range).2

variable [NeZero q] {T : Test k m q p} {Q : KMat K n}
  (near : frob (Q.map re - segQ (re P.χ₀) (re P.h) O T (re σ₀) (vecK u)) ≤
    theta0 (re P.δ) (re P.h) / (8000 * n ^ 2))

omit seg [NeZero q] in
/-- The test of step 1, in real numbers. -/
private theorem test_iff : P.θ₀ / 2 ≤ Q.trace ∧ Q.trace ^ 2 ≤ 2500 * n * frobSq ((matJ u)ᵀ * Q) ↔
    theta0 (re P.δ) (re P.h) / 2 ≤ (Q.map re).trace ∧
      (Q.map re).trace / (50 * √n) ≤ frob ((matJ (vecK u).ofLp)ᵀ * Q.map re) := by
  have squares : P.θ₀ / 2 ≤ Q.trace ∧ Q.trace ^ 2 ≤ 2500 * n * frobSq ((matJ u)ᵀ * Q) ↔
      theta0 (re P.δ) (re P.h) / 2 ≤ (Q.map re).trace ∧
        (Q.map re).trace ^ 2 ≤ (50 * √n * frob ((matJ (vecK u).ofLp)ᵀ * Q.map re)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt n.cast_nonneg, ← re_le_re, ← re_le_re (x := _ ^ 2), ← map_matJ_mul, ← re_frobSq,
      ← AddMonoidHom.map_trace]
    norm_num [theta0, varpi, map_ofNat]
  refine squares.trans (and_congr_right fun large => ?_)
  rw [div_le_iff₀' (by positivity [hP.conv.n_real]),
    pow_le_pow_iff_left₀ ((half_pos hP.conv.theta0_pos).le.trans large) (by positivity) two_ne_zero]

include near

private theorem goodDirection_one (cols : Q ∈ colsIn (linearSpan X) .castSucc)
    (yes : P.θ₀ / 2 ≤ Q.trace ∧ Q.trace ^ 2 ≤ 2500 * n * frobSq ((matJ u)ᵀ * Q)) : GoodDirection X ε σ₀
      (bestCol ((matJ u)ᵀ * Q) fun j => ((matJ u)ᵀ * Q).col j ⬝ᵥ ((matJ u)ᵀ * Q).col j) := by
  obtain ⟨j, chosen, best⟩ :=
    bestCol_spec n.succ_pos ((matJ u)ᵀ * Q) fun j => ((matJ u)ᵀ * Q).col j ⬝ᵥ ((matJ u)ᵀ * Q).col j
  have col (i) : vecK (((matJ u)ᵀ * Q).col i) = WithLp.toLp 2 (((matJ (vecK u).ofLp)ᵀ * Q.map re).col i) := by
    rw [← map_matJ_mul]
    rfl
  obtain ⟨large, steep⟩ := (test_iff hP).1 yes
  rw [chosen]
  refine .of_pos (matJ_mul_mem cols seg.mem j) ?_
  rw [col]
  refine direction_one hP.isLat seg hP.conv near large steep fun i => ?_
  rw [← col, ← col, norm_vecK_sq, norm_vecK_sq]
  exact re_le_re.2 (best i)

private theorem goodDirection_two (hT : IsDist T (re P.α) (re P.δ)) (stuck : P.Stuck T (σ₀, u))
    (hσ : √2 * integerSmoothing ε * maxGramSchmidtNorm (fam P.B) ≤ re σ')
    (no : ¬(P.θ₀ / 2 ≤ Q.trace ∧ Q.trace ^ 2 ≤ 2500 * n * frobSq ((matJ u)ᵀ * Q)))
    {G : Bool → Matrix (Fin n) (Fin n) K} (cols : ∀ b j, vecK ((G b).col j) ∈ linearSpan X)
    (path : ∀ b, frob ((G b).map re - pathG O T (vecK u) (re (P.factor u b) * re σ₀) (re (P.factor u b) * re P.χ₀)
      (re (P.pathLen σ₀ σ' (P.factor u b)))) ≤ varpi (re P.δ) / (100 * n ^ 2)) {b}
    (best : ∀ b', |(G b').trace| ≤ |(G b).trace|) : GoodDirection X ε σ₀ (bestCol (G b) fun j => |G b j j|) := by
  have hc := hP.conv
  obtain ⟨j, chosen, diag⟩ := bestCol_spec (by linarith [hP.n_ge]) (G b) fun j => |G b j j|
  have flat := trace_lt_of_not hP.isLat seg hc stuck.2 near (mt (test_iff hP).2 no)
  have smooth (t) (ht : re σ' ≤ √2 * t) (pos : 0 < t) : IsSmooth ε t X := by
    refine hP.lat_eq ▸ hP.indep.isBasis.isSmooth hP.ε_pos (by linarith [hc.eps_le_small]) pos ?_
    exact le_of_mul_le_mul_left ((mul_assoc ..).ge.trans (hσ.trans ht)) (by positivity : 0 < √2)
  have len (b) := hP.pathLen_spec (σ' := σ') (factor_mul_pos hP seg b)
  have best' (b') : |((G b').map re).trace| ≤ |((G b).map re).trace| := by
    rw [← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace, ← re_abs, ← re_abs]
    exact re_le_re.2 (best b')
  have diag' (i) : |(G b).map re i i| ≤ |(G b).map re j j| := by simpa using re_le_re.2 (diag i)
  rw [chosen]
  exact .of_pos (cols b j) (direction_two hP.isLat seg hc hT flat smooth (hP.one_le_factor seg)
    (factor_spec hP seg false).2 (factor_spec hP seg true).2 (fun b => (len b).1) (fun b => (len b).2) path best' diag')

end

variable [NeZero q] {T : Test k m q p} (hR : P.Ready O D samp law E ans T ε η H) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 4)
  (le : ∀ b, re (P.pathLen σ₀ σ' (P.factor u b)) ≤ H) {c : ℝ} (hc : (1 + η) * exp (η * H) ≤ c)
  (acc : P.AccDir m O.Y law (.Icc (re σ₀) (c * max (exp (re P.h) * re σ₀) (re σ'))) σ₀ u σ')
include hR hε hε' le hc acc

/-- The estimate of `G_μ` in step 2. -/
private theorem pr_pathEstimate [Enc K] [FloorRing K] (seg : IsSeg X (re σ₀) (vecK u)) (b : Bool) :
    (pr E (P.pathEstimate D samp σ₀ u σ' ε₀ (P.factor u b)) fun G => varpi (re P.δ) / (100 * n ^ 2) <
      frob (G.map re - pathG O T (vecK u) (re (P.factor u b) * re σ₀) (re (P.factor u b) * re P.χ₀)
        (re (P.pathLen σ₀ σ' (P.factor u b))))) ≤ .ofReal (re (ε₀ / 3)) := by
  have hP := hR.setup
  have pos := factor_mul_pos hP seg b
  have one := hP.one_le_factor seg b
  replace le := le b
  unfold Setup.pathEstimate
  unfold Setup.pathLen at le ⊢
  split_ifs at le ⊢ with short
  · refine (prob_eq_zero (hE := hR.draws.upper) ?_).le.trans zero_le
    refine .pure (not_lt.2 (le_trans (b := 0) (by simp [frob_eq_sqrt, pathG]) ?_))
    positivity [hP.conv.varpi_pos]
  obtain ⟨len_pos, le_top, top_le⟩ := hP.path_spec pos (not_le.1 short)
  rw [← map_mul, ← map_mul]
  refine pr_estimate_path hR ⟨re_pos.2 pos, seg.mem, seg.le⟩ (by positivity) (by linarith) rfl (re_pos.1 len_pos) le
    (le_mul_of_one_le_left hP.χ_pos.le (re_le_re.1 ((map_one re).trans_le one))) (factor_mul_le hP seg b)
    ((acc.path b (not_le.1 short)).mono le_rfl (Set.Icc_subset_Icc ?_ ?_))
  · rw [map_mul]
    exact le_mul_of_one_le_left seg.pos.le one
  · have hη0 : 0 ≤ η := hP.η_nonneg
    have end_pos : 0 < re σ' := re_pos.2 (pos.trans ((one_lt_div pos).1 (not_le.1 short)))
    calc _ = (1 + η) * (exp (re (P.A.path (σ' / (P.factor u b * σ₀)))) * re (P.factor u b * σ₀)) := mul_assoc ..
      _ ≤ (1 + η) * (exp (η * H) * re σ') := by grw [top_le, le]
      _ ≤ c * max (exp (re P.h) * re σ₀) (re σ') := by
        rw [← mul_assoc]
        exact mul_le_mul hc (le_max_right ..) end_pos.le (hc.trans' (by positivity))

/-- P02 Proposition 21.12, for exact and for rounded numbers; `H` bounds the numbers `h_μ`. -/
theorem pr_direction [Enc K] [FloorRing K] (hT : IsDist T (re P.α) (re P.δ)) (stuck : P.Stuck T (σ₀, u))
    (hσ : √2 * integerSmoothing ε * maxGramSchmidtNorm (fam P.B) ≤ re σ') :
    (pr E (P.direction D samp σ₀ u σ' ε₀) fun a =>
      ¬(a ≠ 0 ∧ vecK a ∈ linearSpan X ∧ NearOrth (vecK a) (linearSpan (smoothTerm ε X (re σ₀ / 2))))) ≤
        .ofReal (re ε₀) := by
  have ⟨hP, hD, hs, _, H_nonneg⟩ := hR
  have hE := hD.upper
  have seg : IsSeg X (re σ₀) (vecK u) := stuck.1
  have hη0 : 0 ≤ η := hP.η_nonneg
  have path := pr_pathEstimate hR hε hε' le hc acc seg
  have thirds : ENNReal.ofReal (re ε₀) =
      .ofReal (re (ε₀ / 3)) + (.ofReal (re (ε₀ / 3)) + (.ofReal (re (ε₀ / 3)) + 0)) := by
    have nonneg : 0 ≤ re (ε₀ / 3) := re_nonneg.2 (by positivity)
    rw [add_zero, ← ENNReal.ofReal_add nonneg nonneg, ← ENNReal.ofReal_add nonneg (by positivity), ← map_add, ← map_add]
    congr 2
    ring
  have theta : re P.θ₀ = theta0 (re P.δ) (re P.h) := by simp [theta0, varpi, map_ofNat]
  rw [thirds]
  refine prob_bind_le (pr_estimate_mat hR seg (by positivity) (by linarith)
    (by rw [vecK_smul, map_div₀]) (acc.ray.mono le_rfl (Set.Icc_subset_Icc_right ?_))) fun Q oQ near => ?_
  · have factor_le : 1 + η ≤ c := (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))).trans hc
    rw [mul_assoc]
    exact mul_le_mul factor_le (le_max_left ..) (by positivity [seg.pos]) (by linarith)
  rw [not_lt, theta] at near
  rw [pr_def, wp_bind, wp_step, wp_whether]
  split
  next yes =>
    have cols := sure_estimateNow hs (fun _ => statMat_mem) _ _ _ _ _ Q oQ
    refine (prob_eq_zero (.step ?_)).le.trans zero_le
    exact not_not.2 (goodDirection_one hP seg near cols yes)
  next no =>
    refine prob_bind_le (path false) fun G₁ o₁ near₁ => prob_bind_le (path true) fun G₂ o₂ near₂ =>
      (prob_eq_zero ?_).le
    let G (b : Bool) := bif b then G₂ else G₁
    have cols : ∀ b j, vecK ((G b).col j) ∈ linearSpan X :=
      Bool.rec (sure_pathEstimate hs seg.mem _ _ o₁) (sure_pathEstimate hs seg.mem _ _ o₂)
    have good (b) := goodDirection_two hP seg near hT stuck hσ no cols (Bool.rec (not_lt.1 near₁) (not_lt.1 near₂))
      (b := b)
    refine .step (not_not.2 ?_)
    split
    next le => exact good false (Bool.rec le_rfl le)
    next lt => exact good true (Bool.rec (not_le.1 lt).le le_rfl)

end QL.P02

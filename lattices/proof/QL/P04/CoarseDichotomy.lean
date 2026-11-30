/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Lemmas.Stored
public import QLStatement.P04.Lemmas.Tools
import QL.P04.Prelim.Average
import QL.Gauss.RandomMatrix.Series
import QL.Gauss.Continuous.Polynomial
import QL.LinAlg.Tensor.Two
import QL.Num.Logs.Basic
public import QL.Gauss.Continuous.Coord
import QL.Comb.Sums
import QL.Analysis.Matrix.Functions
public import QL.LinAlg.Positive.Relative
import QL.Prob.Tail.PaleyZygmund

/-! # Paper 4, Section 7.2: the dichotomy

Proposition 7.3 by the projected subgradient method, Lemma 7.4 on the case (Primal), Lemma 7.5 on the case (Dual). -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

attribute [sign] Dims

variable {n f h : ℕ} {Q S P Y : Op n f ℝ} {Z : Matrix (Fin f) (Fin f) ℝ}

/-! ## The parameters (7.2), partial traces, the operator `I - Q - I ⊗ Z` -/

/-- `positivity` looks through the numbers of (7.2). -/
@[positivity tt _, d₁ _ _, d₂ _ _, bst _ _, Ψ _ _] meta def evalDims := QL.unfoldPositivity

private theorem tt_eq : (tt h : ℝ) = 16 * h := by simp [tt]

private theorem Ψ_eq : (Ψ f h : ℝ) = f * d₁ f h / (200 * h * tt h ^ 2) := by simp [Ψ]

private theorem bst_eq : (bst f h : ℝ) = d₂ f h / tt h ^ 2 := by simp [bst]

private theorem le_d₁ : (f / h : ℝ) ≤ d₁ f h := by
  simpa [d₁] using (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (f / h : ℚ))

private theorem le_d₂ : (d₁ f h / 2 : ℝ) ≤ d₂ f h := by
  simpa [d₂] using (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (d₁ f h / 2 : ℚ))

theorem Dims.bst_pos (hd : Dims n f h) : (0 : ℝ) < bst f h := by
  obtain ⟨one_le_f, -, eight_le_h, -⟩ := hd
  positivity

@[sign] theorem Dims.Ψ_pos (hd : Dims n f h) : (0 : ℝ) < Ψ f h := by
  obtain ⟨one_le_f, -, eight_le_h, -⟩ := hd
  positivity

private theorem posSemidef_tr₁ (hS : S.PosSemidef) : (tr₁ S).PosSemidef := by
  rw [show tr₁ S = ∑ i, S.submatrix (i, ·) (i, ·) by ext; simp [tr₁, Matrix.sum_apply]]
  exact posSemidef_sum _ fun i _ => hS.submatrix _

private theorem posSemidef_tr₂ (hS : S.PosSemidef) : (tr₂ S).PosSemidef := by
  rw [show tr₂ S = ∑ a, S.submatrix (·, a) (·, a) by ext; simp [tr₂, Matrix.sum_apply]]
  exact posSemidef_sum _ fun i _ => hS.submatrix _

private theorem tr₁_le (hS : S ≤ 1) : tr₁ S ≤ (n : ℝ) • 1 := by
  rw [le_iff] at hS ⊢
  convert posSemidef_tr₁ hS using 1
  ext a b
  simp [tr₁, one_apply]

private theorem tr₂_le (hS : S ≤ 1) : tr₂ S ≤ (f : ℝ) • 1 := by
  rw [le_iff] at hS ⊢
  convert posSemidef_tr₂ hS using 1
  ext a b
  simp [tr₂, one_apply]

private theorem trace_tr₂ (S : Op n f ℝ) : (tr₂ S).trace = S.trace := by simp [tr₂, trace, Fintype.sum_prod_type]

/-- PAPER. P04 Section 7.2, after (7.2): the partial traces of `Σ = vec(E) vec(E)ᵀ`. -/
theorem tr_vecMulVec (E : Matrix (Fin n) (Fin f) ℝ) :
    tr₁ (vecMulVec (vec E) (vec E)) = Eᵀ * E ∧ tr₂ (vecMulVec (vec E) (vec E)) = E * Eᵀ := by
  constructor <;> ext <;> simp [tr₁, tr₂, vec, vecMulVec_apply, mul_apply]

/-- PAPER. P04 Section 7.2, after (7.2): `tr(Z tr₁ Σ) = tr((I ⊗ Z) Σ)`, for all `Z`. -/
theorem trace_mul_tr₁ (Z : Matrix (Fin f) (Fin f) ℝ) (S : Op n f ℝ) :
    (Z * tr₁ S).trace = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Z * S).trace :=
  calc (Z * tr₁ S).trace = ∑ a, ∑ b, ∑ i, Z a b * S (i, b) (i, a) := by simp [tr₁, trace, mul_apply, mul_sum]
    _ = ∑ i, ∑ a, ∑ b, Z a b * S (i, b) (i, a) := sum_comm_cycle
    _ = _ := by simp [trace, mul_apply, Fintype.sum_prod_type, one_apply]

theorem isSymm_slack {R : Type} [CommRing R] {Q : Op n f R} {Z} (hQ : Q.IsSymm) (hZ : Z.IsSymm) :
    (slack Q Z).IsSymm :=
  (isSymm_one.sub hQ).sub (by rw [IsSymm, ← kroneckerMap_transpose, transpose_one, hZ.eq])

/-- `tr((I - Q) Σ) ≤ tr Σ` -/
private theorem trace_one_sub_mul_le (hQ : Q.PosSemidef) (hS : S.PosSemidef) : ((1 - Q) * S).trace ≤ S.trace := by
  simpa using trace_mul_mono (sub_le_self 1 hQ.nonneg) hS

theorem Primal.le_trace (hQ : Q.PosSemidef) (hS : Primal h Q S) : Ψ f h / 2 ≤ S.trace :=
  hS.big.trans (trace_one_sub_mul_le hQ hS.psd)

/-! ## Proposition 7.3 -/

variable {X : Matrix (Fin f) (Fin f) ℝ}

/-- The point of `𝒵` that is closest to a symmetric matrix `Z` (Appendix A.3); see `projZ_closest`. -/
@[expose] noncomputable def projZ (n : ℕ) (Z : Matrix (Fin f) (Fin f) ℝ) : Matrix (Fin f) (Fin f) ℝ :=
  (max 1 (frob Z⁺ / (2 * n)))⁻¹ • Z⁺

private theorem posSemidef_projZ : (projZ n X).PosSemidef := (posSemidef_posPart X).smul (by positivity)

private theorem frob_projZ_le (hn : 1 ≤ n) : frob (projZ n X) ≤ 2 * n := by
  rw [projZ, frob_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), ← div_le_iff₀ (by positivity)]
  exact le_max_right ..

/-- The angle at `projZ n X` between `X` and a point of `𝒵` is obtuse. -/
private theorem projZ_pythagoras (hn : 1 ≤ n) (hX : X.IsSymm) (hZ : Z.PosSemidef) (hZ' : frob Z ≤ 2 * n) :
    frob (X - projZ n X) ^ 2 + frob (projZ n X - Z) ^ 2 ≤ frob (X - Z) ^ 2 := by
  set t := max 1 (frob X⁺ / (2 * n)) with ht
  set p := projZ n X
  have symm : p.IsSymm := posSemidef_projZ.isSymm
  have t_pos : 0 < t := by positivity
  have posPart_eq : X⁺ = t • p := (smul_inv_smul₀ t_pos.ne' _).symm
  have self : (X * p).trace = t * frob p ^ 2 := by
    refine mul_left_cancel₀ t_pos.ne' ?_
    simpa [posPart_eq, symm.frob_sq] using congrArg trace hX.mul_posPart
  have other : (X * Z).trace ≤ t * (p * Z).trace := by
    simpa [posPart_eq] using trace_mul_mono (CFC.le_posPart (a := X) hX) hZ
  have excess : (t - 1) * (p * Z).trace ≤ (t - 1) * frob p ^ 2 := by
    rcases max_cases 1 (frob X⁺ / (2 * n)) with ⟨one, -⟩ | ⟨quot, lt⟩
    · simp [ht, one]
    have boundary : frob p = 2 * n := by
      refine mul_left_cancel₀ t_pos.ne' ?_
      rw [← abs_of_pos t_pos, ← frob_smul, ← posPart_eq, abs_of_pos t_pos, ht, quot, div_mul_cancel₀ _ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (le_max_left ..))
    calc (p * Z).trace ≤ frob p * frob Z := (le_abs_self _).trans (abs_trace_mul_le p Z)
      _ ≤ frob p * (2 * n) := mul_le_mul_of_nonneg_left hZ' (norm_nonneg _)
      _ = frob p ^ 2 := by rw [boundary, sq]
  rw [hX.frob_sub_sq, symm.frob_sub_sq, hX.frob_sub_sq]
  linarith

theorem projZ_spec (hn : 1 ≤ n) (hX : X.IsSymm) : (projZ n X).PosSemidef ∧ frob (projZ n X) ≤ 2 * n ∧
    ∀ Z : Matrix (Fin f) (Fin f) ℝ, Z.PosSemidef → frob Z ≤ 2 * n → frob (projZ n X - Z) ≤ frob (X - Z) := by
  refine ⟨posSemidef_projZ, frob_projZ_le hn, fun Z hZ hZ' => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  linarith [projZ_pythagoras hn hX hZ hZ', sq_nonneg (frob (X - projZ n X))]

/-- Appendix A.3: `projZ n X`, which lies in `𝒵` by `projZ_spec`, is closer to `X` than every other point of `𝒵`. -/
theorem projZ_closest (hn : 1 ≤ n) (hX : X.IsSymm) (hZ : Z.PosSemidef) (hZ' : frob Z ≤ 2 * n) (ne : Z ≠ projZ n X) :
    frob (X - projZ n X) < frob (X - Z) := by
  have apart : frob (projZ n X - Z) ≠ 0 := fun e => ne (sub_eq_zero.1 (frob_eq_zero.1 e)).symm
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  linarith [projZ_pythagoras hn hX hZ hZ', sq_pos_of_ne_zero apart]

/-- The subgradient `Δ_i = f I - tr₁ P_i`. -/
noncomputable abbrev subgrad (P : Op n f ℝ) : Matrix (Fin f) (Fin f) ℝ := (f : ℝ) • 1 - tr₁ P

private theorem isSymm_subgrad (hP : P.PosSemidef) : (subgrad P).IsSymm :=
  (isSymm_one.smul _).sub (posSemidef_tr₁ hP).isSymm

/-- `‖Δ_i‖_F ≤ n √f` -/
theorem frob_grad_sq_le (hf : f ≤ n) (psd : P.PosSemidef) (le_one : P ≤ 1) : frob (subgrad P) ^ 2 ≤ f * n ^ 2 := by
  have upper : subgrad P ≤ (n : ℝ) • 1 :=
    (sub_le_self _ (posSemidef_tr₁ psd).nonneg).trans (smul_le_smul_of_nonneg_right (mod_cast hf) PosSemidef.one.nonneg)
  have lower : -((n : ℝ) • 1) ≤ subgrad P := by
    simpa using sub_le_sub (PosSemidef.one.smul f.cast_nonneg).nonneg (tr₁_le le_one)
  have norm_le := ((isSymm_subgrad psd).norm_le_iff n.cast_nonneg).2 ⟨lower, upper⟩
  grw [frob_sq_le, norm_le, Fintype.card_fin]

/-- The regret bound of the projected subgradient method, if each projection is computed up to an error `ξ`. -/
theorem regret_le (hf : f ≤ n) {Z : ℕ → Matrix (Fin f) (Fin f) ℝ} {Pi : ℕ → Op n f ℝ} (h₀ : Z 0 = 0) {l : ℕ}
    (hZ : ∀ i < l, (Z i).IsSymm) (hP : ∀ i < l, (Pi i).PosSemidef ∧ Pi i ≤ 1) {Y : Matrix (Fin f) (Fin f) ℝ}
    (hY : Y.IsSymm) {c ξ : ℝ}
    (step : ∀ i < l, frob (Z (i + 1) - Y) ^ 2 ≤ frob (Z i - c • subgrad (Pi i) - Y) ^ 2 + ξ) :
    frob (Z l - Y) ^ 2 + 2 * c * ∑ i ∈ range l, ((Z i - Y) * subgrad (Pi i)).trace ≤
      frob Y ^ 2 + l * (c ^ 2 * (f * n ^ 2) + ξ) := by
  induction l with
  | zero => simp [h₀]
  | succ l ih =>
    rw [Nat.forall_lt_succ_right] at hZ hP step
    have next : frob (Z (l + 1) - Y) ^ 2 ≤ frob (Z l - Y) ^ 2 - 2 * (c * ((Z l - Y) * subgrad (Pi l)).trace) +
        c ^ 2 * frob (subgrad (Pi l)) ^ 2 + ξ := by
      simpa only [sub_right_comm (Z l) _ Y, (hZ.2.sub hY).frob_sub_sq, frob_smul, mul_pow, sq_abs, Matrix.mul_smul,
        trace_smul, smul_eq_mul] using step.2
    grw [frob_grad_sq_le hf hP.2.1 hP.2.2] at next
    rw [sum_range_succ]
    push_cast
    linarith [ih hZ.1 hP.1 step.1]

/-- The last two steps of the proof of Proposition 7.3: `Z = 0`, and `Z = 2n z zᵀ` for an eigenvector `z`. -/
private theorem primal_of_forall (hd : Dims n f h) (hQ : Q.PosSemidef) (psd : S.PosSemidef) (le_one : S ≤ 1)
    (large : ∀ Z : Matrix (Fin f) (Fin f) ℝ, Z.PosSemidef → frob Z ≤ 2 * n →
      Ψ f h / 2 ≤ ((1 - Q) * S).trace + (Z * subgrad S).trace) : Primal h Q S := by
  refine ⟨psd, le_one, ?_, by simpa using large 0 .zero (by simp)⟩
  obtain ⟨O, d, eigen⟩ := (posSemidef_tr₁ psd).isSymm.exists_spectral
  refine (eigen.le_smul_iff _).2 fun i => not_lt.1 fun lt => ?_
  set z := O.col i
  have unit : z ⬝ᵥ z = 1 := col_dotProduct_self eigen.left i
  have n_pos : (0 : ℝ) < n := mod_cast hd.one_le.trans hd.le
  have first : ((1 - Q) * S).trace ≤ n * f :=
    (trace_one_sub_mul_le hQ psd).trans (by simpa using trace_mul_mono le_one .one)
  have second : ((2 * n : ℝ) • vecMulVec z z * subgrad S).trace = 2 * n * (f - d i) := by
    rw [trace_mul_comm, Matrix.mul_smul, trace_smul, trace_mul_vecMulVec, map_sub quad, Pi.sub_apply, eigen.quad_col,
      map_smul, Pi.smul_apply, quad_one, unit, smul_eq_mul, smul_eq_mul, mul_one]
  have frob_Z : frob ((2 * n : ℝ) • vecMulVec z z) ≤ 2 * n := by
    simp [frob_smul, frob_vecMulVec, norm₂_eq_one.2 unit]
  have negative : n * f + 2 * n * (f - d i) < 0 :=
    calc n * f + 2 * n * (f - d i) < n * f - 2 * n * f := by nlinarith
      _ < 0 := by nlinarith [mul_pos n_pos (Nat.cast_pos.2 hd.one_le : (0 : ℝ) < f)]
  linarith [large _ (posSemidef_smul_vecMulVec (by positivity) z) frob_Z, hd.Ψ_pos]

/-- The end of the proof of Proposition 7.3, in the form that Appendix A.3 uses too (`a = 1`, `b = 1/4` in the proof;
`a = 0.98`, `b = 1/8 + 0.01` in the appendix). The hypotheses `hP` and `eqPi` are P04 (7.3). -/
theorem primal_of_regret (hd : Dims n f h) (hQ : Q.PosSemidef) {l : ℕ} (hl : 1 ≤ l)
    (Pi : Fin l → Op n f ℝ) (Z : Fin l → Matrix (Fin f) (Fin f) ℝ) (hP : ∀ i, (Pi i).PosSemidef ∧ Pi i ≤ 1) {a b : ℝ}
    (hab : 1 / 2 ≤ a - 1 / 4 - b) (eqPi : ∀ i, (slack Q (Z i))⁺.trace - Ψ f h / 4 ≤ (slack Q (Z i) * Pi i).trace)
    (notDual : ∀ i, a * Ψ f h ≤ f * (Z i).trace + (slack Q (Z i))⁺.trace)
    (regret : ∀ Y : Matrix (Fin f) (Fin f) ℝ, Y.PosSemidef → frob Y ≤ 2 * n →
      1 / l * ∑ i, ((Z i - Y) * subgrad (Pi i)).trace ≤ b * Ψ f h) :
    Primal h Q ((l : ℝ)⁻¹ • ∑ i, Pi i) := by
  have l_pos : (0 : ℝ) < l := mod_cast hl
  have le_one : (l : ℝ)⁻¹ • ∑ i, Pi i ≤ 1 :=
    calc (l : ℝ)⁻¹ • ∑ i, Pi i ≤ (l : ℝ)⁻¹ • ∑ _ : Fin l, 1 :=
      smul_le_smul_of_nonneg_left (sum_le_sum fun i _ => (hP i).2) (by positivity)
      _ = 1 := by simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, l_pos.ne']
  refine primal_of_forall hd hQ ((posSemidef_sum _ fun i _ => (hP i).1).smul (by positivity)) le_one
    fun Y hY hY' => ?_
  have each (i) : (a - 1 / 4) * Ψ f h ≤ ((1 - Q) * Pi i).trace + (Z i * subgrad (Pi i)).trace := by
    have split : (slack Q (Z i) * Pi i).trace + f * (Z i).trace =
        ((1 - Q) * Pi i).trace + (Z i * subgrad (Pi i)).trace := by
      simp only [slack, Matrix.sub_mul _ (_ ⊗ₖ _), Matrix.mul_sub (Z i), trace_sub, trace_mul_tr₁]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    linarith [eqPi i, notDual i]
  have mean : (Y * subgrad ((l : ℝ)⁻¹ • ∑ i, Pi i)).trace = 1 / l * ∑ i, (Y * subgrad (Pi i)).trace := by
    simp [trace_mul_tr₁, mul_sum, mul_sub, l_pos.ne']
  calc (Ψ f h / 2 : ℝ) ≤ 1 / l * ∑ _ : Fin l, (a - 1 / 4) * Ψ f h - b * Ψ f h := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ l_pos.ne']
        nlinarith [hd.Ψ_pos]
    _ ≤ 1 / l * ∑ i, (((1 - Q) * Pi i).trace + (Z i * subgrad (Pi i)).trace) -
          1 / l * ∑ i, ((Z i - Y) * subgrad (Pi i)).trace := by
        refine sub_le_sub ?_ (regret Y hY hY')
        gcongr with i
        exact each i
    _ = _ := by
        rw [mean]
        simp [Matrix.sub_mul (Z _), mul_sum, sum_add_distrib, mul_add, mul_sub]
        ring

/-- The orthogonal projection onto the span of the eigenvectors of `Y_i` with positive eigenvalues. -/
private noncomputable def proj (Q : Op n f ℝ) (Z : Matrix (Fin f) (Fin f) ℝ) : Op n f ℝ :=
  cfc (fun x : ℝ => if 0 < x then 1 else 0) (slack Q Z)

private theorem proj_spec (hQ : Q.IsSymm) (hZ : Z.IsSymm) :
    ((proj Q Z).PosSemidef ∧ proj Q Z ≤ 1) ∧ slack Q Z * proj Q Z = (slack Q Z)⁺ := by
  obtain ⟨O, d, eigen⟩ := (isSymm_slack hQ hZ).exists_spectral
  have projection : Spectral (proj Q Z) O fun i => if 0 < d i then 1 else 0 := eigen.cfc _
  refine ⟨⟨projection.posSemidef_iff.2 fun i => ?_, (projection.le_iff eigen.spectral_one).2 fun i => ?_⟩,
    (eigen.mul projection).unique eigen.posPart fun i => ?_⟩ <;> grind

/-- The iterates `Z_(i+1)` of the projected subgradient method. -/
private noncomputable def iter (Q : Op n f ℝ) (c : ℝ) : ℕ → Matrix (Fin f) (Fin f) ℝ
  | 0 => 0
  | i + 1 => projZ n (iter Q c i - c • subgrad (proj Q (iter Q c i)))

section
variable {l : ℕ} {Z : ℕ → Matrix (Fin f) (Fin f) ℝ} {Pi : ℕ → Op n f ℝ} (hd : Dims n f h) (h₀ : Z 0 = 0)
  (step : ∀ i, Z (i + 1) = projZ n (Z i - (2 / √(f * l)) • subgrad (Pi i))) (hP : ∀ i, (Pi i).PosSemidef ∧ Pi i ≤ 1)
include h₀ step

private theorem posSemidef_iterate : ∀ i, (Z i).PosSemidef
  | 0 => h₀ ▸ .zero
  | i + 1 => step i ▸ posSemidef_projZ

include hd hP

/-- The display after (7.3), for `c = 2/√(f l)`. -/
theorem mean_regret_le (hl : 1 ≤ l) {Y : Matrix (Fin f) (Fin f) ℝ} (hY : Y.PosSemidef) (hY' : frob Y ≤ 2 * n) :
    1 / l * ∑ i : Fin l, ((Z i - Y) * subgrad (Pi i)).trace ≤ 2 * n ^ 2 * √f / √l := by
  have l_pos : (0 : ℝ) < l := mod_cast hl
  have symm (i) : (Z i).IsSymm := (posSemidef_iterate h₀ step i).isSymm
  set c := 2 / √(f * l) with hc
  have closer (i) : frob (Z (i + 1) - Y) ≤ frob (Z i - c • subgrad (Pi i) - Y) :=
    step i ▸ (projZ_spec (hd.one_le.trans hd.le) ((symm i).sub ((isSymm_subgrad (hP i).1).smul c))).2.2 Y hY hY'
  have regret := regret_le hd.le h₀ (l := l) (fun i _ => symm i) (fun i _ => hP i) hY.isSymm
    (ξ := 0) fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (closer i) 2).trans_eq (add_zero _).symm
  rw [Fin.sum_univ_eq_sum_range fun j => ((Z j - Y) * subgrad (Pi j)).trace]
  calc _ ≤ 1 / l * ((frob Y ^ 2 + l * (c ^ 2 * (f * n ^ 2))) / (2 * c)) := by
        gcongr
        rw [le_div_iff₀' (by positivity)]
        linarith [sq_nonneg (frob (Z l - Y))]
    _ = frob Y ^ 2 / (2 * c * l) + c * n ^ 2 * f / 2 := by field
    _ ≤ (2 * n) ^ 2 / (2 * c * l) + c * n ^ 2 * f / 2 := by gcongr
    _ = 2 * n ^ 2 / (c * l) + c * n ^ 2 * f / 2 := by field
    _ = 2 * n ^ 2 * √f / √l := by
        have half : 2 * n ^ 2 / (c * l) = n ^ 2 * √f / √l ∧ c * n ^ 2 * f / 2 = n ^ 2 * √f / √l := by logs [c]
        rw [half.1, half.2]
        ring

/-- The proof of Proposition 7.3: the projected subgradient method computes `Z` or `Σ`, for all `P_i` with (7.3). -/
theorem subgradient_method (hQ : Q.PosSemidef) (hl : (8 * n ^ 2 * √f / Ψ f h) ^ 2 ≤ l)
    (eqPi : ∀ i, (slack Q (Z i))⁺.trace - Ψ f h / 4 ≤ (slack Q (Z i) * Pi i).trace) :
    (∃ i < l, Dual h Q (Z i)) ∨ Primal h Q ((l : ℝ)⁻¹ • ∑ i : Fin l, Pi i) := by
  refine or_iff_not_imp_left.2 fun notDual => ?_
  have one_le_n : 1 ≤ n := hd.one_le.trans hd.le
  have one_le_l : 1 ≤ l := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hl)
  refine primal_of_regret hd hQ one_le_l (fun i => Pi i) (fun i => Z i) (fun i => hP i) (a := 1) (b := 1 / 4)
    (by norm_num) (fun i => eqPi i) (fun i => ?_) fun Y hY hY' => ?_
  · exact (one_mul _).trans_le (le_of_not_ge fun small => notDual ⟨i, i.2, posSemidef_iterate h₀ step i, small⟩)
  calc _ ≤ 2 * n ^ 2 * √f / √l := mean_regret_le hd h₀ step hP one_le_l hY hY'
    _ ≤ 1 / 4 * Ψ f h := by logs

end

/-- PAPER. P04 Proposition 7.3. -/
theorem prop_dichotomy (hd : Dims n f h) {Q : Op n f ℝ} (hQ : Q.PosSemidef) :
    (∃ S, Primal h Q S) ∨ ∃ Z, Dual h Q Z := by
  obtain ⟨l, hl⟩ := exists_nat_ge ((8 * n ^ 2 * √f / Ψ f h) ^ 2)
  set Z := iter Q (2 / √(f * l))
  have spec (i) := proj_spec hQ.isSymm (posSemidef_iterate (Z := Z) rfl (fun _ => rfl) i).isSymm
  have eqPi (i) : (slack Q (Z i))⁺.trace - Ψ f h / 4 ≤ (slack Q (Z i) * proj Q (Z i)).trace := by
    rw [(spec i).2]
    linarith [hd.Ψ_pos]
  rcases subgradient_method hd (Z := Z) rfl (fun _ => rfl) (fun i => (spec i).1) hQ hl eqPi with ⟨i, -, dual⟩ | primal
  exacts [.inr ⟨_, dual⟩, .inl ⟨_, primal⟩]

/-! ## Lemma 7.4 -/

theorem gaussLaw_eq (hS : S.PosSemidef) : gaussLaw S = (normalVec ((2 * π) • S)).map Matrix.ofPairs := by
  rw [normalVec, normal_op (hS.smul two_pi_pos.le), inv_smul_smul₀ two_pi_pos.ne',
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance : IsProbabilityMeasure (gaussLaw S) := by
  unfold gaussLaw
  infer_instance

theorem measurableSet_goodBy (a b c : ℝ) (h : ℕ) (Q S : Op n f ℝ) : MeasurableSet {v | GoodBy a b c h Q S v} := by
  simp only [GoodBy, quad_apply]
  unfold frobIp vec
  refine IsClosed.measurableSet (.and (isClosed_le ?_ ?_) (.and (isClosed_le ?_ ?_) (isClosed_le ?_ ?_))) <;> fun_prop

section
variable {N : ℕ} {A : Matrix (Fin n × Fin f) (Fin N) ℝ} {a b c : ℝ}

/-- Independent standard normal variables `ξ_j`. -/
private noncomputable abbrev normals (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- `v = ∑ ξ_j √λ_j E_j` for `Σ = ∑ λ_j vec(E_j) vec(E_j)ᵀ`; the columns of `A` are the vectors `√λ_j vec(E_j)`. -/
private theorem gaussLaw_mul_transpose : gaussLaw (A * Aᵀ) = (normals N).map fun ξ => Matrix.ofPairs (A *ᵥ ξ) := by
  have standard : normals N = normalVec ((2 * π) • 1) := by
    rw [← sq_sqrt two_pi_pos.le, normalVec_smul_one, realGaussian_sqrt_two_pi]
  have image : normalVec ((2 * π) • (A * Aᵀ)) = (normals N).map (A *ᵥ ·) := by
    simp [standard, normalVec_map (PosSemidef.one.smul two_pi_pos.le)]
  rw [gaussLaw_eq (S := A * Aᵀ) (posSemidef_self_mul_conjTranspose A), image,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The first inequality of (7.4), by the Paley-Zygmund inequality. -/
private theorem prob_frob_ge {d : Fin N → ℝ} (hd : ∀ j, 0 ≤ d j) (pos : 0 < ∑ j, d j) (ha : 0 ≤ a) (ha' : a < 1) :
    (1 - a) ^ 2 / 3 ≤ (normals N).real {ξ | a * ∑ j, d j ≤ quad (diagonal d) ξ} := by
  have meas : Measurable (quad (diagonal d)) := by simp only [funext (quad_apply (diagonal d))]; fun_prop
  refine paley_zygmund meas ((memLp_two_iff_integrable_sq meas.aestronglyMeasurable).2
    (integrable_quad_pow_pi _ 2)) pos ha ha' three_pos ?_ ?_
  · rw [integral_quad_pi, trace_diagonal]
  · calc _ = (∑ j, d j) ^ 2 + 2 * ∑ j, d j ^ 2 := integral_quad_diagonal_sq d
      _ ≤ 3 * (∑ j, d j) ^ 2 := by linarith [sum_sq_le_sq_sum_of_nonneg (s := univ) fun j _ => hd j]

/-- The second inequality of (7.4), by Markov's inequality. -/
private theorem prob_quad_ge (hQ : Q.PosSemidef) {T : ℝ} (hT : 0 < T) (le : (Q * (A * Aᵀ)).trace ≤ T) (hb : 0 < b) :
    (normals N).real {ξ | b * T ≤ quad Q (A *ᵥ ξ)} ≤ 1 / b := by
  simp only [← quad_conj]
  rw [le_div_iff₀' hb]
  refine le_of_mul_le_mul_left ?_ hT
  calc T * (b * (normals N).real {ξ | b * T ≤ quad (Aᵀ * Q * A) ξ})
      = b * T * (normals N).real {ξ | b * T ≤ quad (Aᵀ * Q * A) ξ} := by ring
    _ ≤ ∫ ξ, quad (Aᵀ * Q * A) ξ ∂normals N := mul_meas_ge_le_integral_of_nonneg
        (.of_forall (Matrix.PosSemidef.quad_nonneg (hQ.conj Aᵀ))) (by simpa using integrable_quad_pow_pi _ 1) _
    _ = (Q * (A * Aᵀ)).trace := by rw [integral_quad_pi, trace_mul_cycle, trace_mul_comm]
    _ ≤ T * 1 := by rwa [mul_one]

/-- The third inequality of (7.4), by [Tro12, Corollary 4.2]. -/
private theorem prob_norm_ge (hd : Dims n f h) (hS : Primal h Q (A * Aᵀ)) (pos : 0 < (A * Aᵀ).trace) (hc : 0 ≤ c) :
    (normals N).real {ξ | √(c * f * h) ≤ ‖Matrix.ofPairs (A *ᵥ ξ)‖} ≤ (n + f) * exp (-(c * h / 4)) := by
  have f_pos : (0 : ℝ) < f := mod_cast hd.one_le
  have series (ξ) : Matrix.ofPairs (A *ᵥ ξ) = ∑ j, ξ j • Matrix.ofPairs (A.col j) := by
    ext
    simp [Matrix.sum_apply, Matrix.ofPairs, mulVec, dotProduct, mul_comm]
  have cols : ∑ j, (Matrix.ofPairs (A.col j))ᵀ * Matrix.ofPairs (A.col j) = tr₁ (A * Aᵀ) := by
    ext
    simpa [Matrix.sum_apply, mul_apply, tr₁, Matrix.ofPairs] using sum_comm
  have rows : ∑ j, Matrix.ofPairs (A.col j) * (Matrix.ofPairs (A.col j))ᵀ = tr₂ (A * Aᵀ) := by
    ext
    simpa [Matrix.sum_apply, mul_apply, tr₂, Matrix.ofPairs] using sum_comm
  have var_pos : 0 < max ‖tr₂ (A * Aᵀ)‖ ‖tr₁ (A * Aᵀ)‖ :=
    lt_max_of_lt_left (norm_pos_iff.2 fun zero => by simp [← trace_tr₂, zero] at pos)
  have var_le : max ‖tr₂ (A * Aᵀ)‖ ‖tr₁ (A * Aᵀ)‖ ≤ 2 * f := by
    rw [max_le_iff, (posSemidef_tr₁ hS.psd).norm_le_iff (by positivity)]
    exact ⟨by linarith [((posSemidef_tr₂ hS.psd).norm_le_iff f_pos.le).2 (tr₂_le hS.le_one)], hS.tr_le⟩
  rw [← cols, ← rows] at var_pos var_le
  simp only [series]
  calc _ ≤ _ := matrixSeries n f N (fun j => Matrix.ofPairs (A.col j)) _ (sqrt_nonneg _) var_pos
    _ ≤ (n + f) * exp (-(c * f * h / (2 * (2 * f)))) := by
        rw [sq_sqrt (by positivity), neg_div]
        gcongr
    _ = (n + f) * exp (-(c * h / 4)) := by
        congr 3
        field

/-- The proof of Lemma 7.4, for any constants. -/
private theorem le_prob_goodBy (hd : Dims n f h) (hQ : Q.PosSemidef) (hS : Primal h Q S)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < b) (hc : 0 ≤ c) :
    (1 - a) ^ 2 / 3 - 1 / b - (n + f) * exp (-(c * h / 4)) ≤ (gaussLaw S).real {v | GoodBy a b c h Q S v} := by
  have trace_pos : 0 < S.trace := (half_pos hd.Ψ_pos).trans_le (hS.le_trace hQ)
  have trace_mul_le : (Q * S).trace ≤ S.trace := by
    have nonneg : 0 ≤ ((1 - Q) * S).trace := (half_pos hd.Ψ_pos).le.trans hS.big
    simpa [Matrix.sub_mul] using nonneg
  obtain ⟨N, A, d, nonneg, rfl, gram, Spectral.trace_eq⟩ := exists_factor hS.psd
  have cover : {ξ | a * ∑ j, d j ≤ quad (diagonal d) ξ} ⊆ {ξ | GoodBy a b c h Q (A * Aᵀ) (Matrix.ofPairs (A *ᵥ ξ))} ∪
      {ξ | b * (A * Aᵀ).trace ≤ quad Q (A *ᵥ ξ)} ∪ {ξ | √(c * f * h) ≤ ‖Matrix.ofPairs (A *ᵥ ξ)‖} := fun ξ first => by
    by_contra! neither
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at neither first
    obtain ⟨⟨bad, second⟩, third⟩ := neither
    rw [Spectral.trace_eq, ← gram, quad_transpose_mul] at first
    exact bad ⟨first, second.le, (le_sqrt (norm_nonneg _) (by positivity)).1 third.le⟩
  have union := measureReal_mono (μ := normals _) cover
  grw [measureReal_union_le, measureReal_union_le, prob_quad_ge hQ trace_pos trace_mul_le hb,
    prob_norm_ge hd hS trace_pos hc, ← prob_frob_ge nonneg (trace_pos.trans_eq Spectral.trace_eq.symm) ha ha'] at union
  rw [gaussLaw_mul_transpose, map_measureReal_apply (by fun_prop) (measurableSet_goodBy ..),
    sub_le_iff_le_add, sub_le_iff_le_add, add_right_comm]
  exact union

/-- `(n + f) e^(-10 h) ≤ e^(-9 h)`, with a margin of one percent in the exponent. -/
private theorem Dims.tail_le (hd : Dims n f h) (hc : 9.9 ≤ c) : (n + f) * exp (-(c * h)) ≤ exp (-(9 * h)) := by
  obtain ⟨-, f_le, eight_le, n_le⟩ := hd
  logs

private theorem Dims.exp_le (hd : Dims n f h) : exp (-(9 * h)) ≤ 0.0005 := by logs [hd.eight]

end

/-- The probability in Lemma 7.4 if the constants are changed by one percent (Appendix A.3). -/
theorem high_margin (hd : Dims n f h) (hQ : Q.PosSemidef) (hS : Primal h Q S) :
    0.037 < (gaussLaw S).real {v | GoodBy (1.01 / 2) (0.99 * 24) (0.99 * 40) h Q S v} :=
  calc (0.037 : ℝ) < 0.49 ^ 2 / 3 - 1 / 23.7 - exp (-(9 * h)) := by linarith [hd.exp_le]
    _ ≤ (1 - 1.01 / 2) ^ 2 / 3 - 1 / (0.99 * 24) - (n + f) * exp (-(9.9 * h)) := by linarith [hd.tail_le le_rfl]
    _ = (1 - 1.01 / 2) ^ 2 / 3 - 1 / (0.99 * 24) - (n + f) * exp (-(0.99 * 40 * h / 4)) := by ring_nf
    _ ≤ _ := le_prob_goodBy hd hQ hS (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- By (7.4) and `tr Σ ≥ Ψ/2`. -/
private theorem GoodV.le_frob_sq (hQ : Q.PosSemidef) (hS : Primal h Q S) {v} (hv : GoodV h Q S v) :
    Ψ f h / 4 ≤ frob v ^ 2 := by
  linarith [hS.le_trace hQ, hv.1, frob_sq_eq v]

theorem GoodV.ne_zero (hd : Dims n f h) (hQ : Q.PosSemidef) (hS : Primal h Q S) {v} (hv : GoodV h Q S v) : v ≠ 0 := by
  rintro rfl
  have le := hv.le_frob_sq hQ hS
  rw [frob_eq_zero.2 rfl] at le
  linarith [hd.Ψ_pos]

/-- PAPER. P04 Lemma 7.4. -/
theorem lem_high (hd : Dims n f h) {Q S : Op n f ℝ} (hQ : Q.PosSemidef) (hS : Primal h Q S) :
    1 / 30 ≤ (gaussLaw S).real {v | GoodV h Q S v} ∧ ∀ v, GoodV h Q S v →
      quad Q (vec v) ≤ 48 * frob v ^ 2 ∧ f * ‖v‖ ^ 2 / (10 ^ 7 * h ^ 5) ≤ frob v ^ 2 := by
  refine ⟨?_, fun v hv => ?_⟩
  · calc (1 / 30 : ℝ) ≤ 1 / 12 - 1 / 24 - exp (-(9 * h)) := by linarith [hd.exp_le]
      _ ≤ 1 / 12 - 1 / 24 - (n + f) * exp (-(10 * h)) := by linarith [hd.tail_le (c := 10) (by norm_num)]
      _ = (1 - 1 / 2) ^ 2 / 3 - 1 / 24 - (n + f) * exp (-(40 * h / 4)) := by ring_nf
      _ ≤ _ := le_prob_goodBy hd hQ hS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have frob_ge_Ψ := hv.le_frob_sq hQ hS
  obtain ⟨frob_ge, quad_le, norm_le⟩ := hv
  obtain ⟨one_le_f, -, eight_le_h, -⟩ := hd
  refine ⟨by linarith [frob_sq_eq v], ?_⟩
  calc _ = f / (10 ^ 7 * h ^ 5) * ‖v‖ ^ 2 := by ring
    _ ≤ d₁ f h / (32000 * h ^ 2 * tt h ^ 2) * ‖v‖ ^ 2 := by
        gcongr ?_ * _
        logs [tt_eq (h := h), le_d₁ (f := f) (h := h)]
    _ = Ψ f h / (160 * f * h) * ‖v‖ ^ 2 := by rw [Ψ_eq]; field
    _ ≤ Ψ f h / (160 * f * h) * (40 * f * h) := by gcongr
    _ = Ψ f h / 4 := by field
    _ ≤ _ := frob_ge_Ψ

/-! ## Lemma 7.5 -/

theorem le_norm₂_mulVec {ι : Type} [Fintype ι] {P : Matrix ι ι ℝ} {w : ι → ℝ} {c : ℝ} (le : c * (w ⬝ᵥ w) ≤ quad P w) :
    c * norm₂ w ≤ norm₂ (P *ᵥ w) := by
  rcases (norm_nonneg (WithLp.toLp 2 w)).eq_or_lt with zero | pos
  · simp [← zero]
  refine le_of_mul_le_mul_left ?_ pos
  calc norm₂ w * (c * norm₂ w) = c * (w ⬝ᵥ w) := by rw [← norm₂_sq]; ring
    _ ≤ |w ⬝ᵥ P *ᵥ w| := le.trans (le_abs_self _)
    _ ≤ norm₂ w * norm₂ (P *ᵥ w) := abs_dot_le ..

theorem posSemidef_ups (Q : Op n f ℝ) (Z : Matrix (Fin f) (Fin f) ℝ) : (ups Q Z).PosSemidef :=
  posSemidef_tr₂ (posSemidef_posPart _)

private theorem spectral_stretch {O : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (eigen : Spectral (ups Q Z) O d) :
    Spectral (stretch h Q Z) O fun i => 1 + max (1 - (bst f h : ℝ)⁻¹ * d i) 0 :=
  eigen.spectral_one.add (eigen.spectral_one.sub (eigen.smul _)).posPart

/-- `wᵀ P w ≥ (3/2) ‖w‖²` on `𝒜^⊥`; so every larger operator expands `𝒜^⊥`. -/
private theorem expands_of_le (hd : Dims n f h) {P' : Matrix (Fin n) (Fin n) ℝ} (le : stretch h Q Z ≤ P') :
    Expands P' (above (ups Q Z) (bst f h / 2)) := fun w orth => by
  refine le_norm₂_mulVec (le_trans ?_ (quad_mono le w))
  obtain ⟨O, d, eigen⟩ := (posSemidef_ups Q Z).isSymm.exists_spectral
  rw [(spectral_stretch eigen).quad_eq, eigen.dot, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases lt_or_ge (bst f h / 2 : ℝ) (d i) with large | small
  · have zero : (Oᵀ *ᵥ w) i = 0 := orth _ (Submodule.subset_span ⟨_, large, eigen.mulVec_col i⟩)
    simp [zero]
  · have half : (bst f h : ℝ)⁻¹ * d i ≤ 1 / 2 := (inv_mul_le_iff₀ hd.bst_pos).2 (by linarith)
    gcongr
    linarith [le_max_left (1 - (bst f h : ℝ)⁻¹ * d i) 0]

/-- PAPER. P04 Lemma 7.5, part (a). -/
theorem lo_dim (hd : Dims n f h) {Q : Op n f ℝ} (_hQ : Q.PosSemidef) {Z} (hZ : Dual h Q Z) :
    (Module.finrank ℝ (above (ups Q Z) (bst f h / 2)) : ℝ) ≤ f / (50 * h) ∧ (stretch h Q Z).IsSymm ∧
      1 ≤ stretch h Q Z ∧ Expands (stretch h Q Z) (above (ups Q Z) (bst f h / 2)) := by
  refine ⟨?_, isSymm_one.add (posSemidef_posPart _).isSymm, le_add_of_nonneg_right (posSemidef_posPart _).nonneg,
    expands_of_le hd le_rfl⟩
  obtain ⟨O, d, eigen⟩ := (posSemidef_ups Q Z).isSymm.exists_spectral
  obtain ⟨one_le_f, -, eight_le_h, -⟩ := hd
  have markov : bst f h / 2 * (Module.finrank ℝ (above (ups Q Z) (bst f h / 2)) : ℝ) ≤ Ψ f h :=
    calc _ = bst f h / 2 * (#{i | (bst f h / 2 : ℝ) < d i} : ℝ) :=
          congrArg (_ * ·) (congrArg Nat.cast
            ((finrank_span_eigenvectors _ (Set.Ioi _)).trans (eigen.eigCount_eq _)))
      _ ≤ ∑ i, d i := mul_card_filter_le_sum (fun i _ => eigen.posSemidef_iff.1 (posSemidef_ups Q Z) i) _
      _ = (slack Q Z)⁺.trace := eigen.trace_eq.symm.trans (trace_tr₂ _)
      _ ≤ Ψ f h := (le_add_of_nonneg_left (mul_nonneg f.cast_nonneg hZ.psd.trace_nonneg)).trans hZ.small
  calc _ ≤ 2 * Ψ f h / (bst f h : ℝ) := (le_div_iff₀' (by positivity)).2 (by linarith)
    _ = f * d₁ f h / (100 * h * d₂ f h) := by rw [Ψ_eq, bst_eq]; field
    _ ≤ f / (50 * h) := by logs [le_d₂ (f := f) (h := h)]

/-- PAPER. For P04 Proposition 7.13, part (b): the dimension of `𝒜` can be read off `P`; it is the number of eigenvalues
below `3/2`. -/
theorem finrank_above_eq (hd : Dims n f h) (Q : Op n f ℝ) (Z : Matrix (Fin f) (Fin f) ℝ) :
    Module.finrank ℝ (above (ups Q Z) (bst f h / 2)) =
      Module.finrank ℝ (Submodule.span ℝ {v | ∃ μ : ℝ, μ < 3 / 2 ∧ stretch h Q Z *ᵥ v = μ • v}) := by
  obtain ⟨O, d, eigen⟩ := (posSemidef_ups Q Z).isSymm.exists_spectral
  refine (finrank_span_eigenvectors _ (Set.Ioi _)).trans (.trans ?_ (finrank_span_eigenvectors _ (Set.Iio _)).symm)
  rw [eigen.eigCount_eq, (spectral_stretch eigen).eigCount_eq]
  refine congrArg card (filter_congr fun i _ => ?_)
  rw [Set.mem_Ioi, Set.mem_Iio, ← lt_sub_iff_add_lt', max_lt_iff, div_lt_iff₀ two_pos, sub_lt_comm,
    lt_inv_mul_iff₀ hd.bst_pos]
  exact ⟨fun lt => ⟨by linarith, by norm_num⟩, fun lt => by linarith [lt.1]⟩

private theorem norm₂_tensorOfTwo (a : Fin n → ℝ) {z : Fin f → ℝ} (hz : z ⬝ᵥ z = 1) : norm₂ (tensorOfTwo a z) = norm₂
    a := by
  rw [norm₂_eq_sqrt_dot, tensorOfTwo_dotProduct, hz, mul_one, norm₂_eq_sqrt_dot]

/-- `∑_j (a ⊗ z_j)ᵀ Y (a ⊗ z_j) ≤ aᵀ (tr₂ Y) a` for orthonormal vectors `z_j`. -/
private theorem sum_quad_tensorOfTwo_le (hY : Y.PosSemidef) (a : Fin n → ℝ) {k : ℕ} {W : Matrix (Fin f) (Fin k) ℝ}
    (hW : Wᵀ * W = 1) : ∑ j, quad Y (tensorOfTwo a (W.col j)) ≤ quad (tr₂ Y) a := by
  let E : Matrix (Fin f) (Fin n × Fin f) ℝ := .of fun b p => if p.2 = b then a p.1 else 0
  have slice (z) : quad Y (tensorOfTwo a z) = quad (E * Y * Eᵀ) z := by
    rw [quad_mul_mul]
    refine congrArg (quad Y) (funext fun p => ?_)
    simp [E, tensorOfTwo_apply, vecMul, dotProduct, mul_comm]
  calc ∑ j, quad Y (tensorOfTwo a (W.col j)) ≤ (E * Y * Eᵀ).trace := by
        simpa only [slice] using (hY.conj E).sum_quad_col_le hW
    _ = ∑ b, ∑ j, ∑ i, a i * Y (i, b) (j, b) * a j := by simp [E, trace, mul_apply, Fintype.sum_prod_type, sum_mul]
    _ = ∑ i, ∑ j, ∑ b, a i * Y (i, b) (j, b) * a j := sum_comm_cycle.trans (sum_comm_cycle.trans sum_comm)
    _ = quad (tr₂ Y) a := by simp [quad_apply, dotProduct, mulVec, tr₂, mul_sum, sum_mul, mul_assoc]

/-- Proof of Lemma 7.5 (b): orthonormal vectors `z_1, …, z_(d₂)` of `𝓕` with `z_jᵀ Z z_j ≤ 1/(2t²)`. -/
private theorem Dual.exists_small (hZ : Dual h Q Z) (hd : Dims n f h) (𝓕 : Submodule ℝ (Fin f → ℝ))
    (h𝓕 : d₁ f h ≤ Module.finrank ℝ 𝓕) : ∃ (k : ℕ) (W : Matrix (Fin f) (Fin k) ℝ), d₂ f h ≤ k ∧ Wᵀ * W = 1 ∧
      ∀ j, W.col j ∈ 𝓕 ∧ quad Z (W.col j) ≤ 1 / (2 * tt h ^ 2) := by
  obtain ⟨one_le_f, -, eight_le_h, -⟩ := hd
  obtain ⟨W, m, orth, mem, diag⟩ := hZ.psd.isSymm.exists_orthonormal_conj_diagonal 𝓕
  have eigenvalue (j) : quad Z (W.col j) = m j := by
    rw [← mulVec_single_one, ← quad_conj, diag]
    simp [quad_apply]
  set large : Finset _ := {j | 1 / (2 * tt h ^ 2) < m j}
  have markov : 1 / (2 * tt h ^ 2) * (#large : ℝ) ≤ Ψ f h / f :=
    calc _ ≤ ∑ j, m j := mul_card_filter_le_sum (fun j _ => eigenvalue j ▸ Matrix.PosSemidef.quad_nonneg hZ.psd _) _
      _ ≤ Z.trace := by simpa only [eigenvalue] using hZ.psd.sum_quad_col_le orth
      _ ≤ Ψ f h / f := (le_div_iff₀' (by positivity)).2
          ((le_add_of_nonneg_right (posSemidef_posPart _).trace_nonneg).trans hZ.small)
  have few : (#large : ℝ) ≤ d₁ f h / 2 :=
    calc (#large : ℝ) ≤ 2 * tt h ^ 2 * (Ψ f h / f) := by rwa [one_div, inv_mul_le_iff₀ (by positivity)] at markov
      _ = d₁ f h / (100 * h) := by rw [Ψ_eq]; field
      _ ≤ d₁ f h / 2 := by gcongr; num
  have many : (d₁ f h / 2 : ℝ) ≤ #largeᶜ := by
    have total : #large + #largeᶜ = Module.finrank ℝ 𝓕 := (card_add_card_compl large).trans (Fintype.card_fin _)
    num
  let e := largeᶜ.orderEmbOfFin rfl
  refine ⟨_, W.submatrix id e, Nat.ceil_le.2 ((Rat.cast_le (K := ℝ)).1 (by simpa using many)), ?_,
    fun j => ⟨mem _, (eigenvalue (e j)).trans_le ?_⟩⟩
  · exact (congrArg (·.submatrix e e) orth).trans (submatrix_one e e.injective)
  · exact not_lt.1 fun lt => mem_compl.1 (largeᶜ.orderEmbOfFin_mem rfl j) (mem_filter.2 ⟨mem_univ _, lt⟩)

/-- Proof of Lemma 7.5 (b): `‖v_j - Y v_j‖ ≤ 1/t`. -/
private theorem norm₂_sub_posPart_le (hQ : Q.IsSymm) (hZ : Z.IsSymm) (le_one : (slack Q Z)⁺ ≤ 1) {u z} {t : ℝ}
    (ht : 0 < t) (hu : u ⬝ᵥ u = 1) (hz : z ⬝ᵥ z = 1) (smallQ : quad Q (tensorOfTwo u z) ≤ 1 / (2 * t ^ 2))
    (smallZ : quad Z z ≤ 1 / (2 * t ^ 2)) : norm₂ ((1 - (slack Q Z)⁺) *ᵥ tensorOfTwo u z) ≤ 1 / t := by
  have unit : tensorOfTwo u z ⬝ᵥ tensorOfTwo u z = 1 := by rw [tensorOfTwo_dotProduct, hu, hz, mul_one]
  have quad_slack : quad (slack Q Z) (tensorOfTwo u z) = 1 - quad Q (tensorOfTwo u z) - quad Z z := by
    simp only [slack, quad_apply, sub_mulVec, dotProduct_sub, one_mulVec, unit, kronecker_mulVec_tensorOfTwo,
      tensorOfTwo_dotProduct, hu,
      one_mul]
  have large : 1 - 1 / t ^ 2 ≤ quad (slack Q Z)⁺ (tensorOfTwo u z) :=
    calc 1 - 1 / t ^ 2 = 1 - 1 / (2 * t ^ 2) - 1 / (2 * t ^ 2) := by field
      _ ≤ quad (slack Q Z) (tensorOfTwo u z) := by linarith
      _ ≤ quad (slack Q Z)⁺ (tensorOfTwo u z) := quad_mono (CFC.le_posPart (isSymm_slack hQ hZ)) _
  refine norm₂_le_of_sq (by positivity) ?_
  calc _ ≤ quad (1 - (slack Q Z)⁺) (tensorOfTwo u z) :=
        (le_iff.1 le_one).mulVec_sq_le (sub_le_self _ (posSemidef_posPart _).nonneg) _
    _ = 1 - quad (slack Q Z)⁺ (tensorOfTwo u z) := by rw [map_sub quad, Pi.sub_apply, quad_one, unit]
    _ ≤ (1 / t) ^ 2 := by rw [div_pow, one_pow]; linarith

/-- Proof of Lemma 7.5 (b): `⟨a, û⟩ ≤ (2/t) ‖a‖` if `aᵀ Υ a ≤ b_* ‖a‖²`. -/
private theorem Dual.dot_le (hZ : Dual h Q Z) (hd : Dims n f h) (hQ : Q.PosSemidef) {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1)
    (𝓕 : Submodule ℝ (Fin f → ℝ)) (h𝓕 : d₁ f h ≤ Module.finrank ℝ 𝓕)
    (hv : ∀ z ∈ 𝓕, norm₂ z = 1 → quad Q (tensorOfTwo u z) ≤ 1 / (2 * tt h ^ 2)) {a : Fin n → ℝ}
    (ha : quad (ups Q Z) a ≤ bst f h * (a ⬝ᵥ a)) : a ⬝ᵥ u ≤ 2 / tt h * norm₂ a := by
  obtain ⟨k, W, many, orth, small⟩ := hZ.exists_small hd 𝓕 h𝓕
  obtain ⟨one_le_f, -, eight_le_h, -⟩ := hd
  set Y := (slack Q Z)⁺
  have psd : Y.PosSemidef := posSemidef_posPart _
  have le_one : Y ≤ 1 := by
    simpa using (isSymm_slack hQ.isSymm hZ.psd.isSymm).posPart_le zero_le_one (by
      simpa [slack, sub_sub] using (hQ.add (PosSemidef.one.kronecker hZ.psd)).nonneg)
  have : Nonempty (Fin k) := ⟨⟨0, lt_of_lt_of_le (by positivity) many⟩⟩
  obtain ⟨j, -, least⟩ : ∃ j ∈ univ, quad Y (tensorOfTwo a (W.col j)) ≤ (1 / tt h * norm₂ a) ^ 2 := by
    refine exists_le_of_sum_le univ_nonempty ?_
    calc ∑ j, quad Y (tensorOfTwo a (W.col j)) ≤ bst f h * (a ⬝ᵥ a) := (sum_quad_tensorOfTwo_le psd a orth).trans ha
      _ = d₂ f h * (1 / tt h * norm₂ a) ^ 2 := by
          rw [bst_eq, ← norm₂_sq]
          ring
      _ ≤ k * (1 / tt h * norm₂ a) ^ 2 := by gcongr
      _ = _ := by simp
  set z := W.col j
  have unit : z ⬝ᵥ z = 1 := by simpa [z, mul_apply, dotProduct] using congrFun₂ orth j j
  have near : norm₂ ((1 - Y) *ᵥ tensorOfTwo u z) ≤ 1 / tt h := norm₂_sub_posPart_le hQ.isSymm hZ.psd.isSymm le_one
    (by positivity) hu unit (hv z (small j).1 (norm₂_eq_one.2 unit)) (small j).2
  have image : norm₂ (Y *ᵥ tensorOfTwo a z) ≤ 1 / tt h * norm₂ a :=
    norm₂_le_of_sq (mul_nonneg (by positivity) (norm_nonneg _)) ((psd.mulVec_sq_le le_one _).trans least)
  calc a ⬝ᵥ u = (Y *ᵥ tensorOfTwo a z) ⬝ᵥ tensorOfTwo u z + tensorOfTwo a z ⬝ᵥ (1 - Y) *ᵥ tensorOfTwo u z := by
        rw [sub_mulVec, dotProduct_sub, one_mulVec, tensorOfTwo_dotProduct, unit, dotProduct_mulVec, ← mulVec_transpose,
          psd.isSymm.eq]
        ring
    _ ≤ norm₂ (Y *ᵥ tensorOfTwo a z) * norm₂ (tensorOfTwo u z) + norm₂ (tensorOfTwo a z) *
      norm₂ ((1 - Y) *ᵥ tensorOfTwo u z) :=
        add_le_add ((le_abs_self _).trans (abs_dot_le ..)) ((le_abs_self _).trans (abs_dot_le ..))
    _ ≤ 1 / tt h * norm₂ a * 1 + norm₂ a * (1 / tt h) := by
        rw [norm₂_tensorOfTwo u unit, norm₂_tensorOfTwo a unit, norm₂_eq_one.2 hu]
        gcongr
    _ = 2 / tt h * norm₂ a := by ring

/-- PAPER. P04 Lemma 7.5, part (b). -/
theorem lo_short (hd : Dims n f h) {Q : Op n f ℝ} (hQ : Q.PosSemidef) {Z} (hZ : Dual h Q Z) {u : Fin n → ℝ}
    (hu : norm₂ u = 1) (𝓕 : Submodule ℝ (Fin f → ℝ)) (h𝓕 : d₁ f h ≤ Module.finrank ℝ 𝓕)
    (hv : ∀ z ∈ 𝓕, frob (vecMulVec u z) = 1 → quad Q (vec (vecMulVec u z)) ≤ 1 / (2 * tt h ^ 2)) :
    bst f h ≤ ‖ups Q Z‖ ∧ norm₂ (stretch h Q Z *ᵥ u) ^ 2 ≤ 1 + 12 / tt h ^ 2 := by
  replace hv (z) (hz : z ∈ 𝓕) (unit : norm₂ z = 1) := hv z hz (by rw [frob_vecMulVec, hu, unit, mul_one])
  have unit : u ⬝ᵥ u = 1 := norm₂_eq_one.1 hu
  have bst_pos : (0 : ℝ) < bst f h := hd.bst_pos
  obtain ⟨O, d, eigen⟩ := (posSemidef_ups Q Z).isSymm.exists_spectral
  set c := Oᵀ *ᵥ u with hc
  let low : Fin n → ℝ := fun i => if d i < bst f h then c i else 0
  have total : ∑ i, c i ^ 2 = 1 := (eigen.dot u).symm.trans unit
  have component : ∑ i, low i ^ 2 ≤ (2 / tt h) ^ 2 := by
    have norm_sq : norm₂ (O *ᵥ low) ^ 2 = ∑ i, low i ^ 2 := by
      rw [norm₂_sq, eigen.dot, mulVec_mulVec, eigen.left, one_mulVec]
    have dot_eq : (O *ᵥ low) ⬝ᵥ u = ∑ i, low i ^ 2 := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← hc]
      exact sum_congr rfl fun i _ => by grind
    have in_span : quad (ups Q Z) (O *ᵥ low) ≤ bst f h * ((O *ᵥ low) ⬝ᵥ (O *ᵥ low)) := by
      rw [eigen.quad_eq, eigen.dot, mulVec_mulVec, eigen.left, one_mulVec, mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases lt : d i < bst f h
      · gcongr
      · simp [low, lt]
    have dot_le := hZ.dot_le hd hQ unit 𝓕 h𝓕 hv in_span
    rw [dot_eq, ← norm_sq] at dot_le
    nlinarith [sq_nonneg (norm₂ (O *ᵥ low) - 2 / tt h)]
  constructor
  · by_contra! lt
    have all : low = c := funext fun i => ite_eq_left (((le_abs_self _).trans (eigen.abs_le i)).trans_lt lt)
    have two_lt : (2 : ℝ) < tt h := tt_eq.symm ▸ by num [hd.eight]
    rw [all, total] at component
    exact component.not_gt (pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).2 two_lt) two_ne_zero)
  have each (i) : (1 + max (1 - (bst f h : ℝ)⁻¹ * d i) 0) ^ 2 * c i ^ 2 ≤ c i ^ 2 + 3 * low i ^ 2 := by
    by_cases lt : d i < bst f h
    · have nonneg : 0 ≤ d i := eigen.posSemidef_iff.1 (posSemidef_ups Q Z) i
      calc _ ≤ (1 + 1) ^ 2 * c i ^ 2 := by
            gcongr
            exact max_le (sub_le_self _ (by positivity)) zero_le_one
        _ = _ := by simp only [low, ite_eq_left lt]; ring
    · rw [max_eq_right (sub_nonpos.2 ((one_le_inv_mul₀ bst_pos).2 (not_lt.1 lt)))]
      simp [sq_nonneg]
  calc norm₂ (stretch h Q Z *ᵥ u) ^ 2 ≤ ∑ i, (c i ^ 2 + 3 * low i ^ 2) := by
        rw [norm₂_sq, (spectral_stretch eigen).dot_mulVec]
        exact sum_le_sum fun i _ => each i
    _ ≤ 1 + 3 * (2 / tt h) ^ 2 := by rw [sum_add_distrib, ← mul_sum, total]; gcongr
    _ = 1 + 12 / tt h ^ 2 := by ring

/-- Lemma 7.5 for `P̂` (Appendix A.3, the case (Dual)). -/
theorem DualStep.restart (hd : Dims n f h) {Q : Op n f ℝ} (hQ : Q.PosSemidef) {Z} (hZ : Dual h Q Z) {c ς : ℝ}
    (hc : 1 / 2 < c) {P'} (hP : DualStep c ς h Q Z (some P')) :
    1 ≤ P' ∧ Expands P' (above (ups Q Z) (bst f h / 2)) ∧ 1 ≤ Module.finrank ℝ (above (ups Q Z) (bst f h / 2)) ∧
      ∀ u, norm₂ (P' *ᵥ u) ≤ (1 + ς) * norm₂ (stretch h Q Z *ᵥ u) := by
  obtain ⟨norm_ge, -, le, near⟩ := hP
  obtain ⟨-, -, one_le, -⟩ := lo_dim hd hQ hZ
  refine ⟨one_le.trans le, expands_of_le hd le, ?_, fun u => ?_⟩
  · have half_lt : (bst f h / 2 : ℝ) < ‖ups Q Z‖ := by nlinarith [hd.bst_pos]
    obtain ⟨O, d, eigen⟩ := (posSemidef_ups Q Z).isSymm.exists_spectral
    obtain ⟨i, large⟩ : ∃ i, (bst f h / 2 : ℝ) < |d i| := by
      simpa using mt (eigen.norm_le_iff (half_pos hd.bst_pos).le).2 half_lt.not_ge
    rw [abs_of_nonneg (eigen.posSemidef_iff.1 (posSemidef_ups Q Z) i)] at large
    refine Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2
      ⟨_, Submodule.subset_span ⟨_, large, eigen.mulVec_col i⟩, fun zero => ?_⟩)
    simpa [zero] using col_dotProduct_self eigen.left i
  · have expand : norm₂ u ≤ norm₂ (stretch h Q Z *ᵥ u) := by
      simpa using le_norm₂_mulVec (c := 1) (by simpa [quad_one] using quad_mono one_le u)
    calc norm₂ (P' *ᵥ u) ≤ norm₂ (stretch h Q Z *ᵥ u) + norm₂ ((P' - stretch h Q Z) *ᵥ u) := by
          simpa [sub_mulVec] using norm₂_add_le (stretch h Q Z *ᵥ u) ((P' - stretch h Q Z) *ᵥ u)
      _ ≤ norm₂ (stretch h Q Z *ᵥ u) + ς * norm₂ (stretch h Q Z *ᵥ u) := by
          gcongr
          exact (norm₂_mulVec_le ..).trans (mul_le_mul near expand (norm_nonneg _) ((norm_nonneg _).trans near))
      _ = _ := by ring

end QL.P04

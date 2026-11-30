/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Machine.Steps
import QL.Algo.Lattice.Rat.Chol
import QL.P04.Machine.Rational
import QL.Poly.Tactic.Reuse.Keep
import QL.Analysis.Matrix.Functions

/-! # Paper 4, Appendix A.3: the dichotomy, by the projected subgradient method with rounding -/

public section

namespace QL.P04

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n f h ν : ℕ} {K : ℝ}

/-! ## The number of iterations -/

open Real in
/-- PAPER. P04 Appendix A.3, dichotomy: `j'` is the least integer `≥ 1` such that `l = f j'²` is at least four times the
lower bound for `l` in the proof of Proposition 7.3. -/
theorem isLeast_dichJ (hd : Dims n f h) :
    IsLeast {j : ℕ | 1 ≤ j ∧ 4 * (8 * n ^ 2 * √f / Ψ f h) ^ 2 ≤ f * j ^ 2} (dichJ n f h) := by
  have f_pos : (0 : ℝ) < f := mod_cast hd.one_le
  have n_pos : (0 : ℝ) < n := mod_cast hd.one_le.trans hd.le
  have bound : 4 * (8 * n ^ 2 * √f / Ψ f h) ^ 2 = f * (16 * n ^ 2 / Ψ f h) ^ 2 := by
    simp only [div_pow, mul_pow, sq_sqrt f_pos.le]
    ring
  have large (j : ℕ) : 4 * (8 * n ^ 2 * √f / Ψ f h) ^ 2 ≤ f * j ^ 2 ↔ dichJ n f h ≤ j := by
    rw [bound, mul_le_mul_iff_right₀ f_pos, sq_le_sq₀ (by positivity) j.cast_nonneg, dichJ, Nat.ceil_le,
      ← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  refine ⟨⟨Nat.ceil_pos.2 ?_, (large _).2 le_rfl⟩, fun j hj => (large j).1 hj.2⟩
  exact_mod_cast (by positivity : (0 : ℝ) < 16 * n ^ 2 / Ψ f h)

open Real in
/-- For `l = f j'²`, the bound `2 n² √f/√l` in the proof of Proposition 7.3 is `2 n²/j' ≤ Ψ/8`. -/
theorem regret_dichJ (hd : Dims n f h) :
    2 * n ^ 2 * √f / √(f * dichJ n f h ^ 2 : ℕ) = (2 * n ^ 2 / dichJ n f h : ℝ) ∧
      (2 * n ^ 2 / dichJ n f h : ℝ) ≤ 1 / 8 * Ψ f h := by
  obtain ⟨one_le, large⟩ := (isLeast_dichJ hd).1
  have f_pos : (0 : ℝ) < f := mod_cast hd.one_le
  have n_pos : (0 : ℝ) < n := mod_cast hd.one_le.trans hd.le
  have Ψ_pos := hd.Ψ_pos
  have same : 2 * n ^ 2 * √f / √(f * dichJ n f h ^ 2 : ℕ) = (2 * n ^ 2 / dichJ n f h : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, sqrt_mul f_pos.le, sqrt_sq (Nat.cast_nonneg _)]
    field
  refine ⟨same, same ▸ ?_⟩
  calc _ ≤ 2 * n ^ 2 * √f / (2 * (8 * n ^ 2 * √f / Ψ f h)) := by
        gcongr
        exact le_sqrt_of_sq_le (by push_cast; linarith)
    _ = _ := by field

/-! ## The point of `𝒵` that is closest to an operator -/

/-- The divisor `max {1, w/(2n)}` for an approximation `ρ` of `w` from below. -/
private theorem divisor_near (hn : 1 ≤ n) {w ρ δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (upper : ρ ≤ w)
    (lower : (1 - δ / 2) * w ≤ ρ) (hw : 0 ≤ w) : (max 1 (ρ / (2 * n)))⁻¹ * w ≤ 4 * n ∧
      |(max 1 (ρ / (2 * n)))⁻¹ - (max 1 (w / (2 * n)))⁻¹| * w ≤ 2 * n * δ := by
  obtain ⟨δ_nonneg, δ_le⟩ := hδ
  have approx_le : max 1 (ρ / (2 * n)) ≤ max 1 (w / (2 * n)) := by gcongr
  have le_approx : (1 - δ / 2) * max 1 (w / (2 * n)) ≤ max 1 (ρ / (2 * n)) := by
    rw [mul_max_of_nonneg _ _ (by linarith), ← mul_div_assoc]
    gcongr
    linarith
  have w_le : w ≤ 2 * n * max 1 (w / (2 * n)) := (div_le_iff₀' (by positivity)).1 (le_max_right _ _)
  have approx_pos : 0 < max 1 (ρ / (2 * n)) := by positivity
  generalize max 1 (ρ / (2 * n)) = m' at *
  generalize max 1 (w / (2 * n)) = m at *
  have m_pos : 0 < m := approx_pos.trans_le approx_le
  have scaled : m'⁻¹ * w ≤ 4 * n := by
    rw [inv_mul_le_iff₀ approx_pos]
    nlinarith [mul_le_mul_of_nonneg_right δ_le m_pos.le]
  have relative : (m - m') / m ≤ δ / 2 := (div_le_iff₀ m_pos).2 (by linarith)
  refine ⟨scaled, ?_⟩
  calc |m'⁻¹ - m⁻¹| * w = (m - m') / m * (m'⁻¹ * w) := by
        rw [abs_of_nonneg (sub_nonneg.2 (inv_anti₀ approx_pos approx_le))]
        field
    _ ≤ δ / 2 * (4 * n) := by gcongr
    _ = 2 * n * δ := by ring

/-- The scaled positive part is close to the point of `𝒵` that is closest to it. -/
private theorem scaled_near (hn : 1 ≤ n) {W : Matrix (Fin f) (Fin f) ℚ} (hW : (re W).PosSemidef) :
    let A := re ((max 1 (sqrtBelow (ν + 1) (frobIp W W) / (2 * n)))⁻¹ • W)
    A.PosSemidef ∧ frob A ≤ 4 * n ∧ frob (A - projZ n (re W)) ≤ 2 * n * (1 / 2 ^ ν) := by
  obtain ⟨root_nonneg, lower, upper⟩ := sqrtBelow_cast (K := ℝ) (ν + 1) (x := frobIp W W)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [cast_frobIp] at lower upper
  rw [pow_succ, ← div_div] at lower
  have unit : (1 / 2 ^ ν : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, by logs⟩
  have root_ge : (1 - 1 / 2 ^ ν / 2) * frob (re W) ≤ (sqrtBelow (ν + 1) (frobIp W W) : ℝ) := by
    refine le_of_sq_le_sq (le_trans ?_ lower) root_nonneg
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [unit.1, unit.2]) (sq_nonneg _)
  obtain ⟨scaled, near⟩ := divisor_near hn unit (le_of_sq_le_sq upper (norm_nonneg _)) root_ge (norm_nonneg _)
  simp only [re_smul, projZ, (CFC.posPart_eq_self _).2 hW.nonneg]
  rw [← sub_smul, frob_smul, frob_smul]
  push_cast
  exact ⟨hW.smul (by positivity), by rwa [abs_of_pos (by positivity)], near⟩

private theorem closest_near (hn : 1 ≤ n) (hf : f ≤ n) {W : Matrix (Fin f) (Fin f) ℚ} (hW : (re W).PosSemidef) :
    (re (closest n ν W)).PosSemidef ∧ frob (re (closest n ν W) - projZ n (re W)) ≤ 4 * n ^ 2 * (1 / 2 ^ ν) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have unit : (0 : ℝ) < 1 / 2 ^ ν := by positivity
  obtain ⟨psd, -, scaled⟩ := scaled_near (ν := ν) hn hW
  rw [closest]
  generalize (max 1 (sqrtBelow (ν + 1) (frobIp W W) / (2 * n)))⁻¹ • W = A at *
  have rounded := frob_roundMat_sub ν A
  have symm := isSymm_re.2 (isSymm_roundMat ν (symm_of_psd psd))
  have shift : ((f / 2 ^ ν : ℚ) : ℝ) = f * (1 / 2 ^ ν) := by push_cast; ring
  rw [re_add, re_smul, re_one, shift]
  rw [Fintype.card_fin] at rounded
  generalize (1 / 2 ^ ν : ℝ) = δ at *
  have shift_pos := mul_nonneg f.cast_nonneg unit.le
  constructor
  · convert (psd_add (symm.sub psd.isSymm) (c := f * δ) (by linarith)).add psd using 1
    abel
  · rw [add_sub_right_comm]
    refine (frob_add_le _ _).trans ((add_le_add ((frob_sub_le_add _ _ _).trans (add_le_add rounded scaled))
      ((frob_smul _ _).trans_le (mul_le_mul (abs_of_nonneg shift_pos).le frob_one (norm_nonneg _) shift_pos))).trans ?_)
    rw [Fintype.card_fin]
    logs

private theorem closest_spec (hn : 1 ≤ n) (hf : f ≤ n) {Y : Matrix (Fin f) (Fin f) ℚ} {E : Eigen (Fin f)}
    (hE : Diagonalizes ν Y E) : (re (closest n ν E.pos)).PosSemidef ∧ frob (re (closest n ν E.pos)) ≤ 6 * n ^ 2 ∧
      ∀ Z : Matrix (Fin f) (Fin f) ℝ, Z.PosSemidef → frob Z ≤ 2 * n →
        frob (re (closest n ν E.pos) - Z) ^ 2 ≤ frob (re Y - Z) ^ 2 + 56 * n ^ 4 * (1 / 2 ^ (ν / 4)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨psd, part⟩ := hE.pos
  obtain ⟨psd', close⟩ := closest_near (ν := ν) hn hf psd
  obtain ⟨-, inside, nearest⟩ := projZ_spec hn psd.isSymm
  replace close := close.trans (show _ ≤ 4 * n ^ 2 * (1 / 2 ^ (ν / 4) : ℝ) by logs)
  have le_one : (1 / 2 ^ (ν / 4) : ℝ) ≤ 1 := by logs
  have unit : (0 : ℝ) < 1 / 2 ^ (ν / 4) := by positivity
  generalize (1 / 2 ^ (ν / 4) : ℝ) = η at *
  refine ⟨psd', ?_, fun Z hZ hZ' => ?_⟩
  · have triangle := frob_sub_le_add (re (closest n ν E.pos)) (projZ n (re E.pos)) 0
    rw [sub_zero, sub_zero] at triangle
    nlinarith [mul_le_mul_of_nonneg_left le_one (sq_nonneg (n : ℝ))]
  have lipschitz := frob_posPart_sub_le (isSymm_re.2 hE.symm) hZ.isSymm
  rw [(CFC.posPart_eq_self _).2 hZ.nonneg] at lipschitz
  have exact_le := (nearest Z hZ hZ').trans ((frob_sub_le_add _ _ _).trans (add_le_add part lipschitz))
  have diameter : frob (projZ n (re E.pos) - Z) ≤ 4 * n := by linarith [frob_sub_le (projZ n (re E.pos)) Z]
  have sq_le := pow_le_pow_left₀ (norm_nonneg _) ((frob_sub_le_add _ _ Z).trans (add_le_add_left close _)) 2
  have a_pos : 0 ≤ frob (projZ n (re E.pos) - Z) := norm_nonneg _
  generalize frob (projZ n (re E.pos) - Z) = a at *
  generalize frob (re Y - Z) = b at *
  have exact_sq : a ^ 2 ≤ b ^ 2 + 2 * η * a := by
    rcases le_total a η with c | c
    · nlinarith
    · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 c) (show a - η ≤ b by linarith) 2]
  have linear : η * a ≤ η * (4 * n ^ 4) := by logs
  have mixed : n ^ 2 * η * a ≤ η * (4 * n ^ 4) := by logs
  have square : n ^ 4 * η * η ≤ n ^ 4 * η := mul_le_of_le_one_right (by positivity) le_one
  nlinarith

private theorem onGrid_closest (n : ℕ) (W : Matrix (Fin f) (Fin f) ℚ) : MDen (2 ^ ν) (closest n ν W) :=
  (onGrid_roundMat ν _).add ((MDen.smul (.grid ⟨f, by simp⟩) .one).congr (mul_one _))

/-! ## The iterations -/

/-- An iteration that does not return `Z`, with the operator `P` and the next point `Z'`. -/
private structure Round (h ν : ℕ) (Q : Op n f ℝ) (Z : Matrix (Fin f) (Fin f) ℝ) (P : Op n f ℝ)
    (Z' : Matrix (Fin f) (Fin f) ℝ) : Prop where
  symm : Z.IsSymm
  mem : P.PosSemidef ∧ P ≤ 1
  trace_le : (slack Q Z)⁺.trace - Ψ f h / 4 ≤ (slack Q Z * P).trace
  not_dual : 0.98 * Ψ f h ≤ f * Z.trace + (slack Q Z)⁺.trace
  next : ∀ Y : Matrix (Fin f) (Fin f) ℝ, Y.PosSemidef → frob Y ≤ 2 * n → frob (Z' - Y) ^ 2 ≤
    frob (Z - (2 / (f * dichJ n f h) : ℝ) • ((f : ℝ) • 1 - tr₁ P) - Y) ^ 2 + 56 * n ^ 4 * (1 / 2 ^ (ν / 4))

/-- After `i` iterations: the point `Z_(i+1)` and the sum `P_1 + ⋯ + P_i`. -/
private structure Iterated (h ν : ℕ) (Q : Op n f ℚ) (i : ℕ) (p : Matrix (Fin f) (Fin f) ℚ × Op n f ℚ) : Prop where
  psd : (re p.1).PosSemidef
  norm : frob (re p.1) ≤ 6 * n ^ 2
  grid : MDen (2 ^ ν) p.1 ∧ MDen (2 ^ (5 * ν)) p.2
  past : ∃ (Z : ℕ → Matrix (Fin f) (Fin f) ℝ) (P : ℕ → Op n f ℝ), Z 0 = 0 ∧ Z i = re p.1 ∧
    ∑ j ∈ Finset.range i, P j = re p.2 ∧ ∀ j < i, Round h ν (re Q) (Z j) (P j) (Z (j + 1))

variable {Q : Op n f ℚ} {i : ℕ} {p : Matrix (Fin f) (Fin f) ℚ × Op n f ℚ}

private theorem iterated_start : Iterated h ν Q 0 (0, 0) :=
  ⟨re_zero (𝕜 := ℚ) (ι := Fin f) (κ := Fin f) ▸ .zero, by simp [re_zero],
    ⟨fun _ _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩, 0, 0, rfl, re_zero.symm, re_zero.symm, nofun⟩

private theorem Iterated.frob_le (hp : Iterated h ν Q i p) (hQ : Fit h ν K Q) : frob (re p.1) ≤ K ^ 3 := by
  powers hQ.prec [hp.norm]

namespace Fit

variable (hQ : Fit h ν K Q)
include hQ

private theorem dichJ_mem : 1 ≤ dichJ n f h ∧ (dichJ n f h : ℝ) ≤ K ^ 7 := by
  refine ⟨(isLeast_dichJ hQ.dims).1.1, ?_⟩
  rw [dichJ, ← Rat.natCeil_cast (K := ℝ)]
  push_cast
  powers hQ.prec [(hQ.prec.Ψ_mem hQ.dims).1, hQ.dims.Ψ_pos, hQ.dims.one_le, hQ.dims.le]

/-- The error of the approximation of `f tr Z_i + tr((Y_i)₊)` is at most `0.01 Ψ`. -/
private theorem test {Z : Matrix (Fin f) (Fin f) ℚ} {E : Eigen (Fin n × Fin f)} (hE : Diagonalizes ν (slack Q Z) E) :
    |((f * Z.trace + E.pos.trace : ℚ) : ℝ) - (f * (re Z).trace + (slack (re Q) (re Z))⁺.trace)| ≤ 0.01 * Ψ f h := by
  have small : Fintype.card (Fin n × Fin f) * (1 / 2 ^ (ν / 4)) ≤ 0.01 * (Ψ f h : ℝ) := by
    powers hQ.prec [hQ.prec.card_le hQ.dims, (hQ.prec.Ψ_mem hQ.dims).1, hQ.dims.Ψ_pos]
  have near := (abs_trace_le _).trans (mul_le_mul_of_nonneg_left hE.pos.2 (Nat.cast_nonneg _))
  rw [trace_sub, re_slack] at near
  push_cast [cast_trace]
  rw [add_sub_add_left_eq_sub]
  exact near.trans small

private theorem fits_next {Z : Matrix (Fin f) (Fin f) ℚ} (symm : Z.IsSymm) (hZ : frob (re Z) ≤ K ^ 3) {P : Op n f ℚ}
    (hP : (re P).PosSemidef ∧ re P ≤ 1) : let Y := Z - (2 / (f * dichJ n f h) : ℚ) • ((f : ℚ) • 1 - tr₁ P)
    Y.IsSymm ∧ Fits ν Y := by
  refine ⟨symm.sub (((isSymm_one.smul _).sub (isSymm_tr₁ (symm_of_psd hP.1))).smul _),
    hQ.prec.fits 1 4 (by rw [Fintype.card_fin]; powers hQ.prec [hQ.dims.le]) ?_⟩
  have grad : frob ((f : ℝ) • 1 - tr₁ (re P)) ≤ K ^ 2 := by
    refine le_of_sq_le_sq ((frob_grad_sq_le hQ.dims.le hP.1 hP.2).trans ?_) (sq_nonneg K)
    powers hQ.prec [hQ.dims.le]
  rw [re_sub, re_smul, re_sub, re_smul, re_one, re_tr₁]
  push_cast
  grw [frob_sub_le, frob_smul, hZ, grad]
  obtain ⟨j_pos, -⟩ := hQ.dichJ_mem
  powers hQ.prec [hQ.dims.one_le]

end Fit

private theorem onGrid_proj {ι : Type} [Fintype ι] [DecidableEq ι] {E : Eigen ι} (hE : MDen (2 ^ (2 * ν)) E.1) :
    MDen (2 ^ (5 * ν)) (E.proj ν) := by
  refine ((hE.mul (.diagonal (D := 2 ^ ν) fun c => ?_)).mul hE.transpose).congr (by ring)
  dsimp only
  split
  exacts [Den.one.sub (.grid ⟨3, by simp⟩), .zero]

private theorem Iterated.next (hp : Iterated h ν Q i p) (hQ : Fit h ν K Q) {E : Eigen (Fin n × Fin f)}
    (hE : Diagonalizes ν (slack Q p.1) E) (failed : ¬f * p.1.trace + E.pos.trace ≤ 99 / 100 * Ψ f h)
    {E' : Eigen (Fin f)}
    (hE' : Diagonalizes ν (p.1 - (2 / (f * dichJ n f h) : ℚ) • ((f : ℚ) • 1 - tr₁ (E.proj ν))) E') :
    Iterated h ν Q (i + 1) (closest n ν E'.pos, p.2 + E.proj ν) := by
  obtain ⟨psd, norm, next⟩ := closest_spec (hQ.dims.one_le.trans hQ.dims.le) hQ.dims.le hE'
  obtain ⟨Z, P, start, now, sum, rounds⟩ := hp.past
  have round : Round h ν (re Q) (re p.1) (re (E.proj ν)) (re (closest n ν E'.pos)) := by
    refine ⟨hp.psd.isSymm, hE.proj_mem, ?_, ?_, fun Y hY hY' => ?_⟩
    · have small : 1 / 2 ^ (ν / 4) ≤ (Ψ f h : ℝ) / 4 := by powers hQ.prec [(hQ.prec.Ψ_mem hQ.dims).1, hQ.dims.Ψ_pos]
      linarith [re_slack Q p.1 ▸ hE.trace_proj]
    · have large := Rat.cast_lt (K := ℝ).2 (not_le.1 failed)
      rw [Rat.cast_mul (99 / 100), Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at large
      linarith [(abs_le.1 (hQ.test hE)).2]
    · simpa only [re_sub, re_smul, re_one, re_tr₁, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        using next Y hY hY'
  refine ⟨psd, norm, ⟨onGrid_closest n _, hp.grid.2.add (onGrid_proj hE.grid)⟩,
    Function.update Z (i + 1) (re (closest n ν E'.pos)), Function.update P i (re (E.proj ν)), by simpa using start,
    by simp, ?_, fun j hj => ?_⟩
  · rw [Finset.sum_range_succ, Function.update_self, re_add, ← sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_range.1 hj).ne ..)
  · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | lt
    · simpa [now] using round
    · simpa [lt.ne, hj.ne] using rounds j lt

/-- As `0.98 - 1/4 - 1/8 - 0.01 > 1/2`, the mean of the operators `P_i` satisfies (Primal). -/
private theorem Iterated.primal (hp : Iterated h ν Q (f * dichJ n f h ^ 2) p) (hQ : Fit h ν K Q) :
    Primal h (re Q) (re (((f * dichJ n f h ^ 2 : ℕ) : ℚ)⁻¹ • p.2)) := by
  obtain ⟨Z, P, start, -, sum, rounds⟩ := hp.past
  obtain ⟨j_pos, j_hi⟩ := hQ.dichJ_mem
  have Ψ_pos := hQ.dims.Ψ_pos
  have f_pos := hQ.dims.one_le
  have exact := (regret_dichJ hQ.dims).2
  have rounding : 14 * n ^ 4 * (f * dichJ n f h) * (1 / 2 ^ (ν / 4)) ≤ 0.01 * (Ψ f h : ℝ) := by
    powers hQ.prec [(hQ.prec.Ψ_mem hQ.dims).1, hQ.dims.le]
  have margin : (1 / 2 : ℝ) < 0.98 - 1 / 4 - (1 / 8 + 0.01) := by norm_num
  rw [re_smul, ← sum, Finset.sum_range, Rat.cast_inv, Rat.cast_natCast]
  refine primal_of_regret hQ.dims hQ.psd (Nat.mul_pos hQ.dims.one_le (pow_pos j_pos 2)) (P ·) (Z ·)
    (fun j => (rounds j j.2).mem) margin.le (fun j => (rounds j j.2).trace_le)
    (fun j => (rounds j j.2).not_dual) fun Y hY hY' => ?_
  have regret := regret_le hQ.dims.le start (fun j hj => (rounds j hj).symm) (fun j hj => (rounds j hj).mem) hY.isSymm
    fun j hj => (rounds j hj).next Y hY hY'
  grw [Finset.sum_range, hY'] at regret
  replace regret := (le_div_iff₀' (by positivity)).2 ((le_add_of_nonneg_left (sq_nonneg _)).trans regret)
  calc _ ≤ _ := mul_le_mul_of_nonneg_left regret (by positivity)
    _ = 2 * n ^ 2 / dichJ n f h + 14 * n ^ 4 * (f * dichJ n f h) * (1 / 2 ^ (ν / 4) : ℝ) := by
        push_cast
        field_simp
        ring
    _ ≤ _ := by linarith

/-! ## The text -/

section
variable {S : Interface} {ans : AllowedAnswers S}

private theorem Iterated.diagonalize (hp : Iterated h ν Q i p) (hQ : Fit h ν K Q) :
    (slack Q p.1).IsSymm ∧ Fits ν (slack Q p.1) :=
  ⟨isSymm_slack (symm_of_psd hQ.psd) (symm_of_psd hp.psd), hQ.fits_slack (hp.frob_le hQ)⟩

private theorem dichRound_sure (hQ : Fit h ν K Q) (hp : Iterated h ν Q i p) :
    (dichRound h ν Q p).Sure ans (Sum.elim (Iterated h ν Q (i + 1)) fun Z =>
      Dual h (re Q) (re Z) ∧ ∃ j P, Iterated h ν Q j (Z, P)) := by
  refine .bind' (.step ?_)
  refine .bind (diagonalize_sure (hp.diagonalize hQ).1 (hp.diagonalize hQ).2) fun Y hY =>
    .bind' (.step ?_)
  refine .ite (fun passed => .pure ⟨⟨hp.psd, ?_⟩, i, p.2, hp⟩) fun failed => .bind' (.step ?_)
  · have small := Rat.cast_le (K := ℝ).2 passed
    rw [Rat.cast_mul (99 / 100), Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at small
    linarith [(abs_le.1 (hQ.test hY)).1]
  obtain ⟨symm, fits⟩ := hQ.fits_next (symm_of_psd hp.psd) (hp.frob_le hQ) hY.proj_mem
  exact .bind (diagonalize_sure symm fits) fun _ next => .step_bind (.pure (hp.next hQ hY failed next))

theorem dichotomy_sure (hQ : Fit h ν K Q) : (dichotomy h ν Q).Sure ans
    (Sum.elim (fun Z => Dual h (re Q) (re Z)) fun S => Primal h (re Q) (re S)) := by
  refine .bind (.forEachUntil (fun u => Iterated h ν Q u.length) iterated_start
    fun _ _ _ _ _ hp => by simpa using dichRound_sure hQ hp) ?_
  rintro (p | Z) last
  · exact .bind' (.step (.pure (Iterated.primal (by simpa using last) hQ)))
  · exact .pure last.1

end

/-- The entries of `Z_(i+1)` are at most `2^(6 n²)`, those of `P_1 + ⋯ + P_i` at most `2^i`, in absolute value. -/
private theorem Iterated.abs_le (hp : Iterated h ν Q i p) :
    (∀ a b, |p.1 a b| ≤ 2 ^ (6 * n ^ 2)) ∧ ∀ a b, |p.2 a b| ≤ 2 ^ i := by
  obtain ⟨Z, P, -, -, sum, rounds⟩ := hp.past
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have real : |(p.1 a b : ℝ)| ≤ 2 ^ (6 * n ^ 2) :=
      ((abs_le_frob (re p.1) a b).trans hp.norm).trans (mod_cast Nat.lt_two_pow_self.le)
    exact_mod_cast real
  · have entry (j) (hj : j ∈ Finset.range i) : |P j a b| ≤ 1 := (abs_le_l2_opNorm _ a b).trans
      (((rounds j (Finset.mem_range.1 hj)).mem.1.norm_le_iff zero_le_one).2
        ((rounds j (Finset.mem_range.1 hj)).mem.2.trans_eq (one_smul ..).symm))
    have total := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ entry)
    rw [← Matrix.sum_apply, sum, re_apply, Finset.card_range, nsmul_one] at total
    exact_mod_cast total.trans (show _ ≤ (2 : ℝ) ^ i by exact_mod_cast Nat.lt_two_pow_self.le)

variable {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {ν f n h : Γ.ι → ℕ} {K : Γ.ι → ℝ} {Q : ∀ i, Op (n i) (f i) ℚ}

section
variable (hn : PolyU Γ n) (hf : PolyU Γ f) (hν : PolyU Γ ν)
  {p : ∀ i, Matrix (Fin (f i)) (Fin (f i)) ℚ × Op (n i) (f i) ℚ} (hp : Poly Γ p)
  (hj : Poly Γ fun i => dichJ (n i) (f i) (h i)) (fit : ∀ i, Fit (h i) (ν i) (K i) (Q i))
include hn hf hν hp hj fit

/-- The end of an iteration, from `P_i` on. -/
private theorem feas_advance (inv : ∀ i, ∃ j, Iterated (h i) (ν i) (Q i) j (p i)) {P : ∀ i, Op (n i) (f i) ℚ}
    (hP : Poly Γ P) (mem : ∀ i, (re (P i)).PosSemidef ∧ re (P i) ≤ 1) : Feas Γ ans fun i =>
      (diagonalize (ν i) ((p i).1 - (2 / (f i * dichJ (n i) (f i) (h i)) : ℚ) • ((f i : ℚ) • 1 - tr₁ (P i)))).bind
        fun next => (Alg.step [9, 3, 5, 1] next.pos).bind fun W =>
          .pure (Sum.inl (closest (n i) (ν i) W, (p i).2 + P i) : _ ⊕ Matrix (Fin (f i)) (Fin (f i)) ℚ) := by
  have next (i) := (inv i).elim fun _ hp => (fit i).fits_next (symm_of_psd hp.psd) (hp.frob_le (fit i)) (mem i)
  refine .bind (feas_diagonalize (.fin hf) hν (by poly [tr₁]) (fun i => (next i).1) fun i => (next i).2) ?_
  poly [closest, frobIp, vec]

private theorem feas_dichRound (inv : ∀ i, ∃ j, Iterated (h i) (ν i) (Q i) j (p i)) (hQ : Poly Γ Q)
    (hΨ : Poly Γ fun i => Ψ (f i) (h i)) : Feas Γ ans fun i => dichRound (h i) (ν i) (Q i) (p i) := by
  have fits (i) := (inv i).elim fun _ hp => hp.diagonalize (fit i)
  keep hp
  refine .bind (feas_diagonalize ((PolyEnum.fin hn).prod (.fin hf)) hν (slack.poly hQ hp.fst hn)
    (fun i => (fits i).1) fun i => (fits i).2) ?_
  enter Y hY diagonalized
  have mem (i) := (diagonalize_sure (fits i).1 (fits i).2 _ (diagonalized i)).proj_mem
  keep value := by poly
  refine .ite (by poly) (by poly) (.step_share (poly_proj hν.weakenSub hY.weakenSub) fun hP => ?_)
  exact feas_advance hn.weaken⁺ hf.weaken⁺ hν.weaken⁺ hp.weaken⁺ hj.weaken⁺ (fun _ => fit _) (fun _ => inv _) hP
    fun _ => mem _

end

theorem feas_dichotomy (hn : PolyU Γ n) (hf : PolyU Γ f) (hh : PolyU Γ h) (hν : PolyU Γ ν) (hQ : Poly Γ Q)
    (fit : ∀ i, Fit (h i) (ν i) (K i) (Q i)) : Feas Γ ans fun i => dichotomy (h i) (ν i) (Q i) := by
  have hΨ := Ψ.poly hf.toPoly hh.toPoly
  have hj : Poly Γ fun i => dichJ (n i) (f i) (h i) := by poly [dichJ]
  have short : PolyU Γ fun i => dichJ (n i) (f i) (h i) := by
    refine .of_le hj (n := fun i => 16 * n i ^ 2 * (51200 * h i ^ 3)) (by poly) fun i => Nat.ceil_le.2 ?_
    have h_pos : (0 : ℚ) < h i := by have := (fit i).dims.eight; positivity
    have one_le : (1 : ℚ) ≤ f i * d₁ (f i) (h i) := by
      exact_mod_cast Nat.mul_pos (fit i).dims.one_le (Nat.ceil_pos.2 (by have := (fit i).dims.one_le; positivity))
    rw [Ψ, tt, div_div_eq_mul_div]
    push_cast
    exact (div_le_self (by positivity) one_le).trans_eq (by ring)
  have hl : PolyU Γ fun i => f i * dichJ (n i) (f i) (h i) ^ 2 := by poly
  have pairs : PolyEnum Γ fun i => Fin (n i) × Fin (f i) := by poly
  have iterate : Small Γ _ fun i Z => ∃ j P, Iterated (h i) (ν i) (Q i) j (Z, P) :=
    (Small.matrix (.fin hf) (.fin hf) (.rat hν.bd (show PBd Γ fun i => 6 * n i ^ 2 by poly))).mono
      fun _ _ ⟨_, _, hp⟩ a b => ⟨hp.grid.1.den_le a b, hp.abs_le.1 a b⟩
  have small : Small Γ _ fun i p => ∃ j ≤ f i * dichJ (n i) (f i) (h i) ^ 2, Iterated (h i) (ν i) (Q i) j p :=
    (iterate.prod (.matrix pairs pairs (.rat ((PBd.const 5).mul hν.bd) hl.bd))).mono fun _ p ⟨j, le, hp⟩ =>
      ⟨⟨j, p.2, hp⟩, fun a b => ⟨hp.grid.2.den_le a b, (hp.abs_le.2 a b).trans (pow_le_pow_right₀ one_le_two le)⟩⟩
  refine .bind (.forEachUntil (fun i u => Iterated (h i) (ν i) (Q i) u.length) (fun _ => iterated_start)
    (fun i _ _ _ _ _ _ hp o => by simpa using dichRound_sure (fit i) hp _ o)
    (small.mono fun i p ⟨u, v, e, hp⟩ => ⟨_, by simpa using (congrArg List.length e).ge.trans' (by simp), hp⟩)
    (by poly) (by poly) ((feas_dichRound hn.weaken hf.weaken hν.weaken Poly.var.snd hj.weaken (fun _ => fit _)
      (fun q => q.2.2.elim fun _ ⟨_, _, hp⟩ => ⟨_, hp⟩) hQ.weaken hΨ.weaken).resize_sure (small.sum iterate).weaken ?_))
    (by poly)
  rintro ⟨i, p, u, v, e, hp⟩
  refine (dichRound_sure (fit i) hp).mono ?_
  rintro (next | Z) out
  exacts [⟨_, Nat.succ_le_of_lt (by simpa using (congrArg List.length e).ge.trans_lt' (by simp)), out⟩, out.2]

end QL.P04

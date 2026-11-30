/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Round.Places
import QL.LinAlg.Euclid.Norm
public import QL.P04.Machine.Diagonal
import QL.Algo.Lattice.Rat.Chol
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.P04.Machine.Rational
import QL.Poly.Tactic.Reuse.Keep
public import QL.Num.Logs.Basic
import QL.Analysis.Matrix.Functions
public import QL.P04.Prelim.Par

/-! # Paper 4, Appendices A.2 and A.3: the matrix `S`, the vector `z`, the case (Dual), the factor `c` -/

public section

namespace QL.P04

open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {n f h ν y : ℕ} {K : ℝ}

/-! ### Numbers that are at most `2^(-ν/8)` -/

/-- The precision `ν` is large: `2^⌊ν/4⌋` is at least a high power of a bound `K` for the parameters. -/
structure Prec (n h ν : ℕ) (K : ℝ) : Prop where
  big : 10 ^ 6 ≤ K
  n_le : n ≤ K
  h_le : h ≤ K
  pow : K ^ 25 ≤ 2 ^ (ν / 4)

/-- Compares products and sums of powers of `K` and of `2^ν`, by `hp : Prec n h ν K`, the hypotheses and the facts. -/
macro (name := powers) "powers " hp:term:max " [" facts:term,* "]" : tactic =>
  `(tactic| logs [($hp).big, ($hp).n_le, ($hp).h_le, ($hp).pow, $[$facts:term],*])

@[inherit_doc powers] macro "powers " hp:term:max : tactic => `(tactic| powers $hp [])

/-- For `K = 1/ε ≤ n_*`. -/
theorem Par.Ok.prec {P : Par} (hP : P.Ok) (hν : 100 * P.lg ≤ ν) : Prec P.n P.h ν (2 ^ P.lg) := by
  have M_le : (P.M : ℝ) ≤ 2 ^ P.lg := mod_cast hP.M_le
  refine ⟨by linarith [@Par.le_M' P], by linarith [@Par.n_le_M P], le_trans (mod_cast Par.h_le_M) M_le, ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

namespace Prec

variable (hp : Prec n h ν K)
include hp

@[sign] theorem one_le : 1 ≤ K := le_trans (by norm_num) hp.big

/-- Jacobi's method applies to matrices whose sizes and norms are powers of `K`. -/
theorem fits {ι : Type} [Fintype ι] {A : Matrix ι ι ℚ} (a b : ℕ) (card : Fintype.card ι ≤ K ^ a)
    (norm : frob (re A) ≤ K ^ b) (e : 3 * a + b ≤ 24 := by norm_num) : Fits ν A := by
  constructor
  grw [card, norm]
  powers hp

variable (hd : Dims n f h)
include hd

theorem card_le : Fintype.card (Fin n × Fin f) ≤ K ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  powers hp [hd.le]

theorem Ψ_mem : 1 ≤ (Ψ f h : ℝ) * K ^ 4 ∧ Ψ f h ≤ K ^ 2 := by
  have d₁_le : d₁ f h ≤ f := Nat.ceil_le.2 (by logs [hd.eight])
  have d₁_pos : 1 ≤ d₁ f h := by logs [hd.eight, hd.one_le, d₁]
  powers hp [hd.eight, hd.le, hd.one_le, Ψ, tt]

theorem le_bst : 1 ≤ (bst f h : ℝ) * K ^ 3 := by powers hp [hd.eight, hd.one_le, bst, d₂, d₁, tt]

end Prec

theorem frob_le_trace {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    frob A ≤ A.trace := by
  obtain ⟨O, d, spectral⟩ := hA.isSymm.exists_spectral
  refine le_of_sq_le_sq ?_ hA.trace_nonneg
  rw [spectral.frob_sq, spectral.trace_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => spectral.posSemidef_iff.1 hA i

/-- What holds of the operators `Q` in a run of the machine: the trace, and so `‖Q‖`, is at most a power of `K`. -/
structure Fit (h ν : ℕ) (K : ℝ) (Q : Op n f ℚ) : Prop where
  prec : Prec n h ν K
  dims : Dims n f h
  psd : (re Q).PosSemidef
  trace_le : (re Q).trace ≤ K ^ 9

theorem Fit.frob_slack {Q : Op n f ℚ} (hQ : Fit h ν K Q) {Z : Matrix (Fin f) (Fin f) ℚ} (hZ : frob (re Z) ≤ K ^ 3) :
    frob (re (slack Q Z)) ≤ K ^ 10 := by
  have hp := hQ.prec
  have card := hp.card_le hQ.dims
  have tensor : frob ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ re Z) ≤ K ^ 2 * K ^ 3 := by
    refine (frob_le_card_mul (c := K ^ 3) (by positivity) fun i j => ?_).trans (by gcongr)
    rw [kroneckerMap_apply, one_apply]
    split_ifs
    exacts [(one_mul (re Z i.2 j.2)).symm ▸ (abs_le_frob ..).trans hZ, by simpa using by positivity]
  rw [re_slack, slack]
  grw [frob_sub_le, frob_sub_le, frob_one, card, frob_le_trace hQ.psd, hQ.trace_le, tensor]
  powers hp

/-! ### The approximate square root -/

/-- The rounding is possible, because the least eigenvalue of `N` exceeds `2^(-ν/8)`. -/
private theorem isRoot_round {N : Matrix (Fin f) (Fin f) ℚ} (h₁ : (1 / 2 ^ y : ℝ) • 1 ≤ re N) (hν : y + f + 10 ≤ ν) :
    IsRoot (re N) (re (roundMat ν (ldlRoot ν ((199 / 200 : ℚ) • N)))) := by
  have hN : (re N).PosDef := (PosDef.one.smul (by positivity)).of_le h₁
  have scaled : (re ((199 / 200 : ℚ) • N)).PosDef := by rw [re_smul]; exact hN.smul (by norm_num)
  set E := ldlRoot ν ((199 / 200 : ℚ) • N)
  have key (w : Fin f → ℝ) : 0.99 * quad (re N) w ≤ quad (re (roundMat ν E) * (re (roundMat ν E))ᵀ) w ∧
      quad (re (roundMat ν E) * (re (roundMat ν E))ᵀ) w ≤ quad (re N) w := by
    have least := quad_mono h₁ w
    have nonneg := Matrix.PosSemidef.quad_nonneg hN.posSemidef w
    have near := norm₂_round_root (c := w) hν scaled (by logs) (ldlRoot_spec ν scaled)
    simp only [re_smul, map_smul, Pi.smul_apply, smul_eq_mul, quad_one, ← norm₂_sq] at least near
    obtain ⟨lower, upper⟩ := near (by logs [norm_nonneg (WithLp.toLp 2 w)])
    rw [quad_mul_transpose, show (re (roundMat ν E))ᵀ = re (roundMat ν Eᵀ) from rfl]
    logs [norm_nonneg (WithLp.toLp 2 (re (roundMat ν Eᵀ) *ᵥ w))]
  have s₁ := hN.isSymm
  have s₂ := isSymm_mul_transpose_self (re (roundMat ν E))
  exact ⟨le_of_quad (s₁.smul _) s₂ fun w => le_of_eq_of_le (by simp) (key w).1, le_of_quad s₂ s₁ fun w => (key w).2⟩

/-! ### The vector `z` -/

section
variable {V Θ : Matrix (Fin f) (Fin f) ℝ} {d : Fin f → ℝ} {δ τ : ℝ}

private theorem quad_near (hΘ : frob (Vᵀ * Θ * V - diagonal d) ≤ δ) (c : Fin f → ℝ) :
    |quad Θ (V *ᵥ c) - ∑ i, d i * c i ^ 2| ≤ δ * c ⬝ᵥ c := by
  have error : |quad (Vᵀ * Θ * V - diagonal d) c| ≤ δ * c ⬝ᵥ c := (abs_quad_le _ c).trans
    (mul_le_mul_of_nonneg_right ((l2_opNorm_le_frob _).trans hΘ) (dotProduct_self_nonneg c))
  rw [quad_apply, sub_mulVec, dotProduct_sub, ← quad_apply, quad_conj] at error
  simpa [dotProduct, mulVec_diagonal, sq, mul_left_comm] using error

private theorem norm_near (hV : frob (Vᵀ * V - 1) ≤ δ) (c : Fin f → ℝ) :
    |norm₂ (V *ᵥ c) ^ 2 - c ⬝ᵥ c| ≤ δ * c ⬝ᵥ c := by
  rw [norm₂_sq]
  simpa [quad_one, sq, ← dotProduct.eq_1] using quad_near (Θ := 1) (d := 1) (by simpa using hV) c

/-- If not all eigenvalues are at least `τ`, some approximate eigenvalue is at most `1.01 τ`. -/
private theorem exists_small (hs : Θ.IsSymm) (hV : frob (Vᵀ * V - 1) ≤ δ) (hΘ : frob (Vᵀ * Θ * V - diagonal d) ≤ δ)
    (hτ : 0 < τ) (δ_le : δ ≤ 1 / 1000) (δ_le_τ : δ ≤ τ / 1000) (h : ¬τ • 1 ≤ Θ) : ∃ a, d a ≤ 1.01 * τ := by
  by_contra! large
  have unit : IsUnit V := by
    refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero V.mulVecLin).2 fun c (hc : V *ᵥ c = 0) => ?_)
    have lower := (abs_le.1 (norm_near hV c)).1
    rw [hc, norm₂_sq, dotProduct_zero] at lower
    exact dotProduct_self_eq_zero.1 (by nlinarith [dotProduct_self_nonneg c])
  refine h (le_of_quad (isSymm_one.smul _) hs fun w => ?_)
  obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 unit w
  have c_nonneg := dotProduct_self_nonneg c
  have diagonal_ge : 1.01 * τ * c ⬝ᵥ c ≤ ∑ i, d i * c i ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => sq (c i) ▸ mul_le_mul_of_nonneg_right (large i).le (sq_nonneg _)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, quad_one, ← norm₂_sq]
  calc τ * norm₂ (V *ᵥ c) ^ 2 ≤ τ * (c ⬝ᵥ c + δ * c ⬝ᵥ c) := by
        gcongr
        linarith [(abs_le.1 (norm_near hV c)).2]
    _ ≤ τ * (c ⬝ᵥ c + 1 / 1000 * c ⬝ᵥ c) := by gcongr
    _ ≤ 1.01 * τ * c ⬝ᵥ c - τ / 1000 * c ⬝ᵥ c := by nlinarith [mul_nonneg hτ.le c_nonneg]
    _ ≤ ∑ i, d i * c i ^ 2 - δ * c ⬝ᵥ c := by gcongr
    _ ≤ quad Θ (V *ᵥ c) := by linarith [(abs_le.1 (quad_near hΘ c)).1]

end

/-- The combination of two eigenvectors for `d_a < 0 < d_b` on which the quadratic form nearly vanishes. -/
private theorem mix_spec {d : Fin f → ℚ} {a b : Fin f} (neg : d a < 0) (pos : 0 < d b) {τ : ℝ}
    (small : (1 / 2 ^ ν : ℝ) ≤ 1 / 1000) (small' : (d b - d a) * (1 / 2 ^ ν : ℝ) ≤ τ) :
    let c (i : Fin f) : ℝ := (Pi.single a (sqrtBelow ν (d b / (d b - d a))) +
      Pi.single b (sqrtBelow ν (-d a / (d b - d a))) : Fin f → ℚ) i
    0.99 ≤ c ⬝ᵥ c ∧ c ⬝ᵥ c ≤ 1 ∧ |∑ i, d i * c i ^ 2| ≤ τ := by
  intro c
  have ne : a ≠ b := fun e => (neg.trans pos).ne (congrArg d e)
  have gap : 0 < d b - d a := by linarith
  obtain ⟨-, lo₁, hi₁⟩ := sqrtBelow_cast (K := ℝ) ν (div_pos pos gap).le
  obtain ⟨-, lo₂, hi₂⟩ := sqrtBelow_cast (K := ℝ) ν (div_pos (neg_pos.2 neg) gap).le
  have sum_eq (g : Fin f → ℝ) : ∑ i, g i * c i ^ 2 =
      g a * (sqrtBelow ν (d b / (d b - d a)) : ℝ) ^ 2 + g b * (sqrtBelow ν (-d a / (d b - d a)) : ℝ) ^ 2 := by
    rw [Fintype.sum_eq_add a b ne fun i hi => by simp [c, hi.1, hi.2]]
    simp [c, ne, ne.symm]
  have dot_eq := sum_eq 1
  simp only [Pi.one_apply, one_mul] at dot_eq
  simp only [dotProduct, dot_eq, sum_eq, ← sq]
  push_cast at lo₁ hi₁ lo₂ hi₂
  replace neg : (d a : ℝ) < 0 := by exact_mod_cast neg
  replace pos : (0 : ℝ) < d b := by exact_mod_cast pos
  replace gap : (0 : ℝ) < d b - d a := by linarith
  have weights : (d b / (d b - d a) : ℝ) + -d a / (d b - d a) = 1 := by field_simp; ring
  have balance : (d a : ℝ) * (d b / (d b - d a)) + d b * (-d a / (d b - d a)) = 0 := by ring
  have weight₂ := div_pos (neg_pos.2 neg) gap
  have unit : (0 : ℝ) ≤ 1 / 2 ^ ν := by positivity
  generalize (d b / (d b - d a) : ℝ) = x at *
  generalize (-d a / (d b - d a) : ℝ) = x' at *
  generalize (1 / 2 ^ ν : ℝ) = δ at *
  have err₁ : δ * (x * -d a) ≤ δ * (d b - d a) := mul_le_mul_of_nonneg_left (by nlinarith) unit
  have err₂ : δ * (x' * d b) ≤ δ * (d b - d a) := mul_le_mul_of_nonneg_left (by nlinarith) unit
  exact ⟨by nlinarith, by linarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

private theorem flatCoords_spec {τ : ℚ} {d : Fin f → ℚ} {a b : Fin f} (ha : (d a : ℝ) ≤ 1.01 * τ)
    (hb : -(d b : ℝ) ≤ 1.01 * τ) (small : (1 / 2 ^ ν : ℝ) ≤ 1 / 1000)
    (small' : ∀ a b, (d b - d a) * (1 / 2 ^ ν : ℝ) ≤ 1.01 * τ) :
    let c (i : Fin f) : ℝ := flatCoords ν τ d i
    0.99 ≤ c ⬝ᵥ c ∧ c ⬝ᵥ c ≤ 1 ∧ |∑ i, d i * c i ^ 2| ≤ 1.01 * τ := by
  have test (i) : |d i| ≤ 101 / 100 * τ ↔ |(d i : ℝ)| ≤ 1.01 * τ := by
    rw [← Rat.cast_le (K := ℝ)]
    norm_num
  unfold flatCoords
  cases found : (List.finRange f).find? fun i => |d i| ≤ 101 / 100 * τ with
  | some i =>
    have flat : |(d i : ℝ)| ≤ 1.01 * τ := (test i).1 (by simpa using List.find?_some found)
    simp [Pi.single_apply, apply_ite ((↑) : ℚ → ℝ), dotProduct, flat]
    norm_num
  | none =>
    have large (i) : 1.01 * τ < |(d i : ℝ)| :=
      not_le.1 ((test i).not.1 (by simpa using List.find?_eq_none.1 found i (List.mem_finRange i)))
    have neg : d a < 0 := Rat.cast_lt_zero.1 (not_le.1 fun h : (0 : ℝ) ≤ d a => ha.not_gt (abs_of_nonneg h ▸ large a))
    have pos : 0 < d b := Rat.cast_pos.1 (not_le.1 fun h : (d b : ℝ) ≤ 0 => hb.not_gt (abs_of_nonpos h ▸ large b))
    obtain ⟨a', ea⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome (p := fun i => decide (d i < 0)).2 ⟨a, List.mem_finRange a, by simpa⟩)
    obtain ⟨b', eb⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome (p := fun i => decide (0 < d i)).2 ⟨b, List.mem_finRange b, by simpa⟩)
    rw [ea, eb]
    exact mix_spec (by simpa using List.find?_some ea) (by simpa using List.find?_some eb) small (small' a' b')

/-- What holds of `Θ̂` and `τ` when the machine needs the vector `z`: `τ` exceeds `2^(-ν/8)`. -/
structure Indefinite (n h ν : ℕ) (K : ℝ) (Θ : Matrix (Fin f) (Fin f) ℚ) (τ : ℚ) : Prop where
  prec : Prec n h ν K
  le : f ≤ n
  symm : Θ.IsSymm
  entries : ∀ i j, |(Θ i j : ℝ)| ≤ K ^ 2
  large : 1 ≤ τ * K
  goes_on : ¬((τ : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -(τ : ℝ) • 1)

namespace Indefinite

variable {Θ : Matrix (Fin f) (Fin f) ℚ} {τ : ℚ} (H : Indefinite n h ν K Θ τ)
include H

private theorem frob_le : frob (re Θ) ≤ K ^ 3 := by
  have hp := H.prec
  refine (frob_le_card_mul (c := K ^ 2) (by positivity) H.entries).trans ?_
  rw [Fintype.card_fin]
  powers hp [H.le]

private theorem fits : Fits ν Θ := H.prec.fits 1 3 (by rw [Fintype.card_fin]; powers H.prec [H.le]) H.frob_le

private theorem τ_pos : (0 : ℝ) < τ := pos_of_mul_pos_left (one_pos.trans_le H.large) (zero_le_one.trans H.prec.one_le)

/-- The vector before it is rounded. -/
private theorem unrounded {E : Eigen (Fin f)} (hE : Diagonalizes ν Θ E) :
    let z (i : Fin f) : ℝ := (E.1 *ᵥ flatCoords ν τ E.values) i
    0.989 ≤ norm₂ z ∧ norm₂ z ≤ 1.005 ∧ |quad (re Θ) z| ≤ 1.02 * τ := by
  have τ_pos := H.τ_pos
  obtain ⟨orth, diag⟩ := hE.conj
  have small : (1 / 2 ^ (ν / 4) : ℝ) ≤ 1 / 10 ^ 6 := by powers H.prec
  have small_τ : (1 / 2 ^ (ν / 4) : ℝ) ≤ τ / 10 ^ 6 := by powers H.prec [H.large]
  obtain ⟨a, ha⟩ := exists_small (isSymm_re.2 H.symm) orth diag τ_pos (by linarith) (by linarith)
    fun e => H.goes_on (.inl e)
  obtain ⟨b, hb⟩ := exists_small (d := fun i => -(E.values i : ℝ)) (isSymm_re.2 H.symm).neg orth
    (by rw [Matrix.mul_neg, Matrix.neg_mul, ← diagonal_neg, neg_sub_neg, frob_sub_comm]; exact diag) τ_pos
    (by linarith) (by linarith) fun e => H.goes_on (.inr (by rwa [neg_smul, le_neg]))
  have gap (a b) : (E.values b - E.values a : ℝ) ≤ 2 * (K ^ 3 + 1) := by
    linarith [(abs_le.1 (hE.abs_values_le a)).1, (abs_le.1 (hE.abs_values_le b)).2, H.frob_le]
  obtain ⟨lo, hi, flat⟩ := flatCoords_spec (ν := ν) ha hb (by powers H.prec) fun a b => by
    grw [gap]
    powers H.prec [H.large]
  simp only [cast_mulVec]
  obtain ⟨norm_lo, norm_hi⟩ := abs_le.1 (norm_near orth fun i => flatCoords ν τ E.values i)
  obtain ⟨quad_lo, quad_hi⟩ := abs_le.1 (quad_near diag fun i => flatCoords ν τ E.values i)
  obtain ⟨flat_lo, flat_hi⟩ := abs_le.1 flat
  have error_le := mul_le_of_le_one_right (show (0 : ℝ) ≤ 1 / 2 ^ (ν / 4) by positivity) hi
  exact ⟨le_of_sq_le_sq (by linarith) (norm_nonneg _), le_of_sq_le_sq (by linarith) (by norm_num),
    abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem rounded {z : Fin f → ℚ} (lo : 0.989 ≤ norm₂ fun i => (z i : ℝ))
    (hi : norm₂ (fun i => (z i : ℝ)) ≤ 1.005) (flat : |quad (re Θ) fun i => (z i : ℝ)| ≤ 1.02 * τ) :
    let r (i : Fin f) : ℝ := roundVec ν z i
    0.988 ≤ norm₂ r ∧ norm₂ r ≤ 2 ∧ |quad (re Θ) r| ≤ 1.03 * τ := by
  intro r
  set z' : Fin f → ℝ := fun i => (z i : ℝ)
  have hp := H.prec
  have close : norm₂ (r - z') ≤ K * (1 / 2 ^ ν) := by
    refine (PiLp.norm_le_sqrt_card_mul (x := WithLp.toLp 2 (r - z')) (c := 1 / 2 ^ ν) (by positivity)
      fun i => ?_).trans ?_
    · refine le_trans ?_ (half_le_self (by positivity))
      simpa [r, z', roundVec, nearPlaces_eq] using Rat.cast_le (K := ℝ).2 (abs_round_sub ν (z i))
    · rw [Fintype.card_fin]
      powers hp [H.le]
  obtain ⟨norm_lo, norm_hi⟩ := abs_le.1 ((abs_norm_sub_norm_le (WithLp.toLp 2 r) (WithLp.toLp 2 z')).trans
    (close.trans (show _ ≤ 1 / 10 ^ 6 by powers hp)))
  have moved : norm₂ (re Θ *ᵥ (r - z')) ≤ τ / 10 ^ 6 := by
    grw [norm₂_mulVec_le, l2_opNorm_le_frob, H.frob_le, close]
    powers hp [H.large, H.τ_pos]
  have expand : quad (re Θ) r = quad (re Θ) z' + (r ⬝ᵥ re Θ *ᵥ (r - z') + z' ⬝ᵥ re Θ *ᵥ (r - z')) := by
    have swap : r ⬝ᵥ re Θ *ᵥ z' = z' ⬝ᵥ re Θ *ᵥ r := (isSymm_re.2 H.symm).bilin_comm r z'
    simp only [quad_apply, mulVec_sub, dotProduct_sub, swap]
    ring
  have term {w : Fin f → ℝ} (hw : norm₂ w ≤ 2) : |w ⬝ᵥ re Θ *ᵥ (r - z')| ≤ 2 * (τ / 10 ^ 6) :=
    (abs_dot_le w _).trans (mul_le_mul hw moved (norm_nonneg _) two_pos.le)
  refine ⟨by linarith, by linarith, ?_⟩
  grw [expand, abs_add_le, abs_add_le, flat, term (w := r) (by linarith), term (w := z') (by linarith)]
  linarith [H.τ_pos]

end Indefinite

/-- What Algorithm 5.5 (step 4) and Appendix A.2 require of `z`. -/
structure IsFlat (ν : ℕ) (Θ : Matrix (Fin f) (Fin f) ℚ) (τ : ℚ) (z : Fin f → ℚ) : Prop where
  ne_zero : (algebraMap ℚ ℝ ∘ z) ≠ 0
  flat : |quad (re Θ) (algebraMap ℚ ℝ ∘ z)| ≤ 1.1 * τ * norm₂ (algebraMap ℚ ℝ ∘ z) ^ 2
  grid : ∀ i, ∃ m : ℤ, z i = m / 2 ^ ν
  lo : 1 / 2 ≤ norm₂ (algebraMap ℚ ℝ ∘ z)
  hi : norm₂ (algebraMap ℚ ℝ ∘ z) ≤ 2

private theorem Indefinite.isFlat {Θ : Matrix (Fin f) (Fin f) ℚ} {τ : ℚ} (H : Indefinite n h ν K Θ τ)
    {E : Eigen (Fin f)} (hE : Diagonalizes ν Θ E) : IsFlat ν Θ τ (roundVec ν (E.1 *ᵥ flatCoords ν τ E.values)) := by
  obtain ⟨lo, hi, flat⟩ := H.unrounded hE
  obtain ⟨lo, hi, flat⟩ := H.rounded lo hi flat
  refine ⟨fun e => ?_, flat.trans ?_, fun _ => ⟨_, rfl⟩, le_trans (by norm_num) lo, hi⟩
  · have positive := lo.trans_eq ((congrArg norm₂ e).trans norm_zero)
    norm_num at positive
  · calc 1.03 * (τ : ℝ) ≤ 1.1 * τ * 0.988 ^ 2 := by linarith [H.τ_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lo 2) (by positivity [H.τ_pos])

/-! ### The case (Dual) -/

theorem Diagonalizes.frob_pos_le {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ} {E : Eigen ι}
    (hE : Diagonalizes ν A E) : frob (re E.pos) ≤ frob (re A) + 1 := by
  have part := frob_posPart_sub_le (isSymm_re.2 hE.symm) isSymm_zero
  have triangle := frob_sub_le_add (re E.pos) (re A)⁺ 0
  have le_one : (1 / 2 ^ (ν / 4) : ℝ) ≤ 1 := by logs
  rw [CFC.posPart_zero, sub_zero, sub_zero] at part
  rw [sub_zero, sub_zero] at triangle
  linarith [hE.pos.2]

namespace Fit

variable {Q : Op n f ℚ} (hQ : Fit h ν K Q) {Z : Matrix (Fin f) (Fin f) ℚ}
include hQ

theorem fits_slack (hZ : frob (re Z) ≤ K ^ 3) : Fits ν (slack Q Z) :=
  hQ.prec.fits 2 10 (hQ.prec.card_le hQ.dims) (hQ.frob_slack hZ)

private theorem frob_dual (hZ : Dual h (re Q) (re Z)) : frob (re Z) ≤ K ^ 3 := by
  have hf : (1 : ℝ) ≤ f := by exact_mod_cast hQ.dims.one_le
  calc frob (re Z) ≤ (re Z).trace := frob_le_trace hZ.psd
    _ ≤ f * (re Z).trace := le_mul_of_one_le_left hZ.psd.trace_nonneg hf
    _ ≤ Ψ f h := (le_add_of_nonneg_right (posSemidef_posPart _).trace_nonneg).trans hZ.small
    _ ≤ K ^ 3 := by powers hQ.prec [(hQ.prec.Ψ_mem hQ.dims).2]

/-- The approximation `Υ̂` of `Υ`. -/
private theorem ups_near (hZ : frob (re Z) ≤ K ^ 3) {E : Eigen (Fin n × Fin f)} (hE : Diagonalizes ν (slack Q Z) E) :
    (tr₂ E.pos).IsSymm ∧ frob (re (tr₂ E.pos)) ≤ K ^ 12 ∧
      frob (re (tr₂ E.pos) - ups (re Q) (re Z)) ≤ f * (1 / 2 ^ (ν / 4)) := by
  refine ⟨isSymm_tr₂ (symm_of_psd hE.pos.1), ?_, ?_⟩
  · grw [re_tr₂, frob_tr₂_le, hE.frob_pos_le, hQ.frob_slack hZ]
    powers hQ.prec [hQ.dims.le]
  · have e : re (tr₂ E.pos) - ups (re Q) (re Z) = tr₂ (re E.pos - (re (slack Q Z))⁺) := by
      ext
      simp [ups, tr₂]
    exact e ▸ (frob_tr₂_le _).trans (mul_le_mul_of_nonneg_left hE.pos.2 f.cast_nonneg)

private theorem fits_ups {U : Matrix (Fin n) (Fin n) ℚ} (hU : frob (re U) ≤ K ^ 12) : Fits ν U :=
  hQ.prec.fits 1 12 (by simpa using hQ.prec.n_le) hU

private theorem fits_gap {U : Matrix (Fin n) (Fin n) ℚ} (hU : frob (re U) ≤ K ^ 12) : Fits ν (1 - (bst f h)⁻¹ • U) := by
  have bst_pos := hQ.dims.bst_pos
  refine hQ.prec.fits 1 16 (by simpa using hQ.prec.n_le) ?_
  grw [re_sub, re_one, re_smul, Rat.cast_inv, frob_sub_le, frob_smul, abs_of_pos (inv_pos.2 bst_pos), frob_one, hU,
    Fintype.card_fin]
  powers hQ.prec [hQ.prec.le_bst hQ.dims]

/-- The test `‖Υ̂‖ < 0.9 b_*`, up to an error of at most `2^(-ν/8)`. -/
private theorem norm_ups {U : Matrix (Fin n) (Fin n) ℚ} {Υ : Matrix (Fin n) (Fin n) ℝ}
    (near : frob (re U - Υ) ≤ f * (1 / 2 ^ (ν / 4))) {E : Eigen (Fin n)} (hE : Diagonalizes ν U E) :
    (E.norm < 9 / 10 * bst f h → ‖Υ‖ < bst f h) ∧ (¬E.norm < 9 / 10 * bst f h → 0.8 * bst f h ≤ ‖Υ‖) := by
  have bst_pos := hQ.dims.bst_pos
  have small : (f + 1) * (1 / 2 ^ (ν / 4)) ≤ (bst f h : ℝ) / 10 := by
    powers hQ.prec [hQ.prec.le_bst hQ.dims, hQ.dims.le]
  obtain ⟨lo, hi⟩ := abs_le.1 hE.norm
  obtain ⟨lo', hi'⟩ := abs_le.1 ((abs_norm_sub_norm_le (re U) _).trans ((l2_opNorm_le_frob _).trans near))
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- The matrix `P̂` is symmetric, `P̂ ⪰ P` and `‖P̂ - P‖ ≤ ε`. -/
private theorem stretch_near {ε : ℚ} (hε : 1 / K ≤ ε) {U : Matrix (Fin n) (Fin n) ℚ}
    (near : frob (re U - ups (re Q) (re Z)) ≤ f * (1 / 2 ^ (ν / 4))) {E : Eigen (Fin n)}
    (hE : Diagonalizes ν (1 - (bst f h)⁻¹ • U) E) :
    let P := re (roundMat ν (1 + E.pos + (ε / 2) • 1))
    P.IsSymm ∧ stretch h (re Q) (re Z) ≤ P ∧ ‖P - stretch h (re Q) (re Z)‖ ≤ ε := by
  intro P
  have hp := hQ.prec
  have bst_pos := hQ.dims.bst_pos
  have ε_pos : (0 : ℝ) < ε := lt_of_lt_of_le (by positivity) hε
  have small : n * (1 / 2 ^ ν / 2) + (1 / 2 ^ (ν / 4) + (bst f h : ℝ)⁻¹ * (f * (1 / 2 ^ (ν / 4)))) ≤ ε / 2 := by
    powers hp [hp.le_bst hQ.dims, hQ.dims.le]
  have symm : P.IsSymm :=
    isSymm_re.2 (isSymm_roundMat ν ((isSymm_one.add (symm_of_psd hE.pos.1)).add (isSymm_one.smul _)))
  have rounded := frob_roundMat_sub ν (1 + E.pos + (ε / 2) • 1)
  have part := hE.pos.2
  have lipschitz := frob_posPart_sub_le (isSymm_re.2 hE.symm)
    (isSymm_one.sub ((posSemidef_ups (re Q) (re Z)).isSymm.smul (bst f h : ℝ)⁻¹))
  simp only [re_add, re_sub, re_one, re_smul, Fintype.card_fin, Rat.cast_inv, Rat.cast_div,
    Rat.cast_ofNat] at rounded part lipschitz
  rw [sub_sub_sub_cancel_left, ← smul_sub, frob_smul, abs_of_pos (inv_pos.2 bst_pos),
    frob_sub_comm (ups _ _)] at lipschitz
  have close : frob (P - stretch h (re Q) (re Z) - ((ε : ℝ) / 2) • 1) ≤ ε / 2 := by
    have split : P - stretch h (re Q) (re Z) - ((ε : ℝ) / 2) • 1 = (P - (1 + re E.pos + ((ε : ℝ) / 2) • 1)) +
        (re E.pos - (1 - (bst f h : ℝ)⁻¹ • ups (re Q) (re Z))⁺) := by
      rw [stretch]
      abel
    grw [split, frob_add_le, rounded, frob_sub_le_add _ (1 - (bst f h : ℝ)⁻¹ • re U)⁺, part, lipschitz, near]
    exact small
  have symm' : (stretch h (re Q) (re Z)).IsSymm := isSymm_one.add (posSemidef_posPart _).isSymm
  refine ⟨symm, le_iff.2 (by simpa using psd_add ((symm.sub symm').sub (isSymm_one.smul _)) close), ?_⟩
  rw [← sub_add_cancel (P - _) (((ε : ℝ) / 2) • 1)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [l2_opNorm_le_frob (P - stretch h (re Q) (re Z) - ((ε : ℝ) / 2) • 1),
    mul_le_of_le_one_right (half_pos ε_pos).le (l2_opNorm_one_le (κ := Fin n))]

end Fit

/-! ### The factor `c` -/

section
variable (hp : Prec n h ν K) (hd : Dims n f h) {Q S : Op n f ℝ} (hQ : Q.PosSemidef) (hS : Primal h Q S)
  {v : Matrix (Fin n) (Fin f) ℚ} (hv : GoodV h Q S (re v))
include hp hd hv

private theorem norm_good_le : ‖re v‖ ≤ K ^ 2 := by
  obtain ⟨-, -, norm_le⟩ := hv
  powers hp [hd.le]

private theorem fits_gram : Fits ν (vᵀ * v) := by
  refine hp.fits 1 5 (by rw [Fintype.card_fin]; powers hp [hd.le]) ((frob_le_sqrt_mul _).trans ?_)
  rw [re_mul, re_transpose, l2_opNorm_transpose_mul, Fintype.card_fin]
  powers hp [norm_good_le hp hd hv, hd.le]

include hQ hS in
/-- From an approximation `m` of `‖v‖²`. -/
private theorem scale_spec {s : ℕ} (hs : 1 ≤ s) {m : ℚ} (near : |m - ‖re v‖ ^ 2| ≤ 1 / 2 ^ (ν / 4)) :
    let c : ℚ := round (2 ^ (ν / 4) * sqrtBelow ν ((2 * s / 17) ^ 2 / m)) / 2 ^ (ν / 4)
    (s : ℝ) / 9 ≤ ‖re (c • v)‖ ∧ ‖re (c • v)‖ ≤ s / 8 := by
  intro c
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have Ψ_le : Ψ f h ≤ 4 * frob (re v) ^ 2 := by linarith [hv.1, frob_sq_eq (re v), hS.le_trace hQ]
  grw [frob_le_sqrt_mul, Fintype.card_fin] at Ψ_le
  have norm_pos : 0 < ‖re v‖ := (norm_nonneg _).lt_of_ne' fun zero => hd.Ψ_pos.not_ge (by simpa [zero] using Ψ_le)
  have small₁ : 1 / 2 ^ (ν / 4) ≤ ‖re v‖ ^ 2 / 10 ^ 6 := by powers hp [(hp.Ψ_mem hd).1, hd.le, hd.Ψ_pos]
  have small₂ : (1 / 2 ^ ν : ℝ) ≤ 1 / 10 ^ 6 := by powers hp
  have small₃ : ‖re v‖ * (1 / 2 ^ (ν / 4)) ≤ 1 / 10 ^ 6 := by powers hp [norm_good_le hp hd hv]
  obtain ⟨near_lo, near_hi⟩ := abs_le.1 near
  have m_pos : (0 : ℝ) < m := by linarith [pow_pos norm_pos 2]
  obtain ⟨root_pos, lo, hi⟩ := sqrtBelow_cast (K := ℝ) ν (x := (2 * s / 17) ^ 2 / m)
    (div_nonneg (sq_nonneg _) (by exact_mod_cast m_pos.le))
  have rounded : |(c : ℝ) - sqrtBelow ν ((2 * s / 17) ^ 2 / m)| ≤ 1 / 2 ^ (ν / 4) / 2 := by
    simpa [c] using Rat.cast_le (K := ℝ).2 (abs_round_sub (ν / 4) (sqrtBelow ν ((2 * s / 17) ^ 2 / m)))
  push_cast at lo hi
  rw [re_smul, norm_smul, Real.norm_eq_abs, ← abs_of_pos norm_pos, ← abs_mul]
  generalize (sqrtBelow ν ((2 * s / 17) ^ 2 / m) : ℝ) = ρ at *
  rw [← mul_div_assoc, div_le_iff₀ m_pos] at lo
  rw [le_div_iff₀ m_pos] at hi
  have target := sq_nonneg (2 * s / 17 : ℝ)
  have upper : ρ * ‖re v‖ ≤ 1.001 * (2 * s / 17) := le_of_sq_le_sq (by
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show 0.999 * ‖re v‖ ^ 2 ≤ m by linarith) (sq_nonneg ρ)]) (by positivity)
  have lower : 0.999 * (2 * s / 17) ≤ ρ * ‖re v‖ := le_of_sq_le_sq (by
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show m ≤ 1.0001 * ‖re v‖ ^ 2 by linarith) (sq_nonneg ρ),
      mul_le_mul_of_nonneg_right (show 0.9999 ≤ (1 - 1 / 2 ^ ν : ℝ) by linarith) target]) (by positivity)
  have moved_lo := mul_le_mul_of_nonneg_right (abs_le.1 rounded).1 norm_pos.le
  have moved_hi := mul_le_mul_of_nonneg_right (abs_le.1 rounded).2 norm_pos.le
  rw [abs_of_nonneg (by linarith)]
  constructor <;> linarith

end

/-- The entries of `x = c v` are multiples of `2^(-ν)`. -/
theorem MDen.scaled {v : Matrix (Fin n) (Fin f) ℚ} (hv : MDen (2 ^ (2 * (ν / 4))) v) {c : ℚ}
    (hc : ∃ m : ℤ, c = m / 2 ^ (ν / 4)) : MDen (2 ^ ν) (c • v) := by
  refine (MDen.smul (.grid hc) hv).of_dvd ?_
  rw [← pow_add]
  exact pow_dvd_pow 2 (by omega)

/-! ### The texts -/

section
variable {S : Interface} {ans : AllowedAnswers S} {N Θ Z : Matrix (Fin f) (Fin f) ℚ} {τ ε : ℚ} {Q : Op n f ℚ}
  {v : Matrix (Fin n) (Fin f) ℚ} {s : ℕ}

theorem chooseRoot_sure (h₁ : (1 / 2 ^ y : ℝ) • 1 ≤ re N) (hν : y + f + 10 ≤ ν) :
    (chooseRoot ν N).Sure ans fun S => IsRoot (re N) (re S) ∧ MDen (2 ^ ν) S :=
  .bind' (.step (.step ⟨isRoot_round h₁ hν, onGrid_roundMat _ _⟩))

theorem chooseFlat_sure (H : Indefinite n h ν K Θ τ) : (chooseFlat ν Θ τ).Sure ans (IsFlat ν Θ τ) :=
  .bind (diagonalize_sure H.symm H.fits) fun _ hE => .bind' (.step (.step (H.isFlat hE)))

theorem dualCase_sure (hQ : Fit h ν K Q) (hε : 1 / K ≤ ε) (hZ : Dual h (re Q) (re Z)) : (dualCase h ε ν Q Z).Sure ans
    fun o => DualStep 0.8 ε h (re Q) (re Z) (o.map re) ∧ ∀ P ∈ o, MDen (2 ^ ν) P := by
  have small := hQ.frob_dual hZ
  refine .bind (diagonalize_sure (isSymm_slack (symm_of_psd hQ.psd) (symm_of_psd hZ.psd)) (hQ.fits_slack small))
    fun Y hY => ?_
  obtain ⟨symm, bound, near⟩ := hQ.ups_near small hY
  refine .step_bind (.bind (diagonalize_sure symm (hQ.fits_ups bound)) fun U hU => .step_bind ?_)
  obtain ⟨no, restart⟩ := hQ.norm_ups near hU
  refine .ite (fun low => .pure ⟨no low, nofun⟩) fun high => ?_
  refine .bind (diagonalize_sure (isSymm_one.sub (symm.smul _)) (hQ.fits_gap bound)) fun gap hgap => .step_bind ?_
  exact .pure ⟨⟨restart high, hQ.stretch_near hε near hgap⟩, fun _ e => Option.some.inj e ▸ onGrid_roundMat _ _⟩

theorem chooseScale_onGrid : (chooseScale s ν v).Sure ans fun c => ∃ m : ℤ, c = m / 2 ^ (ν / 4) :=
  .bind' fun _ _ => .step_bind (.step ⟨_, rfl⟩)

theorem chooseScale_sure (hp : Prec n h ν K) (hd : Dims n f h) (hs : 1 ≤ s) {Q S : Op n f ℝ} (hQ : Q.PosSemidef)
    (hS : Primal h Q S) (hv : GoodV h Q S (re v)) : (chooseScale s ν v).Sure ans fun c =>
      ((s : ℝ) / 9 ≤ ‖re (c • v)‖ ∧ ‖re (c • v)‖ ≤ s / 8) ∧ ∃ m : ℤ, c = m / 2 ^ (ν / 4) := by
  refine .bind (diagonalize_sure (by simp [IsSymm]) (fits_gram hp hd hv)) fun E hE =>
    .bind' (.step ?_)
  have near := hE.norm
  rw [re_mul, re_transpose, l2_opNorm_transpose_mul] at near
  exact .step ⟨scale_spec hp hd hQ hS hv hs near, _, rfl⟩

end

variable {Γ : Ctx} {ν f n h s : Γ.ι → ℕ} {Z : ∀ i, Matrix (Fin (f i)) (Fin (f i)) ℚ} {Q : ∀ i, Op (n i) (f i) ℚ}

derive_poly Ψ [d₁, tt]
derive_poly bst [d₂, d₁, tt]
derive_poly slack tr₂ given (R := ℚ)

variable {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {K : Γ.ι → ℝ}
  {τ ε : Γ.ι → ℚ}

theorem feas_chooseRoot (hν : PolyU Γ ν) (hZ : Poly Γ Z) (pos : ∀ i, (re (Z i)).PosDef) :
    Feas Γ ans fun i => chooseRoot (ν i) (Z i) := by
  have enum := hZ.enum_of_matrix
  have root := poly_ldlRoot (A := fun i => (199 / 200 : ℚ) • Z i) hν (by poly)
    fun i => by rw [re_smul]; exact (pos i).smul (by norm_num)
  poly [chooseRoot]

theorem feas_chooseFlat (hν : PolyU Γ ν) (hZ : Poly Γ Z) (hτ : Poly Γ τ)
    (H : ∀ i, Indefinite (n i) (h i) (ν i) (K i) (Z i) (τ i)) : Feas Γ ans fun i => chooseFlat (ν i) (Z i) (τ i) := by
  refine .bind (feas_diagonalize hZ.enum_of_matrix hν hZ (fun i => (H i).symm) fun i => (H i).fits) ?_
  enter E hE diagonalized
  have values := Eigen.values.poly hE
  poly [flatCoords, roundVec]

theorem feas_dualCase (hn : PolyU Γ n) (hh : PolyU Γ h) (hε : Poly Γ ε) (hν : PolyU Γ ν) (hQ : Poly Γ Q) (hZ : Poly Γ Z)
    (fit : ∀ i, Fit (h i) (ν i) (K i) (Q i)) (dual : ∀ i, Dual (h i) (re (Q i)) (re (Z i))) :
    Feas Γ ans fun i => dualCase (h i) (ε i) (ν i) (Q i) (Z i) := by
  have hf := hZ.enum_of_matrix.un
  have hb := bst.poly hf.toPoly hh.toPoly
  have symm (i) := isSymm_slack (symm_of_psd (fit i).psd) (symm_of_psd (dual i).psd)
  have fits (i) := (fit i).fits_slack ((fit i).frob_dual (dual i))
  refine .bind (feas_diagonalize ((PolyEnum.fin hn).prod (.fin hf)) hν (slack.poly hQ hZ hn) symm fits) ?_
  enter Y hY diagonalized
  have near (i) := (fit i).ups_near ((fit i).frob_dual (dual i)) (diagonalize_sure (symm i) (fits i) _ (diagonalized i))
  have symm_ups (i) := (near i).1
  have bound (i) := (near i).2.1
  keep hΥ := (poly_pos hY).share fun positive => tr₂.poly positive hn.weaken hf.weaken
  refine .bind (feas_diagonalize (.fin hn) hν hΥ symm_ups fun i => (fit i).fits_ups (bound i)) ?_
  enter U hU eigen
  keep norm := Eigen.norm.poly hU
  have gap := feas_diagonalize (pace := pace) (ans := ans) (.fin hn) hν (by poly)
    (fun i => isSymm_one.sub ((symm_ups i).smul _)) fun i => (fit i).fits_gap (bound i)
  exact .ite (by poly) (by poly) (.bind gap.weakenSub (by poly))

theorem feas_chooseScale {v : ∀ i, Matrix (Fin (n i)) (Fin (f i)) ℚ} {Q S' : ∀ i, Op (n i) (f i) ℝ} (hf : PolyU Γ f)
    (hs : Poly Γ s) (hν : PolyU Γ ν) (hv : Poly Γ v) (hp : ∀ i, Prec (n i) (h i) (ν i) (K i))
    (hd : ∀ i, Dims (n i) (f i) (h i)) (good : ∀ i, GoodV (h i) (Q i) (S' i) (re (v i))) :
    Feas Γ ans fun i => chooseScale (s i) (ν i) (v i) := by
  refine .bind (feas_diagonalize (.fin hf) hν (by poly) (fun i => by simp [IsSymm])
    fun i => fits_gram (hp i) (hd i) (good i)) ?_
  poly

end QL.P04

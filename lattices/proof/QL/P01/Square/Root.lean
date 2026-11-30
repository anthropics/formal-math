/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Relaxed
public import QL.P01.Square.Filtered
import QL.P01.Square.Alpha
import QL.P01.Weyl.Product
import QL.P01.Constants
import QL.P01.Weyl.Dim
import QL.P01.Data.Flag
import QL.P01.Boot.Params
import QL.P01.Shape.Basic
import QL.P01.Square.Norms
import QL.Num.Logs.Basic

/-! # The square-root step on the lattices `L_ν` (Proposition 21.14): what holds of its numbers and its output -/

public section

namespace QL.Square

open Real
open scoped MatrixOrder

variable {δ : ℕ} {ν : Shape δ} {E : Type} [Field E] [NumberField E]

theorem one_le_mRoot (δ l : ℕ) : 1 ≤ mRoot δ l := Nat.succ_le_of_lt (by unfold mRoot; positivity)

@[sign] private theorem one_le_pathNorm (α : Path ν ν) : (1 : ℝ) ≤ ν.pathNorm α.tab :=
  mod_cast Shape.one_le_pathNorm α.dominant

theorem epsRoot_pos (α : Path ν ν) : 0 < epsRoot α := by
  unfold epsRoot; positivity

/-- Proof of 21.14, Step 1: these numbers satisfy the hypothesis of Lemma 21.9. -/
theorem le_epsRoot (α : Path ν ν) : nucNorm (sigmaOf ℂ α.R) * dimV α.shape / dimV ν ≤ epsRoot α := by
  have hd : (0 : ℝ) < dimV ν := mod_cast dimV_pos ν
  have nuclear_le : nucNorm (sigmaOf ℂ α.R) ≤ √(dimV ν) * √(ν.pathNorm α.tab) :=
    calc _ ≤ √(dimV ν) * √(pieceNorm Path.R α) := by
          rw [← sqrt_mul hd.le, pieceNorm, homInner_eq_len_sq]
          exact le_sqrt_of_sq_le ((tensor_norms _).1.trans
            (mul_le_mul_of_nonneg_right (mod_cast rank_sigmaOf_le α.R_mem) (sq_nonneg _)))
      _ ≤ _ := by gcongr; exact_mod_cast α.pieceNorm_le
  calc _ ≤ √(dimV ν) * √(ν.pathNorm α.tab) * dimV α.shape / dimV ν := by gcongr
    _ = epsRoot α := by
      rw [epsRoot]
      field_simp
      rw [sq_sqrt hd.le]

/-- Proof of 21.14, Step 2: `l / log (1 + l)` increases with `l`. -/
private theorem monotoneOn_div_log : MonotoneOn (fun x : ℝ => x / log (1 + x)) (Set.Ioi 0) := fun x hx y hy h => by
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have h1 := log_le_sub_one_of_pos (x := (1 + y) / (1 + x)) (by positivity)
  have h2 := one_sub_inv_le_log_of_pos (x := 1 + x) (by positivity)
  rw [log_div (by positivity) (by positivity),
    show (1 + y) / (1 + x) - 1 = (y - x) * (1 + x)⁻¹ by field_simp; ring] at h1
  rw [show 1 - (1 + x)⁻¹ = x * (1 + x)⁻¹ by field_simp; ring] at h2
  refine (div_le_div_iff₀ (log_pos (by linarith)) (log_pos (by linarith))).2 ?_
  nlinarith [mul_le_mul_of_nonneg_left h1 hx.le, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h)]

/-- Proof of 21.14, Step 2: `1 + log δ ≤ 2 log (1 + δ)`, as `e δ ≤ (1 + δ)²`. -/
private theorem one_add_log_le {δ : ℝ} (hδ : 0 < δ) : 1 + log δ ≤ 2 * log (1 + δ) := by
  have h : exp 1 * δ ≤ (1 + δ) ^ 2 := by nlinarith [exp_one_lt_d9, sq_nonneg (1 - δ)]
  logs

/-- Proof of 21.14, Step 2: the two bounds of Lemma 20.13 give `log Π ≤ δ² log (1 + l)`. -/
private theorem log_le_of_potential {δ l : ℕ} (hl : 1 ≤ l) (hδ : 1 ≤ δ) {P : ℝ} (h0 : 0 < P)
    (h1 : P ≤ ((l + δ - 1 : ℕ) : ℝ) ^ (δ * (δ - 1) / 2)) (h2 : log P ≤ (1 + log δ) * (l * (δ / 2))) :
    log P ≤ δ ^ 2 * log (1 + l) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hδ' : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  rcases le_or_gt l δ with h | h
  · have hL : 0 < log (1 + l : ℝ) := log_pos (by linarith)
    have hD : 0 < log (1 + δ : ℝ) := log_pos (by linarith)
    have e1 : (l : ℝ) / log (1 + l) ≤ δ / log (1 + δ) :=
      monotoneOn_div_log (show (0 : ℝ) < l by linarith) (show (0 : ℝ) < δ by linarith) (by exact_mod_cast h)
    calc log P ≤ 1 / 2 * (1 + log δ) * δ * l := by linarith
      _ = 1 / 2 * (1 + log δ) * δ * (l / log (1 + l)) * log (1 + l) := by field_simp
      _ ≤ 1 / 2 * (2 * log (1 + δ)) * δ * (δ / log (1 + δ)) * log (1 + l) := by
        gcongr; exact one_add_log_le (by linarith)
      _ = _ := by field_simp
  · have e1 : ((l + δ - 1 : ℕ) : ℝ) ≤ 2 * l := by exact_mod_cast (by omega : l + δ - 1 ≤ 2 * l)
    have e3 : P ≤ (1 + l) ^ δ ^ 2 :=
      calc P ≤ (2 * l) ^ (δ * (δ - 1) / 2) := h1.trans (pow_le_pow_left₀ (by positivity) e1 _)
        _ ≤ (2 * l) ^ (δ ^ 2 / 2 : ℝ) := pow_pairs_le_rpow (by linarith) δ
        _ ≤ ((1 + l) ^ 2) ^ (δ ^ 2 / 2 : ℝ) := by gcongr; nlinarith
        _ = _ := sq_rpow_half (by positivity) δ
    simpa using log_le_log h0 e3

/-- Proof of 21.14, Step 2: `log Π(α) ≤ δ² log (1 + l)`. -/
theorem log_pathNorm_le_sq (h0 : ν ≠ 0) (α : Path ν ν) : log (ν.pathNorm α.tab) ≤ δ ^ 2 * log (1 + ν.cols) := by
  have hδ := Shape.rank_pos h0
  have hl := Shape.cols_pos.2 h0
  refine log_le_of_potential hl hδ (zero_lt_one.trans_le (one_le_pathNorm α)) ?_
    ((Shape.potential α.dominant).2.trans ?_)
  · rw [Nat.cast_sub (by omega)]
    exact_mod_cast (Shape.potential α.dominant).1.trans (Int.cast_le.2 ν.ddProd_le)
  · have h : 2 * ∑ i, min (ν.len i) (δ - ν.len i) ≤ ν.cols * δ := by
      simpa [Finset.mul_sum] using Finset.sum_le_card_nsmul .univ (fun i => 2 * min (ν.len i) (δ - ν.len i)) δ
        fun i _ => by have := ν.len_le i; omega
    have h : (2 : ℝ) * (∑ i, min (ν.len i) (δ - ν.len i) : ℕ) ≤ ν.cols * δ := mod_cast h
    exact mul_le_mul_of_nonneg_left (by linarith) (add_nonneg zero_le_one (log_natCast_nonneg δ))

/-- Proof of Proposition 21.14: `λ(α) ≤ 2 ν`, by Theorem 20.16 (a). -/
theorem shape_le_two_smul (α : Path ν ν) : α.shape ≤ 2 • ν := two_smul ℕ ν ▸ α.shape_le

/-- Proof of Proposition 21.14: `λ(α)` has at most `2 l` columns, by Theorem 20.16 (a). -/
theorem cols_shape_le (α : Path ν ν) : α.shape.cols ≤ 2 * ν.cols := two_mul ν.cols ▸ α.cols_shape_le

/-- Proof of 21.14, Step 3: `#𝒜(ν,ν) ≤ (1 + l)^(δ²/2)`. -/
theorem card_path_le : (Fintype.card (Path ν ν) : ℝ) ≤ (1 + ν.cols) ^ (δ ^ 2 / 2 : ℝ) :=
  le_trans (mod_cast Path.card_le ν ν) (dimV_le_rpow le_rfl)

/-- Proof of 21.14, Step 3: `ε_α ≤ (1 + 2 l)^(δ²/2) Π(α)^(1/2)`. -/
theorem epsRoot_le_mul (α : Path ν ν) :
    epsRoot α ≤ (1 + 2 * ν.cols) ^ (δ ^ 2 / 2 : ℝ) * √(ν.pathNorm α.tab) :=
  mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀
    (one_le_sqrt.2 (mod_cast dimV_pos ν)))).trans (dimV_le_rpow (mod_cast cols_shape_le α))) (sqrt_nonneg _)

/-- Proof of 21.14, Step 3: `ε_α ≤ (1 + l)^(2 δ²)` by Step 2, as `1 + 2 l ≤ (1 + l)²`. -/
theorem epsRoot_le_pow (h0 : ν ≠ 0) (α : Path ν ν) : epsRoot α ≤ (1 + ν.cols) ^ (2 * δ ^ 2) := by
  have square : (1 + 2 * ν.cols : ℝ) ≤ (1 + ν.cols) ^ 2 := by nlinarith
  have root_le : √(ν.pathNorm α.tab) ≤ (1 + ν.cols) ^ δ ^ 2 := by
    logs [one_le_pathNorm α, log_pathNorm_le_sq h0 α]
  calc epsRoot α ≤ (1 + 2 * ν.cols) ^ (δ ^ 2 / 2 : ℝ) * √(ν.pathNorm α.tab) := epsRoot_le_mul α
    _ ≤ ((1 + ν.cols) ^ 2) ^ (δ ^ 2 / 2 : ℝ) * (1 + ν.cols) ^ δ ^ 2 := by gcongr
    _ = _ := by rw [sq_rpow_half (by positivity), ← pow_add, two_mul]

/-- Proof of 21.14, Step 3: `Θ₀(N, m_Z)² / Θ₀(N)² = log (2 N m_Z) / log (2 N²) ≤ 1 + 2 log m_Z`, as
`log (2 N²) ≥ 1/2`. -/
theorem Theta0_sq_div {N mZ : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ mZ) :
    Theta0 N mZ ^ 2 / Theta0 N N ^ 2 = log (2 * N * mZ) / log (2 * N ^ 2) ∧
      log (2 * N * mZ) / log (2 * N ^ 2) ≤ 1 + 2 * log mZ := by
  have half_le : 1 / 2 ≤ log (2 * N ^ 2) := by logs
  have split : log (2 * N * mZ) ≤ log (2 * N ^ 2) + log mZ := by logs
  constructor
  · rw [Theta0, Theta0, mul_pow, mul_pow _ (√_), mul_assoc 2 N N, ← sq, sq_sqrt (log_nonneg (by nlinarith)),
      sq_sqrt (by linarith), mul_div_mul_left _ _ (by positivity)]
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [log_nonneg hm]

/-- Proof of 21.14, Step 3, last line: the factors above give the constant `6`. -/
private theorem log_le_of_le {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) (hδ : 2 ≤ δ) {s Ω : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 2 ^ 9 * (1 + l) ^ (δ ^ 2 / 2 : ℝ) * (1 + l) ^ (δ ^ 2 / 2 : ℝ) * Theta0 N (mRoot δ l) *
      (1 + l) ^ (2 * δ ^ 2) * exp (Ω / 2)) : log s - Ω / 2 - theta0 N ≤ 6 * δ ^ 2 * log (1 + l) := by
  have hl' : (1 : ℝ) ≤ l := mod_cast hl
  have hN' : (1 : ℝ) ≤ N := mod_cast hN
  have hm : (1 : ℝ) ≤ mRoot δ l := mod_cast one_le_mRoot δ l
  have log_s : log s ≤ 9 * log 2 + 3 * (δ ^ 2 * log (1 + l)) + log (Theta0 N (mRoot δ l)) + Ω / 2 := by logs
  have log_ratio := log_le_sub_one_of_pos (x := Theta0 N (mRoot δ l) ^ 2 / Theta0 N N ^ 2 / 2 ^ 4) (by positivity)
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity), log_pow, log_pow, log_pow,
    (Theta0_sq_div hN' hm).1] at log_ratio
  have ratio_le := (Theta0_sq_div hN' hm).2
  have log_mRoot : log (mRoot δ l : ℝ) ≤ 2 * log 2 + 2 * (δ ^ 2 * log (1 + l)) := by
    have : (mRoot δ l : ℝ) ≤ 2 ^ 2 * (1 + l) ^ (2 * δ ^ 2) := by
      unfold mRoot
      push_cast
      rw [pow_mul]
      gcongr <;> nlinarith
    logs
  have large : 2 ^ 2 * log 2 ≤ δ ^ 2 * log (1 + l : ℝ) := by gcongr; exacts [mod_cast hδ, by linarith]
  push_cast at log_s log_ratio
  rw [theta0]
  linarith [log_two_gt_d9]

variable (U : LatData E (Fin δ)) {ϖ : Path ν ν → Matrix (SST ν × SST ν) (SST ν × SST ν) E}

theorem valid_rootFiltered (hϖ : IsProj U Path.R ϖ) : (rootFiltered U ϖ).Valid (U.weyl ν).lat :=
  ((filtered_spaces U (decompHyp_path ν ν)).2 _ ϖ le_epsRoot hϖ).1.1

/-- Proof of 21.14, Step 1: `m_Z` bounds the numbers of elements of the sets `Z_(α,v)`. -/
theorem card_Z_rootFiltered (hϖ : IsProj U Path.R ϖ) (α : Path ν ν) (v : Place E) :
    ((rootFiltered U ϖ).Z α v).card ≤ mRoot δ ν.cols := by
  refine (((filtered_spaces U (decompHyp_path ν ν)).2 _ ϖ le_epsRoot hϖ).1.2 α v).trans (Nat.mul_le_mul_left 4 ?_)
  rcases max_choice (dimV ν) (dimV α.shape) with e | e <;> rw [e]
  all_goals refine (Weyl.dimV_sq_le_pow _).trans (by gcongr; have := cols_shape_le α; omega)

/-- Proof of 21.14, Step 1: `3/5 s T = 3/4 X rk(L_ν) T ≤ rk(L_ν) F ≤ s T` for `s = 5/4 X rk L_ν`. -/
private theorem three_fifths {X s : ℚ} (hs : s = 5 / 4 * X * dimV ν) {F T : Matrix (SST ν) (SST ν) E}
    (lo : TotLe (((3 / 4 * X : ℚ) : E) • T) F) (hi : TotLe F (((5 / 4 * X : ℚ) : E) • T)) :
    ((3 / 5 * s : ℚ) : E) • T = ((3 / 4 * X * dimV ν : ℚ) : E) • T ∧
      TotLe (((3 / 4 * X * dimV ν : ℚ) : E) • T) ((dimV ν : E) • F) ∧ TotLe ((dimV ν : E) • F) ((s : E) • T) := by
  have hF (v : Place E) : ((dimV ν : E) • F).map v = (dimV ν : ℝ) • F.map v := by
    rw [Matrix.map_smul_ringHom, map_natCast]
  subst hs
  refine ⟨by congr 2; ring, smul_totLe_iff.2 fun v => ?_, totLe_smul_iff.2 fun v => ?_⟩ <;> rw [hF]
  · refine le_of_eq_of_le ?_ (smul_le_smul_of_nonneg_left (smul_totLe_iff.1 lo v) (Nat.cast_nonneg _))
    rw [smul_smul]
    congr 1
    push_cast
    ring
  · refine (smul_le_smul_of_nonneg_left (totLe_smul_iff.1 hi v) (Nat.cast_nonneg _)).trans_eq ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring

/-- Proof of 21.14, Step 1: for `X > 0` and an integral form `F` as Corollary 19.6 returns it, `(F, s T, s)` with
`s = 5/4 X rk L_ν` is a majorized form that satisfies the first part of (17.2). -/
theorem ofForm_spec {X : ℚ} (hX : 0 < X) {F : Matrix (SST ν) (SST ν) E} (hF : (U.weyl ν).lat.IsIntegralForm F)
    (lo : TotLe (((3 / 4 * X : ℚ) : E) • ssForm ν U.T) F) (hi : TotLe F (((5 / 4 * X : ℚ) : E) • ssForm ν U.T))
    {s : ℚ} (e : s = 5 / 4 * X * dimV ν) : (U.weylN ν).IsMajorized (.ofForm F (ssForm ν U.T) s) ∧
      TotLe (((3 / 10 * s : ℚ) : E) • ssForm ν U.T) ((dimV ν : E) • F) ∧
      TotLe ((dimV ν : E) • F) ((s : E) • ssForm ν U.T) := by
  have hs : 0 < s := by rw [e]; positivity
  have hs' : (0 : ℝ) < s := mod_cast hs
  obtain ⟨h1, h2, h3⟩ := three_fifths e lo hi
  refine ⟨e ▸ NLat.IsMajorized.ofForm (S := U.weylN ν) hF (totLe_smul_iff.1 hi) (by simp [dimV_eq_card]) (e ▸ hs),
    smul_totLe_iff.2 fun v => le_trans ?_ (smul_totLe_iff.1 (h1 ▸ h2) v), h3⟩
  exact smul_le_smul_of_nonneg_right (by push_cast; linarith) ((U.weylN ν).totPos v).posSemidef.nonneg

/-- Proof of 21.14, Step 3: `s ≤ 2⁹ #𝒜(ν,ν) rk(L_ν) Θ₀(N, m_Z) max ε_α e^(Ω/2)`, for every bound `ε` of the `ε_α`. -/
theorem s_le {N : ℕ} (hN : 1 ≤ N) {Ω : ℝ} {s ρ : Path ν ν → ℚ} (hs : ∀ α, log (s α) ≤ Ω)
    (hρ : ∀ α, Near (ρ α) (Theta0 N (mRoot δ ν.cols) * epsRoot α * √(s α))) {X : ℚ}
    (hX : Near X (16 * ∑ α, (ρ α : ℝ))) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ∀ α : Path ν ν, epsRoot α ≤ ε) :
    (5 / 4 * X * dimV ν : ℝ) ≤
      2 ^ 9 * Fintype.card (Path ν ν) * dimV ν * Theta0 N (mRoot δ ν.cols) * ε * exp (Ω / 2) := by
  have hT := Theta0_pos (N := N) (mZ := mRoot δ ν.cols) (mod_cast hN) (mod_cast one_le_mRoot ..)
  have h1 (α) : (ρ α : ℝ) ≤ 4 * (Theta0 N (mRoot δ ν.cols) * ε * exp (Ω / 2)) := (hρ α).le_four.trans (by
    gcongr
    exacts [hε α, exp_half Ω ▸ sqrt_le_sqrt (le_exp_of_log_le (hs α))])
  have h2 := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => h1 α
  rw [Finset.card_univ, nsmul_eq_mul] at h2
  calc _ ≤ 2 * (4 * (16 * (Fintype.card (Path ν ν) * (4 * (Theta0 N (mRoot δ ν.cols) * ε * exp (Ω / 2)))))) *
        (dimV ν : ℝ) := by
          gcongr
          exacts [by norm_num, hX.le_four.trans (by gcongr)]
    _ = _ := by ring

/-- Proof of 21.14, Steps 1 and 3: the output of the square-root step. -/
theorem isRoot_ofForm (hδ : 2 ≤ δ) (h0 : ν ≠ 0) {N : ℕ} (hN : 1 ≤ N) {Ω : ℝ} {s ρ : Path ν ν → ℚ}
    (hs : ∀ α, log (s α) ≤ Ω) (hρ : ∀ α, Near (ρ α) (Theta0 N (mRoot δ ν.cols) * epsRoot α * √(s α))) {X : ℚ}
    (hX : Near X (16 * ∑ α, (ρ α : ℝ))) {F : Matrix (SST ν) (SST ν) E} (hF : (U.weyl ν).lat.IsIntegralForm F)
    (lo : TotLe (((3 / 4 * X : ℚ) : E) • ssForm ν U.T) F) (hi : TotLe F (((5 / 4 * X : ℚ) : E) • ssForm ν U.T)) :
    IsRoot U N Ω (.ofForm F (ssForm ν U.T) (5 / 4 * X * dimV ν)) := by
  have hT := Theta0_pos (N := N) (mZ := mRoot δ ν.cols) (mod_cast hN) (mod_cast one_le_mRoot ..)
  obtain ⟨h1, h2, h3⟩ := ofForm_spec U (mod_cast hX.pos) hF lo hi rfl
  have h4 := log_le_of_le (Ω := Ω) hN (Shape.cols_pos.2 h0) hδ (by positivity)
    ((s_le hN hs hρ hX (by positivity) (epsRoot_le_pow h0)).trans
      (by gcongr; exacts [card_path_le, dimV_le_rpow le_rfl]))
  refine ⟨h1, rfl, h2, h3, ?_⟩
  simp only [MForm.logBound, MForm.ofForm, Boot.zErr, Const.values.1]
  push_cast
  linarith

end QL.Square

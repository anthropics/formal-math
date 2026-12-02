/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Minimal.Lemma2Setup

/-!
# Lemma 3.2(c) of the paper: Split

Paper, Lemma 3.2(c) and its proof (condensed): "(c) *Split.* For A± ∈ I₁(t) some G ∈ I₁(S) has ‖G − A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊‖ ≤ 24Lτ.
*Proof.* Let σ = E₊ − E₋, Z = xσ. Then ‖y − Z‖ ≤ 2τ, ‖y‖ ≤ 2, Z² ± xZ = 2x²E±. So
W± = ½(y² ± Sy) ∈ S²ℂ[S] (as y = S^d/ε) and ‖W± − x²E±‖ ≤ ½(6τ + 3τ). Put
G₀ = Σ± p_{A±}(S) W± and C = Σ± p_{A±}(x) x² E± = A₋ ⊕ 0 ⊕ ⋯ ⊕ A₊. By (1),
‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β := 12Lτ. As ‖C‖ ≤ 1, G = G₀/(1 + β) ∈ I₁(S) and ‖G − C‖ ≤ 24Lτ."

Lean: `split` below proves this statement, for any `S` with the properties that the proof of Lemma 3.2 provides (listed in
`split`'s docstring), with `sepOp d A₊ A₋` for `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` and the constant `24 * L * τ`,
following the same route: `sigma`, `Zop` (= xσ), `norm_y_sub_Z_le` (‖y − Z‖ ≤ 2τ), `norm_yOp_le_two`,
`Z_sq_add_smul_xZ` (Z² + eZx = 2x²E_e for e = ±1), `Wop`, `Wop_mem` (W± ∈ S²ℂ[S] from S^d = εy),
`norm_W_sub_le`, then `G₀`, `β = 12Lτ` and `G = G₀/(1+β)`.
The constants are the paper's: ‖y² − Z²‖ ≤ ‖y‖‖y − Z‖ + ‖y − Z‖‖Z‖ ≤ 6τ and
‖Sy − xZ‖ = ‖S(y − Z) + (S − x)Z‖ ≤ 2τ + τ = 3τ (using ‖S‖ ≤ 1 from (a)), so
‖W± − x²E±‖ ≤ ½(6τ + 3τ), each sign contributes (9/2 + 1)Lτ, and ‖G₀ − C‖ ≤ 11Lτ ≤ β = 12Lτ.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section NormAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The following proof tracks that of `norm_mul_le_of_le` in Mathlib,
-- Mathlib/Analysis/Normed/Ring/Basic.lean:
--   Copyright (c) 2018 Patrick Massot. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Patrick Massot, Johannes Hölzl
theorem norm_mul_le_of_le {A B : E →L[ℂ] E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem norm_smul_half (A : E →L[ℂ] E) : ‖(1 / 2 : ℂ) • A‖ = ‖A‖ / 2 := by
  rw [norm_smul]
  simp
  ring

/-- The norm computation of (c) in the abstract: the paper's "‖W± − x²E±‖ ≤ ½(6τ + 3τ)" for
`W = ½(y² + e Sy)` against `½(Z² + e xZ)`, from `‖y‖ ≤ 2, ‖Z‖ ≤ 1, ‖S‖ ≤ 1, ‖y − Z‖ ≤ 2τ, ‖S − x‖ ≤ τ`. -/
theorem norm_W_sub_aux (y Z S x : E →L[ℂ] E) (e : ℂ) (he : ‖e‖ = 1) (τ : ℝ)
    (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1) (hS1 : ‖S‖ ≤ 1) (hyZ : ‖y - Z‖ ≤ 2 * τ) (hS : ‖S - x‖ ≤ τ) :
    ‖(1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z))‖ ≤
      (6 * τ + 3 * τ) / 2 := by
  -- ‖y² − Z²‖ = ‖y(y − Z) + (y − Z)Z‖ ≤ 2·2τ + 2τ·1
  have h1 : ‖y * y - Z * Z‖ ≤ 6 * τ := by
    have : y * y - Z * Z = y * (y - Z) + (y - Z) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hy hyZ
    have k2 := norm_mul_le_of_le hyZ hZ
    linarith
  -- ‖Sy − xZ‖ = ‖S(y − Z) + (S − x)Z‖ ≤ 1·2τ + τ·1
  have h2 : ‖S * y - x * Z‖ ≤ 3 * τ := by
    have : S * y - x * Z = S * (y - Z) + (S - x) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hS1 hyZ
    have k2 := norm_mul_le_of_le hS hZ
    linarith
  have hid : (1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z)) =
      (1 / 2 : ℂ) • ((y * y - Z * Z) + e • (S * y - x * Z)) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hid, norm_smul_half]
  have h3 : ‖y * y - Z * Z + e • (S * y - x * Z)‖ ≤ 6 * τ + 3 * τ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, one_mul]
    linarith
  linarith

/-- `A(W − W') + (A − B)W' = AW − BW'` with the corresponding norm bound. -/
theorem norm_mul_sub_mul_le (A B W W' : E →L[ℂ] E) {a c w δ : ℝ} (hA : ‖A‖ ≤ a)
    (hAB : ‖A - B‖ ≤ c) (hW : ‖W - W'‖ ≤ δ) (hW' : ‖W'‖ ≤ w) :
    ‖A * W - B * W'‖ ≤ a * δ + c * w := by
  have : A * W - B * W' = A * (W - W') + (A - B) * W' := by rw [mul_sub, sub_mul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hA hW
  have k2 := norm_mul_le_of_le hAB hW'
  linarith

end NormAlgebra

section Split

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- `σ_j`: `+1` on the last slot, `−1` on slot 0, `0` elsewhere (the diagonal of `σ = E₊ − E₋`). -/
def sigma (d : ℕ) (j : Fin (d + 1)) : ℂ := if j = Fin.last d then 1 else if j = 0 then -1 else 0

/-- Paper: `Z = xσ`, i.e. `(Z v)_j = σ_j t v_j`. -/
def Zop (d : ℕ) (t : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun j => sigma d j • t)

/-- `x² E_s` for a slot `s`: `t²` in slot `s`, zero elsewhere. -/
def x2E (d : ℕ) (t : K →L[ℂ] K) (s : Fin (d + 1)) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => if j = s then t * t else 0)

/-- Paper: `W± = ½ (y² ± S y)`, with `e = ±1`. -/
def Wop (y S : Pw d K →L[ℂ] Pw d K) (e : ℂ) : Pw d K →L[ℂ] Pw d K :=
  (1 / 2 : ℂ) • (y * y + e • (S * y))

theorem sigma_last : sigma d (Fin.last d) = 1 := by
  unfold sigma; rw [ite_eq_left rfl]

theorem sigma_zero (hd : 1 ≤ d) : sigma d 0 = -1 := by
  unfold sigma; rw [ite_eq_right (zero_ne_last hd), ite_eq_left rfl]

theorem sigma_other {j : Fin (d + 1)} (hl : j ≠ Fin.last d) (h0 : j ≠ 0) : sigma d j = 0 := by
  unfold sigma; rw [ite_eq_right hl, ite_eq_right h0]

omit [FiniteDimensional ℂ K] in
theorem Zop_eq (hd : 1 ≤ d) (t : K →L[ℂ] K) : Zop d t = lift d t * (Eplus d K - Eminus d K) := by
  unfold Zop lift Eplus Eminus
  rw [coord_sub, coord_mul]
  refine coord_congr fun j => ?_
  by_cases hl : j = Fin.last d
  · subst hl
    rw [sigma_last, ite_eq_left rfl, ite_eq_right (zero_ne_last hd).symm, sub_zero, mul_one, one_smul]
  · by_cases h0 : j = 0
    · subst h0
      rw [sigma_zero hd, ite_eq_right hl, ite_eq_left rfl, zero_sub, mul_neg, mul_one, neg_one_smul]
    · rw [sigma_other hl h0, ite_eq_right hl, ite_eq_right h0, sub_zero, mul_zero, zero_smul]

theorem norm_sigma_le_one (j : Fin (d + 1)) : ‖sigma d j‖ ≤ 1 := by
  unfold sigma; split_ifs <;> simp

/-- `σ_j² + σ_j = 2·[j = last]`. -/
theorem sigma_rel_plus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + 1 * sigma d j = if j = Fin.last d then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, ite_eq_left rfl]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, ite_eq_right hl]; norm_num
    · rw [sigma_other hl h0, ite_eq_right hl]; norm_num

/-- `σ_j² − σ_j = 2·[j = 0]`. -/
theorem sigma_rel_minus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + (-1) * sigma d j = if j = 0 then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, ite_eq_right (zero_ne_last hd).symm]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, ite_eq_left rfl]; norm_num
    · rw [sigma_other hl h0, ite_eq_right h0]; norm_num

omit [FiniteDimensional ℂ K] in
/-- Paper: "Z² ± xZ = 2x²E±", as `Z² + e•(xZ) = 2 • x²E_s` whenever `σ_j² + eσ_j = 2·[j = s]`. -/
theorem Z_sq_add_smul_xZ (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    Zop d t * Zop d t + e • (lift d t * Zop d t) = (2 : ℂ) • x2E d t s := by
  unfold Zop lift x2E
  rw [coord_mul, coord_mul, coord_smul, coord_add, coord_smul]
  refine coord_congr fun j => ?_
  have h := hrel j
  rw [smul_mul_smul_comm, mul_smul_comm, smul_smul, ← add_smul, ← sq, h]
  split_ifs <;> simp

omit [FiniteDimensional ℂ K] in
theorem norm_Zop_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) : ‖Zop d t‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (norm_sigma_le_one j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [FiniteDimensional ℂ K] in
theorem norm_x2E_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (s : Fin (d + 1)) : ‖x2E d t s‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  split_ifs
  · exact norm_mul_le_of_le ht ht |>.trans (by norm_num)
  · simp

omit [FiniteDimensional ℂ K] in
theorem norm_yDiag_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) : ‖yDiag t u‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (hu j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- Paper: "‖y‖ ≤ 2" (from `|u_j| ≤ 1`, `‖t‖ ≤ 1`, `‖η‖ ≤ 1`). -/
theorem norm_yOp_le_two (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (η : ℂ) (hη : ‖η‖ ≤ 1) : ‖yOp t u η‖ ≤ 2 := by
  unfold yOp
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_yDiag_le t ht u hu
  have h2 : ‖η • shift d K‖ ≤ 1 :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _)
      zero_le_one).trans (by norm_num))
  linarith

/-- Paper: "‖y − Z‖ ≤ 2τ". -/
theorem norm_y_sub_Z_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ) :
    ‖yOp t u η - Zop d t‖ ≤ 2 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have e1 : yOp t u η - Zop d t = coord (fun j => (u j - sigma d j) • t) + η • shift d K := by
    unfold yOp yDiag Zop
    rw [add_sub_right_comm, coord_sub]
    congr 1
    exact coord_congr fun j => (sub_smul _ _ _).symm
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => (u j - sigma d j) • t)‖ ≤ τ := by
    refine norm_coord_le _ _ fun j => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma_last, hul, sub_self, norm_zero]; exact hτ
    · by_cases h0 : j = 0
      · subst h0; rw [sigma_zero hd, hu0, sub_self, norm_zero]; exact hτ
      · rw [sigma_other hl h0, sub_zero]; exact hu j h0 hl
  have h2 : ‖η • shift d K‖ ≤ τ :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _) hτ).trans
      (by simp))
  linarith

/-- Paper: "W± ∈ S²ℂ[S] (as y = S^d/ε)". -/
theorem Wop_mem {S y : Pw d K →L[ℂ] Pw d K} {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0)
    (hpow : S ^ q = ε • y) (e : ℂ) : Wop y S e ∈ Alg2 S := by
  have hy : y = ε⁻¹ • S ^ q := by
    rw [hpow, smul_smul, inv_mul_cancel₀ hε, one_smul]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  unfold Wop
  refine smul_mem_Alg2 _ (add_mem_Alg2 ?_ (smul_mem_Alg2 _ ?_))
  · rw [hy, smul_mul_smul_comm, ← pow_add, show r + 1 + (r + 1) = 2 * r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)
  · rw [hy, mul_smul_comm, ← pow_succ', show r + 1 + 1 = r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)

omit [FiniteDimensional ℂ K] in
/-- `x²E_s = ½ (Z² + e xZ)`. -/
theorem x2E_eq (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    x2E d t s = (1 / 2 : ℂ) • (Zop d t * Zop d t + e • (lift d t * Zop d t)) := by
  rw [Z_sq_add_smul_xZ t e s hrel, smul_smul]
  norm_num

/-- Paper: "‖W± − x²E±‖ ≤ ½(6τ + 3τ)". -/
theorem norm_W_sub_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    ‖Wop (yOp t u η) S e - x2E d t s‖ ≤ (6 * τ + 3 * τ) / 2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0]; simp
    by_cases hl : j = Fin.last d
    · rw [hl, hul]; simp
    exact (hu j h0 hl).trans hτ1
  rw [x2E_eq t e s hrel, Wop]
  exact norm_W_sub_aux _ _ _ _ e he τ (norm_yOp_le_two t ht u hu1 η (hη.trans hτ1))
    (norm_Zop_le t ht) hS1 (norm_y_sub_Z_le hd t ht u hu0 hul τ hu η hη) hS

/-- One sign of (c): for `A = p(t)t²` with `Σ(i+1)|c_i| ≤ L` (as for `A ∈ I₁(t)` under `CoeffBound t L`),
`G_e := p(S) W_e` is in `S²ℂ[S]` and within `(9/2 + 1)Lτ` of `p(x) x² E_s` = "A in slot s"
(Paper: "By (1)"). -/
theorem split_one_sign (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0)
    (L : ℝ) (p : ℂ[X]) (hp : l1 p + ell p ≤ L) (A : K →L[ℂ] K) (hA : A = aeval t (X ^ 2 * p)) :
    aeval S p * Wop (yOp t u η) S e ∈ Alg2 S ∧
    ‖aeval S p * Wop (yOp t u η) S e - coord (fun j => if j = s then A else 0)‖
      ≤ (9 / 2 + 1) * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL : 0 ≤ L := (add_nonneg (l1_nonneg p) (ell_nonneg p)).trans hp
  refine ⟨aeval_mul_mem_Alg2 p (Wop_mem hq hε hpow e), ?_⟩
  have hx : ‖lift d t‖ ≤ 1 := (norm_lift_le t).trans ht
  -- C_e = p(x) x² E_s
  have hC : coord (fun j => if j = s then A else 0) = aeval (lift d t) p * x2E d t s := by
    rw [aeval_lift]
    unfold lift x2E
    rw [coord_mul]
    refine coord_congr fun j => ?_
    split_ifs
    · rw [hA, mul_comm (X ^ 2) p, map_mul, map_pow, aeval_X, pow_two]
    · rw [mul_zero]
  rw [hC]
  -- ‖p(S)(W − x²E) + (p(S) − p(x)) x²E‖ ≤ L · 9τ/2 + Lτ · 1
  have h := norm_mul_sub_mul_le (aeval S p) (aeval (lift d t) p) (Wop (yOp t u η) S e) (x2E d t s)
    (norm_aeval_le_of_coeff hp S hS1) (norm_aeval_sub_le_of_coeff hp S (lift d t) hS1 hx)
    (norm_W_sub_le hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 e he s hrel) (norm_x2E_le t ht s)
  have k3 : L * ‖S - lift d t‖ * 1 ≤ L * τ := by
    rw [mul_one]; exact mul_le_mul_of_nonneg_left hS hL
  linarith

/-- **Lemma 3.2(c) (Split)** of the paper, for the operator `S` built in the proof of Lemma 3.2: for `A₊, A₋ ∈ I₁(t)` there
is `G ∈ I₁(S)` with `‖G − (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊)‖ ≤ 24 L τ`.  Hypotheses: `D = d + 1 ≥ 2`, `‖t‖ ≤ 1`,
`u` as in Lemma 3.1 with bound `τ ≤ 1`, the shift weight `η` with `‖η‖ ≤ τ` (the paper takes `η = τ`),
`‖S − x‖ ≤ τ`, `‖S‖ ≤ 1`, `S^q = ε y` with `ε ≠ 0`, `q ≥ 1`, and `CoeffBound t L` (i.e. `L = L(t)`). -/
theorem split (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (L : ℝ) (hL : CoeffBound t L) (Ap Am : K →L[ℂ] K) (hAp : Ap ∈ I1 t) (hAm : Am ∈ I1 t) :
    ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL1 : 1 ≤ L := hL.1
  obtain ⟨pp, hpp, hppL⟩ := hL.2 Ap hAp
  obtain ⟨pm, hpm, hpmL⟩ := hL.2 Am hAm
  -- G₀ = G₊ + G₋, C = C₊ + C₋
  set Gp := aeval S pp * Wop (yOp t u η) S 1
  set Gm := aeval S pm * Wop (yOp t u η) S (-1)
  set Cp : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = Fin.last d then Ap else 0)
  set Cm : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = 0 then Am else 0)
  set C := sepOp d Ap Am
  obtain ⟨hGp, hGp'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow 1
    (by simp) (Fin.last d) (sigma_rel_plus hd) L pp hppL Ap hpp
  obtain ⟨hGm, hGm'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow (-1)
    (by simp) 0 (sigma_rel_minus hd) L pm hpmL Am hpm
  have hC : C = Cp + Cm := by
    simp only [C, Cp, Cm, sepOp, coord_add]
    refine coord_congr fun j => ?_
    by_cases hl : j = Fin.last d
    · subst hl; simp [(zero_ne_last hd).symm]
    · simp [hl]
  -- Paper: ‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β := 12Lτ
  set β : ℝ := 12 * L * τ
  have hβ : 0 ≤ β := by positivity
  have hG0C : ‖(Gp + Gm) - C‖ ≤ β := by
    have : Gp + Gm - C = (Gp - Cp) + (Gm - Cm) := by rw [hC]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ 12 * L * τ
    nlinarith
  -- Paper: "As ‖C‖ ≤ 1, G = G₀/(1+β) ∈ I₁(S) and ‖G − C‖ ≤ β‖G‖ + β ≤ 24Lτ."
  have hC1 : ‖C‖ ≤ 1 := norm_sepOp_le Ap Am 1 hAp.2 hAm.2
  have hc0 : (0 : ℝ) < 1 + β := by positivity
  set c : ℝ := (1 + β)⁻¹
  have hcβ : (c : ℂ) + (c : ℂ) * (β : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    have : c + c * β = 1 := by
      rw [show c + c * β = c * (1 + β) by ring]
      exact inv_mul_cancel₀ hc0.ne'
    rw [this, Complex.ofReal_one]
  refine ⟨(c : ℂ) • (Gp + Gm), ⟨smul_mem_Alg2 _ (add_mem_Alg2 hGp hGm), ?_⟩, ?_⟩
  · -- ‖G‖ ≤ (‖C‖ + β)/(1 + β) ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0, mul_one]
    have := norm_le_norm_add_norm_sub' (Gp + Gm) C
    linarith
  · -- ‖G − C‖ = ‖G₀ − C − βC‖/(1 + β) ≤ 2β/(1 + β) ≤ 24Lτ
    have hid : (c : ℂ) • (Gp + Gm) - C = (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) := by
      have e1 : (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) =
          (c : ℂ) • (Gp + Gm) - ((c : ℂ) • C + ((c : ℂ) * (β : ℂ)) • C) := by
        rw [smul_sub, smul_sub, smul_smul]
        abel
      rw [e1]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      rw [add_apply, smul_apply, smul_apply, ← add_smul, hcβ, one_smul]
    rw [hid, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have : β * ‖C‖ ≤ β := mul_le_of_le_one_right hβ hC1
    show _ ≤ (1 + 12 * L * τ) * (24 * L * τ)
    nlinarith

end Split

end IspMinimal

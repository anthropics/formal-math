/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Forms.Embedding
public import QL.LinAlg.Form.Integer
import QL.LinAlg.Matrix.Inverse
import QL.LinAlg.Positive.Factor
import QL.Num.Round.Log
import QL.Lattice.Reduce.Gram.FullRank
import QL.LinAlg.Hermite.Basic
import QL.LinAlg.Hermite.Algorithm
import QL.Lattice.Reduce.Gram.Plane
public import QL.LinAlg.Gram.Definite
import QL.Analysis.Operator.Form

/-! # The lattices of the decoders (Propositions 6.3 and 27.1, Steps 1 and 3)

`Λ = ℤ^m` with the Gram matrix `G`; points of `Λ_ℚ` are given by coordinates, the rows of `W` are the products of the
`χ_i` with the basis. Proposition 6.3 is the case `q = ⌈48 m^(3/2)⌉`, `τ = 1/2`. -/

public section

namespace QL.Decoder

open Matrix

variable {m : ℕ}

/-! ## Embedding into an integral lattice (Lemma 6.1)
`Λ' = ℤ^m` with the Gram matrix `G`; `x₀` is given by its rational coordinates, `p i = b(x₀, e_i)` and `n = b(x₀, x₀) +
ϑ`. The space `Λ'_ℚ ⊕ ℚ e₀` has the basis `(e₀, e_1, …, e_m)`, the lattice `J` the basis `(x₀ + e₀, e_1, …, e_m)`. -/

section Border

variable {R S : Type} (n n' : R) (p p' q q' : Fin m → R) (G H : Matrix (Fin m) (Fin m) R)

@[simp] theorem border_zero : border n p p' G 0 = vecCons n p := rfl

@[simp] theorem border_succ (i : Fin m) : border n p p' G i.succ = vecCons (p' i) (G i) := rfl

@[simp] theorem border_transpose : (border n p p' G)ᵀ = border n p' p Gᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem border_map (f : R → S) :
    (border n p p' G).map f = border (f n) (fun i => f (p i)) (fun i => f (p' i)) (G.map f) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

variable [CommRing R]

@[simp] theorem border_mulVec (a : R) (w : Fin m → R) :
    border n p p' G *ᵥ vecCons a w = vecCons (n * a + p ⬝ᵥ w) (a • p' + G *ᵥ w) := by
  ext i
  cases i using Fin.cases <;> simp [mulVec, mul_comm]

theorem border_mul : border n p p' G * border n' q q' H =
    border (n * n' + p ⬝ᵥ q') (n • q + p ᵥ* H) (n' • p' + G *ᵥ q') (vecMulVec p' q + G * H) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mul_apply, Fin.sum_univ_succ, mulVec, vecMul, dotProduct, vecMulVec_apply, mul_comm]

@[simp] theorem det_border_zero : (border n 0 p' G).det = n * G.det := by
  simp [det_succ_row_zero, Fin.sum_univ_succ]
  rfl

/-- The vectors `x₀ + e₀, e_1, …, e_m` are a basis of `Λ'_ℚ ⊕ ℚ e₀`. -/
private theorem det_basis (x₀ : Fin m → R) : (border 1 x₀ 0 1).det = 1 := by
  rw [← det_transpose]
  simp

theorem quad_border (a : R) (w : Fin m → R) :
    quad (border n p p G) (vecCons a w) = n * a ^ 2 + 2 * a * p ⬝ᵥ w + quad G w := by
  simp [quad_apply, dotProduct_comm w p]
  ring

end Border

theorem ratV_cons (a : ℤ) (y : Fin m → ℤ) : ratV (vecCons a y) = vecCons (a : ℚ) (ratV y) := by
  ext i
  cases i using Fin.cases <;> rfl

theorem ratM_border (n : ℤ) (p p' : Fin m → ℤ) (G : Matrix (Fin m) (Fin m) ℤ) :
    ratM (border n p p' G) = border (n : ℚ) (ratV p) (ratV p') (ratM G) := border_map ..

attribute [sign] Glue

section
variable {G : Matrix (Fin m) (Fin m) ℤ} {x₀ : Fin m → ℚ} {ϑ : ℚ} {p : Fin m → ℤ} {n : ℤ}

/-- `b(χ_i, y)` from the products of `χ_i` with the basis. -/
private theorem bilin_dualRows (hG : Matrix.PosDef G) (W : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) (y : Fin m → ℚ) :
    (ratM G).bilin (Pair.dualRows G W i) y = ratV (W i) ⬝ᵥ y := by
  rw [hG.map_intCast.isSymm.bilin_comm, bilin_apply, Pair.dualRows, mulVec_inv_cancel _ hG.map_intCast.isUnit_det,
    dotProduct_comm]

namespace Glue

theorem dot (h : Glue G x₀ ϑ p n) (y : Fin m → ℚ) : ratV p ⬝ᵥ y = (ratM G).bilin x₀ y := by
  rw [h.form.map_intCast.isSymm.bilin_comm, bilin_apply, h.dual, dotProduct_comm]

/-- The vector `y + a (x₀ + e₀)` has the squared norm `b(a x₀ + y, a x₀ + y) + a² ϑ`. -/
theorem quad_rat (h : Glue G x₀ ϑ p n) (a : ℚ) (y : Fin m → ℚ) :
    quad (ratM (border n p p G)) (vecCons a y) = quad (ratM G) (a • x₀ + y) + ϑ * a ^ 2 := by
  rw [quad_add h.form.map_intCast.isSymm, quad_smul_vec, LinearMap.map_smul₂, ← h.dot, ratM_border, quad_border,
    ← h.int,
    smul_eq_mul]
  ring

/-- Proof of 6.1 (a): the products of the basis vectors of `J` are the integers `n`, `p i` and `G i j`. -/
theorem gram_eq (h : Glue G x₀ ϑ p n) :
    border 1 x₀ 0 1 * border ϑ 0 0 (ratM G) * (border 1 x₀ 0 1)ᵀ = ratM (border n p p G) := by
  have hs : (ratM G).IsSymm := h.form.map_intCast.isSymm
  simp [border_mul, ratM_border, ← h.int, ← mulVec_transpose, hs.eq, h.dual, add_comm, quad_apply, dotProduct_comm x₀]

/-- PAPER. Lemma 6.1 (a): the `m + 1` vectors `x₀ + e₀, e_1, …, e_m`, which generate `J`, are linearly independent, and
their Gram matrix is that of an integral form. -/
theorem integral (h : Glue G x₀ ϑ p n) : LinearIndependent ℚ (border 1 x₀ 0 1).row ∧
    border 1 x₀ 0 1 * border ϑ 0 0 (ratM G) * (border 1 x₀ 0 1)ᵀ = ratM (border n p p G) ∧
    Matrix.PosDef (border n p p G) := by
  refine ⟨linearIndependent_rows_of_det_ne_zero ((det_basis x₀).trans_ne one_ne_zero), h.gram_eq,
    posDef_map_intCast_iff.1 (posDef_iff_quad.2 ⟨?_, fun x hx => ?_⟩)⟩
  · rw [border_map, IsSymm, border_transpose, h.form.map_intCast.isSymm.eq]
  · rw [← cons_head_tail x, h.quad_rat] at *
    have nonneg := h.form.map_intCast.quad_nonneg (vecHead x • x₀ + vecTail x)
    rcases eq_or_ne (vecHead x) 0 with ha | ha
    · simp only [ha, zero_smul, zero_add] at hx ⊢
      simpa using! h.form.map_intCast.quad_pos (x := vecTail x) fun ht => hx (by simp [ht])
    · positivity

theorem isForm (h : Glue G x₀ ϑ p n) : Matrix.PosDef (border n p p G) := h.integral.2.2

/-- The vector `x + e₀`, `x = x₀ + y`, has the coordinates `(1, y)` and the squared norm `b(x, x) + ϑ`. -/
theorem quad_cons (h : Glue G x₀ ϑ p n) (y : Fin m → ℤ) :
    (quad (border n p p G) (vecCons 1 y) : ℤ) = quad (ratM G) (x₀ + ratV y) + ϑ := by
  refine (quad_map (Int.castRingHom ℚ) ..).symm.trans ?_
  exact (congrArg _ (ratV_cons 1 y)).trans ((h.quad_rat ..).trans (by simp))

/-- PAPER. Lemma 6.1 (b); `vecCons a x` is `x + a e₀`. (It holds for all `x₀` and `ϑ`.) -/
theorem _root_.QL.Decoder.bijOn_add_unit (G : Matrix (Fin m) (Fin m) ℤ) (x₀ : Fin m → ℚ) (ϑ : ℚ) :
    Set.BijOn (vecCons 1) {x | (∃ y, x = x₀ + ratV y) ∧ quad (ratM G) x = 1 - ϑ}
      {u | (∃ y, u = vecCons 1 x₀ + vecCons 0 (ratV y)) ∧ quad (border ϑ 0 0 (ratM G)) u = 1} := by
  have coset (x y : Fin m → ℚ) : vecCons 1 x = vecCons 1 x₀ + vecCons 0 y ↔ x = x₀ + y := by simp
  have norm (x : Fin m → ℚ) : quad (border ϑ 0 0 (ratM G)) (vecCons 1 x) = quad (ratM G) x + ϑ := by
    simp [quad_border, add_comm]
  refine ⟨fun x ⟨⟨y, mem⟩, short⟩ => ⟨⟨y, (coset ..).2 mem⟩, by rw [norm, short, sub_add_cancel]⟩,
    fun x _ x' _ same => by simpa using same, ?_⟩
  rintro _ ⟨⟨y, rfl⟩, unit⟩
  have sum := (coset _ (ratV y)).2 rfl
  exact ⟨_, ⟨⟨y, rfl⟩, eq_sub_of_add_eq ((norm _).symm.trans (sum ▸ unit))⟩, sum⟩

/-- Lemma 6.1 (b) in the basis of `J`: the point `x = x₀ + y` is given by `y`, the coset by `u 0 = 1`. -/
theorem bijOn_units (h : Glue G x₀ ϑ p n) :
    Set.BijOn (vecCons 1) {y : Fin m → ℤ | quad (ratM G) (x₀ + ratV y) = 1 - ϑ}
      {u | u 0 = 1 ∧ quad (border n p p G) u = 1} := by
  have printed := bijOn_add_unit G x₀ ϑ
  have norm (y : Fin m → ℤ) :
      quad (border n p p G) (vecCons 1 y) = 1 ↔ quad (border ϑ 0 0 (ratM G)) (vecCons 1 (x₀ + ratV y)) = 1 := by
    rw [← Int.cast_inj (α := ℚ), h.quad_cons]
    simp [quad_border, add_comm]
  refine ⟨fun y hy => ⟨rfl, (norm y).2 (printed.mapsTo ⟨⟨y, rfl⟩, hy⟩).2⟩,
    fun y _ y' _ same => by simpa using same, fun u ⟨first, unit⟩ => ?_⟩
  have coords : vecCons 1 (vecTail u) = u := first ▸ cons_head_tail u
  obtain ⟨x, ⟨-, short⟩, same⟩ := printed.surjOn ⟨⟨vecTail u, by simp⟩, (norm _).1 (coords ▸ unit)⟩
  obtain rfl : x = x₀ + ratV (vecTail u) := by simpa using same
  exact ⟨_, short, coords⟩

/-- PAPER. Lemma 6.1 (c). The rows of `W` are the products of the `χ_i` with the basis of `Λ'`. The family
`X = (χ₀, χ'_1, …, χ'_m)` lies in `J♯`, as its products with the basis of `J` are the integers `border 1 0 k W`; it has
full rank; and the norms are as printed. -/
theorem dual_set (h : Glue G x₀ ϑ p n) {W : Matrix (Fin m) (Fin m) ℤ} (hW : LinearIndependent ℚ (Pair.dualRows G W))
    {k : Fin m → ℤ} (hk : ∀ i, |k i - (ratM G).bilin (Pair.dualRows G W i) x₀| ≤ 1 / 2) :
    let b := border ϑ 0 0 (ratM G)
    let χ := Pair.dualRows G W
    let χ₀ : Fin (m + 1) → ℚ := ϑ⁻¹ • vecCons 1 0
    let χ' (i : Fin m) := vecCons 0 (χ i) + (k i - (ratM G).bilin (χ i) x₀) • χ₀
    let X := vecCons χ₀ χ'
    (∀ i j, b.bilin (X i) (border 1 x₀ 0 1 j) = border 1 0 k W i j) ∧ LinearIndependent ℚ X ∧
      quad b χ₀ = 1 / ϑ ∧ ∀ i, quad b (χ' i) ≤ quad (ratM G) (χ i) + 1 / (4 * ϑ) := by
  intro b χ χ₀ χ' X
  have ne := h.pos.ne'
  have components (i) : χ' i = vecCons ((k i - (ratM G).bilin (χ i) x₀) / ϑ) (χ i) := by
    simp [χ', χ₀, div_eq_mul_inv]
  have form (a a' : ℚ) (y y') : b.bilin (vecCons a y) (vecCons a' y') = a * (ϑ * a') + (ratM G).bilin y y' := by
    simp [b, bilin_apply]
  have basis (i j) : (ratM G).bilin (χ i) ((1 : Matrix _ _ ℚ) j) = W i j := by
    simp [χ, bilin_dualRows h.form, dotProduct, one_apply]
  have norm : quad b χ₀ = 1 / ϑ := by simp [b, χ₀, quad_apply, ne]
  refine ⟨fun i j => ?_, ?_, norm, fun i => ?_⟩
  · cases i using Fin.cases <;> cases j using Fin.cases
    · simp [X, b, χ₀, bilin_apply, ne]
    · simp [X, b, χ₀, bilin_apply]
    · simp [X, components, form, ne]
    · simp [X, components, form, basis]
  · have rows : X = (border ϑ⁻¹ 0 (fun i => (k i - (ratM G).bilin (χ i) x₀) / ϑ) (of χ)).row :=
      funext (Fin.cases (by simp [X, χ₀, row]) fun i => components i)
    have given : (of χ).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hW)).ne_zero
    exact rows ▸ linearIndependent_rows_of_det_ne_zero
      ((det_border_zero ..).trans_ne (mul_ne_zero (inv_ne_zero ne) given))
  · have along : (k i - (ratM G).bilin (χ i) x₀) ^ 2 * quad b χ₀ ≤ (1 / 2) ^ 2 * quad b χ₀ :=
      mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hk i)).1 (abs_le.1 (hk i)).2) (by rw [norm]; positivity)
    calc quad b (χ' i) = quad (ratM G) (χ i) + (k i - (ratM G).bilin (χ i) x₀) ^ 2 * quad b χ₀ := by
          rw [components, ← bilin_self, form, bilin_self, norm]
          field
      _ ≤ quad (ratM G) (χ i) + (1 / 2) ^ 2 * quad b χ₀ := by gcongr
      _ = _ := by
          rw [norm]
          field

/-- A family of vectors of `J♯`, read off its products `Y` with the basis of `J`. -/
private theorem isShortDual_of_bilin (h : Glue G x₀ ϑ p n) {X : Fin (m + 1) → Fin (m + 1) → ℚ}
    {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {R : ℚ}
    (products : ∀ i j, (border ϑ 0 0 (ratM G)).bilin (X i) (border 1 x₀ 0 1 j) = Y i j) (full : LinearIndependent ℚ X)
    (short : ∀ i, quad (border ϑ 0 0 (ratM G)) (X i) ≤ R) : IsShortDual (border n p p G) Y R := by
  set B := border 1 x₀ 0 1
  have unit : IsUnit B.det := det_basis x₀ ▸ isUnit_one
  have symm : (border ϑ 0 0 (ratM G)).IsSymm := by
    rw [IsSymm, border_transpose, h.form.map_intCast.isSymm.eq]
  have coords (i) : Bᵀ *ᵥ (ratM (border n p p G))⁻¹ *ᵥ ratV (Y i) = X i := by
    have row : ratV (Y i) = ratM (border n p p G) *ᵥ Bᵀ⁻¹ *ᵥ X i := by
      rw [← h.gram_eq, mulVec_mulVec, mul_nonsing_inv_cancel_right _ _ (isUnit_det_transpose _ unit), ← mulVec_mulVec]
      exact funext fun j => (products i j).symm.trans (symm.bilin_comm ..)
    rw [row, mulVec_mulVec (Bᵀ⁻¹ *ᵥ X i), nonsing_inv_mul _ h.isForm.map_intCast.isUnit_det, one_mulVec,
      mulVec_inv_cancel _ (isUnit_det_transpose _ unit)]
  refine ⟨h.isForm.linearIndependent_ofDual.1 (.of_comp Bᵀ.mulVecLin (funext coords ▸ full :)), fun i => ?_⟩
  refine le_of_eq_of_le ?_ (short i)
  rw [← coords, ← quad_conj, transpose_transpose, h.gram_eq]
  exact (h.isForm.bilin_ofDual ..).symm

/-- Lemma 6.1 (c) in the basis of `J`; `W i ⬝ᵥ x₀ = b(χ_i, x₀)`. -/
theorem isShortDual (h : Glue G x₀ ϑ p n) {W : Matrix (Fin m) (Fin m) ℤ} {R R' : ℚ} (hW : IsShortDual G W R)
    {k : Fin m → ℤ} (hk : ∀ i, |k i - ratV (W i) ⬝ᵥ x₀| ≤ 1 / 2) (h₀ : 1 / ϑ ≤ R')
    (h₁ : R + 1 / (4 * ϑ) ≤ R') : IsShortDual (border n p p G) (border 1 0 k W) R' := by
  have given (i) : quad (ratM G) (Pair.dualRows G W i) ≤ R := (h.form.bilin_ofDual ..).trans_le (hW.short i)
  obtain ⟨products, full, first, others⟩ := h.dual_set (h.form.linearIndependent_ofDual.2 hW.det_ne)
    fun i => bilin_dualRows h.form W i x₀ ▸ hk i
  exact h.isShortDual_of_bilin products full
    (Fin.cases (first.trans_le h₀) fun i => (others i).trans ((add_le_add_left (given i) _).trans h₁))

end Glue

end

/-! ## The lattices -/

theorem ratM_conj (B G : Matrix (Fin m) (Fin m) ℤ) : ratM (B * G * Bᵀ) = ratM B * ratM G * (ratM B)ᵀ := by
  rw [ratM, Matrix.map_mul, Matrix.map_mul, transpose_map]

theorem den_pos (m : ℕ) : 0 < den m := Nat.succ_pos _

theorem le_den_sq (m : ℕ) : 48 ^ 2 * m ^ 3 ≤ den m ^ 2 := Nat.le_of_pred_lt (Nat.lt_succ_sqrt' _)

/-- PAPER. Proposition 6.3, proof, Step 1: `q = ⌈48 m^(3/2)⌉`. -/
theorem den_eq_ceil {m : ℕ} (hm : 1 ≤ m) : den m = ⌈48 * (m : ℝ) ^ (3 / 2 : ℝ)⌉₊ := by
  have hx : (48 * (m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (48 ^ 2 * m ^ 3 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul m.cast_nonneg]
    norm_num
  have h : (den m - 1) ^ 2 < 48 ^ 2 * m ^ 3 := (Nat.sqrt_le' _).trans_lt (Nat.sub_lt (by positivity) one_pos)
  refine ((Nat.ceil_eq_iff (den_pos m).ne').2 ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_,
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩).symm
  · rw [hx]; exact_mod_cast h
  · rw [hx]; exact_mod_cast le_den_sq m

/-- Proposition 6.3 (b): there is at most one such `z`. -/
theorem IsError.unique {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) {t z z' : Fin m → ℚ} (h : IsError G t z)
    (h' : IsError G t z') : z = z' := by
  obtain ⟨⟨y, rfl⟩, h⟩ := h
  obtain ⟨⟨y', rfl⟩, h'⟩ := h'
  have difference : t + ratV y - (t + ratV y') = ratV (y - y') := by rw [map_sub, add_sub_add_left_eq_sub]
  have short : quad (ratM G) (ratV (y - y')) < 1 := by
    have parallelogram := quad_add_add_quad_sub (ratM G) (t + ratV y) (t + ratV y')
    rw [difference] at parallelogram
    linarith [hG.map_intCast.quad_nonneg (t + ratV y + (t + ratV y'))]
  have zero : y - y' = 0 := by
    by_contra ne
    rw [quad_map, eq_intCast] at short
    exact short.not_ge (mod_cast hG.quad_pos ne)
  rw [sub_eq_zero.1 zero]

/-- Proof of 6.3: we may assume that the coordinates of `t` lie in `[0, 1)`, as `t + Λ` stays the same. -/
theorem mem_coset_reduced {t z : Fin m → ℚ} : (∃ y, z = reduced t + ratV y) ↔ ∃ y, z = t + ratV y := by
  refine ⟨fun ⟨u, h⟩ => ⟨u - fun i => ⌊t i⌋, ?_⟩, fun ⟨u, h⟩ => ⟨u + fun i => ⌊t i⌋, ?_⟩⟩
  all_goals
    ext i
    simp only [h, reduced, castVec_apply, eq_intCast, Int.fract, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
    ring

theorem abs_reduced_le (t : Fin m → ℚ) (i : Fin m) : |reduced t i| ≤ 1 :=
  Int.abs_fract.trans_le (Int.fract_lt_one _).le

theorem IsError.mem_errors {G : Matrix (Fin m) (Fin m) ℤ} {t z : Fin m → ℚ} (h : IsError G t z) :
    z ∈ errors G (1 - 1 / 2) t := ⟨h.1, h.2.le.trans_eq (by norm_num)⟩

/-- The rows of `W` are a full-rank set `(χ_i)` in `Λ♯` whose Gram-Schmidt vectors have squared norms at most `R`. -/
structure IsGsDual (G W : Matrix (Fin m) (Fin m) ℤ) (R : ℚ) : Prop where
  det_ne : W.det ≠ 0
  short : ∀ i, gsSq (ratM W * (ratM G)⁻¹ * (ratM W)ᵀ) i ≤ R

theorem _root_.QL.IsShortDual.isGsDual {G W : Matrix (Fin m) (Fin m) ℤ} {R : ℚ} (hW : IsShortDual G W R)
    (hG : Matrix.PosDef G) :
    IsGsDual G W R :=
  have hP := rowsGram_eq (ratM G)⁻¹ W ▸ posDef_rowsGram hG.map_intCast.inv hW.det_ne
  ⟨hW.det_ne, fun i => (gsSq_le_diag hP i).trans ((conj_apply _ _ i i).trans_le (hW.short i))⟩

/-- The coefficients that `planeTrial` computes. -/
@[expose] noncomputable def plane (q : ℕ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) : Fin m → ℤ :=
  nearestPlane (ratM W * (ratM G)⁻¹ * (ratM W)ᵀ) ((q : ℚ) • (ratM G *ᵥ t) ᵥ* (ratM W)⁻¹)

section
variable {G : Matrix (Fin m) (Fin m) ℤ} {q : ℕ} {t' : Fin m → ℚ} {p : Fin m → ℤ} (hq : 0 < q)
  (hp : ratM G *ᵥ (q : ℚ) • t' = ratV p)
include hq hp

/-- If `q t' ∈ Λ♯` has the products `p` with the basis, then `b(y, t') = (y ⬝ᵥ p)/q`. -/
private theorem bilin_eq_div (y : Fin m → ℤ) : (ratM G).bilin (ratV y) t' = (y ⬝ᵥ p : ℤ) / q := by
  rw [eq_div_iff (by positivity), mul_comm, ← smul_eq_mul, ← map_smul, bilin_apply, hp, castVec_dotProduct,
    eq_intCast]

private theorem mem_integralOn {y : Fin m → ℤ} : y ∈ integralOn G t' ↔ (q : ℤ) ∣ y ⬝ᵥ p := by
  refine exists_congr fun n => ?_
  rw [bilin_eq_div hq hp, div_eq_iff (by positivity), mul_comm]
  norm_cast

omit hq hp in
/-- PAPER. Proposition 6.3, proof, Step 1: as `q t' ∈ Λ♯`, the map `y ↦ b(y, t')` induces an embedding of `Λ/Λ'` into
`(1/q)ℤ/ℤ`, which `k/q ↦ k` identifies with `ℤ/qℤ`; so `Λ/Λ'` is cyclic. -/
theorem exists_embedding (hq : 0 < q) (hp : ratM G *ᵥ (q : ℚ) • t' = ratV p) :
    ∃ φ : (Fin m → ℤ) ⧸ (integralOn G t').toAddSubgroup →+ ZMod q, Function.Injective φ ∧
    (∀ y : Fin m → ℤ, ∃ k : ℤ, (ratM G).bilin (ratV y) t' = k / q ∧ φ y = k) ∧
    IsAddCyclic ((Fin m → ℤ) ⧸ (integralOn G t').toAddSubgroup) := by
  let f : (Fin m → ℤ) →+ ZMod q :=
    (Int.castAddHom _).comp ⟨⟨(· ⬝ᵥ p), zero_dotProduct p⟩, fun a b => add_dotProduct a b p⟩
  have kernel : (integralOn G t').toAddSubgroup = f.ker := AddSubgroup.ext fun y =>
    (mem_integralOn hq hp).trans (ZMod.intCast_zmod_eq_zero_iff_dvd (y ⬝ᵥ p) q).symm
  rw [kernel]
  exact ⟨QuotientAddGroup.kerLift f, QuotientAddGroup.kerLift_injective f, fun y => ⟨_, bilin_eq_div hq hp y, rfl⟩,
    isAddCyclic_of_injective _ (QuotientAddGroup.kerLift_injective f)⟩

/-- Section 6, introduction: `Λ'` has index at most `q`. -/
theorem index_integralOn_mem : (integralOn G t').toAddSubgroup.index ∈ Set.Icc 1 q := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨φ, inj, -⟩ := exists_embedding hq hp
  have := Finite.of_injective φ inj
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective φ inj).trans_eq (Nat.card_zmod q)⟩

end

/-- The choices of Step 1. -/
structure Choice (m : ℕ) where
  /-- the denominator -/
  q : ℕ
  /-- `ϑ_j ∈ [τ, 1 + τ)` -/
  τ : ℚ
  /-- the target, with coordinates in `[0, 1)` -/
  t : Fin m → ℚ
  /-- `t' = (∑ n_i χ_i)/q` -/
  n : Fin m → ℤ
  /-- a basis of `Λ'`, by rows -/
  B : Matrix (Fin m) (Fin m) ℤ
  /-- a representative of a generator of `Λ/Λ'` -/
  v : Fin m → ℤ

namespace Choice

variable (C : Choice m) (G W : Matrix (Fin m) (Fin m) ℤ) (j : ℕ)

/-- The integers `b(q t', e_i)`. -/
@[expose] def p : Fin m → ℤ := C.n ᵥ* W

/-- The point `t'`. -/
@[expose] noncomputable def t' : Fin m → ℚ := (C.q : ℚ)⁻¹ • (ratM G)⁻¹ *ᵥ ratV (C.p W)

/-- The point `x_j = t' - j v`. -/
@[expose] noncomputable def x : Fin m → ℚ := C.t' G W - ratV ((j : ℤ) • C.v)

/-- The integer `b(x_j, x_j) + ϑ_j`. -/
@[expose] noncomputable def corner : ℤ := ⌈quad (ratM G) (C.x G W j) + C.τ⌉

/-- The products of `x_j` with the basis of `Λ'`. -/
@[expose] def edge : Fin m → ℤ := fun k => C.B k ⬝ᵥ C.p W / C.q - j * (C.B *ᵥ G *ᵥ C.v) k

/-- The Gram matrix of `J_j`. -/
@[expose] noncomputable def gram : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  border (C.corner G W j) (C.edge G W j) (C.edge G W j) (C.B * G * C.Bᵀ)

/-- The products of `χ₀` and the `χ'_i` with the basis of `J_j`. -/
@[expose] noncomputable def dual : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  border 1 0 (fun i => round (ratV (W i) ⬝ᵥ C.x G W j)) (W * C.Bᵀ)

/-- Step 2: `z = x + t - t'` for the vector `x + e₀` of `J_j` with the coordinates `u`, `u 0 = 1`. -/
@[expose] noncomputable def cand (u : Fin (m + 1) → ℤ) : Fin m → ℚ :=
  (C.x G W j + ratV (vecTail u ᵥ* C.B)) + C.t - C.t' G W

/-- What the circuit holds of the choices. -/
noncomputable abbrev held : Held m :=
  ⟨C.q, C.τ, C.t, C.B, C.v, C.t' G W, C.B * G * C.Bᵀ, W * C.Bᵀ, C.B *ᵥ C.p W, C.B *ᵥ G *ᵥ C.v⟩

end Choice

namespace Choice

variable (C : Choice m) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) (j : ℕ)

/-- The number `ϑ_j`. -/
@[expose] noncomputable def slack : ℚ := C.corner G W j - quad (ratM G) (C.x G W j)

/-- What Step 1 requires of the choices. -/
structure Good : Prop where
  pos : 0 < C.q
  tau_pos : 0 < C.τ
  tau_le : C.τ ≤ 1 / 2
  target : C.t = reduced t
  near : quad (ratM G) (C.t' G W - C.t) ≤ (C.τ / 4) ^ 2
  det_ne : C.B.det ≠ 0
  /-- the rows of `B` are a basis of `Λ'` -/
  basis : ∀ y, y ∈ integralOn G (C.t' G W) ↔ ∃ u, y = u ᵥ* C.B
  /-- `v` represents a generator of `Λ/Λ'` -/
  gen : ∀ y : (Fin m → ℤ) ⧸ (integralOn G (C.t' G W)).toAddSubgroup, y ∈ AddSubgroup.zmultiples ↑C.v

theorem slack_mem : C.slack G W j ∈ Set.Ico C.τ (1 + C.τ) := by
  have := Int.le_ceil (quad (ratM G) (C.x G W j) + C.τ)
  have := Int.ceil_lt_add_one (quad (ratM G) (C.x G W j) + C.τ)
  rw [slack, corner]
  constructor <;> linarith

theorem cand_eq (u : Fin (m + 1) → ℤ) :
    C.cand G W j u = C.t + ratV (vecTail u ᵥ* C.B - (j : ℤ) • C.v) := by
  ext i
  simp [cand, x, ratV]
  ring

variable {C G W t}

theorem mulVec_t' (hG : Matrix.PosDef G) : ratM G *ᵥ C.t' G W = (C.q : ℚ)⁻¹ • ratV (C.p W) := by
  rw [t', mulVec_smul, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]

/-- Step 1: `q t' ∈ Λ♯`. -/
theorem mulVec_smul_t' (hG : Matrix.PosDef G) (pos : 0 < C.q) : ratM G *ᵥ (C.q : ℚ) • C.t' G W = ratV (C.p W) := by
  rw [mulVec_smul, mulVec_t' hG, smul_inv_smul₀ (by positivity)]

/-- The form in the basis of `Λ'`. -/
theorem Good.isUnit_det (h : C.Good G W t) : IsUnit (ratM C.B).det :=
  ((det_map_ne_zero Int.cast_injective).2 h.det_ne).isUnit

theorem Good.quad_eq (h : C.Good G W t) (y : Fin m → ℚ) (u : Fin m → ℤ) :
    quad (ratM (C.B * G * C.Bᵀ)) (y ᵥ* (ratM C.B)⁻¹ + ratV u) = quad (ratM G) (y + ratV (u ᵥ* C.B)) := by
  rw [ratM_conj, castVec_vecMul, quad_mul_mul, add_vecMul, inv_vecMul_cancel _ h.isUnit_det]

/-- Step 1: `q (t - t') = ∑ a_i χ̃_i` with `a_i ∈ (-1/2, 1/2]` (`nearestPlane_mem`), so `‖q (t' - t)‖² ≤ m R/4`. -/
theorem near_le (hG : Matrix.PosDef G) {R : ℚ} (hW : IsGsDual G W R) (pos : 0 < C.q) (hn : C.n = plane C.q G W C.t) :
    C.q ^ 2 * quad (ratM G) (C.t' G W - C.t) ≤ m / 4 * R := by
  set Γ := ratM W * (ratM G)⁻¹ * (ratM W)ᵀ
  set target := (C.q : ℚ) • (ratM G *ᵥ C.t) ᵥ* (ratM W)⁻¹
  have gram : Γ.PosDef := (rowsGram_eq (ratM G)⁻¹ W).subst (posDef_rowsGram hG.map_intCast.inv hW.det_ne)
  have unit : IsUnit (ratM W).det := ((det_map_ne_zero Int.cast_injective).2 hW.det_ne).isUnit
  have products : (ratM W)ᵀ *ᵥ (target - ratV (plane C.q G W C.t)) = ratM G *ᵥ (-(C.q : ℚ)) • (C.t' G W - C.t) := by
    rw [mulVec_transpose, sub_vecMul, smul_vecMul, inv_vecMul_cancel _ unit, neg_smul, smul_sub, mulVec_neg, mulVec_sub,
      mulVec_smul_t' hG pos, ← hn, ← castVec_vecMul, neg_sub, mulVec_smul, p]
  calc C.q ^ 2 * quad (ratM G) (C.t' G W - C.t) = quad Γ (target - ratV (plane C.q G W C.t)) := by
        rw [quad_mul_mul, ← mulVec_transpose, products, ← quad_inv_mulVec_self hG.map_intCast,
          inv_mulVec_cancel _ hG.map_intCast.isUnit_det, quad_smul_vec, neg_sq]
    _ ≤ 1 / 4 * ∑ i, gsSq Γ i := nearestPlane_spec gram target
    _ ≤ 1 / 4 * ∑ _ : Fin m, R := by
        gcongr with i
        exact hW.short i
    _ = m / 4 * R := by
        simp
        ring

/-- Step 1: `‖t' - t‖ ≤ √m R₁/(2q)`, where `R₁² = R`. -/
theorem norm_sub_le (hG : Matrix.PosDef G) {R : ℚ} (hW : IsGsDual G W R) (pos : 0 < C.q)
    (hn : C.n = plane C.q G W C.t) :
    √(quad (ratM G) (C.t' G W - C.t) : ℚ) ≤ √m * √R / (2 * C.q) := by
  have square : (C.q : ℝ) ^ 2 * (quad (ratM G) (C.t' G W - C.t) : ℚ) ≤ m / 4 * R := by
    simpa using (Rat.cast_le (K := ℝ)).2 (near_le hG hW pos hn)
  rw [← Real.sqrt_mul m.cast_nonneg, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * C.q),
    ← Real.sqrt_div' _ (by positivity)]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).2 (by linarith))

/-- Step 1: `x_j ∈ Λ'♯`, as `b(y, t')` and `b(y, v)` are integers for `y ∈ Λ'`. -/
private theorem Good.bilin_x (h : C.Good G W t) (hG : Matrix.PosDef G) (k : Fin m) :
    (ratM G).bilin (ratV (C.B k)) (C.x G W j) = C.edge G W j k := by
  have mem : C.B k ∈ integralOn G (C.t' G W) := (h.basis _).2 ⟨Pi.single k 1, (single_one_vecMul k C.B).symm⟩
  have dual := mulVec_smul_t' (W := W) hG h.pos
  have first : (ratM G).bilin (ratV (C.B k)) (C.t' G W) = (C.B k ⬝ᵥ C.p W / C.q : ℤ) := by
    rw [bilin_eq_div h.pos dual, Int.cast_div_charZero ((mem_integralOn h.pos dual).1 mem), Int.cast_natCast]
  have second : (ratM G).bilin (ratV (C.B k)) (ratV ((j : ℤ) • C.v)) = (j * C.B k ⬝ᵥ G *ᵥ C.v : ℤ) := by
    rw [bilin_map, map_smul, bilin_apply, eq_intCast, smul_eq_mul]
  rw [x, map_sub, first, second, ← Int.cast_sub]
  rfl

/-- Step 1: Lemma 6.1 applies to `Λ'`, `x_j` (in the basis of `Λ'`) and `ϑ_j`. -/
theorem Good.glue (h : C.Good G W t) (hG : Matrix.PosDef G) :
    Glue (C.B * G * C.Bᵀ) (C.x G W j ᵥ* (ratM C.B)⁻¹) (C.slack G W j) (C.edge G W j) (C.corner G W j) := by
  refine ⟨?_, ?_, h.tau_pos.trans_le (C.slack_mem G W j).1, ?_⟩
  · exact posDef_map_intCast_iff.1 (rowsGram_intCast (K := ℚ) G C.B ▸ posDef_rowsGram hG.map_intCast h.det_ne)
  · rw [ratM_conj, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, inv_vecMul_cancel _ h.isUnit_det]
    exact funext (h.bilin_x j hG)
  · have := h.quad_eq (C.x G W j) 0
    simp_all [slack]

theorem Good.isForm (h : C.Good G W t) (hG : Matrix.PosDef G) : Matrix.PosDef (C.gram G W j) := (h.glue j hG).isForm

private theorem ratV_mul_transpose (W B : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    ratV ((W * Bᵀ) i) = ratM B *ᵥ ratV (W i) := by
  ext k
  simp [mul_apply, mulVec, dotProduct, mul_comm, ratV]

/-- Step 1: `Λ♯ ⊆ Λ'♯`, as `Λ' ⊆ Λ`; the products of the `χ_i` with the basis of `Λ'` are the rows of `W Bᵀ`. -/
private theorem Good.isShortDual_sublattice (h : C.Good G W t) {R : ℚ} (hW : IsShortDual G W R) :
    IsShortDual (C.B * G * C.Bᵀ) (W * C.Bᵀ) R := by
  refine ⟨by simp [hW.det_ne, h.det_ne], fun i => ?_⟩
  rw [dualSq, ratV_mul_transpose, ratM_conj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
    ← mul_assoc, quad_conj, inv_mulVec_cancel _ h.isUnit_det]
  exact hW.short i

/-- Step 1: `χ₀, χ'_1, …, χ'_m` form a full-rank set in `J_j♯` of squared norm at most `max(1/τ, R + 1/(4τ))`. -/
theorem Good.isShortDual (h : C.Good G W t) (hG : Matrix.PosDef G) {R R' : ℚ} (hW : IsShortDual G W R)
    (h₀ : 1 / C.τ ≤ R')
    (h₁ : R + 1 / (4 * C.τ) ≤ R') : IsShortDual (C.gram G W j) (C.dual G W j) R' := by
  have slack := (C.slack_mem G W j).1
  have pos := h.tau_pos
  refine (h.glue j hG).isShortDual (h.isShortDual_sublattice hW) (fun i => ?_) (le_trans (by gcongr) h₀)
    (le_trans (by gcongr) h₁)
  rw [ratV_mul_transpose, dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, inv_vecMul_cancel _ h.isUnit_det,
    dotProduct_comm, abs_sub_comm]
  exact abs_sub_round _

/-- Step 1: `t' + Λ = ⋃_{j < q} (x_j + Λ')`, as `v` generates `Λ/Λ'`, a group of at most `q` elements. -/
theorem Good.cover (h : C.Good G W t) (hG : Matrix.PosDef G) (z : Fin m → ℚ) :
    (∃ y, z = C.t' G W + ratV y) ↔ ∃ j < C.q, ∃ y ∈ integralOn G (C.t' G W), z = C.x G W j + ratV y := by
  classical
  have shift (j : ℕ) (y : Fin m → ℤ) : C.x G W j + ratV y = C.t' G W + ratV (y - (j : ℤ) • C.v) := by
    ext i
    simp [x, ratV]
    ring
  refine ⟨?_, fun ⟨j, _, y, _, e⟩ => ⟨_, e.trans (shift j y)⟩⟩
  rintro ⟨y, rfl⟩
  have index := index_integralOn_mem h.pos (mulVec_smul_t' (W := W) hG h.pos)
  have := Nat.finite_of_card_ne_zero (Nat.one_le_iff_ne_zero.1 index.1)
  obtain ⟨j, small, multiple⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 (h.gen (-y : _ → ℤ)))
  refine ⟨j, (Finset.mem_range.1 small).trans_le (addOrderOf_le_card.trans index.2), y + (j : ℤ) • C.v, ?_,
    by rw [shift, add_sub_cancel_right]⟩
  simpa [add_comm] using QuotientAddGroup.eq_iff_sub_mem.1 ((QuotientAddGroup.mk_nsmul _ C.v j).trans multiple)

/-- The triangle inequality: `‖z + w‖ ≤ a + b` if `‖z‖ ≤ a` and `‖w‖ ≤ b`. -/
private theorem quad_add_le (hG : Matrix.PosDef G) {z w : Fin m → ℚ} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : quad (ratM G) z ≤ a ^ 2) (hw : quad (ratM G) w ≤ b ^ 2) :
    quad (ratM G) (z + w) ≤ quad (ratM G) z + 2 * (a * b) + b ^ 2 := by
  have h : (ratM G).bilin z w ≤ a * b := le_of_sq_le_sq ((bilin_sq_le hG.map_intCast.posSemidef z w).trans
    ((mul_le_mul hz hw (hG.map_intCast.quad_nonneg w) (sq_nonneg a)).trans_eq (mul_pow ..).symm))
    (mul_nonneg ha hb)
  rw [quad_add hG.map_intCast.isSymm]
  linarith

/-- Proof of 27.1, Step 3: `‖z⁺‖ ≤ 1 - 3τ/4`, hence `1 ≥ 1 - b(z⁺, z⁺) ≥ 3τ/2 - 9τ²/16 ≥ τ`. -/
private theorem Good.plus_le (h : C.Good G W t) (hG : Matrix.PosDef G) {z : Fin m → ℚ}
    (hz : quad (ratM G) z ≤ (1 - C.τ) ^ 2) :
    1 - quad (ratM G) (z + (C.t' G W - C.t)) ∈ Set.Icc C.τ 1 := by
  have pos := h.tau_pos
  have le := h.tau_le
  have norm : quad (ratM G) (z + (C.t' G W - C.t)) ≤ (1 - 3 / 4 * C.τ) ^ 2 := by
    linarith [quad_add_le hG (by linarith) (by positivity) hz h.near]
  have gap : 3 / 2 * C.τ - 9 / 16 * C.τ ^ 2 ≤ 1 - quad (ratM G) (z + (C.t' G W - C.t)) := by linarith
  exact ⟨le_trans (by nlinarith) gap, sub_le_self _ (hG.map_intCast.quad_nonneg _)⟩

/-- Proof of 6.3, Step 3, the case `τ = 1/2` with its strict inequalities: `‖z⁺‖ < 5/8` and `1 - b(z⁺, z⁺) > 39/64`. -/
private theorem Good.plus_lt (h : C.Good G W t) (hG : Matrix.PosDef G) (hτ : C.τ = 1 / 2) {z : Fin m → ℚ}
    (hz : IsError G t z) :
    quad (ratM G) (z + (C.t' G W - C.t)) < (5 / 8) ^ 2 ∧ 39 / 64 < 1 - quad (ratM G) (z + (C.t' G W - C.t)) := by
  have near : quad (ratM G) (C.t' G W - C.t) ≤ (1 / 8) ^ 2 := h.near.trans_eq (by rw [hτ]; norm_num)
  have norm : quad (ratM G) (z + (C.t' G W - C.t)) < (5 / 8) ^ 2 := by
    linarith [quad_add_le hG (a := 1 / 2) (by norm_num) (by norm_num) (hz.2.le.trans_eq (by norm_num)) near, hz.2]
  exact ⟨norm, by linarith⟩

/-- Proofs of 6.3 and 27.1, Step 3: `b(x, x) - b(x_j, x_j)` is an integer for `x ∈ x_j + Λ'`, as `x_j ∈ Λ'♯`. -/
private theorem _root_.QL.Decoder.Glue.exists_int {G : Matrix (Fin m) (Fin m) ℤ} {x₀ ϑ p n} (h : Glue G x₀ ϑ p n)
    (u : Fin m → ℤ) : ∃ k : ℤ, quad (ratM G) (x₀ + ratV u) - quad (ratM G) x₀ = k := by
  refine ⟨2 * p ⬝ᵥ u + quad G u, ?_⟩
  rw [quad_add h.form.map_intCast.isSymm, ← h.dot, quad_map, castVec_dotProduct, add_assoc,
    add_sub_cancel_left]
  simp

/-- Proofs of 6.3 and 27.1, Step 3: two numbers of `[τ, 1 + τ)` that differ by an integer are equal. -/
private theorem eq_of_sub_eq_int {τ a b : ℚ} (ha : a ∈ Set.Ico τ (1 + τ)) (hb : b ∈ Set.Ico τ (1 + τ)) {k : ℤ}
    (h : a - b = k) : a = b := by
  have lower : (-1 : ℚ) < k := by linarith [ha.1, hb.2]
  have upper : (k : ℚ) < 1 := by linarith [ha.2, hb.1]
  norm_cast at lower upper
  rwa [show k = 0 by omega, Int.cast_zero, sub_eq_zero] at h

/-- Proofs of 6.3 and 27.1, Step 3: if `1 - b(z⁺, z⁺)` lies in `[τ, 1]`, it is `ϑ_j`, and `z⁺ + e₀` has norm one. -/
private theorem Good.exists_unit_of_mem (h : C.Good G W t) (hG : Matrix.PosDef G) {z : Fin m → ℚ}
    (hz : ∃ y : Fin m → ℤ, z = t + ratV y) (range : 1 - quad (ratM G) (z + (C.t' G W - C.t)) ∈ Set.Icc C.τ 1) :
    ∃ j < C.q, ∃ u, u 0 = 1 ∧ quad (C.gram G W j) u = 1 ∧ C.cand G W j u = z := by
  obtain ⟨y, rfl⟩ := h.target ▸ mem_coset_reduced.2 hz
  obtain ⟨j, hj, _, mem, plus⟩ := (h.cover hG (C.t + ratV y + (C.t' G W - C.t))).1 ⟨y, by abel⟩
  obtain ⟨u, rfl⟩ := (h.basis _).1 mem
  rw [plus, ← h.quad_eq] at range
  have glue := h.glue j hG
  obtain ⟨k, integer⟩ := glue.exists_int u
  have equal := eq_of_sub_eq_int ⟨range.1, range.2.trans_lt (lt_add_of_pos_right _ h.tau_pos)⟩ (C.slack_mem G W j)
    (k := 1 - k - C.corner G W j) (by push_cast; linarith [glue.int])
  refine ⟨j, hj, vecCons 1 u, rfl, (glue.bijOn_units.mapsTo (eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 equal.symm))).2, ?_⟩
  rw [cand, tail_cons, ← plus]
  abel

/-- Step 3: a point `z ∈ t + Λ` with `‖z‖ ≤ 1 - τ` comes from a vector of norm one of some `J_j`. -/
theorem Good.exists_unit (h : C.Good G W t) (hG : Matrix.PosDef G) {z : Fin m → ℚ} (hz : z ∈ errors G (1 - C.τ) t) :
    ∃ j < C.q, ∃ u, u 0 = 1 ∧ quad (C.gram G W j) u = 1 ∧ C.cand G W j u = z :=
  h.exists_unit_of_mem hG hz.1 (h.plus_le hG hz.2)

/-- Proof of 6.3, Step 3: the same for `τ = 1/2` and `‖z‖ < 1/2`, by `1 ≥ 1 - b(z⁺, z⁺) > 39/64`. -/
theorem Good.exists_unit_of_isError (h : C.Good G W t) (hG : Matrix.PosDef G) (hτ : C.τ = 1 / 2) {z : Fin m → ℚ}
    (hz : IsError G t z) : ∃ j < C.q, ∃ u, u 0 = 1 ∧ quad (C.gram G W j) u = 1 ∧ C.cand G W j u = z :=
  h.exists_unit_of_mem hG hz.1 ⟨(hτ.trans_le (by norm_num)).trans (h.plus_lt hG hτ hz).2.le,
    sub_le_self _ (hG.map_intCast.quad_nonneg _)⟩

end Choice

theorem runs_le {ε : ℚ} {n : ℕ} : runs ε ≤ n ↔ (ε : ℝ)⁻¹ ≤ 4 ^ n := by
  rw [runs, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le]
  norm_cast

theorem ceil_half_logb_le_iff {ε : ℝ} (h0 : 0 < ε) {n : ℕ} : ⌈1 / 2 * Real.logb 2 (1 / ε)⌉₊ ≤ n ↔ ε⁻¹ ≤ 4 ^ n := by
  rw [Nat.ceil_le, one_div, inv_mul_le_iff₀ two_pos, show (4 : ℝ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num,
    ← Real.logb_le_iff_le_two_pow (by positivity), one_div, Nat.cast_mul, Nat.cast_ofNat]

/-- PAPER. Proposition 6.3, proof, Step 2: the number `⌈½ lg(1/ε)⌉` of executions. -/
theorem runs_eq_ceil {ε : ℚ} (h0 : 0 < ε) : runs ε = ⌈1 / 2 * Real.logb 2 (1 / ε)⌉₊ :=
  eq_of_forall_ge_iff fun _ => runs_le.trans (ceil_half_logb_le_iff (mod_cast h0)).symm

/-- Proofs of Corollary 5.3 and Propositions 6.3 and 27.1: `(1/4)^(½ lg(1/ε)) = ε`. -/
theorem quarter_rpow {ε : ℝ} (h0 : 0 < ε) : (1 / 4 : ℝ) ^ (1 / 2 * Real.logb 2 (1 / ε)) = ε := by
  have half : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 2⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [Real.rpow_mul (by norm_num), half, Real.inv_rpow zero_le_two,
    Real.rpow_logb two_pos (by norm_num) (by positivity), one_div, inv_inv]

theorem quarter_pow_ceil_le {ε : ℝ} (h0 : 0 < ε) : (1 / 4 : ℝ) ^ ⌈1 / 2 * Real.logb 2 (1 / ε)⌉₊ ≤ ε := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _)).trans_eq (quarter_rpow h0)

theorem quarter_pow_runs_le {ε : ℚ} (h0 : 0 < ε) : (1 / 4 : ℝ) ^ runs ε ≤ ε :=
  runs_eq_ceil h0 ▸ quarter_pow_ceil_le (mod_cast h0)

/-! ### The choices in Step 1 of Propositions 6.3 and 27.1, by one Hermite normal form
The vectors `(q, 0)` and `(b(q t', e_i), e_i)` span the lattice of the `(b(q t', y) + q k, y)`. The first row of its
Hermite normal form is `(g, v)`, and the others are `(0, y)` for a basis of `Λ'`. -/

variable (q : ℕ) (τ : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)

/-- The choices that `choosing` computes. -/
@[expose] noncomputable def choice : Choice m where
  q := q
  τ := τ
  t := reduced t
  n := plane q G W (reduced t)
  B := (kernelForm q (plane q G W (reduced t) ᵥ* W)).submatrix Fin.succ Fin.succ
  v := vecTail (kernelForm q (plane q G W (reduced t) ᵥ* W) 0)

variable {q τ G W}

private theorem cons_mem_rowSpan_border {n a : ℤ} {p p' y : Fin m → ℤ} {B : Matrix (Fin m) (Fin m) ℤ} :
    vecCons a y ∈ rowSpan (border n p p' B) ↔ ∃ k u, k * n + u ⬝ᵥ p' = a ∧ k • p + u ᵥ* B = y := by
  simp only [Matrix.mem_span_row, Fin.exists_fin_succ_pi, ← vecCons_inj, ← mulVec_transpose, border_transpose,
    mul_comm _ n,
    dotProduct_comm _ p', ← border_mulVec]
  rfl

variable (hq : 0 < q)
include hq

private theorem linearIndependent_border (p : Fin m → ℤ) :
    LinearIndependent ℤ (border (q : ℤ) 0 p 1).row :=
  linearIndependent_rows_of_det_ne_zero (A := border (q : ℤ) 0 p 1) (by simpa [det_border_zero] using hq.ne')

private theorem isHNFWith_kernelForm (p : Fin m → ℤ) : IsHNFWith (kernelForm q p) id :=
  isHNF_iff_id.1 (isHNF_hnf (linearIndependent_border hq p))

/-- The entries lie between `0` and `q`, the product of the diagonal entries. -/
theorem abs_kernelForm_le (p : Fin m → ℤ) (i k : Fin (m + 1)) : |kernelForm q p i k| ≤ q := by
  have h := isHNFWith_kernelForm hq p
  have e := congrArg det (hnfTransform_mul (linearIndependent_border hq p))
  rw [det_mul, det_border_zero, det_one, mul_one, ← kernelForm, h.isHNF.det_eq_prod] at e
  have hk : kernelForm q p k k ≤ q := Int.le_of_dvd (Nat.cast_pos.2 hq)
    (e ▸ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).mul_left _)
  rcases lt_trichotomy i k with a | rfl | a
  · exact (abs_of_nonneg (h.above k i a).1).trans_le ((h.above k i a).2.le.trans hk)
  · exact (abs_of_pos (h.pos i)).trans_le hk
  · simp [h.zero i k a]

/-- The rows `(g, v)` and `(0, y)` of the Hermite normal form span the `(a, y)` with `a ≡ b(q t', y)` modulo `q`. -/
private theorem dvd_iff (p : Fin m → ℤ) (a : ℤ) (y : Fin m → ℤ) :
    (q : ℤ) ∣ a - y ⬝ᵥ p ↔ ∃ k u, k * kernelForm q p 0 0 = a ∧
      k • vecTail (kernelForm q p 0) + u ᵥ* (kernelForm q p).submatrix Fin.succ Fin.succ = y := by
  have e : kernelForm q p = border (kernelForm q p 0 0) (vecTail (kernelForm q p 0)) 0
      ((kernelForm q p).submatrix Fin.succ Fin.succ) := by
    ext i k
    refine i.cases (k.cases rfl fun _ => rfl) fun i => k.cases ?_ fun _ => rfl
    exact (isHNFWith_kernelForm hq p).zero _ _ i.succ_pos
  have h := @cons_mem_rowSpan_border m (q) a 0 p y 1
  rw [← rowSpan_hnf (linearIndependent_border hq p), ← kernelForm, e, cons_mem_rowSpan_border] at h
  simp only [dotProduct_zero, add_zero, smul_zero, zero_add, vecMul_one, exists_eq_right] at h
  rw [h]
  exact exists_congr fun k => by constructor <;> intro <;> linarith

/-- Step 1, if `√m R₁/(2q) ≤ τ/4`. -/
private theorem good_of_le (hG : Matrix.PosDef G) {R : ℚ} (hW : IsGsDual G W R) (h₀ : 0 < τ) (h₁ : τ ≤ 1 / 2)
    (hR : √m * √R / (2 * q) ≤ τ / 4) : (choice q τ G W t).Good G W t := by
  set C := choice q τ G W t
  have hT := isHNFWith_kernelForm hq (C.p W)
  have hB : IsHNFWith C.B id :=
    ⟨strictMono_id, fun i k h => hT.zero _ _ (Fin.succ_lt_succ_iff.2 h), fun i => hT.pos _,
      fun i l h => hT.above _ _ (Fin.succ_lt_succ_iff.2 h)⟩
  have near : (quad (ratM G) (C.t' G W - C.t) : ℚ) ≤ (τ / 4 : ℝ) ^ 2 :=
    Real.sqrt_le_left (by positivity) |>.1 ((Choice.norm_sub_le hG hW hq rfl).trans hR)
  have basis y : y ∈ integralOn G (C.t' G W) ↔ ∃ u, y = u ᵥ* C.B := by
    have kernel := dvd_iff hq (C.p W) 0 y
    have pivot : kernelForm q (C.p W) 0 0 ≠ 0 := (hT.pos 0).ne'
    simp only [zero_sub, dvd_neg, mul_eq_zero, pivot, or_false, exists_and_left, exists_eq_left, zero_smul, zero_add,
      @eq_comm _ _ y] at kernel
    exact (mem_integralOn hq (Choice.mulVec_smul_t' (C := C) hG hq)).trans kernel
  refine ⟨hq, h₀, h₁, rfl, mod_cast near, ?_, basis, fun y => ?_⟩
  · rw [hB.isHNF.det_eq_prod]
    exact (Finset.prod_pos fun i _ => hB.pos i).ne'
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨k, u, -, rows⟩ := (dvd_iff hq (C.p W) _ y).1 (by rw [sub_self]; exact dvd_zero _)
    exact ⟨k, (QuotientAddGroup.eq_iff_sub_mem.2 ((basis _).2 ⟨u, sub_eq_of_eq_add' rows.symm⟩)).symm⟩

/-- Proof of 27.1, Step 1: `√m R₁/(2q) ≤ τ/4`, as `q² τ² ≥ 4 m R₁²`. -/
theorem good_choice (hG : Matrix.PosDef G) {R : ℚ} (hW : IsGsDual G W R) (h₀ : 0 < τ) (h₁ : τ ≤ 1 / 2)
    (hR : 4 * m * R ≤ q ^ 2 * τ ^ 2) : (choice q τ G W t).Good G W t := by
  have square : (4 * m * R : ℝ) ≤ q ^ 2 * τ ^ 2 := mod_cast hR
  refine good_of_le t hq hG hW h₀ h₁ ?_
  rw [← Real.sqrt_mul m.cast_nonneg, div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity)]
  linarith

omit hq in
/-- Proof of 6.3, Step 1: `√m · 12 m/(2q) ≤ 1/8` for `q = ⌈48 m^(3/2)⌉`. -/
private theorem div_den_le (m : ℕ) : √m * (12 * m) / (2 * den m) ≤ 1 / 8 := by
  have root : 48 * (√m * m) ≤ den m := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt m.cast_nonneg, ← pow_succ']
    exact_mod_cast le_den_sq m
  rw [div_le_iff₀ (by have := den_pos m; positivity)]
  linarith

omit hq in
/-- The case of Proposition 6.3. -/
theorem good_choice_den (hG : Matrix.PosDef G) (hW : IsShortDual G W ((12 * m) ^ 2)) :
    (choice (den m) (1 / 2) G W t).Good G W t := by
  refine good_of_le t (den_pos m) hG (hW.isGsDual hG) one_half_pos le_rfl ?_
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  exact (div_den_le m).trans_eq (by norm_num)

end QL.Decoder

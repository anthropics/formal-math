/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Reduce
import QL.LinAlg.Positive.Factor
import QL.Num.Logs.Basic
import QL.LinAlg.Gram.Root

/-! # Rational approximations of square roots of numbers and of Gram matrices -/

public section

namespace QL

open Matrix Real

theorem sqrtBelow_spec (ν : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ sqrtBelow ν x ∧ (1 - 1 / 2 ^ ν) * x ≤ sqrtBelow ν x ^ 2 ∧ sqrtBelow ν x ^ 2 ≤ x := by
  set N := x.num.toNat * x.den * 4 ^ (ν + 1) with hN
  have hd : (0 : ℚ) < x.den := Nat.cast_pos.2 x.pos
  have e : x = N / (x.den * 2 ^ (ν + 1)) ^ 2 := by
    have : ((x.num.toNat : ℕ) : ℚ) = x * x.den := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hx), Rat.mul_den_eq_num]
    logs [hN]
  have h₁ : (N.sqrt : ℚ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have h₂ : (N : ℚ) ≤ N.sqrt ^ 2 + 2 * N.sqrt := by
    have := Nat.lt_succ_sqrt' N
    exact_mod_cast (show N ≤ N.sqrt ^ 2 + 2 * N.sqrt by rw [Nat.succ_eq_add_one, add_sq] at this; omega)
  have h₃ : 2 * (N.sqrt : ℚ) ≤ 1 / 2 ^ ν * N := by
    rcases Nat.eq_zero_or_pos (x.num.toNat * x.den) with h | h
    · simp [hN, h]
    have : ((2 ^ (ν + 1) : ℕ) : ℚ) ≤ N.sqrt := Nat.cast_le.2 (Nat.le_sqrt'.2 (by
      rw [← pow_mul, mul_comm, pow_mul]; exact Nat.le_mul_of_pos_left _ h))
    logs
  rw [sqrtBelow, ← hN, div_pow]
  have hD : (0 : ℚ) < (x.den * 2 ^ (ν + 1)) ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩ <;> generalize (x.den * 2 ^ (ν + 1) : ℚ) ^ 2 = D at e hD ⊢ <;>
    clear_value N <;> subst e
  · rw [← mul_div_assoc]
    gcongr
    linarith
  · gcongr

theorem sqrtBelow_cast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ν : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ (sqrtBelow ν x : K) ∧ (1 - 1 / 2 ^ ν) * x ≤ (sqrtBelow ν x : K) ^ 2 ∧ (sqrtBelow ν x : K) ^ 2 ≤ x := by
  obtain ⟨nonneg, lo, hi⟩ := sqrtBelow_spec ν hx
  exact ⟨mod_cast nonneg, by simpa using Rat.cast_le (K := K).2 lo, mod_cast hi⟩

theorem abs_sqrtBelow_sub (ν : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    |(sqrtBelow ν x : ℝ) - √x| ≤ √x / 2 ^ ν ∧ sqrtBelow ν x ≤ √x := by
  obtain ⟨nonneg, lower, upper⟩ := sqrtBelow_cast (K := ℝ) ν hx
  have le : (sqrtBelow ν x : ℝ) ≤ √x := le_sqrt_of_sq_le upper
  have near : (1 - 1 / 2 ^ ν) * √x ≤ sqrtBelow ν x := by logs [0 ≤ (1 - 1 / 2 ^ ν : ℝ), (1 - 1 / 2 ^ ν : ℝ) ≤ 1]
  exact ⟨by logs, le⟩

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [StarRing K] [TrivialStar K]

/-- Approximate square roots of the Gram-Schmidt lengths give an approximate Cholesky factor. -/
theorem quad_map_chol (hG : G.PosDef) {r : Fin n → ℚ} {a b : K}
    (h : ∀ i, a * gsSq G i ≤ r i ^ 2 ∧ r i ^ 2 ≤ b * gsSq G i) (x : Fin n → K) :
    let C : Matrix (Fin n) (Fin n) K := (diagonal r * ldlU G).map (↑)
    a * quad (G.map (↑)) x ≤ quad (Cᵀ * C) x ∧ quad (Cᵀ * C) x ≤ b * quad (G.map (↑)) x := by
  have gs (i) : gsSq (G.map (Rat.castHom K)) i = (gsSq G i : ℚ) := gsSq_map ..
  have pos := posDef_of_gsSq_pos (hG.isSymm.map _) fun i => gs i ▸ Rat.cast_pos.2 (gsSq_pos hG i)
  rw [← Rat.coe_castHom, Matrix.map_mul, diagonal_map (map_zero _), ← ldlU_map]
  exact ⟨le_quad_diagonal_mul_ldlU pos (fun i => gs i ▸ (h i).1) x,
    quad_diagonal_mul_ldlU_le pos (fun i => gs i ▸ (h i).2) x⟩

theorem quad_cholBelow (hG : G.PosDef) (ν : ℕ) (x : Fin n → K) :
    (1 - 1 / 2 ^ ν) * quad (G.map (↑)) x ≤ quad (((cholBelow ν G).map (↑))ᵀ * (cholBelow ν G).map (↑)) x ∧
      quad (((cholBelow ν G).map (↑))ᵀ * (cholBelow ν G).map (↑)) x ≤ quad (G.map (↑)) x := by
  simpa only [one_mul] using! quad_map_chol hG (b := 1)
    (fun i => by simpa only [one_mul] using (sqrtBelow_cast ν (gsSq_pos hG i).le).2) x

variable {Γ : Ctx} {n ν : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

derive_poly sqrtBelow

/-- The factor `U`, from the table of the Gram-Schmidt coefficients. -/
theorem poly_ldlU_of_gsMu (hμ : Poly Γ fun i => of (gsMu (G i))) (hn : Known hμ.enum_of_matrix := by poly) :
    Poly Γ fun i => ldlU (G i) :=
  (Poly.matrix_ext (A := fun i => (ldlU (G i))ᵀ) hn hn
    (.ite' (Poly.var₂.eq .var₁) (.const _) (hμ.weaken.mapp .var₁ .var₂))).resize
    ((hμ.leafCount.mul (.const 9)).of_le fun i => leafCount_matrix_le_mul fun j k => by
      have : 0 < leafCount (gsMu (G i) j k) := BinaryTree.size_pos _
      rw [transpose_apply, ldlU, of_apply, of_apply]
      split
      exacts [le_trans (by decide) (Nat.le_mul_of_pos_left 9 this), Nat.le_mul_of_pos_right _ (by decide)])
    |>.transpose_sq

@[poly] theorem poly_ldlU (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef) (hn : Known hG.enum_of_matrix := by poly) :
    Poly Γ fun i => ldlU (G i) := poly_ldlU_of_gsMu (hG.gsMu_fun (fun i => gsSq_ne_zero (hp i)) hn) hn

/-- The factors `U` and `𝖣` of `G = Uᵀ 𝖣 U`. -/
theorem poly_ldl (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef) : Poly Γ fun i => (ldlU (G i), gsSq (G i)) :=
  (poly_ldlU hG hp).mk (hG.gsSq_fun fun i => gsSq_ne_zero (hp i))

/-- An entry of the factor is a root of a Gram-Schmidt length times a Gram-Schmidt coefficient or one. -/
theorem small_cholBelow (hν : PolyU Γ ν) (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef)
    (minors : Known (Low.minors_of_poly hG) := by poly) :
    Small Γ (fun _ => ℚ) fun i q => ∃ j k, q = cholBelow (ν i) (G i) j k := by
  have ne i := gsSq_ne_zero (hp i)
  have factors := (Poly.gsSq_small ne minors).prod ((hG.gsMu_small ne minors).or (Poly.const (1 : ℚ)).small)
  refine (factors.image (f := fun i x => sqrtBelow (ν i) x.1 * x.2) (by poly)).mono ?_
  rintro i _ ⟨j, k, rfl⟩
  refine ⟨(gsSq (G i) j, ldlU (G i) j k), ⟨⟨j, rfl⟩, ?_⟩, diagonal_mul ..⟩
  by_cases same : j = k
  exacts [.inr (if_pos same), .inl ⟨k, j, if_neg same⟩]

@[poly] theorem poly_cholBelow (hν : PolyU Γ ν) (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef)
    (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly) :
    Poly Γ fun i => cholBelow (ν i) (G i) := by
  have roots : Poly Γ fun i k => sqrtBelow (ν i) (gsSq (G i) k) :=
    (hG.gsSq_fun (fun i => gsSq_ne_zero (hp i)) hn cells).fun_map (φ := fun i => sqrtBelow (ν i))
      (sqrtBelow.poly hν.weaken .var)
  exact (Poly.matrix_mul (.const 1) hn (by poly) (poly_ldlU hG hp hn) hn).resize_shape hG (small_cholBelow hν hG hp)
    (fun _ j k => ⟨j, k, rfl⟩) cells

end QL

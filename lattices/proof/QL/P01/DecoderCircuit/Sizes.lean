/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Matrix
public import QL.P01.Decoder.Lattices
import QL.Data.Height.Integer
import QL.P01.Sampler.Shape
import QL.Num.Special.Exp
import QL.LinAlg.Matrix.Dot
import QL.Analysis.Operator.Form

/-! # The bit lengths of the lattices of the decoder (Proposition 6.3, Step 1) -/

namespace QL.Decoder

open Matrix

variable {m β j q : ℕ} {τ : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ}

private theorem quad_le {a c : ℚ} (hG : ∀ i k, |(G i k : ℚ)| ≤ a) {x : Fin m → ℚ} (hx : ∀ i, |x i| ≤ c) :
    quad (ratM G) x ≤ m * (c * (m * (a * c))) := by
  have bound := abs_dotProduct_le_card_mul hx fun i => abs_dotProduct_le_card_mul (hG i) hx
  rw [Fintype.card_fin] at bound
  exact le_of_abs_le bound

/-- The norm of `x` from its distance to `y`. -/
private theorem quad_le_two_mul (hG : Matrix.PosDef G) (x y : Fin m → ℚ) :
    quad (ratM G) x ≤ 2 * quad (ratM G) (x - y) + 2 * quad (ratM G) y := by
  have parallelogram := quad_add_add_quad_sub (ratM G) (x - y) y
  rw [sub_add_cancel] at parallelogram
  linarith [hG.map_intCast.quad_nonneg (x - y - y)]

private theorem rank_le (bits : leafCount (G, W, t) ≤ β) : m ≤ 2 ^ β :=
  ((rows_le_leafCount G).trans (le_of_add_le_left bits)).trans Nat.lt_two_pow_self.le

private theorem abs_gram_le (bits : leafCount (G, W, t) ≤ β) (i k) : |(G i k : ℚ)| ≤ 2 ^ β :=
  mod_cast (abs_entry_le_leafCount G i k).trans (pow_le_pow_right₀ one_le_two (le_of_add_le_left bits))

public theorem den_le (hm : 1 ≤ m) : den m ≤ 48 * m ^ 2 := by
  refine Nat.succ_le_of_lt (Nat.sqrt_lt'.2 ((Nat.sub_lt (by positivity) one_pos).trans_le ?_))
  rw [mul_pow, ← pow_mul]
  gcongr
  omega

/-- The squared norms of the basis vectors of `J_j`. -/
private theorem gram_diag_le (hG : Matrix.PosDef G) (good : (choice q τ G W t).Good G W t) {X : ℚ} (h1 : 1 ≤ X)
    (hX : m ≤ X)
    (hq : q ≤ 48 * X ^ 2) (bG : ∀ i k, |(G i k : ℚ)| ≤ X) (hj : j < q) (i : Fin (m + 1)) :
    (choice q τ G W t).gram G W j i i ≤ (8 * X) ^ 11 := by
  have hT i k : |(kernelForm q ((choice q τ G W t).p W) i k : ℚ)| ≤ 48 * X ^ 2 :=
    le_trans (by exact_mod_cast abs_kernelForm_le good.pos _ i k) hq
  have pow {a b : ℕ} (h : a ≤ b) : X ^ a ≤ X ^ b := pow_le_pow_right₀ h1 h
  set C := choice q τ G W t
  refine i.cases ?_ fun i => ?_
  · have hx i : |(C.t - ratV ((j : ℤ) • C.v)) i| ≤ 2305 * X ^ 4 := by
      have shift : |(j : ℚ) * C.v i| ≤ 48 * X ^ 2 * (48 * X ^ 2) := (abs_mul ..).trans_le <| mul_le_mul
        ((Nat.abs_cast j).trans_le (le_trans (mod_cast hj.le) hq)) (hT 0 i.succ) (abs_nonneg _) (by positivity)
      have reduced : |C.t i| ≤ 1 := abs_reduced_le t i
      simp only [Pi.sub_apply, castVec_apply, eq_intCast, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linarith [abs_sub (C.t i) (j * C.v i), pow (a := 0) (b := 4) (by norm_num)]
    have target := (quad_le bG hx).trans (by gcongr : _ ≤ X * (_ * (X * _)))
    have point := quad_le_two_mul hG (C.t' G W - ratV ((j : ℤ) • C.v)) (C.t - ratV ((j : ℤ) • C.v))
    have near := good.near.trans
      (pow_le_pow_left₀ (by linarith [good.tau_pos]) (by linarith [good.tau_le] : C.τ / 4 ≤ 1 / 8) 2)
    have slack := (C.slack_mem G W j).2
    rw [sub_sub_sub_cancel_right] at point
    rw [Choice.slack, Choice.x] at slack
    change (C.corner G W j : ℚ) ≤ _
    linarith [good.tau_le, pow (a := 0) (b := 11) (by norm_num)]
  · change ratM (C.B * G * C.Bᵀ) i i ≤ _
    rw [ratM_conj, conj_apply]
    refine ((quad_le bG (x := ratV (C.B i)) fun k => hT _ _).trans (by gcongr : _ ≤ X * (_ * (X * _)))).trans ?_
    linarith [pow (a := 7) (b := 11) (by norm_num), pow (a := 0) (b := 11) (by norm_num)]

private theorem leafCount_le {r s : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hr : r < s)
    (h : ∀ i l, (A i l : ℚ) ^ 2 ≤ (2 ^ (11 * (s + 1))) ^ 2) : leafCount A ≤ 40 * ((r + 1) ^ 2 * s) := by
  have indices : leafCount (Enumeration.list : List (Fin r)) ≤ 3 * (r * r) + 1 := leafCount_finRange_le r
  have row i := leafCount_fun_le (A i) fun l =>
    leafCount_int_le_of_le (k := 11 * (s + 1)) (by exact_mod_cast abs_le_of_sq_le_sq (h i l) (by positivity))
  have rows := leafCount_fun_le (δ := fun _ => Fin r → ℤ) A row
  grw [Enumeration.card_fin, indices] at rows
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hr
  exact rows.trans (by ring_nf; omega)

private theorem leafCount_pair_le {J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hJ : Matrix.PosDef J)
    (hχ : IsShortDual J χ ((8 * 2 ^ β) ^ 11)) (hβ : m ≤ β) (diag : ∀ i, J i i ≤ (8 * 2 ^ β : ℚ) ^ 11) :
    leafCount (J, χ) ≤ 80 * ((m + 2) ^ 2 * (β + 2)) := by
  have key {a b : ℚ} (ha : a ≤ (8 * 2 ^ β) ^ 11) (l) (h : b ≤ a * J l l) : b ≤ (2 ^ (11 * (β + 2 + 1))) ^ 2 :=
    h.trans ((mul_le_mul ha (diag l) (hJ.map_intCast.diag_pos (i := l)).le (by positivity)).trans_eq (by ring))
  have gram := leafCount_le (A := J) (s := β + 2) (by omega) fun i l => key (diag i) l <| by
    simpa [quad_apply, bilin_apply] using bilin_sq_le hJ.map_intCast.posSemidef (Pi.single i 1) (Pi.single l 1)
  have dual := leafCount_le (A := χ) (s := β + 2) (by omega) fun i l =>
    key (hχ.short i) l (Sampler.sq_le_dualSq_mul hJ _ l)
  exact (Nat.add_le_add gram dual).trans_eq (by ring)

private theorem short_of_bits (hW : W.det ≠ 0) (bits : leafCount (G, W, t) ≤ β) : IsShortDual G W ((2 ^ β) ^ 2) :=
  ⟨hW, fun i => (le_abs_self _).trans ((IntMatrix.abs_bilin_inv_le G (W i) (W i)).trans
    ((pow_le_pow_right₀ one_le_two (by
    have : leafCount (W i) ≤ leafCount W := leafCount_apply_le W.row i
    change leafCount G + (leafCount W + leafCount t) ≤ β at bits
    omega)).trans_eq (pow_mul _ β 2)))⟩

/-- Proposition 6.3, Step 1: the bit length of `J_j` and its full-rank set. -/
public theorem leafCount_gram_dual_le (hG : Matrix.PosDef G) (hW : W.det ≠ 0) (good : (choice q τ G W t).Good G W t)
    (hβ : m ≤ β)
    (bits : leafCount (G, W, t) ≤ β) (hq : q ≤ 48 * (2 ^ β) ^ 2) (hτ : 1 / τ ≤ 2 ^ β) (hj : j < q) :
    leafCount ((choice q τ G W t).gram G W j, (choice q τ G W t).dual G W j) ≤
      80 * ((m + 2) ^ 2 * (β + 2)) := by
  have one_le : (1 : ℚ) ≤ 2 ^ β := one_le_pow₀ one_le_two
  have first : 1 / τ ≤ (8 * 2 ^ β) ^ 11 := by linarith [pow_le_pow_right₀ one_le (by norm_num : 1 ≤ 11)]
  have others : (2 ^ β) ^ 2 + 1 / (4 * τ) ≤ (8 * 2 ^ β) ^ 11 := by
    linarith [pow_le_pow_right₀ one_le (by norm_num : 1 ≤ 11), pow_le_pow_right₀ one_le (by norm_num : 2 ≤ 11),
      (by ring : 1 / (4 * τ) = 1 / τ / 4)]
  exact leafCount_pair_le (good.isForm j hG) (good.isShortDual j hG (short_of_bits hW bits) first others) hβ
    (gram_diag_le hG good one_le (mod_cast rank_le bits) (mod_cast hq) (abs_gram_le bits) hj)

/-- The bit lengths of `t'` and of the products `b(q t', e_i)`, for any full-rank set. -/
public theorem choice_bits (hG : Matrix.PosDef G) (hW : W.det ≠ 0) (bits : leafCount (G, W, t) ≤ β) (pos : 0 < q)
    (hq : q ≤ 2 ^ (2 * β + 6)) (k : Fin m) :
    |(choice q τ G W t).p W k| ≤ 2 ^ (7 * β + 8) ∧ ((choice q τ G W t).t' G W k).den ≤ 2 ^ (3 * β + 6) ∧
      |(choice q τ G W t).t' G W k| ≤ 2 ^ (3 * β + 2) := by
  have near := Choice.near_le (C := choice q τ G W t) hG ((short_of_bits hW bits).isGsDual hG) pos rfl
  have hm' : (m : ℚ) ≤ 2 ^ β := mod_cast rank_le bits
  have bG := abs_gram_le bits
  change leafCount G + (leafCount W + leafCount t) ≤ β at bits
  have two {b : ℕ} (h : b ≤ β) : (2 : ℚ) ^ b ≤ 2 ^ β := pow_le_pow_right₀ one_le_two h
  have bt i : |(choice q τ G W t).t i| ≤ 2 ^ β := (abs_reduced_le t i).trans (one_le_pow₀ one_le_two)
  have inv i : (ratM G)⁻¹ i i ≤ 2 ^ β := (le_abs_self _).trans ((IntMatrix.abs_inv_le G i i).trans (two (by omega)))
  have hq' : (q : ℚ) ≤ (2 ^ β) ^ 2 * 64 := le_trans (by exact_mod_cast hq) (by ring : (2 : ℚ) ^ (2 * β + 6) = _).le
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast pos
  have e {a b : ℕ} : (2 : ℚ) ^ (a * β + b) = (2 ^ β) ^ a * 2 ^ b := by ring
  have h1 : (1 : ℚ) ≤ 2 ^ β := one_le_pow₀ one_le_two
  obtain ⟨C, rfl, hC⟩ : ∃ C : Choice m, C.q = q ∧ choice q τ G W t = C := ⟨_, rfl, rfl⟩
  rw [hC] at near bt ⊢
  have ht' i : |C.t' G W i| ≤ (2 ^ β) ^ 3 * 2 ^ 2 := by
    generalize (2 : ℚ) ^ β = X at *
    have target := (quad_le bG bt).trans (by gcongr : _ ≤ X * (_ * (X * _)))
    have distance := (le_mul_of_one_le_left (hG.map_intCast.quad_nonneg (C.t' G W - C.t)) (one_le_pow₀ hq1)).trans
      (near.trans (by gcongr : _ ≤ X / 4 * X ^ 2))
    have point : quad (ratM G) (C.t' G W) ≤ 16 * X ^ 5 := by
      linarith [quad_le_two_mul hG (C.t' G W) C.t, pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 5),
        pow_pos (one_pos.trans_le h1) 5]
    exact abs_le_of_sq_le_sq ((coord_sq_le_mul hG.map_intCast (inv i) point).trans_eq (by ring)) (by positivity)
  refine ⟨?_, ?_, (ht' k).trans_eq e.symm⟩
  · have product := congrFun (Choice.mulVec_t' (C := C) (W := W) hG) k
    rw [Pi.smul_apply, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity)] at product
    have bound := (abs_dotProduct_le (ratM G k) ht').trans (mul_le_mul_of_nonneg_right
      ((IntMatrix.sum_abs_le (G k)).trans (two ((leafCount_apply_le G.row k).trans (le_self_add.trans bits))))
      (by positivity))
    rw [← Int.cast_le (R := ℚ)]
    push_cast
    rw [e, show ((C.p W k : ℤ) : ℚ) = _ from product, abs_mul, Nat.abs_cast]
    refine (mul_le_mul hq' bound (abs_nonneg _) (by positivity)).trans ?_
    linarith [pow_le_pow_right₀ h1 (by norm_num : 6 ≤ 7)]
  · refine (IntMatrix.den_le_of_inv (G := G) (z := (G.adjugate *ᵥ C.p W) k) pos ?_).trans ?_
    · rw [Choice.t', Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by positivity), inv_map_eq_smul_adjugate,
        smul_mulVec, ← castVec_mulVec]
      rfl
    · exact (Nat.mul_le_mul hq
        ((IntMatrix.max_det_le G).trans (Nat.pow_le_pow_right two_pos (by omega : _ ≤ β)))).trans_eq
        (by ring)

/-- The bit lengths of the coefficients `n_i`. -/
public theorem plane_bits (hG : Matrix.PosDef G) (hW : W.det ≠ 0) (bits : leafCount (G, W, t) ≤ β) (pos : 0 < q)
    (hq : q ≤ 2 ^ (2 * β + 6)) (k : Fin m) :
    |plane q G W (reduced t) k| ≤ 2 ^ (9 * β + 8) := by
  have hp i : |ratV (plane q G W (reduced t) ᵥ* W) i| ≤ 2 ^ (7 * β + 8) := by
    rw [castVec_apply, eq_intCast]
    exact_mod_cast (choice_bits (τ := 0) hG hW bits pos hq i).1
  have hm : (m : ℚ) ≤ 2 ^ β := mod_cast rank_le bits
  change leafCount G + (leafCount W + leafCount t) ≤ β at bits
  generalize plane q G W (reduced t) = n at hp ⊢
  have e : ratV (n ᵥ* W) ᵥ* (ratM W)⁻¹ = ratV n := by
    rw [castVec_vecMul, vecMul_inv_cancel _ ((det_map_ne_zero Int.cast_injective).2 hW).isUnit]
  have h := abs_dotProduct_le_card_mul hp fun i => (IntMatrix.abs_inv_le W i k).trans
    (pow_le_pow_right₀ one_le_two (by omega : _ ≤ β))
  rw [Fintype.card_fin] at h
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  calc _ ≤ _ := (congrArg abs (congrFun e k)).ge.trans h
    _ ≤ 2 ^ β * (2 ^ (7 * β + 8) * 2 ^ β) := by gcongr
    _ = _ := by ring

public theorem leafCount_reduced_le (t : Fin m → ℚ) : leafCount (reduced t) ≤ leafCount t * 7 :=
  leafCount_fun_le_mul fun i => by
    have den_le : (reduced t i).den ≤ 2 ^ leafCount (t i) :=
      (Rat.sub_intCast_den ..).trans_le (den_le_of_leafCount le_rfl)
    have := leafCount_rat_le_of_le (k := 0) den_le (abs_reduced_le t i)
    have := size_add_size_le (t i)
    omega

/-- The bit length of the target of the nearest plane algorithm. -/
public theorem target_bits (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) (c : ℚ) (k : Fin m) :
    ((c • (ratM G *ᵥ t) ᵥ* (ratM W)⁻¹) k).den ≤
      2 ^ (leafCount c + (leafCount G + leafCount t + m + leafCount W + m) + 1) ∧
      |(c • (ratM G *ᵥ t) ᵥ* (ratM W)⁻¹) k| ≤
        2 ^ (leafCount c + (leafCount G + leafCount t + m + leafCount W + m) + 1) := by
  have h := ((((Ht.intCast (abs_entry_le_leafCount G)).mul' (.col (ν := Unit) t)).transpose.mul'
    (IntMatrix.ht_inv W)).smul c).mono (Nat.le_succ _)
  exact ⟨h.den_le () k, h.abs_le () k⟩

public theorem den_le_succ (m : ℕ) : den m ≤ 48 * (m * m) + 1 := by
  rcases m with _ | m
  exacts [by decide, (den_le m.succ_pos).trans (sq (m + 1) ▸ Nat.le_succ _)]

/-- A point of `t + Λ` of norm at most one has the denominators of `t` and small coordinates. -/
public theorem errors_bits {z : Fin m → ℚ} (h : z ∈ errors G 1 t) (hG : Matrix.PosDef G) (i : Fin m) :
    (z i).den ≤ 2 ^ leafCount t ∧ |z i| ≤ 2 ^ leafCount G := by
  have h1 : (1 : ℚ) ≤ 2 ^ leafCount G := one_le_pow₀ one_le_two
  refine ⟨?_, abs_le_of_sq_le_sq ((coord_sq_le_mul hG.map_intCast (le_of_abs_le (IntMatrix.abs_inv_le G i i))
    (h.2.trans (by linarith : _ ≤ (2 : ℚ) ^ leafCount G))).trans_eq (sq _).symm) (by positivity)⟩
  obtain ⟨⟨y, rfl⟩, -⟩ := h
  rw [Pi.add_apply, castVec_apply, eq_intCast, Rat.add_intCast_den]
  exact den_le_of_leafCount (leafCount_apply_le t i)

/-- Proposition 6.3, Step 1: the bit length of `R = 145 m²`. -/
public theorem leafCount_radius_le (hβ : m ≤ β) : leafCount (145 * m ^ 2 : ℚ) ≤ 4 * β + 24 := by
  have hX : (m : ℚ) ≤ 2 ^ β := by exact_mod_cast hβ.trans Nat.lt_two_pow_self.le
  refine (leafCount_rat_le_of_le (j := 0) (k := 8 + β * 2) (by norm_cast) ?_).trans_eq (by ring)
  rw [abs_of_nonneg (by positivity), pow_add, pow_mul]
  gcongr
  norm_num

end QL.Decoder

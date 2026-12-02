/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Minimal.Blocks

/-!
# Notation on `K^D`  (paper, §2, last paragraph)

Paper, §2 (condensed): "On K^D write v = (v_0, …, v_{D−1}), [b]_j for b in slot j, V⁻v = √2 v_0, V⁺v = √2 v_{D−1},
and E₋, E₊ for the projections onto the first and last slot."

Lean: `Pw d K` is the Hilbert sum of `D = d + 1` copies of `K` (`PiLp 2`), slots indexed by
`Fin (d + 1)`, slot `0` first and `Fin.last d` last.  `prj j` is `v ↦ v_j`, `sing j` is `b ↦ [b]_j`,
`coord A` is the block-diagonal operator `(A_j)_j`, `lift d A = A ⊗ 1`, `shift` is `[b]_j ↦ [b]_{j+1}`,
`Vminus = √2 • prj 0`, `Vplus = √2 • prj (Fin.last d)`, `Eminus`/`Eplus` the slot projections as
operators on `Pw d K`, `Vmap b = ([b]_0 + [b]_{D−1})/√2` (the embedding `K ⊂ K^D` of the
Construction), and `sepOp d Ap Am = Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap` (the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` of
Lemma 3.2(c); mind the argument order: plus first).
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- The Hilbert sum of `d + 1` copies of `K`: the paper's `K^D` with `D = d + 1`. -/
abbrev Pw (d : ℕ) (K : Type) : Type := PiLp 2 (fun _ : Fin (d + 1) => K)

section Next

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- `v ↦ v_j`. -/
def prj (t : Fin (d + 1)) : Pw d K →L[ℂ] K := PiLp.proj 2 (fun _ : Fin (d + 1) => K) t

/-- An operator into `Pw d K` from its coordinates. -/
def mkPi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Fin (d + 1) → E →L[ℂ] K) :
    E →L[ℂ] Pw d K :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (d + 1) => K)).symm :
      (Fin (d + 1) → K) →L[ℂ] Pw d K) ∘L ContinuousLinearMap.pi B

/-- `b ↦ [b]_j`: `b` in slot `j`. -/
def sing (t : Fin (d + 1)) : K →L[ℂ] Pw d K :=
  mkPi (fun s => if s = t then ContinuousLinearMap.id ℂ K else 0)

/-- The block-diagonal operator `(coord A v)_j = A_j v_j`. -/
def coord (A : Fin (d + 1) → K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => A t ∘L prj t)

/-- `A ⊗ 1`: `A` in every slot. -/
def lift (d : ℕ) (A : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun _ => A)

/-- The slot shift `(shift v)_0 = 0`, `(shift v)_{j+1} = v_j` (so `[b]_j ↦ [b]_{j+1}`,
`[b]_{D-1} ↦ 0`). -/
def shift (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => Fin.cases 0 (fun s : Fin d => prj s.castSucc) t)

/-- The scalar `1/√2` as a complex number. -/
def isq2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The scalar `√2` as a complex number. -/
def sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- Paper: `V⁻ v = √2 v_0`. -/
def Vminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj 0

/-- Paper: `V⁺ v = √2 v_{D−1}`. -/
def Vplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj (Fin.last d)

/-- Paper: `E₋`, the projection onto the first slot. -/
def Eminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = 0 then 1 else 0)

/-- Paper: `E₊`, the projection onto the last slot. -/
def Eplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then 1 else 0)

/-- The Construction's embedding `b ↦ ([b]_0 + [b]_{D−1})/√2`. -/
def Vmap (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : K →L[ℂ] Pw d K :=
  isq2 • (sing 0 + sing (Fin.last d))

/-- `Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap`: `Ap` in the last slot, `Am` in slot `0`, zero elsewhere. -/
def sepOp (d : ℕ) (Ap Am : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then Ap else if t = 0 then Am else 0)

@[simp] theorem prj_apply (t : Fin (d + 1)) (ξ : Pw d K) : prj t ξ = ξ t := rfl

@[simp] theorem mkPi_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Fin (d + 1) → E →L[ℂ] K) (x : E) (t : Fin (d + 1)) : mkPi B x t = B t x := rfl

theorem sing_apply (t s : Fin (d + 1)) (v : K) : sing t v s = if s = t then v else 0 := by
  unfold sing
  rw [mkPi_apply]
  split_ifs <;> rfl

@[simp] theorem sing_apply_self (t : Fin (d + 1)) (v : K) : sing t v t = v := by
  simp [sing_apply]

theorem sing_apply_ne {t s : Fin (d + 1)} (h : s ≠ t) (v : K) : sing t v s = 0 := by
  simp [sing_apply, h]

@[simp] theorem coord_apply (A : Fin (d + 1) → K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    coord A ξ t = A t (ξ t) := rfl

@[simp] theorem lift_apply (A : K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    lift d A ξ t = A (ξ t) := rfl

@[simp] theorem shift_apply_zero (ξ : Pw d K) : shift d K ξ 0 = 0 := rfl

@[simp] theorem shift_apply_succ (ξ : Pw d K) (s : Fin d) :
    shift d K ξ s.succ = ξ s.castSucc := rfl

theorem Vmap_apply (v : K) (t : Fin (d + 1)) :
    Vmap d K v t = isq2 • (sing 0 v t + sing (Fin.last d) v t) := rfl

@[simp] theorem Vminus_apply (ξ : Pw d K) : Vminus d K ξ = sq2 • ξ 0 := rfl

@[simp] theorem Vplus_apply (ξ : Pw d K) : Vplus d K ξ = sq2 • ξ (Fin.last d) := rfl

theorem coord_mul (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A * coord B = coord (fun t => A t * B t) := rfl

theorem coord_add (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A + coord B = coord (fun t => A t + B t) := rfl

theorem coord_sub (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A - coord B = coord (fun t => A t - B t) := rfl

theorem coord_smul (a : ℂ) (A : Fin (d + 1) → K →L[ℂ] K) :
    a • coord A = coord (fun t => a • A t) := rfl

theorem coord_congr {A B : Fin (d + 1) → K →L[ℂ] K} (h : ∀ t, A t = B t) : coord A = coord B := by
  rw [show A = B from funext h]

theorem lift_mul (A B : K →L[ℂ] K) : lift d (A * B) = lift d A * lift d B := rfl

theorem lift_one : lift d (1 : K →L[ℂ] K) = 1 := rfl

theorem lift_zero : lift d (0 : K →L[ℂ] K) = 0 := rfl

theorem lift_sub (A B : K →L[ℂ] K) : lift d (A - B) = lift d A - lift d B := rfl

theorem lift_pow (A : K →L[ℂ] K) (n : ℕ) : lift d A ^ n = lift d (A ^ n) := by
  induction n with
  | zero => simp [lift_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, lift_mul]

theorem aeval_lift (A : K →L[ℂ] K) (p : ℂ[X]) : aeval (lift d A) p = lift d (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, lift_pow, ← Algebra.smul_def, ← Algebra.smul_def]
    rfl

/-! ### Norms and inner products on `Pw d K` -/

theorem zero_ne_last (hd : 1 ≤ d) : (0 : Fin (d + 1)) ≠ Fin.last d := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

omit [InnerProductSpace ℂ K] in
theorem norm_sq_Pw (ξ : Pw d K) : ‖ξ‖ ^ 2 = ∑ t, ‖ξ t‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d + 1) => K) ξ

-- The following proof tracks that of `le_of_sq_le_sq` in Mathlib,
-- Mathlib/Algebra/Order/Ring/Abs.lean:
--   Copyright (c) 2016 Jeremy Avigad. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

theorem norm_isq2_sq : ‖isq2‖ ^ 2 = 1 / 2 := by
  unfold isq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem norm_sq2 : ‖sq2‖ = Real.sqrt 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_sq2_sq : ‖sq2‖ ^ 2 = 2 := by
  rw [norm_sq2, Real.sq_sqrt (by norm_num)]

theorem sq2_mul_isq2 : sq2 * isq2 = 1 := by
  unfold sq2 isq2
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
  simp

theorem finrank_Pw [FiniteDimensional ℂ K] : finrank ℂ (Pw d K) = finrank ℂ K * (d + 1) := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin (d + 1) → K)).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

omit [InnerProductSpace ℂ K] in
theorem norm_apply_le (ξ : Pw d K) (t : Fin (d + 1)) : ‖ξ t‖ ≤ ‖ξ‖ :=
  PiLp.norm_apply_le ξ t

theorem norm_coord_le (A : Fin (d + 1) → K →L[ℂ] K) (C : ℝ) (hA : ∀ t, ‖A t‖ ≤ C) :
    ‖coord A‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [mul_pow, norm_sq_Pw, norm_sq_Pw, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [coord_apply, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _))

theorem norm_lift_le (A : K →L[ℂ] K) : ‖lift d A‖ ≤ ‖A‖ :=
  norm_coord_le _ _ fun _ => le_rfl

theorem norm_shift_le : ‖shift d K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [one_mul, norm_sq_Pw, norm_sq_Pw, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [shift_apply_zero, shift_apply_succ, norm_zero]
  have := sq_nonneg ‖ξ (Fin.last d)‖
  linarith

theorem norm_prj_le (t : Fin (d + 1)) : ‖(prj t : Pw d K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact norm_apply_le ξ t

theorem inner_sing (ζ : Pw d K) (t : Fin (d + 1)) (v : K) :
    ⟪ζ, sing t v⟫_ℂ = ⟪ζ t, v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem norm_sing (t : Fin (d + 1)) (v : K) : ‖(sing t v : Pw d K)‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, norm_zero]
    simp
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem Vmap_apply_zero (hd : 1 ≤ d) (v : K) : Vmap d K v 0 = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd), add_zero]

theorem Vmap_apply_last (hd : 1 ≤ d) (v : K) : Vmap d K v (Fin.last d) = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd).symm, zero_add]

theorem Vmap_apply_ne {t : Fin (d + 1)} (h0 : t ≠ 0) (hl : t ≠ Fin.last d) (v : K) :
    Vmap d K v t = 0 := by
  rw [Vmap_apply, sing_apply_ne h0, sing_apply_ne hl]
  simp

/-- The embedding `b ↦ ([b]_0 + [b]_{D−1})/√2` is an isometry (`D ≥ 2`). -/
theorem norm_Vmap (hd : 1 ≤ d) (v : K) : ‖Vmap d K v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd)]
  · rw [Vmap_apply_zero hd, Vmap_apply_last hd, norm_smul, mul_pow, norm_isq2_sq]
    ring
  · intro c _ hc
    rw [Vmap_apply_ne hc.1 hc.2]
    simp

/-- Paper (3), first part: `V⁻ b = b` for `b` in the image of the embedding. -/
theorem Vminus_Vmap (hd : 1 ≤ d) (v : K) : Vminus d K (Vmap d K v) = v := by
  rw [Vminus_apply, Vmap_apply_zero hd, smul_smul, sq2_mul_isq2, one_smul]

/-- Paper (3), first part: `V⁺ b = b` for `b` in the image of the embedding. -/
theorem Vplus_Vmap (hd : 1 ≤ d) (v : K) : Vplus d K (Vmap d K v) = v := by
  rw [Vplus_apply, Vmap_apply_last hd, smul_smul, sq2_mul_isq2, one_smul]

theorem lift_Vmap (A : K →L[ℂ] K) (v : K) : lift d A (Vmap d K v) = Vmap d K (A v) := by
  refine PiLp.ext fun t => ?_
  rw [lift_apply, Vmap_apply, Vmap_apply]
  simp only [sing_apply, map_smul, map_add]
  split_ifs <;> simp

omit [InnerProductSpace ℂ K] in
theorem pyth_last_zero (hd : 1 ≤ d) (ξ : Pw d K) :
    ‖ξ (Fin.last d)‖ ^ 2 + ‖ξ 0‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_Pw, ← Finset.sum_pair (f := fun t => ‖ξ t‖ ^ 2) (zero_ne_last hd).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- Paper (3), second part: `½ (‖V⁻ v‖² + ‖V⁺ v‖²) ≤ ‖v‖²`. -/
theorem pyth_V (hd : 1 ≤ d) (ξ : Pw d K) :
    (‖Vminus d K ξ‖ ^ 2 + ‖Vplus d K ξ‖ ^ 2) / 2 ≤ ‖ξ‖ ^ 2 := by
  rw [Vminus_apply, Vplus_apply, norm_smul, norm_smul, mul_pow, mul_pow, norm_sq2_sq]
  have := pyth_last_zero hd ξ
  linarith

theorem norm_sepOp_le (Sp Sm : K →L[ℂ] K) (M : ℝ) (hp : ‖Sp‖ ≤ M) (hm : ‖Sm‖ ≤ M) :
    ‖sepOp d Sp Sm‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  refine norm_coord_le _ _ fun t => ?_
  split_ifs
  · exact hp
  · exact hm
  · rwa [norm_zero]

theorem inner_sepOp (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      ⟪ζ (Fin.last d), Sp (ξ (Fin.last d))⟫_ℂ + ⟪ζ 0, Sm (ξ 0)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_add_of_mem (Fin.last d) 0 (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd).symm]
  · unfold sepOp
    rw [coord_apply, coord_apply]
    simp only [ite_true, zero_ne_last hd, ite_false]
  · intro c _ hc
    unfold sepOp
    rw [coord_apply]
    simp [hc.1, hc.2]

/-- `⟪w, (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊) v⟫ = ½ ⟪V⁺ w, A₊ V⁺ v⟫ + ½ ⟪V⁻ w, A₋ V⁻ v⟫`: the operator
`A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` is `½ ((V⁻)* A₋ V⁻ + (V⁺)* A₊ V⁺)`, stated through inner products. -/
theorem inner_sepOp_V (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      (⟪Vplus d K ζ, Sp (Vplus d K ξ)⟫_ℂ + ⟪Vminus d K ζ, Sm (Vminus d K ξ)⟫_ℂ) / 2 := by
  rw [inner_sepOp hd]
  simp only [Vplus_apply, Vminus_apply, map_smul, inner_smul_left, inner_smul_right]
  have hc : (starRingEnd ℂ) sq2 = sq2 := by unfold sq2; exact Complex.conj_ofReal _
  have hs : sq2 * sq2 = 2 := by
    unfold sq2; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hc, ← mul_assoc, ← mul_assoc, hs]
  ring

theorem sepOp_add (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap + Bp) (Am + Bm) = sepOp d Ap Am + sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_add]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_sub (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap - Bp) (Am - Bm) = sepOp d Ap Am - sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_sub]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_smul (a : ℂ) (Ap Am : K →L[ℂ] K) :
    sepOp d (a • Ap) (a • Am) = a • sepOp d Ap Am := by
  unfold sepOp
  rw [coord_smul]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

end Next

end IspMinimal

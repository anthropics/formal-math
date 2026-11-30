/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Solovay.Kernel
import Mathlib.Data.Set.Finite.List

/-! # [vMW12] Section 4.3.3: the procedure compute-sequence, Claim 4.12 and Theorem 4.5

With the kernel of Section 4.3.5 a node approximates `V₁, W₁, V₂, W₂`, so that there are 9 factors in place of 5. -/

public section

namespace QL.VMW12

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n G : Type} [Fintype n] [DecidableEq n]

/-! ### The levels -/

/-- The accuracy `ε_ℓ = b ε_(ℓ-1)^1.5` of the level `ℓ`. -/
@[expose] noncomputable def eps (d : ℕ) : ℕ → ℝ
  | 0 => epsZero d
  | ℓ + 1 => bConst d * eps d ℓ ^ (1.5 : ℝ)

/-- The number `log (1 / ε_ℓ)`, which is rational. -/
@[expose] def expo (d ℓ : ℕ) : ℚ := 8 + 8 * lgDim d + (3 / 2) ^ ℓ

/-- The exponent of a power of two below `ε_ℓ / (4 c)`. -/
@[expose] def fineBits (d ℓ : ℕ) : ℕ := ⌈expo d ℓ⌉₊ + (8 + lgDim d)

/-- The exponent of a power of two below `ε_j / (4 c 9^(j-1))`. -/
@[expose] def trackBits (d j : ℕ) : ℕ := fineBits d j + 4 * (j - 1)

/-- The exponent of the power of two between `√ε_ℓ` and `2 √ε_ℓ`. -/
@[expose] def rootBits (d ℓ : ℕ) : ℕ := ⌊expo d ℓ / 2⌋₊

/-- The smallest `L` with `ε_L ≤ 2⁻ᵗ`. -/
@[expose] def depth (d t : ℕ) : ℕ := (List.range t).findIdx fun ℓ => (t : ℚ) ≤ expo d ℓ

/-- `f(2⁻ᵗ) = 2^(-inputBits d m t)`: the accuracy of the given matrices, for candidates of at most `m` gates. -/
@[expose] def inputBits (d m t : ℕ) : ℕ := trackBits d (depth d t) + m.size + 1

section
variable {d ℓ j t m : ℕ}

@[sign] theorem one_le_cConst : (1 : ℝ) ≤ cConst d := by
  simp only [cConst, Rat.cast_pow, Rat.cast_ofNat]
  exact one_le_pow₀ one_le_two

theorem eps_eq_rpow (d ℓ : ℕ) : eps d ℓ = 2 ^ (-(expo d ℓ : ℝ)) := by
  induction ℓ with
  | zero =>
    simp only [eps, epsZero, expo, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, inv_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    congr 1
    push_cast
    ring
  | succ ℓ ih =>
    simp only [eps, ih, bConst, expo, Rat.cast_pow, Rat.cast_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring

@[sign] theorem eps_pos : 0 < eps d ℓ := eps_eq_rpow d ℓ ▸ by positivity

theorem expo_pos : 0 < expo d ℓ := by
  unfold expo
  positivity

theorem expo_mono (d : ℕ) : Monotone (expo d) := fun _ _ h => by
  unfold expo
  gcongr
  norm_num

theorem eps_le_inv_two_pow_iff : eps d ℓ ≤ 2⁻¹ ^ t ↔ (t : ℚ) ≤ expo d ℓ := by
  rw [eps_eq_rpow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
    Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff]
  exact_mod_cast Iff.rfl

theorem eps_le_epsZero : eps d ℓ ≤ epsZero d := by
  change _ ≤ eps d 0
  rw [eps_eq_rpow, eps_eq_rpow]
  gcongr
  · exact one_le_two
  · exact expo_mono d ℓ.zero_le

theorem eps_le_one : eps d ℓ ≤ 1 := by simpa using (eps_le_inv_two_pow_iff (t := 0)).2 (mod_cast expo_pos.le)

/-- The levels shrink, since `b √ε₀ = 1 / √2`. -/
theorem eps_succ_le : eps d (ℓ + 1) ≤ 3 / 4 * eps d ℓ := by
  have square_le : (bConst d * √(eps d ℓ)) ^ 2 ≤ (3 / 4) ^ 2 :=
    calc (bConst d * √(eps d ℓ)) ^ 2 = (bConst d : ℝ) ^ 2 * eps d ℓ := by rw [mul_pow, Real.sq_sqrt eps_pos.le]
      _ ≤ (bConst d : ℝ) ^ 2 * epsZero d := by gcongr; exact eps_le_epsZero
      _ = 2⁻¹ := by
        simp only [bConst, epsZero, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, inv_pow]
        field_simp
        ring
      _ ≤ (3 / 4) ^ 2 := by norm_num
  calc eps d (ℓ + 1) = bConst d * √(eps d ℓ) * eps d ℓ := by
        rw [eps, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add_one eps_pos.ne']
        norm_num
    _ ≤ 3 / 4 * eps d ℓ := by
      gcongr
      exact le_of_sq_le_sq square_le (by norm_num)

theorem inv_two_pow_fineBits_le : 2⁻¹ ^ fineBits d ℓ ≤ eps d ℓ / (4 * cConst d) := by
  have ceil_le : (2⁻¹ : ℝ) ^ ⌈expo d ℓ⌉₊ ≤ eps d ℓ := by
    rw [eps_eq_rpow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    gcongr
    · exact one_le_two
    · exact_mod_cast Nat.le_ceil _
  have four_c : (4 * cConst d : ℝ) = 2 ^ (8 + lgDim d) := by
    simp only [cConst, Rat.cast_pow, Rat.cast_ofNat]
    ring
  rw [fineBits, pow_add, four_c, inv_pow _ (8 + _), ← div_eq_mul_inv]
  gcongr

/-- The printed choice `ε* = ε₀ / c` is admissible. -/
theorem radius_spec (d : ℕ) :
    0 < epsZero d / cConst d ∧ epsZero d / cConst d + 3 * epsZero d / cConst d ≤ epsZero d := by
  have ε_pos : 0 < epsZero d := by unfold epsZero; positivity
  have four_le : 4 ≤ cConst d := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (Nat.le_add_right 6 _))
  refine ⟨by positivity, ?_⟩
  calc _ = 4 * epsZero d / cConst d := by ring
    _ ≤ 4 * epsZero d / 4 := by gcongr
    _ = epsZero d := by ring

/-- The relative error `ε_j / (2 c 9^(j-1))` that one gate of the net adds to the matrix `M̂_j`. -/
@[expose] noncomputable def drift (d j : ℕ) : ℝ := eps d j / (2 * cConst d * 9 ^ (j - 1))

@[sign] theorem drift_pos : 0 < drift d j := by
  unfold drift
  positivity

theorem eps_div_cConst_le_one : eps d ℓ / cConst d ≤ 1 := (div_le_self eps_pos.le one_le_cConst).trans eps_le_one

theorem one_add_drift_pow_le {r : ℕ} (hr : r ≤ 9 ^ (j - 1)) : (1 + drift d j) ^ r - 1 ≤ eps d j / cConst d := by
  have total_le : 2 * (r * drift d j) ≤ eps d j / cConst d :=
    calc 2 * (r * drift d j) ≤ 2 * (9 ^ (j - 1) * drift d j) := by
          gcongr
          exact_mod_cast hr
      _ = eps d j / cConst d := by
        unfold drift
        field_simp
  have small : r * drift d j ≤ 1 := by linarith [eps_div_cConst_le_one (d := d) (ℓ := j)]
  exact (Real.one_add_pow_sub_one_le drift_pos.le small).trans total_le

theorem inv_two_pow_trackBits_le : 2⁻¹ ^ trackBits d j ≤ drift d j / 2 := by
  calc (2⁻¹ : ℝ) ^ trackBits d j = 2⁻¹ ^ fineBits d j / 16 ^ (j - 1) := by
        rw [trackBits, pow_add, pow_mul, div_eq_mul_inv, ← inv_pow]
        norm_num
    _ ≤ eps d j / (4 * cConst d) / 9 ^ (j - 1) := by
      gcongr
      · exact inv_two_pow_fineBits_le
      · norm_num
    _ = drift d j / 2 := by
      unfold drift
      field_simp
      norm_num

theorem trackBits_mono (d : ℕ) : Monotone (trackBits d) := fun _ _ h => by
  unfold trackBits fineBits
  gcongr
  exact expo_mono d h

private theorem sqrt_eps : √(eps d ℓ) = 2 ^ (-(expo d ℓ / 2 : ℝ)) := by
  rw [eps_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
  congr 1
  ring

theorem sqrt_eps_le : √(eps d ℓ) ≤ 2⁻¹ ^ rootBits d ℓ := by
  rw [sqrt_eps, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  gcongr
  · exact one_le_two
  · exact_mod_cast Nat.floor_le (half_pos expo_pos).le

theorem inv_two_pow_rootBits_le : 2⁻¹ ^ rootBits d ℓ ≤ 2 * √(eps d ℓ) := by
  have lt_floor : (expo d ℓ / 2 : ℝ) < rootBits d ℓ + 1 := mod_cast Nat.lt_floor_add_one (expo d ℓ / 2)
  rw [sqrt_eps, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, mul_comm, ← Real.rpow_add_one two_ne_zero]
  gcongr
  · exact one_le_two
  · linarith

private theorem le_pow_three_halves (t : ℕ) : (t : ℚ) ≤ (3 / 2) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have bernoulli : 1 + t * 2⁻¹ ≤ (1 + 2⁻¹ : ℚ) ^ t := one_add_mul_le_pow (by norm_num) t
    rw [pow_succ, Nat.cast_succ]
    norm_num at bernoulli
    linarith

theorem depth_le (d t : ℕ) : depth d t ≤ t := List.findIdx_le_length.trans List.length_range.le

theorem expo_lt_of_lt_depth (h : ℓ < depth d t) : expo d ℓ < t := by
  simpa using List.not_of_lt_findIdx h

theorem le_expo_depth (d t : ℕ) : (t : ℚ) ≤ expo d (depth d t) := by
  rcases (depth_le d t).eq_or_lt with last | lt
  · rw [last, expo]
    exact le_add_of_nonneg_of_le (by positivity) (le_pow_three_halves t)
  · have found := List.findIdx_getElem (xs := List.range t) (w := lt.trans_eq List.length_range.symm)
    exact (of_decide_eq_true found).trans_eq (congrArg _ (List.getElem_range _))

/-- `depth d t` is the smallest `L` with `ε_L ≤ 2⁻ᵗ`. -/
theorem isLeast_depth (d t : ℕ) : IsLeast {L | eps d L ≤ 2⁻¹ ^ t} (depth d t) :=
  ⟨eps_le_inv_two_pow_iff.2 (le_expo_depth d t),
    fun _ h => not_lt.1 fun lt => (expo_lt_of_lt_depth lt).not_ge (eps_le_inv_two_pow_iff.1 h)⟩

/-- The tree has depth `O(log log (1 / ε))`, so that its size is `polylog (1 / ε)`. -/
theorem pow_depth_le {a : ℕ} (pos : 0 < a) (ha : a ≤ 11) : a ^ depth d t ≤ a * (t + 1) ^ 6 := by
  cases last : depth d t with
  | zero => exact Nat.mul_pos pos (by positivity)
  | succ ℓ =>
    have pow_le : (3 / 2 : ℚ) ^ ℓ ≤ t + 1 :=
      calc (3 / 2 : ℚ) ^ ℓ ≤ expo d ℓ := le_add_of_nonneg_left (by positivity)
        _ ≤ t := (expo_lt_of_lt_depth (last ▸ ℓ.lt_succ_self)).le
        _ ≤ t + 1 := by linarith
    have base_le : (a : ℚ) ≤ (3 / 2) ^ 6 := (Nat.cast_le.2 ha).trans (by norm_num)
    have size_le : (a : ℚ) ^ ℓ ≤ (t + 1) ^ 6 :=
      calc (a : ℚ) ^ ℓ ≤ ((3 / 2) ^ 6) ^ ℓ := by gcongr
        _ = ((3 / 2) ^ ℓ) ^ 6 := pow_right_comm ..
        _ ≤ (t + 1) ^ 6 := by gcongr
    rw [pow_succ']
    exact Nat.mul_le_mul_left a (mod_cast size_le)

theorem inv_two_pow_inputBits_le : 2⁻¹ ^ inputBits d m t ≤ eps d (depth d t) / cConst d := by
  have bits_le : fineBits d (depth d t) ≤ inputBits d m t := by
    unfold inputBits trackBits
    omega
  calc (2⁻¹ : ℝ) ^ inputBits d m t ≤ 2⁻¹ ^ fineBits d (depth d t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) bits_le
    _ ≤ eps d (depth d t) / (4 * cConst d) := inv_two_pow_fineBits_le
    _ ≤ eps d (depth d t) / cConst d := by
      gcongr
      linarith [one_le_cConst (d := d)]

/-- The function `f` is a polynomial in `ε`. -/
theorem inputBits_le (d m t : ℕ) : inputBits d m t ≤ 6 * t + (18 + 9 * lgDim d + m.size) := by
  have expo_le : expo d (depth d t) ≤ (2 * t + (9 + 8 * lgDim d) : ℕ) := by
    cases last : depth d t with
    | zero =>
      simp only [expo]
      push_cast
      linarith [t.cast_nonneg (α := ℚ)]
    | succ ℓ =>
      have below : expo d ℓ < t := expo_lt_of_lt_depth (last ▸ ℓ.lt_succ_self)
      simp only [expo, pow_succ] at below ⊢
      push_cast
      linarith [t.cast_nonneg (α := ℚ), (lgDim d).cast_nonneg (α := ℚ)]
  have ceil_le := Nat.ceil_le.2 expo_le
  have depth_le := depth_le d t
  unfold inputBits trackBits fineBits
  omega

end

/-! ### Distances -/

section
variable {δ δ' : ℝ} {A B : Mat n} {U V : specialUnitaryGroup n ℂ}

theorem Close.mono (h : Close δ A U) (le : δ ≤ δ') : Close δ' A U := h.trans le

theorem Close.nonneg (h : Close δ A U) : 0 ≤ δ := (norm_nonneg _).trans h

theorem close_one : Close 0 (1 : Mat n) 1 := by simp [Close]

theorem Close.norm_le (h : Close δ A U) : ‖val A‖ ≤ 1 + δ := by
  have unit_le : ‖U.1‖ ≤ 1 := by
    nontriviality Matrix n n ℂ
    exact (CStarRing.norm_of_mem_unitary U.2.1).le
  exact (norm_le_norm_add_norm_sub' _ U.1).trans (add_le_add unit_le h)

theorem Close.conjTranspose (h : Close δ A U) : Close δ Aᴴ U⁻¹ := by
  change ‖val Aᴴ - U.1ᴴ‖ ≤ δ
  rwa [val_conjTranspose, ← conjTranspose_sub, l2_opNorm_conjTranspose]

theorem Close.trunc (h : Close δ A U) (p : ℕ) : Close (2⁻¹ ^ p + δ) (trunc p A) U :=
  (norm_sub_le_norm_sub_add_norm_sub _ (val A) _).trans (add_le_add (norm_trunc_sub_le p A) h)

/-- Inequalities (4.2) and (4.3). -/
theorem Close.mul (hA : Close δ A U) (hB : Close δ' B V) : Close (δ * (1 + δ') + δ') (A * B) (U * V) := by
  have left : ‖val A * val B - U * val B‖ ≤ δ * (1 + δ') := by
    rw [← sub_mul]
    exact (norm_mul_le ..).trans (mul_le_mul hA hB.norm_le (norm_nonneg _) hA.nonneg)
  have right : ‖(U * val B - U * V : Matrix n n ℂ)‖ ≤ δ' := by
    rwa [← mul_sub, CStarRing.norm_mem_unitary_mul _ U.2.1]
  rw [Close, map_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add left right)

theorem Close.within (hU : Close δ A U) (hV : Close δ' A V) : Within (δ + δ') U V :=
  (norm_sub_le_norm_sub_add_norm_sub _ (val A) _).trans (add_le_add (norm_sub_rev (val A) U.1 ▸ hU) hV)

theorem Close.of_within (hU : Close δ A U) (near : Within δ' U V) : Close (δ + δ') A V :=
  (norm_sub_le_norm_sub_add_norm_sub _ U.1 _).trans (add_le_add hU near)

theorem Close.norm_sub_le (hA : Close δ A U) (hB : Close δ' B U) : ‖val (A - B)‖ ≤ δ + δ' := by
  rw [map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ U.1 _).trans (add_le_add hA (norm_sub_rev (val B) U.1 ▸ hB))

theorem Close.of_norm_sub_le (hB : Close δ' B U) (near : ‖val (A - B)‖ ≤ δ) : Close (δ + δ') A U :=
  (norm_sub_le_norm_sub_add_norm_sub _ (val B) _).trans (add_le_add (map_sub val A B ▸ near) hB)

theorem Within.mono (h : Within δ U V) (le : δ ≤ δ') : Within δ' U V := h.trans le

theorem within_mul_right_iff (W : specialUnitaryGroup n ℂ) : Within δ (U * W) (V * W) ↔ Within δ U V := by
  change ‖(U * W - V * W : Matrix n n ℂ)‖ ≤ δ ↔ _
  rw [← sub_mul, CStarRing.norm_mul_mem_unitary _ W.2.1, Within]

theorem exists_close (U : specialUnitaryGroup n ℂ) (pos : 0 < δ) : ∃ A, Close δ A U := by
  set r := δ / (2 * (Fintype.card n + 1))
  have r_pos : 0 < r := by positivity
  choose re re_near using fun j k => exists_rat_near (U.1 j k).re r_pos
  choose im im_near using fun j k => exists_rat_near (U.1 j k).im r_pos
  refine ⟨fun j k => ⟨re j k, im j k⟩, ?_⟩
  calc _ ≤ Fintype.card n * (r + r) := by
        refine norm_le_card_mul (by positivity) fun j k => (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        exact add_le_add (abs_sub_comm (U.1 j k).re _ ▸ (re_near j k).le)
          (abs_sub_comm (U.1 j k).im _ ▸ (im_near j k).le)
    _ ≤ (Fintype.card n + 1) * (r + r) := by gcongr; exact le_add_of_nonneg_right zero_le_one
    _ = δ := by
      unfold r
      field_simp
      norm_num

variable {gate : G → Mat n} {mat : G → specialUnitaryGroup n ℂ} {w : List G} {d m t j : ℕ}

/-- Line 15. -/
theorem Close.trunc_fineBits (h : Close (eps d (j + 1) / cConst d) A U) :
    Close (eps d j / cConst d) (VMW12.trunc (fineBits d j) A) U := by
  refine (h.trunc _).mono ?_
  calc 2⁻¹ ^ fineBits d j + eps d (j + 1) / cConst d ≤ eps d j / (4 * cConst d) + 3 / 4 * eps d j / cConst d := by
        gcongr
        · exact inv_two_pow_fineBits_le
        · exact eps_succ_le
    _ = eps d j / cConst d := by ring

/-- The product of approximations of at most `m` gates. -/
theorem close_word (nonneg : 0 ≤ δ) (gates : ∀ g, Close δ (gate g) (mat g)) (short : w.length ≤ m)
    (small : m * δ ≤ 1) : Close (2 * (m * δ)) (wordProd gate w) (wordProd mat w) := by
  have compound : Close ((1 + δ) ^ w.length - 1) (wordProd gate w) (wordProd mat w) := by
    clear short
    induction w with
    | nil => simpa [wordProd] using close_one
    | cons g w ih =>
      rw [wordProd_cons, wordProd_cons]
      exact (ih.mul (gates g)).mono (le_of_eq (by rw [List.length_cons]; ring))
  refine compound.mono (.trans ?_ (Real.one_add_pow_sub_one_le nonneg small))
  gcongr
  exact le_add_of_nonneg_right nonneg

/-- Line 9 can be accomplished using the known matrices at distance at most `f(ε)` from the gates. -/
theorem close_word_drift (gates : ∀ g, Close (2⁻¹ ^ inputBits d m t) (gate g) (mat g)) (short : w.length ≤ m)
    (hj : j ≤ depth d t) : Close (drift d j / 2) (wordProd gate w) (wordProd mat w) := by
  have error_le : 2 * (m * (2⁻¹ : ℝ) ^ inputBits d m t) ≤ 2⁻¹ ^ trackBits d (depth d t) :=
    calc 2 * (m * (2⁻¹ : ℝ) ^ inputBits d m t) ≤ 2 * (2 ^ m.size * 2⁻¹ ^ inputBits d m t) := by
          gcongr
          exact_mod_cast m.lt_size_self.le
      _ = 2⁻¹ ^ trackBits d (depth d t) := by
        simp only [inputBits, pow_add, inv_pow]
        field_simp
  have le_one : (2⁻¹ : ℝ) ^ trackBits d (depth d t) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (close_word (by positivity) gates short (by linarith)).mono (error_le.trans ?_)
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (trackBits_mono d hj)).trans inv_two_pow_trackBits_le

end

/-! ### The algorithm -/

/-- What the algorithm knows of the set of gates: the hardcoded candidates for line 2 with approximations of their
products, the number `ε*`, the label of the adjoint of a gate and an approximation of each gate. -/
structure Kit (n G : Type) where
  frame : Frame n
  net : List (List G × Mat n)
  radius : ℚ
  adj : G → G
  gate : G → Mat n

/-- Whether the sequence is inverted. -/
inductive Mode
  | forward
  | inverse
  deriving @[expose] DecidableEq

/-- The matrices `M̂_j` of the nodes on the path to the root, each with its level `j`; `none` is the symbol `⋆`. -/
abbrev Track (n : Type) : Type := List (ℕ × Option (Mat n))

/-- The matrix of the lowest level of a list. -/
@[expose] def Track.top (Ms : Track n) : Mat n := (Ms.head?.bind (·.2)).getD 1

/-- The calls on lines 19-23 and 25-29. -/
@[expose] def calls {α : Type} (Υ : α) (q : Quad α) : Mode → List (α × Mode)
  | .forward => [(Υ, .forward), (q.w₂, .inverse), (q.v₂, .inverse), (q.w₂, .forward), (q.v₂, .forward),
      (q.w₁, .inverse), (q.v₁, .inverse), (q.w₁, .forward), (q.v₁, .forward)]
  | .inverse => [(q.v₁, .inverse), (q.w₁, .inverse), (q.v₁, .forward), (q.w₁, .forward),
      (q.v₂, .inverse), (q.w₂, .inverse), (q.v₂, .forward), (q.w₂, .forward), (Υ, .inverse)]

/-- The operator `X` in the forward mode, `X†` in the inverse mode. -/
@[expose] def Mode.act {M : Type} [Inv M] : Mode → M → M
  | .forward, X => X
  | .inverse, X => X⁻¹

section
variable {α β : Type} {R : α → β → Prop} {Υ : α} {Υ' : β} {q : Quad α} {q' : Quad β}

theorem length_calls (Υ : α) (q : Quad α) (mode : Mode) : (calls Υ q mode).length = 9 := by cases mode <;> rfl

theorem forall₂_calls (hΥ : R Υ Υ') (hq : q.Rel R q') (mode : Mode) :
    List.Forall₂ (fun c x => c.2 = x.2 ∧ R c.1 x.1) (calls Υ q mode) (calls Υ' q' mode) := by
  cases mode <;> simp [calls, hΥ, hq.v₁, hq.w₁, hq.v₂, hq.w₂]

theorem forall_mem_calls {P : α → Prop} (hΥ : P Υ) (v₁ : P q.v₁) (w₁ : P q.w₁) (v₂ : P q.v₂) (w₂ : P q.w₂)
    (mode : Mode) : ∀ c ∈ calls Υ q mode, P c.1 := by
  cases mode <;> simp [calls, *]

theorem word_calls (Υ : specialUnitaryGroup n ℂ) (q : Quad (specialUnitaryGroup n ℂ)) (mode : Mode) :
    wordProd (fun x => x.2.act x.1) (calls Υ q mode) = mode.act (q.comm * Υ) := by
  cases mode <;> simp [wordProd, calls, Mode.act, Quad.comm, commutatorElement_def, mul_assoc]

end

/-! ### The three properties of Claim 4.12 -/

/-- Property (iii) at the level `j`: `M'` is `M` with `X` multiplied on in `r` steps. -/
@[expose] def Absorbs (X : specialUnitaryGroup n ℂ) (r j : ℕ) (M M' : Mat n) : Prop :=
  ∀ ⦃δ W⦄, Close δ M W → Close ((1 + δ) * (1 + drift (Fintype.card n) j) ^ r - 1) M' (X * W)

/-- Property (iii) for one entry of the list; the symbol `⋆` stays. -/
inductive Updates (X : specialUnitaryGroup n ℂ) (r : ℕ) : ℕ × Option (Mat n) → ℕ × Option (Mat n) → Prop
  | star (j : ℕ) : Updates X r (j, none) (j, none)
  | matrix {j : ℕ} {M M' : Mat n} : Absorbs X r j M M' → Updates X r (j, some M) (j, some M')

/-- Property (iii) between the given and the returned list. -/
@[expose] def Follows (X : specialUnitaryGroup n ℂ) (r : ℕ) : Track n → Track n → Prop := List.Forall₂ (Updates X r)

/-- The properties of the output and the returned list `out`, for the operator `X` and `r` leaves. -/
structure Delivers (mat : G → specialUnitaryGroup n ℂ) (X : specialUnitaryGroup n ℂ) (r : ℕ) (flag : Bool)
    (Ms : Track n) (out : List G × Track n) : Prop where
  silent : flag = false → out.1 = []
  product : flag = true → wordProd mat out.1 = X
  follows : Follows X r Ms out.2

section
variable {X Y : specialUnitaryGroup n ℂ} {r r' j : ℕ} {Ms Ms' Ms'' : Track n} {M M' M'' B : Mat n}

theorem Absorbs.trans (h : Absorbs X r j M M') (h' : Absorbs Y r' j M' M'') : Absorbs (Y * X) (r + r') j M M'' :=
  fun _ _ hM => mul_assoc Y X _ ▸ (h' (h hM)).mono (le_of_eq (by ring))

/-- Lines 10 and 11, by the inequalities (4.1), (4.2) and (4.3). -/
theorem absorbs_trunc (hB : Close (drift (Fintype.card n) j / 2) B X) (M : Mat n) :
    Absorbs X 1 j M (trunc (trackBits (Fintype.card n) j) (B * M)) := by
  intro δ W hM
  have trunc_le : 2⁻¹ ^ trackBits (Fintype.card n) j ≤ (1 + δ) * (drift (Fintype.card n) j / 2) :=
    inv_two_pow_trackBits_le.trans (le_mul_of_one_le_left hB.nonneg (le_add_of_nonneg_right hM.nonneg))
  exact ((hB.mul hM).trunc _).mono (by linarith)

theorem Follows.refl (Ms : Track n) : Follows 1 0 Ms Ms := by
  refine List.forall₂_same.2 ?_
  rintro ⟨j, _ | M⟩ -
  · exact .star j
  · exact .matrix fun δ W hM => by simpa using hM

theorem Follows.trans (h : Follows X r Ms Ms') (h' : Follows Y r' Ms' Ms'') : Follows (Y * X) (r + r') Ms Ms'' := by
  induction h generalizing Ms'' with
  | nil => exact List.forall₂_nil_left_iff.1 h' ▸ .nil
  | cons head _ ih =>
    obtain _ | ⟨head', tail'⟩ := h'
    refine .cons ?_ (ih tail')
    obtain j | first := head
    · obtain _ | _ := head'
      exact .star j
    · obtain _ | second := head'
      exact .matrix (first.trans second)

theorem Follows.tail {p : ℕ × Option (Mat n)} (h : Follows X r (p :: Ms) Ms') : Follows X r Ms Ms'.tail := by
  obtain _ | ⟨-, tail⟩ := h
  exact tail

theorem Follows.levels_le_iff (h : Follows X r Ms Ms') (L : ℕ) : (∀ p ∈ Ms', p.1 ≤ L) ↔ ∀ p ∈ Ms, p.1 ≤ L := by
  induction h with
  | nil => rfl
  | cons head _ ih => cases head <;> simp only [List.forall_mem_cons, ih]

theorem Follows.close_top (h : Follows X r ((j, some 1) :: Ms) Ms') :
    Close ((1 + drift (Fintype.card n) j) ^ r - 1) Ms'.top X := by
  obtain _ | ⟨_ | absorbs, -⟩ := h
  simpa [Track.top] using absorbs close_one

end

namespace Kit

variable (K : Kit n G)

open Classical in
/-- Line 2: the first candidate whose hardcoded approximation is close to `Û`. -/
@[expose] noncomputable def nearest (U : Mat n) : List G :=
  let bound := K.radius + 3 * epsZero (Fintype.card n) / (2 * cConst (Fintype.card n))
  ((K.net.find? fun p => NormLe (U - p.2) bound).map (·.1)).getD []

/-- Lines 1-13. -/
@[expose] noncomputable def leaf (U : Mat n) (mode : Mode) (flag : Bool) (Ms : Track n) : List G × Track n :=
  let w := K.nearest U
  let labels := if mode = .forward then w else w.reverse.map K.adj
  let factor := if mode = .forward then wordProd K.gate w else (wordProd K.gate w)ᴴ
  (if flag then labels else [],
    Ms.map fun p => (p.1, p.2.map fun M => trunc (trackBits (Fintype.card n) p.1) (factor * M)))

/-- The list `⋆, …, ⋆, I` of line 16 at a node of level `ℓ`. -/
@[expose] def fresh (L ℓ : ℕ) : Track n := (ℓ, some 1) :: (List.range' (ℓ + 1) (L - ℓ)).map (·, none)

/-- One of the calls on lines 19-29 at a node of level `ℓ`, made to `run` after the output and with the list `s`. -/
@[expose]
def relay (run : Mat n → Mode → Bool → Track n → List G × Track n) (ℓ : ℕ) (flag : Bool) (s : List G × Track n)
    (c : Mat n × Mode) : List G × Track n :=
  let r := run c.1 c.2 flag ((ℓ, none) :: s.2)
  (s.1 ++ r.1, r.2.tail)

/-- The procedure compute-sequence: the output and the returned list of matrices. -/
@[expose] noncomputable def computeSequence (L : ℕ) : ℕ → Mat n → Mode → Bool → Track n → List G × Track n
  | 0, U, mode, flag, Ms => K.leaf U mode flag Ms
  | ℓ + 1, U, mode, flag, Ms =>
    let Υ := trunc (fineBits (Fintype.card n) ℓ) U
    let Υ' := (computeSequence L ℓ Υ .forward false (fresh L (ℓ + 1))).2.top
    let q := computeVW K.frame (rootBits (Fintype.card n) ℓ) (U * Υ'ᴴ)
    (calls Υ q mode).foldl (relay (computeSequence L ℓ) (ℓ + 1) flag) ([], Ms)

/-- Algorithm 1 with `ε = 2⁻ᵗ`. -/
@[expose] noncomputable def compile (t : ℕ) (U : Mat n) : List G :=
  let L := depth (Fintype.card n) t
  (K.computeSequence L L U .forward true []).1

/-- The kit describes the gates `mat g`: they are closed under adjoints, and the candidates, of at most `m` gates, come
within `ε*` of every operator. The printed choice is `ε* = ε₀ / c`. -/
structure Valid (mat : G → specialUnitaryGroup n ℂ) (m : ℕ) : Prop where
  frame : K.frame.Valid
  adj : ∀ g, mat (K.adj g) = (mat g)⁻¹
  short : ∀ p ∈ K.net, p.1.length ≤ m
  hard : ∀ p ∈ K.net, Close (epsZero (Fintype.card n) / (2 * cConst (Fintype.card n))) p.2 (wordProd mat p.1)
  dense : ∀ U, ∃ p ∈ K.net, Within K.radius U (wordProd mat p.1)
  radius : K.radius + 3 * epsZero (Fintype.card n) / cConst (Fintype.card n) ≤ epsZero (Fintype.card n)

variable {K} {mat : G → specialUnitaryGroup n ℂ} {m t : ℕ} {A : Mat n} {U : specialUnitaryGroup n ℂ}

/-- The properties (i), (ii) and (iii) hold of all calls at the level `ℓ` on `A`, with `X` for `Ũ`. -/
@[expose]
def Yields (K : Kit n G) (mat : G → specialUnitaryGroup n ℂ) (L ℓ : ℕ) (A : Mat n) (X : specialUnitaryGroup n ℂ) :
    Prop :=
  ∀ mode flag Ms, (∀ p ∈ Ms, p.1 ≤ L) →
    Delivers mat (mode.act X) (9 ^ ℓ) flag Ms (K.computeSequence L ℓ A mode flag Ms)

variable {L ℓ : ℕ} {B : Mat n} {X : specialUnitaryGroup n ℂ}

/-- Line 2 succeeds. -/
theorem exists_nearest (hK : K.Valid mat m) (hA : Close (epsZero (Fintype.card n) / cConst (Fintype.card n)) A U) :
    ∃ p ∈ K.net, K.nearest A = p.1 ∧ Within (epsZero (Fintype.card n)) U (wordProd mat p.1) := by
  set ε : ℚ := epsZero (Fintype.card n)
  set c : ℚ := cConst (Fintype.card n)
  set bound := K.radius + 3 * ε / (2 * c) with bound_def
  have cast_bound : (bound : ℝ) = ε / c + K.radius + ε / (2 * c) := by
    rw [bound_def]
    push_cast
    ring
  obtain ⟨p, hp, near⟩ := hK.dense U
  have passes : ‖val (A - p.2)‖ ≤ bound := cast_bound ▸ (hA.of_within near).norm_sub_le (hK.hard p hp)
  have test (M : Mat n) : NormLe M bound ↔ ‖val M‖ ≤ bound := normLe_iff (mod_cast (norm_nonneg _).trans passes)
  classical
  obtain ⟨p', found⟩ : ∃ p', (K.net.find? fun p => NormLe (A - p.2) bound) = some p' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨p, hp, decide_eq_true ((test _).2 passes)⟩)
  have hp' := List.mem_of_find?_eq_some found
  have found_close : Close (bound + ε / (2 * c)) A (wordProd mat p'.1) :=
    (hK.hard p' hp').of_norm_sub_le ((test _).1 (of_decide_eq_true (List.find?_some found :)))
  refine ⟨p', hp', congrArg (fun o => (o.map (·.1)).getD []) found, ?_⟩
  refine (hA.within found_close).mono ?_
  calc (ε / c + (bound + ε / (2 * c)) : ℝ) = K.radius + 3 * ε / c := by
        rw [cast_bound]
        ring
    _ ≤ ε := mod_cast hK.radius

/-- The base case of Claim 4.12. -/
theorem yields_zero (hK : K.Valid mat m)
    (gates : ∀ g, Close (2⁻¹ ^ inputBits (Fintype.card n) m t) (K.gate g) (mat g)) (short : (K.nearest A).length ≤ m) :
    K.Yields mat (depth (Fintype.card n) t) 0 A (wordProd mat (K.nearest A)) := by
  intro mode flag Ms levels
  refine ⟨by rintro rfl; rfl, ?_, ?_⟩
  · rintro rfl
    cases mode
    · rfl
    · exact word_reverse_map_inv hK.adj _
  · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 ?_)
    rintro ⟨j, _ | M⟩ hp
    · exact .star j
    have product_close := close_word_drift gates short (levels _ hp)
    cases mode
    · exact .matrix (absorbs_trunc product_close M)
    · exact .matrix (absorbs_trunc product_close.conjTranspose M)

/-- The calls on lines 19-29, one after the other. -/
theorem delivers_foldl {cs : List (Mat n × Mode)} {xs : List (specialUnitaryGroup n ℂ × Mode)}
    (each : List.Forall₂ (fun c x => c.2 = x.2 ∧ K.Yields mat L ℓ c.1 x.1) cs xs) (hℓ : ℓ < L) {flag : Bool}
    {Ms : Track n} (levels : ∀ p ∈ Ms, p.1 ≤ L) {r : ℕ} {s : List G × Track n} (hs : Delivers mat X r flag Ms s) :
    Delivers mat (wordProd (fun x => x.2.act x.1) xs * X) (r + cs.length * 9 ^ ℓ) flag Ms
      (cs.foldl (relay (K.computeSequence L ℓ) (ℓ + 1) flag) s) := by
  induction each generalizing X r s with
  | nil => simpa [wordProd] using hs
  | @cons c x cs xs head _ ih =>
    have levels' : ∀ p ∈ (ℓ + 1, none) :: s.2, p.1 ≤ L :=
      List.forall_mem_cons.2 ⟨hℓ, (hs.follows.levels_le_iff L).2 levels⟩
    have call := head.2 c.2 flag _ levels'
    have next : Delivers mat (x.2.act x.1 * X) (r + 9 ^ ℓ) flag Ms
        (relay (K.computeSequence L ℓ) (ℓ + 1) flag s c) := by
      refine ⟨fun off => ?_, fun on => ?_, head.1 ▸ hs.follows.trans call.follows.tail⟩
      · simp only [relay, hs.silent off, call.silent off, List.append_nil]
      · simp only [relay, wordProd_append, hs.product on, call.product on, ← head.1]
    rw [wordProd_cons, mul_assoc, List.length_cons, add_one_mul, add_comm _ (9 ^ ℓ), ← add_assoc]
    exact ih next

omit [Fintype n] in
theorem levels_fresh (hℓ : ℓ < L) : ∀ p ∈ fresh (n := n) L (ℓ + 1), p.1 ≤ L := by
  simp only [fresh, List.forall_mem_cons, List.forall_mem_map, List.mem_range'_1]
  exact ⟨hℓ, fun _ _ => by omega⟩

/-- Line 16. -/
theorem Yields.close_top (h : K.Yields mat L ℓ A X) (hℓ : ℓ < L) :
    Close (eps (Fintype.card n) (ℓ + 1) / cConst (Fintype.card n))
      (K.computeSequence L ℓ A .forward false (fresh L (ℓ + 1))).2.top X :=
  (h .forward false _ (levels_fresh hℓ)).follows.close_top.mono (one_add_drift_pow_le le_rfl)

/-- Line 17. -/
theorem exists_rel_computeVW (hK : K.Valid mat m)
    (hA : Close (eps (Fintype.card n) (ℓ + 1) / cConst (Fintype.card n)) A U)
    (hB : Close (eps (Fintype.card n) (ℓ + 1) / cConst (Fintype.card n)) B X)
    (near : Within (eps (Fintype.card n) ℓ) U X) :
    ∃ q, Quad.Rel (Close (eps (Fintype.card n) ℓ / cConst (Fintype.card n)))
        (computeVW K.frame (rootBits (Fintype.card n) ℓ) (A * Bᴴ)) q ∧
      ∀ q', Quad.Rel (Within (eps (Fintype.card n) ℓ)) q q' →
        Within (eps (Fintype.card n) (ℓ + 1)) U (q'.comm * X) := by
  have input : Close (3 * (eps (Fintype.card n) (ℓ + 1) / cConst (Fintype.card n))) (A * Bᴴ) (U * X⁻¹) :=
    (hA.mul hB.conjTranspose).mono (by nlinarith [hA.nonneg, eps_div_cConst_le_one (d := Fintype.card n) (ℓ := ℓ + 1)])
  have near_one : Within (eps (Fintype.card n) ℓ) (U * X⁻¹) 1 := (within_mul_right_iff X).1 (by simpa using near)
  obtain ⟨q, close, commutator⟩ := computeVW_spec hK.frame eps_pos eps_le_epsZero sqrt_eps_le inv_two_pow_rootBits_le
    (input.mono (le_of_eq (by rw [eps]; ring))) near_one
  exact ⟨q, close, fun q' h => by simpa [eps] using (within_mul_right_iff X).2 (commutator q' h)⟩

/-- [vMW12] Claim 4.12, with `9` for `5`. -/
theorem exists_yields (hK : K.Valid mat m)
    (gates : ∀ g, Close (2⁻¹ ^ inputBits (Fintype.card n) m t) (K.gate g) (mat g))
    (hℓ : ℓ ≤ depth (Fintype.card n) t) (hA : Close (eps (Fintype.card n) ℓ / cConst (Fintype.card n)) A U) :
    ∃ X, Within (eps (Fintype.card n) ℓ) U X ∧ K.Yields mat (depth (Fintype.card n) t) ℓ A X := by
  induction ℓ generalizing A U with
  | zero =>
    obtain ⟨p, hp, found, near⟩ := exists_nearest hK hA
    exact ⟨_, found ▸ near, yields_zero hK gates (found ▸ hK.short p hp)⟩
  | succ ℓ ih =>
    replace ih := fun {A U} => @ih A U (Nat.le_of_succ_le hℓ)
    obtain ⟨Υ, Υ_near, Υ_yields⟩ := ih hA.trunc_fineBits
    obtain ⟨q, close, commutator⟩ := exists_rel_computeVW hK hA (Υ_yields.close_top hℓ) Υ_near
    obtain ⟨v₁, v₁_near, v₁_yields⟩ := ih close.v₁
    obtain ⟨w₁, w₁_near, w₁_yields⟩ := ih close.w₁
    obtain ⟨v₂, v₂_near, v₂_yields⟩ := ih close.v₂
    obtain ⟨w₂, w₂_near, w₂_yields⟩ := ih close.w₂
    refine ⟨_, commutator ⟨v₁, w₁, v₂, w₂⟩ ⟨v₁_near, w₁_near, v₂_near, w₂_near⟩, fun mode flag Ms levels => ?_⟩
    have each := forall₂_calls (q' := ⟨v₁, w₁, v₂, w₂⟩) Υ_yields ⟨v₁_yields, w₁_yields, v₂_yields, w₂_yields⟩ mode
    have start : Delivers mat 1 0 flag Ms ([], Ms) := ⟨fun _ => rfl, fun _ => rfl, .refl Ms⟩
    simpa only [computeSequence, word_calls, length_calls, mul_one, zero_add, ← pow_succ'] using
      delivers_foldl each hℓ levels start

/-- [vMW12] Theorem 4.5: the sequence approximates `U` within `ε = 2⁻ᵗ`. -/
theorem within_compile (hK : K.Valid mat m)
    (gates : ∀ g, Close (2⁻¹ ^ inputBits (Fintype.card n) m t) (K.gate g) (mat g))
    (hA : Close (2⁻¹ ^ inputBits (Fintype.card n) m t) A U) : Within (2⁻¹ ^ t) U (wordProd mat (K.compile t A)) := by
  obtain ⟨X, near, yields⟩ := exists_yields hK gates le_rfl (hA.mono inv_two_pow_inputBits_le)
  rw [compile, (yields .forward true [] nofun).product rfl]
  exact near.mono (isLeast_depth _ t).1

/-- The output is a concatenation of `9^ℓ` blocks: candidates, inverted candidates or empty. -/
private theorem output_induction {μ : ℕ → List G → Prop} (nil : ∀ k, μ k [])
    (append : ∀ {a b u v}, μ a u → μ b v → μ (a + b) (u ++ v))
    (net : ∀ p ∈ K.net, μ 1 p.1 ∧ μ 1 (p.1.reverse.map K.adj)) (A : Mat n) (mode : Mode) (flag : Bool) (Ms : Track n) :
    μ (9 ^ ℓ) (K.computeSequence L ℓ A mode flag Ms).1 := by
  induction ℓ generalizing A mode Ms with
  | zero =>
    have found : μ 1 (K.nearest A) ∧ μ 1 ((K.nearest A).reverse.map K.adj) := by
      simp only [nearest]
      cases found : K.net.find? _ with
      | none => exact ⟨nil 1, nil 1⟩
      | some p => exact net p (List.mem_of_find?_eq_some found)
    cases flag
    · exact nil 1
    · cases mode
      exacts [found.1, found.2]
  | succ ℓ ih =>
    have fold (cs : List (Mat n × Mode)) (k s) (hs : μ k s.1) :
        μ (k + cs.length * 9 ^ ℓ) (cs.foldl (relay (K.computeSequence L ℓ) (ℓ + 1) flag) s).1 := by
      induction cs generalizing k s with
      | nil => simpa using hs
      | cons c cs ih' =>
        rw [List.length_cons, add_one_mul, add_comm _ (9 ^ ℓ), ← add_assoc]
        exact ih' _ _ (append hs (ih ..))
    simpa only [computeSequence, length_calls, zero_add, ← pow_succ'] using fold (calls _ _ mode) 0 ([], Ms) (nil 0)

theorem length_computeSequence_le (short : ∀ p ∈ K.net, p.1.length ≤ m) (A : Mat n) (mode : Mode) (flag : Bool)
    (Ms : Track n) : (K.computeSequence L ℓ A mode flag Ms).1.length ≤ 9 ^ ℓ * m := by
  refine output_induction (μ := fun k w => w.length ≤ k * m) (by simp) ?_ (by simpa using short) A mode flag Ms
  intro a b u v hu hv
  rw [List.length_append, add_mul]
  exact add_le_add hu hv

theorem mem_computeSequence {P : G → Prop} (net : ∀ p ∈ K.net, ∀ g ∈ p.1, P g ∧ P (K.adj g)) (A : Mat n) (mode : Mode)
    (flag : Bool) (Ms : Track n) : ∀ g ∈ (K.computeSequence L ℓ A mode flag Ms).1, P g := by
  refine output_induction (μ := fun _ w => ∀ g ∈ w, P g) (by simp) (fun hu hv => List.forall_mem_append.2 ⟨hu, hv⟩)
    (fun p hp => ⟨fun g hg => (net p hp g hg).1, ?_⟩) A mode flag Ms
  exact List.forall_mem_map.2 fun g hg => (net p hp g (List.mem_reverse.1 hg)).2

/-- [vMW12] Theorem 4.5: the length of the sequence is `polylog (1 / ε)`. -/
theorem length_compile_le (short : ∀ p ∈ K.net, p.1.length ≤ m) : (K.compile t A).length ≤ 9 * (t + 1) ^ 6 * m :=
  (length_computeSequence_le short ..).trans (Nat.mul_le_mul_right m (pow_depth_le (by norm_num) (by norm_num)))

end Kit

/-- CONSISTENCY, for comparison with the text: [vMW12] Theorem 4.5, for the gates `mat g` and `ε = 2⁻ᵗ`;
`f(ε) = 2^(-inputBits ..)` is bounded in `inputBits_le`, the time in `Kit.poly_compile`. -/
theorem exists_radius {F : Frame n} (hF : F.Valid) :
    ∃ radius : ℚ, 0 < radius ∧ ∀ (G : Type) [Finite G] (mat : G → specialUnitaryGroup n ℂ) (adj : G → G) (m : ℕ),
      (∀ g, mat (adj g) = (mat g)⁻¹) → (∀ U, ∃ w : List G, w.length ≤ m ∧ Within radius U (wordProd mat w)) →
      ∃ net, ∀ (t : ℕ) (gate : G → Mat n) (A : Mat n) (U : specialUnitaryGroup n ℂ),
        (∀ g, Close (2⁻¹ ^ inputBits (Fintype.card n) m t) (gate g) (mat g)) →
        Close (2⁻¹ ^ inputBits (Fintype.card n) m t) A U →
        let w := Kit.compile ⟨F, net, radius, adj, gate⟩ t A
        w.length ≤ 9 * (t + 1) ^ 6 * m ∧ Within (2⁻¹ ^ t) U (wordProd mat w) := by
  set ε := epsZero (Fintype.card n)
  set c := cConst (Fintype.card n)
  obtain ⟨pos, radius⟩ := radius_spec (Fintype.card n)
  refine ⟨ε / c, pos, fun G _ mat adj m inv dense => ?_⟩
  choose hard hard_close using fun w : List G =>
    exists_close (δ := ε / (2 * c)) (wordProd mat w) (mod_cast (half_pos pos).trans_eq (by ring))
  let words := (List.finite_length_le G m).toFinset.toList
  have mem_words {w} : w ∈ words ↔ w.length ≤ m := by simp [words]
  refine ⟨words.map fun w => (w, hard w), fun t gate A U gates hA => ?_⟩
  have valid : Kit.Valid ⟨F, words.map fun w => (w, hard w), ε / c, adj, gate⟩ mat m := {
    frame := hF
    adj := inv
    short := List.forall_mem_map.2 fun _ => mem_words.1
    hard := List.forall_mem_map.2 fun w _ => hard_close w
    dense U := by
      obtain ⟨w, short, near⟩ := dense U
      exact ⟨_, List.mem_map_of_mem (mem_words.2 short), near⟩
    radius }
  exact ⟨Kit.length_compile_le valid.short, Kit.within_compile valid gates hA⟩

end QL.VMW12

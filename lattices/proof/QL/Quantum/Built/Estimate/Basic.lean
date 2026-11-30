/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Phase
import QL.Num.ZMod.Basic
public import QL.Ket.Operator.Fourier
import QL.Ket.Method.Rotate
public import QLStatement.Base.Routines.Amplitude

/-! # Amplitude estimation (Brassard, Høyer, Mosca, Tapp, Theorem 12): the operators and the law of the outcome -/

public section

namespace QL.AE

open Matrix Ket Real Crypto
open scoped Kronecker

/-! ## Estimating a phase
Brassard, Høyer, Mosca, Tapp (BHMT02): Lemma 7, Definition 8, Lemma 10 and Theorem 11 for `k = 1`. The transform `dft₁`
has the opposite sign in the exponent: it maps `|x⟩` to `|S_M(-x/M)⟩`. -/

/-- BHMT02, Lemma 7: an error in the angle `θ` and the error in `a = sin² θ`. -/
theorem abs_sin_sq_sub_le {θ θ' ε : ℝ} (h : |θ' - θ| ≤ ε) :
    |sin θ' ^ 2 - sin θ ^ 2| ≤ 2 * ε * √(sin θ ^ 2 * (1 - sin θ ^ 2)) + ε ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, θ' = θ + d := ⟨θ' - θ, by ring⟩
  rw [add_sub_cancel_left] at h
  have expand : sin (θ + d) ^ 2 - sin θ ^ 2 = sin θ * cos θ * sin (2 * d) + (1 - 2 * sin θ ^ 2) * sin d ^ 2 := by
    rw [sin_add, sin_two_mul]
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq d + sin d ^ 2 * sin_sq_add_cos_sq θ
  have sin_two_mul_le : |sin (2 * d)| ≤ 2 * ε :=
    calc |sin (2 * d)| ≤ |2 * d| := abs_sin_le_abs
      _ = 2 * |d| := by rw [abs_mul, abs_two]
      _ ≤ 2 * ε := by gcongr
  have sin_sq_le : sin d ^ 2 ≤ ε ^ 2 :=
    calc sin d ^ 2 ≤ d ^ 2 := sin_sq_le_sq
      _ = |d| ^ 2 := (sq_abs d).symm
      _ ≤ ε ^ 2 := by gcongr
  have factor_le : |1 - 2 * sin θ ^ 2| ≤ 1 := by
    rw [← cos_two_mul_eq_one_sub]
    exact abs_cos_le_one _
  have root_eq : √(sin θ ^ 2 * (1 - sin θ ^ 2)) = |sin θ * cos θ| := by rw [← cos_sq', ← mul_pow, sqrt_sq_eq_abs]
  calc |sin (θ + d) ^ 2 - sin θ ^ 2|
      ≤ |sin θ * cos θ * sin (2 * d)| + |(1 - 2 * sin θ ^ 2) * sin d ^ 2| := expand ▸ abs_add_le ..
    _ = |sin θ * cos θ| * |sin (2 * d)| + |1 - 2 * sin θ ^ 2| * sin d ^ 2 := by
        rw [abs_mul _ (sin (2 * d)), abs_mul _ (sin d ^ 2), abs_sq]
    _ ≤ |sin θ * cos θ| * (2 * ε) + 1 * ε ^ 2 := by gcongr
    _ = 2 * ε * √(sin θ ^ 2 * (1 - sin θ ^ 2)) + ε ^ 2 := by rw [root_eq]; ring

variable (M : ℕ) [NeZero M]

/-- BHMT02, Definition 8: the state `|S_M(ω)⟩`. -/
@[expose]
noncomputable def wave (ω : ℝ) : ZMod M → ℂ := fun y => ((√M : ℝ) : ℂ)⁻¹ * Complex.exp (2 * π * .I * ω * y.val)

private theorem braket_wave (ω₀ ω₁ : ℝ) : braket (wave M ω₀) (wave M ω₁) =
    (M : ℂ)⁻¹ * ∑ j ∈ .range M, ee (j * (ω₁ - ω₀)) := by
  have root_mul_root : (M : ℂ) = (√M : ℝ) * (√M : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt M.cast_nonneg, Complex.ofReal_natCast]
  have term (y : ZMod M) : star (wave M ω₀ y) * wave M ω₁ y = (M : ℂ)⁻¹ * ee (y.val * (ω₁ - ω₀)) := by
    simp only [wave, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, ee]
    rw [mul_mul_mul_comm, ← mul_inv, ← root_mul_root, ← Complex.exp_add]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  rw [braket, dotProduct, Finset.mul_sum, ← ZMod.sum_val]
  exact Finset.sum_congr rfl fun y _ => term y

/-- BHMT02, Lemma 10, the first case. -/
theorem braket_wave_self (ω : ℝ) : braket (wave M ω) (wave M ω) = 1 := by
  simp [braket_wave, NeZero.ne]

/-- BHMT02, Lemma 10, the second case, with the denominator cleared. -/
theorem norm_braket_wave_sq (ω₀ ω₁ : ℝ) :
    ‖braket (wave M ω₀) (wave M ω₁)‖ ^ 2 * (M ^ 2 * sin ((ω₁ - ω₀) * π) ^ 2) = sin (M * (ω₁ - ω₀) * π) ^ 2 := by
  have geometric := congrArg (· ^ 2) (norm_sum_ee_mul M (ω₁ - ω₀))
  simp only [mul_pow, sq_abs, mul_comm π] at geometric
  rw [braket_wave, norm_mul, norm_inv, Complex.norm_natCast]
  field_simp
  exact geometric

/-- `F |-n⟩ = |S_M(n/M)⟩`. -/
theorem dft₁_mulVec_ket (n : ℤ) : dft₁ M *ᵥ ket ((-n : ℤ) : ZMod M) = wave M (n / M) := by
  funext j
  have exponent : -(((-n : ℤ) : ZMod M) * j) = (n * j.val : ℤ) := by simp
  rw [mulVec_single_one, col_apply, dft₁, of_apply, exponent, ZMod.stdAddChar_coe, wave]
  congr 2
  push_cast
  ring

/-- The amplitude of the outcome `-n` after the inverse transform. -/
private theorem amplitude_wave (ω : ℝ) (n : ℤ) :
    ((dft₁ M)ᴴ *ᵥ wave M ω) ((-n : ℤ) : ZMod M) = braket (wave M (n / M)) (wave M ω) := by
  rw [← dft₁_mulVec_ket, ← conjTranspose_conjTranspose (dft₁ M), ← braket_mulVec, conjTranspose_conjTranspose]
  simp [braket]

/-- Lemma 10 with `sin x ≤ x` in the denominator. -/
private theorem sin_sq_le_norm_braket_sq (ω : ℝ) (k : ℤ) :
    sin ((M * ω - k) * π) ^ 2 ≤ ‖braket (wave M (k / M)) (wave M ω)‖ ^ 2 * ((M * ω - k) * π) ^ 2 := by
  have factor : M * ω - k = M * (ω - k / M) := by field_simp
  rw [factor, ← norm_braket_wave_sq, mul_assoc, mul_pow]
  gcongr _ * (_ * ?_)
  exact sin_sq_le_sq

private theorem pi_sq_le_ten : π ^ 2 ≤ 10 := by nlinarith [pi_pos, pi_lt_d2]

private theorem le_sin_mul_pi_of_le_quarter {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 4) :
    3.14 * δ * (1 - δ / 2) ≤ sin (δ * π) := by
  have cubic_le : δ ^ 2 * π ^ 2 / 6 ≤ δ / 2 :=
    calc δ ^ 2 * π ^ 2 / 6 = δ * δ * π ^ 2 / 6 := by ring
      _ ≤ δ * (1 / 4) * 10 / 6 := by gcongr; exact pi_sq_le_ten
      _ ≤ δ / 2 := by linarith
  calc 3.14 * δ * (1 - δ / 2) ≤ π * δ * (1 - δ ^ 2 * π ^ 2 / 6) := by
        gcongr
        · linarith
        · exact pi_gt_d2.le
    _ = δ * π - (δ * π) ^ 3 / 6 := by ring
    _ ≤ sin (δ * π) := sin_ge_sub_cube (by positivity)

private theorem le_sin_half_sub_mul_pi (t : ℝ) : 1 - 5 * t ^ 2 ≤ sin ((1 / 2 - t) * π) :=
  calc 1 - 5 * t ^ 2 = 1 - t ^ 2 * 10 / 2 := by ring
    _ ≤ 1 - t ^ 2 * π ^ 2 / 2 := by gcongr; exact pi_sq_le_ten
    _ = 1 - (t * π) ^ 2 / 2 := by ring
    _ ≤ cos (t * π) := one_sub_sq_div_two_le_cos
    _ = sin ((1 / 2 - t) * π) := by
      rw [← sin_pi_div_two_sub]
      congr 1
      ring

/-- The inequality behind `8/π²`, for `δ ≤ 1/2`. -/
private theorem eight_mul_le_sin_sq_mul_of_le_half {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 2) :
    8 * (δ * (1 - δ)) ^ 2 ≤ sin (δ * π) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2) := by
  rcases le_total δ (1 / 4) with small | large
  · have poly_le : 8 * (1 - δ) ^ 2 ≤ (3.14 * (1 - δ / 2)) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2) := by
      nlinarith [mul_nonneg h0.le (sub_nonneg.2 small), sq_nonneg (δ ^ 2), pow_pos h0 3]
    have lower_nonneg : 0 ≤ 3.14 * δ * (1 - δ / 2) := mul_nonneg (by positivity) (by linarith)
    calc 8 * (δ * (1 - δ)) ^ 2 = δ ^ 2 * (8 * (1 - δ) ^ 2) := by ring
      _ ≤ δ ^ 2 * ((3.14 * (1 - δ / 2)) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2)) := by gcongr
      _ = (3.14 * δ * (1 - δ / 2)) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2) := by ring
      _ ≤ sin (δ * π) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2) := by gcongr; exact le_sin_mul_pi_of_le_quarter h0 small
  · obtain ⟨t, rfl⟩ : ∃ t, δ = 1 / 2 - t := ⟨1 / 2 - δ, by ring⟩
    have t_sq_le : t ^ 2 ≤ 1 / 16 := by nlinarith
    have lower_nonneg : 0 ≤ 1 - 5 * t ^ 2 := by linarith
    calc 8 * ((1 / 2 - t) * (1 - (1 / 2 - t))) ^ 2
        ≤ (1 - 5 * t ^ 2) ^ 2 * ((1 / 2 - t) ^ 2 + (1 - (1 / 2 - t)) ^ 2) := by
          nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 t_sq_le), pow_nonneg (sq_nonneg t) 3]
      _ ≤ _ := by gcongr; exact le_sin_half_sub_mul_pi t

private theorem eight_mul_le_sin_sq_mul {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    8 * (δ * (1 - δ)) ^ 2 ≤ sin (δ * π) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2) := by
  rcases le_total δ (1 / 2) with h | h
  · exact eight_mul_le_sin_sq_mul_of_le_half h0 h
  · have mirrored := eight_mul_le_sin_sq_mul_of_le_half (δ := 1 - δ) (by linarith) (by linarith)
    rw [sub_mul 1 δ π, one_mul, sin_pi_sub] at mirrored
    linarith

/-- The two nearest outcomes have a total probability of at least `8/π²`. -/
private theorem le_add_of_sin_sq_le {δ p q : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hp : sin (δ * π) ^ 2 ≤ p * (δ * π) ^ 2) (hq : sin (δ * π) ^ 2 ≤ q * ((1 - δ) * π) ^ 2) : 8 / π ^ 2 ≤ p + q := by
  have factor_pos : 0 < (δ * (1 - δ)) ^ 2 := pow_pos (mul_pos h0 (sub_pos.2 h1)) 2
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ factor_pos
  calc 8 * (δ * (1 - δ)) ^ 2 ≤ sin (δ * π) ^ 2 * (δ ^ 2 + (1 - δ) ^ 2) := eight_mul_le_sin_sq_mul h0 h1
    _ = sin (δ * π) ^ 2 * (1 - δ) ^ 2 + sin (δ * π) ^ 2 * δ ^ 2 := by ring
    _ ≤ p * (δ * π) ^ 2 * (1 - δ) ^ 2 + q * ((1 - δ) * π) ^ 2 * δ ^ 2 := by gcongr
    _ = (p + q) * π ^ 2 * (δ * (1 - δ)) ^ 2 := by ring

/-- BHMT02, Theorem 11 for `k = 1`: the outcomes within `1/M` of `ω` have probability `≥ 8/π²`. -/
theorem le_weight_wave (ω : ℝ) {B : Set (ZMod M)} (hB : ∀ n : ℤ, |n / M - ω| ≤ 1 / M → ((-n : ℤ) : ZMod M) ∈ B) :
    8 / π ^ 2 ≤ weight ((dft₁ M)ᴴ *ᵥ wave M ω) B := by
  have hM : (0 : ℝ) < M := mod_cast NeZero.pos M
  have sum_le_weight {s : Finset (ZMod M)} (hs : ∀ y ∈ s, y ∈ B) :
      ∑ y ∈ s, ‖((dft₁ M)ᴴ *ᵥ wave M ω) y‖ ^ 2 ≤ weight ((dft₁ M)ᴴ *ᵥ wave M ω) B :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by simpa using hs y hy) fun _ _ _ => sq_nonneg _
  have mem_of_near (n : ℤ) (h : |n - M * ω| ≤ 1) : ((-n : ℤ) : ZMod M) ∈ B := by
    have scaled : n / M - ω = (n - M * ω) / M := by field_simp
    apply hB
    rw [scaled, abs_div, abs_of_pos hM]
    gcongr
  obtain ⟨n, below, above⟩ : ∃ n : ℤ, n ≤ M * ω ∧ M * ω < n + 1 := ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
  have floor_mem : ((-n : ℤ) : ZMod M) ∈ B := mem_of_near n (by num)
  have ceil_mem : ((-(n + 1) : ℤ) : ZMod M) ∈ B := mem_of_near (n + 1) (by num)
  have of_certain (h : braket (wave M (n / M)) (wave M ω) = 1) : 8 / π ^ 2 ≤ weight ((dft₁ M)ᴴ *ᵥ wave M ω) B :=
    calc 8 / π ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [pi_gt_three])
      _ = ∑ y ∈ {((-n : ℤ) : ZMod M)}, ‖((dft₁ M)ᴴ *ᵥ wave M ω) y‖ ^ 2 := by
          rw [Finset.sum_singleton, amplitude_wave, h, norm_one, one_pow]
      _ ≤ _ := sum_le_weight (by simpa using floor_mem)
  rcases below.eq_or_lt with exact | strictly_below
  · exact of_certain (by rw [exact, mul_div_cancel_left₀ _ hM.ne', braket_wave_self])
  obtain rfl | hM1 := eq_or_ne M 1
  · exact of_certain (by simp [braket_wave])
  have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.2 hM1
  have ceil_bound : sin ((M * ω - n) * π) ^ 2 ≤
      ‖braket (wave M ((n + 1 : ℤ) / M)) (wave M ω)‖ ^ 2 * ((1 - (M * ω - n)) * π) ^ 2 := by
    have shift : (M * ω - (n + 1 : ℤ)) * π = (M * ω - n) * π - π := by push_cast; ring
    have bound := sin_sq_le_norm_braket_sq M ω (n + 1)
    rw [shift, sin_sub_pi, neg_sq] at bound
    exact bound.trans_eq (by ring)
  calc 8 / π ^ 2
      ≤ ‖braket (wave M (n / M)) (wave M ω)‖ ^ 2 + ‖braket (wave M ((n + 1 : ℤ) / M)) (wave M ω)‖ ^ 2 :=
        le_add_of_sin_sq_le (by linarith) (by linarith) (sin_sq_le_norm_braket_sq M ω n) ceil_bound
    _ = ∑ y ∈ {((-n : ℤ) : ZMod M), ((-(n + 1) : ℤ) : ZMod M)}, ‖((dft₁ M)ᴴ *ᵥ wave M ω) y‖ ^ 2 := by
        rw [Finset.sum_pair (by simp), amplitude_wave, amplitude_wave]
    _ ≤ _ := sum_le_weight (by simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        using ⟨floor_mem, ceil_mem⟩)

/-! ## Amplitude estimation -/

variable {S N : Type} [DecidableEq S]

/-- The reflection about `|z⟩` if `c` holds, else the identity. -/
@[expose] def about (z : S) (c : Bool) : Matrix S S ℂ := diagonal fun s => if c ∧ s ≠ z then -1 else 1

/-- The reflection about the span of the basis states that are not `good` if `c` holds, else the identity. -/
@[expose] def sign (good : S → Bool) (c : Bool) : Matrix S S ℂ := diagonal fun s => if c ∧ good s then -1 else 1

/-- One copy of `A`, one of its inverse, and two reflections that are controlled by `c`. -/
@[expose]
def iterate [Fintype S] (A : Matrix S S ℂ) (z : S) (good : S → Bool) (c : Bool) :
    Matrix S S ℂ := A * about z c * Aᴴ * sign good c

variable [Fintype S] [Fintype N] [DecidableEq N] {l : ℕ}

/-- `2^b` iterations that are controlled by the qubit `b`. -/
@[expose]
def block (A : Matrix S S ℂ) (z : S) (good : S → Bool) (b : Fin l) : Matrix ((Ctl l × N) × S) ((Ctl l × N) × S) ℂ :=
  (ctl fun x : Ctl l × N => iterate A z good ((x.1 0).val.testBit b)) ^ 2 ^ (b : ℕ)

/-- The circuit: `A` and the Fourier transform `F`, the iterations, the inverse of `F`. -/
@[expose] noncomputable def op (F : Matrix (Ctl l × N) (Ctl l × N) ℂ) (A : Matrix S S ℂ) (z : S) (good : S → Bool) :
    Matrix ((Ctl l × N) × S) ((Ctl l × N) × S) ℂ :=
  (Fᴴ ⊗ₖ 1) * prodRev (block A z good) * (F ⊗ₖ A)

/-- The law of the outcome `y ∈ ℤ/Tℤ`, `T = 2^l`. -/
@[expose] noncomputable def law [Zero N] (F : Matrix (Ctl l × N) (Ctl l × N) ℂ) (A : Matrix S S ℂ) (z : S)
    (good : S → Bool) : PMF (ZMod (2 ^ l)) :=
  haveI : Nonempty S := ⟨z⟩
  (born (op F A z good *ᵥ ket ((0, 0), z))).map fun x => x.1.1 0

/-- The probability `a₀` of a good outcome in the state `A|z⟩`. -/
@[expose] noncomputable def amp (A : Matrix S S ℂ) (z : S) (good : S → Bool) : ℝ := weight (A *ᵥ ket z) {s | good s}

/-- The estimate `sin²(π y / T)`. -/
@[expose] noncomputable def value (y : ZMod (2 ^ l)) : ℝ := sin (π * y.val / 2 ^ l) ^ 2

/-- The outcomes whose estimate is within `2π √(a₀(1-a₀)) / T + π²/T²` of `a₀`. -/
@[expose] def Close (a₀ : ℝ) : Set (ZMod (2 ^ l)) :=
  {y | |value y - a₀| ≤ 2 * π * √(a₀ * (1 - a₀)) / 2 ^ l + π ^ 2 / (2 ^ l) ^ 2}

variable {A : Matrix S S ℂ} {z : S} {good : S → Bool}

open Crypto.Quantum

private theorem isUnitary_blocks (hA : IsUnitary A) : IsUnitary (prodRev (block (N := N) (l := l) A z good)) :=
  .prodRev fun _ => (isUnitary_ctl fun _ => ((hA.mul (isUnitary_ite _)).mul hA.adj).mul (isUnitary_ite _)).pow _

theorem isUnitary_op {F : Matrix (Ctl l × N) (Ctl l × N) ℂ} (hF : IsUnitary F) (hA : IsUnitary A) :
    IsUnitary (op F A z good) :=
  ((hF.adj.kronecker .one).mul (isUnitary_blocks hA)).mul (hF.kronecker hA)

/-- A global phase of the transform cancels against that of its inverse. -/
theorem op_smul {c : ℂ} (hc : ‖c‖ = 1) (F : Matrix (Ctl l × N) (Ctl l × N) ℂ) :
    op (c • F) A z good = op F A z good := by
  have inverse : star c * c = 1 := by simp [Complex.conj_mul', hc]
  rw [op, op, conjTranspose_smul, smul_kronecker, smul_kronecker, Matrix.smul_mul, smul_mul_smul_comm, inverse,
    one_smul]

/-- P03 Appendix A. If the reflections are not applied, the copies of `A` and of its inverse cancel. -/
theorem iterate_false (hA : IsUnitary A) : iterate A z good false = 1 := by
  simp [iterate, about, sign, mul_eq_one_comm.1 hA]

/-- The iterations are the operator `Λ_T(Q)`, which maps `|j⟩|φ⟩` to `|j⟩ Q^j |φ⟩`. -/
private theorem blocks_eq (hA : IsUnitary A) : prodRev (block (N := N) (l := l) A z good) =
    ctl fun x : Ctl l × N => iterate A z good true ^ (x.1 0).val := by
  have pow (U : Ctl l × N → Matrix S S ℂ) (k : ℕ) : ctl U ^ k = ctl fun x => U x ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ, ih, ctl_mul]
  have key (k : ℕ) : (prodRev fun b : Fin k =>
      (ctl fun x : Ctl l × N => iterate A z good ((x.1 0).val.testBit b)) ^ 2 ^ (b : ℕ)) =
      ctl fun x : Ctl l × N => iterate A z good true ^ ((x.1 0).val % 2 ^ k) := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [prodRev_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow, ctl_mul]
      refine congrArg _ (funext fun x => ?_)
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, add_comm, pow_add]
      rcases Nat.mod_two_eq_zero_or_one ((x.1 0).val / 2 ^ k) with h | h <;> simp [h, iterate_false hA]
  refine (key l).trans (congrArg _ (funext fun x => ?_))
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- `Q = (2 |Ψ⟩⟨Ψ| - 1) S_χ` with `Ψ = A|z⟩`. -/
private theorem iterate_true (hA : IsUnitary A) : iterate A z good true = -(mirror (A *ᵥ ket z) * signs good) := by
  have : about z true = -mirror (ket z) := by
    rw [mirror_ket, about, diagonal_neg]
    exact congrArg _ (funext fun s => by by_cases h : s = z <;> simp [h])
  rw [iterate, this, Matrix.mul_neg, Matrix.neg_mul, mul_mirror_mul hA, Matrix.neg_mul]
  simp [sign, signs]

/-- BHMT02, (3)-(6): `A|z⟩` is the sum of two orthogonal eigenvectors of `Q` with the eigenvalues `exp(±2iθ)`. -/
private theorem exists_eigen (hA : IsUnitary A) : ∃ (θ : ℝ) (P R : S → ℂ), sin θ ^ 2 = amp A z good ∧
    A *ᵥ ket z = P + R ∧ braket P R = 0 ∧ iterate A z good true *ᵥ P = Complex.exp (2 * θ * .I) • P ∧
    iterate A z good true *ᵥ R = Complex.exp (-(2 * θ * .I)) • R := by
  have one : nsq (A *ᵥ ket z) = 1 := by rw [nsq_mulVec_of_isometry _ hA, nsq_ket]
  obtain ⟨P, R, h⟩ := Plane.exists_eigen good one
  exact ⟨_, P, R, (Plane.sin_sq_angle one).trans (nsq_sift ..), iterate_true hA ▸ h⟩

/-- The state after the circuit, for an eigenvector with the eigenvalue `exp(2πiω)` in the second register. -/
private theorem circuit_eigen [Zero N] (hA : IsUnitary A) {P : S → ℂ} {ω : ℝ}
    (hP : iterate A z good true *ᵥ P = Complex.exp (2 * π * .I * ω) • P) :
    (((fourierMatrix (2 ^ l) (Fin 1) ⊗ₖ (1 : Matrix N N ℂ))ᴴ ⊗ₖ 1) * prodRev (block A z good)) *ᵥ
      tensorOfTwo ((fourierMatrix (2 ^ l) (Fin 1) ⊗ₖ (1 : Matrix N N ℂ)) *ᵥ ket (0, 0)) P =
      tensorOfTwo (tensorOfTwo (fun y => ((dft₁ (2 ^ l))ᴴ *ᵥ wave (2 ^ l) ω) (y 0)) (ket 0)) P := by
  have pow (k : ℕ) : (iterate A z good true ^ k) *ᵥ P = Complex.exp (2 * π * .I * ω * k) • P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, hP, mulVec_smul, ih, smul_smul, ← Complex.exp_add]
      push_cast
      ring_nf
  have mid : prodRev (block A z good) *ᵥ
      tensorOfTwo ((fourierMatrix (2 ^ l) (Fin 1) ⊗ₖ (1 : Matrix N N ℂ)) *ᵥ ket (0, 0)) P =
      tensorOfTwo (tensorOfTwo (fun y => wave (2 ^ l) ω (y 0)) (ket 0)) P := by
    rw [blocks_eq hA, ctl_mulVec, ket, ← tensorOfTwo_single, kronecker_mulVec_tensorOfTwo, one_mulVec]
    funext ⟨⟨y, n⟩, s⟩
    rw [show (fun b => tensorOfTwo (tensorOfTwo (fourierMatrix (2 ^ l) (Fin 1) *ᵥ ket 0) (ket (0 : N))) P
      ((y, n), b)) =
      ((fourierMatrix (2 ^ l) (Fin 1) *ᵥ ket 0) y * ket (0 : N) n) • P from rfl, mulVec_smul, pow]
    simp [tensorOfTwo_apply, wave, fourierMatrix]
    ring
  rw [← mulVec_mulVec, mid, kronecker_mulVec_tensorOfTwo, one_mulVec, conjTranspose_kronecker,
    kronecker_mulVec_tensorOfTwo, conjTranspose_one, one_mulVec]
  congr 4
  funext y
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun x => ?_
  simp [fourierMatrix, dft₁, dotProduct]

/-- BHMT02, Theorem 11 and Lemma 7, for the eigenvalue with the angle `θ'`. -/
private theorem le_weight_close {θ' a₀ : ℝ} (h : sin θ' ^ 2 = a₀) :
    8 / π ^ 2 ≤ weight ((dft₁ (2 ^ l))ᴴ *ᵥ wave (2 ^ l) (θ' / π)) (Close a₀) :=
  le_weight_wave _ _ fun n hn => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_iff (2 ^ l) (-n) _).1 rfl
    have hk' : (((-n : ℤ) : ZMod (2 ^ l)).val : ℝ) = -n - 2 ^ l * k := by
      have := congrArg (Int.cast (R := ℝ)) hk
      rw [Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_pow] at this
      exact eq_sub_of_add_eq this.symm
    have value_eq : value ((-n : ℤ) : ZMod (2 ^ l)) = sin (π * n / 2 ^ l) ^ 2 := by
      rw [value, hk', show π * (-n - 2 ^ l * k) / 2 ^ l = -(π * n / 2 ^ l + k * π) by field_simp; ring, sin_neg,
        neg_sq, sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← _root_.zpow_mul, Even.neg_one_zpow (by simp), one_mul]
    have angle_near : |π * n / 2 ^ l - θ'| ≤ π / 2 ^ l := by
      rw [show π * n / 2 ^ l - θ' = π * (n / 2 ^ l - θ' / π) by field_simp, abs_mul, abs_of_pos pi_pos,
        div_eq_mul_one_div π]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) pi_pos.le
    rw [Close, Set.mem_ofPred, value_eq, ← h]
    exact (abs_sin_sq_sub_le angle_near).trans_eq (by ring)

/-- P03 Fact A.3, the probability (BHMT02, Theorem 12). -/
theorem le_pr_close [Zero N] (hA : IsUnitary A) :
    8 / π ^ 2 ≤ (law (N := N) (l := l) (fourierMatrix (2 ^ l) (Fin 1) ⊗ₖ 1) A z good).prob (Close (amp A z good)) := by
  classical
  have : Nonempty S := ⟨z⟩
  obtain ⟨θ, P, R, hθ, sum, orth, hP, hR⟩ := exists_eigen (z := z) (good := good) hA
  have one : nsq P + nsq R = 1 := by
    have := nsq_mulVec_of_isometry _ hA (ket z)
    rwa [nsq_ket, sum, nsq_add, show star P ⬝ᵥ R = 0 from orth, Complex.zero_re, mul_zero, add_zero] at this
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have after_P := circuit_eigen (N := N) (l := l) (ω := θ / π) hA (hP.trans (by congr 2; push_cast; field_simp))
  have after_R := circuit_eigen (N := N) (l := l) (ω := -θ / π) hA (hR.trans (by congr 2; push_cast; field_simp))
  have close_P := le_weight_close (l := l) hθ
  have close_R := le_weight_close (l := l) (θ' := -θ) ((by rw [sin_neg, neg_sq] : _ = _).trans hθ)
  have hF : IsUnitary (fourierMatrix (2 ^ l) (Fin 1) ⊗ₖ (1 : Matrix N N ℂ)) :=
    IsUnitary.kronecker (fourierMatrix_isometry _) .one
  have add (φ : Ctl l × N → ℂ) : tensorOfTwo φ (P + R) = tensorOfTwo φ P + tensorOfTwo φ R :=
    funext fun _ => mul_add ..
  rw [law, PMF.pr_map, pr_born (by rw [nsq_mulVec_of_isometry _ (isUnitary_op hF hA), nsq_ket]), op, ← mulVec_mulVec,
    ket, ← tensorOfTwo_single (0, 0) z, kronecker_mulVec_tensorOfTwo, sum, add, mulVec_add, after_P, after_R]
  generalize (dft₁ (2 ^ l))ᴴ *ᵥ wave (2 ^ l) (θ / π) = α at close_P
  generalize (dft₁ (2 ^ l))ᴴ *ᵥ wave (2 ^ l) (-θ / π) = β at close_R
  generalize Close (l := l) (amp A z good) = B at close_P close_R
  have mixture (a b : ℂ) : nsq (a • P + b • R) = ‖a‖ ^ 2 * nsq P + ‖b‖ ^ 2 * nsq R := by
    rw [nsq_add, nsq_smul, nsq_smul, ← braket, braket_smul_left, braket_smul_right, orth]; simp
  calc 8 / π ^ 2 = 8 / π ^ 2 * nsq P + 8 / π ^ 2 * nsq R := by rw [← mul_add, one, mul_one]
    _ ≤ weight α B * nsq P + weight β B * nsq R := by gcongr <;> exact nsq_nonneg _
    _ = _ := by
      rw [weight_preimage, weight, weight, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr (by congr) fun y _ => (mixture ..).symm.trans ?_
      simp only [weight, Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ => y) (fun c _ hc => by
        simp [show c 0 ≠ y from fun e => hc (funext fun i => Fin.eq_zero i ▸ e)]) (by simp),
        Finset.sum_eq_single 0 (fun n _ hn => by simp [tensorOfTwo_apply, hn]) (by simp)]
      simp [nsq, tensorOfTwo_apply]

/-- The errors of the two approximate Fourier transforms of a run add up. -/
private theorem knorm_op_sub_le [Zero N] (hA : IsUnitary A) {X : Apx (Ctl l) (Ctl l) N} {ε : ℝ} (hX : X.Good ε) :
    knorm (op X.op A z good *ᵥ ket ((0, 0), z) - op (N := N) (X.ideal ⊗ₖ 1) A z good *ᵥ ket ((0, 0), z)) ≤ 2 * ε := by
  have hΨ : nsq (A *ᵥ ket z) = 1 := by rw [nsq_mulVec_of_isometry _ hA, nsq_ket]
  have hΛ := isUnitary_blocks (N := N) (l := l) (z := z) (good := good) hA
  simp only [op, ← mulVec_mulVec, ← tensorOfTwo_single, kronecker_mulVec_tensorOfTwo, one_mulVec]
  refine (knorm_sub_le _ ((X.opᴴ ⊗ₖ 1) *ᵥ prodRev (block A z good) *ᵥ
    tensorOfTwo (tensorOfTwo (X.ideal *ᵥ ket 0) (ket 0)) (A *ᵥ ket z)) _).trans
      ((add_le_add ?_ ?_).trans_eq (two_mul ε).symm)
  · rw [← mulVec_sub, ← mulVec_sub, knorm_mulVec_of_isometry _ ((IsUnitary.adj hX.op).kronecker .one),
      knorm_mulVec_of_isometry _ hΛ]
    refine (knorm_tensorOfTwo_sub_le (by
      rw [nsq_mulVec_of_isometry _ hX.op, nsq_tensorOfTwo, nsq_ket, nsq_ket, one_mul]) hΨ.le).trans ?_
    simpa [knorm, nsq_zero] using hX.near (ket 0)
  have inv (v : Ctl l → ℂ) :
      knorm (X.opᴴ *ᵥ tensorOfTwo v (ket 0) - (X.ideal ⊗ₖ (1 : Matrix N N ℂ))ᴴ *ᵥ tensorOfTwo v (ket 0)) ≤
      ε * knorm (tensorOfTwo v (ket (0 : N))) := by
    rw [conjTranspose_kronecker, kronecker_mulVec_tensorOfTwo, conjTranspose_one, one_mulVec,
      show knorm (tensorOfTwo v (ket (0 : N))) = knorm v by simp [knorm]]
    exact hX.adj.near v
  have kron (F : Matrix (Ctl l × N) (Ctl l × N) ℂ) (w : (Ctl l × N) × S → ℂ) (s : S) :
      (fun x => ((F ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ w) (x, s)) = F *ᵥ fun x => w (x, s) :=
    funext fun x => kronecker_one_mulVec_apply F w (x, s)
  have one : nsq (prodRev (block A z good) *ᵥ tensorOfTwo (tensorOfTwo (X.ideal *ᵥ ket 0) (ket (0 : N)))
      (A *ᵥ ket z)) = 1 := by
    simp only [nsq_mulVec_of_isometry _ hΛ, nsq_mulVec_of_isometry _ hX.ideal, hΨ, nsq_tensorOfTwo, nsq_ket, one_mul]
  have form (s : S) : ∃ v, (fun x => (prodRev (block A z good) *ᵥ
      tensorOfTwo (tensorOfTwo (X.ideal *ᵥ ket 0) (ket (0 : N))) (A *ᵥ ket z)) (x, s)) =
        tensorOfTwo v (ket 0) := by
    refine ⟨fun c => (X.ideal *ᵥ ket 0) c * ((iterate A z good true ^ (c 0).val) *ᵥ A *ᵥ ket z) s, funext fun x => ?_⟩
    rw [blocks_eq hA, ctl_mulVec]
    change ((_ ^ (x.1 0).val) *ᵥ (((X.ideal *ᵥ ket 0) x.1 * ket (0 : N) x.2) • (A *ᵥ ket z))) s = _
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_right_comm]
    rfl
  generalize prodRev (block (N := N) (l := l) A z good) *ᵥ _ = w at one form
  rw [← mul_one ε, ← sqrt_one, ← one, ← knorm_eq_sqrt, ← knorm_comp_equiv (Equiv.prodComm ..),
    ← knorm_comp_equiv (Equiv.prodComm ..) w]
  refine knorm_le_of_slices hX.nonneg fun s => ?_
  obtain ⟨v, hv⟩ := form s
  have := inv v
  rwa [← hv, ← kron, ← kron] at this

/-- The errors of the Fourier transforms of `r` runs add up in norm; by (Close states), the joint law of the outcomes
changes by at most their sum. -/
theorem tv_runs_le [Zero N] (hA : IsUnitary A) {X : Apx (Ctl l) (Ctl l) N} {ε : ℝ} (hX : X.Good ε) (r : ℕ) :
    (PMF.pi fun _ : Fin r => law X.op A z good).totalVariation (.pi fun _ => law (N := N) (X.ideal ⊗ₖ 1) A z good) ≤
      r * (2 * ε) := by
  have : Nonempty S := ⟨z⟩
  have unit {F : Matrix (Ctl l × N) (Ctl l × N) ℂ} (hF : IsUnitary F) :
      nsq (op F A z good *ᵥ ket ((0, 0), z)) = 1 := by rw [nsq_mulVec_of_isometry _ (isUnitary_op hF hA), nsq_ket]
  have gates := unit hX.op
  have ideal := unit (IsUnitary.kronecker hX.ideal .one)
  have total := (knorm_tensorOfFamily_sub_le (J := Fin r) (fun _ => gates.le) fun _ => ideal.le).trans
    (Finset.sum_le_card_nsmul _ _ _ fun _ _ => knorm_op_sub_le hA hX)
  have close := (tv_born_le (by simp only [nsq_tensorOfFamily, gates, Finset.prod_const_one])
    (by simp only [nsq_tensorOfFamily, ideal, Finset.prod_const_one])).trans total
  rw [born_tensorOfFamily fun _ => gates, born_tensorOfFamily fun _ => ideal, Finset.card_fin, nsmul_eq_mul] at close
  simp only [law, ← PMF.map_pi]
  exact (PMF.tv_map_le ..).trans close

end QL.AE

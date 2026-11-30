/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Phase
import QL.Quantum.Built.Prepare.Word
import QL.Quantum.Stages.Rules.Forms
import QL.Num.Logs.Basic
import QL.Num.ZMod.Basic

/-! # Rotations and phase shifts bit by bit (proof of P01 Fact A.10 (b)), and by computed angles

The operation with the angle `2π k / 2^j` is the product of `j` operations with fixed angles, each controlled by one bit
of `k`; these are `Apx.rotation` and `Apx.turn`. -/

public section

namespace QL.ByBits

open Crypto Quantum Matrix Ket Real
open Staged hiding step ctl
open scoped Matrix.Norms.L2Operator

/-- The fixed angle `2π 2^b / 2^j`, in full turns, if the controlling bit `c` is one. -/
@[expose] def step (j b : ℕ) (c : ZMod 2) : ℚ := if c = 1 then 2 ^ b / 2 ^ j else 0

/-- The precision of the approximation of one factor: its error is at most `2^(-e) / j`. -/
@[expose] def sharp (e j : ℕ) : ℕ := e + 1 + Nat.clog 2 j

theorem sum_step {j : ℕ} (k : Bits j) : ∑ b : Fin j, step j b (k b) = k.val / 2 ^ j := by
  rw [Bits.val, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain u | u := ZMod.two_cases (k b) <;> simp [step, u, ZMod.val_one]

/-- Proof of A.10 (b): `U` is approximated within `ε / (2 j)`, where `ε = 2^(-e)` … -/
private theorem half_sharp_le (e : ℕ) {j : ℕ} (hj : 0 < j) : (2⁻¹ : ℝ) ^ sharp e j ≤ 2⁻¹ ^ e / (2 * j) := by
  logs [sharp]

/-- … and so is `U⁻¹`, by the inverse circuit; the two errors add up to `ε / j`. -/
theorem sharp_le (e : ℕ) {j : ℕ} (hj : 0 < j) : (2 : ℝ) * 2⁻¹ ^ sharp e j ≤ 2⁻¹ ^ e / j :=
  calc (2 : ℝ) * 2⁻¹ ^ sharp e j ≤ 2 * (2⁻¹ ^ e / (2 * j)) := by grw [half_sharp_le e hj]
    _ = 2⁻¹ ^ e / j := by ring

theorem rotBy_add_int_mul (α : ℝ) (n : ℤ) : rotBy (α + n * (2 * π)) = rotBy α := by
  rw [rotBy, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem prodRev_rotBy {r : ℕ} (α : Fin r → ℝ) : prodRev (fun b => rotBy (α b)) = rotBy (∑ b, α b) := by
  induction r with
  | zero => ext x y; simp [rot, one_apply]
  | succ r ih => rw [prodRev_succ, ih, rotBy_mul, Fin.sum_univ_succ, add_comm]

/-- The distance of two rotations is at most the difference of their angles. -/
theorem norm_rotBy_sub_le (α β : ℝ) : ‖rotBy α - rotBy β‖ ≤ |α - β| := by
  refine (norm_le_iff_knorm (abs_nonneg _)).2 fun φ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_exp_mul_I_sub_le α β) 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
  refine (pow_le_pow_iff_left₀ (knorm_nonneg _) (mul_nonneg (abs_nonneg _) (knorm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, ← nsq_eq_sq_knorm, ← nsq_eq_sq_knorm]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h (nsq_nonneg φ))
  simp only [nsq, ZMod.sum_univ_two, mulVec, dotProduct, Matrix.sub_apply, rot, of_apply, Complex.sq_norm,
    Complex.normSq_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

section
variable {A : Type} [Fintype A] [DecidableEq A]

variable (e j : ℕ) (k : A → Bits j) (P : A → Prop) [DecidablePred P]

/-- The rotation of a qubit by the fixed angle `2π 2^b / 2^j`, controlled by the bit `b` of `k`. -/
@[expose] noncomputable def rotBit (b : Fin j) : Apx (A × ZMod 2) (A × ZMod 2) Spare :=
  .rotation (sharp e j) (2 ^ b.1 / 2 ^ j) (k · b = 1)

/-- The phase shift by the fixed angle `2π 2^b / 2^j` of the states in `P`, controlled by the bit `b` of `k`. -/
@[expose] noncomputable def shiftBit (b : Fin j) : Apx A A Spare :=
  .turn (sharp e j) (2 ^ b.1 / 2 ^ j) fun a => P a ∧ k a b = 1

/-- The rotation by the angle `2π k / 2^j`: the product of `j` rotations. -/
@[expose] noncomputable def rotReg : Apx (A × ZMod 2) (A × ZMod 2) Spare := .prod (rotBit e j k)

/-- The phase shift by the angle `2π k / 2^j`: the product of `j` phase shifts. -/
@[expose] noncomputable def shiftReg : Apx A A Spare := .prod (shiftBit e j k P)

omit [Fintype A] in
theorem ideal_rotBit (b : Fin j) : (rotBit e j k b).ideal = ctl fun a => rotBy (2 * π * step j b (k a b)) := by
  simp only [rotBit, Apx.rotation, Apx.aim]
  refine congrArg ctl (funext fun a => ?_)
  by_cases k a b = 1 <;> simp [step, rotBy_zero, *]

omit [Fintype A] in
theorem ideal_shiftBit (b : Fin j) : (shiftBit e j k P b).ideal =
    diagonal fun a => if P a then Complex.exp ((2 * π * step j b (k a b) : ℝ) * .I) else 1 := by
  refine congrArg diagonal (funext fun a => ?_)
  by_cases P a <;> by_cases k a b = 1 <;> simp [step, mul_right_comm, *]

/-- Proof of A.10 (b): the product of the `j` rotations is the rotation by `2π k / 2^j`. -/
theorem ideal_rotReg : (rotReg e j k).ideal = ctl fun a => rotBy (2 * π * ((k a).val / 2 ^ j)) := by
  simp only [rotReg, Apx.prod, ideal_rotBit, prodRev_ctl, prodRev_rotBy, ← Finset.mul_sum, ← Rat.cast_sum, sum_step]
  push_cast; rfl

/-- Proof of A.10 (b): the product of the `j` phase shifts is the phase shift by `2π k / 2^j`. -/
theorem ideal_shiftReg : (shiftReg e j k P).ideal =
    diagonal fun a => if P a then Complex.exp ((2 * π * ((k a).val / 2 ^ j) : ℝ) * .I) else 1 := by
  simp only [shiftReg, Apx.prod, ideal_shiftBit, prodRev_diagonal]
  refine congrArg diagonal (funext fun a => ?_)
  split
  · rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Rat.cast_sum, sum_step]
    push_cast; rfl
  · simp

/-- Proof of A.10 (b): each rotation is approximated within `ε / j`, where `ε = 2^(-e)`. -/
theorem good_rotBit (b : Fin j) : (rotBit e j k b).Good (2⁻¹ ^ e / j) := (Apx.good_rotation ..).mono (sharp_le e b.pos)

/-- Proof of A.10 (b): each phase shift is approximated within `ε / j`, where `ε = 2^(-e)`. -/
theorem good_shiftBit (b : Fin j) : (shiftBit e j k P b).Good (2⁻¹ ^ e / j) :=
  (Apx.good_turn ..).mono (sharp_le e b.pos)

theorem mul_div_le (ε : ℝ) (hε : 0 ≤ ε) : j * (ε / j) ≤ ε :=
  (mul_div_left_comm ..).trans_le (mul_le_of_le_one_right hε (div_self_le_one _))

/-- P01 Fact A.10 (b), the error for the rotation of a qubit. -/
theorem good_rotReg : (rotReg e j k).Good (2⁻¹ ^ e) :=
  (Apx.Good.prod (good_rotBit e j k)).mono (mul_div_le j _ (by positivity))

/-- P01 Fact A.10 (b), the error for the phase shifts. -/
theorem good_shiftReg : (shiftReg e j k P).Good (2⁻¹ ^ e) :=
  (Apx.Good.prod (good_shiftBit e j k P)).mono (mul_div_le j _ (by positivity))

end

/-! ## The means of the circuits -/

section
variable {A N : Type} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N] [Zero N] {δ : ℝ}

theorem _root_.QL.approximates_iff {U : Matrix (A × N) (A × N) ℂ} {U₀ : Matrix A A ℂ} :
    Approximates U U₀ δ ↔ Uᴴ * U = 1 ∧ Ket.Near U U₀ δ := by
  have pad (φ : A → ℂ) : tensorOfTwo φ (ket (0 : N)) = besideZero φ := by
    ext x
    simp [tensorOfTwo_apply, besideZero, Pi.single_apply]
  simp only [Ket.Near, pad]
  rfl

theorem _root_.QL.Apx.Good.approximates {X : Apx A A N} (h : X.Good δ) : Approximates X.op X.ideal δ :=
  approximates_iff.2 ⟨h.op, h.near⟩

end

/-- The words come from [vMW12] Theorem 4.3. -/
noncomputable instance means : Means where
  half e j b := halfRotationWord (sharp e j) (2 ^ b / 2 ^ j)
  turn e j b := zeroShiftWord (sharp e j) (2 ^ b / 2 ^ j)
  half_spec e j b hb := by
    obtain ⟨c, unit, near⟩ := halfRotation_near (sharp e j) (2 ^ b / 2 ^ j)
    rw [show 2 * π * ((2 ^ b / 2 ^ j : ℚ) : ℝ) / 2 = π * (2 ^ b / 2 ^ j) by push_cast; ring] at near
    exact ⟨c, unit, near.trans (half_sharp_le e (Nat.zero_lt_of_lt hb))⟩
  turn_spec e j b hb := by
    obtain ⟨c, unit, near⟩ := zeroShift_near (sharp e j) (2 ^ b / 2 ^ j)
    exact ⟨c, unit, by
      simpa [shiftZero, zeroShift, ee_eq_exp] using near.trans (half_sharp_le e (Nat.zero_lt_of_lt hb))⟩
  angle _ := inferInstance
  root _ := inferInstance
  gauss _ := inferInstance

section
variable {A : Type} [Fintype A] [DecidableEq A] (e j : ℕ) (k : A → Bits j)

/-- The text of A.10 (b) under the control of a register: rotations, … -/
theorem mat_rotateBy : (Ket.ctl fun a => (rotateBy e j (k a)).mat).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) =
    (rotReg e j k).op := by
  simp only [rotateBy, mat_rounds, mat_onFst, mat_twisted, ← prodRev_ctl, rotReg, Apx.prod]
  rw [prodRev_submatrix]
  refine congrArg prodRev (funext fun b => ?_)
  ext
  simp [rotBit, Apx.rotation, Apx.aim, Apx.exact, Ket.ctl, one_apply, halfRotation, Means.half, ← ite_and,
    and_comm]

/-- … and phase shifts. -/
theorem mat_shiftBy (c : A → ZMod 2) :
    (Ket.ctl fun a => (shiftBy e j (k a) (c a)).mat) = (shiftReg e j k (c · = 1)).op := by
  have both (u v : ZMod 2) : u * v = 1 ↔ v = 1 ∧ u = 1 := by decide +revert
  simp only [shiftBy, mat_rounds, mat_through, mat_twisted, twist_congr (both ..), ← prodRev_ctl]
  rfl

end

/-! ## Computed angles -/

/-- The digits stand for `⌊θ 2^j⌋ / 2^j` modulo `1`. -/
theorem exists_val_turnDigits (j : ℕ) (θ : ℚ) :
    ∃ n : ℤ, ((turnDigits j θ).val / 2 ^ j : ℝ) + n = toPlaces j (θ : ℝ) := by
  have pos : (0 : ℤ) < 2 ^ j := by positivity
  have h₀ := Int.emod_nonneg ⌊θ * 2 ^ j⌋ pos.ne'
  have lt := (Int.toNat_lt h₀).2 ((Int.emod_lt_of_pos _ pos).trans_eq (Nat.cast_pow 2 _).symm)
  have e : ((2 : ℝ) ^ j * (⌊θ * 2 ^ j⌋ / 2 ^ j : ℤ) + (⌊θ * 2 ^ j⌋ % 2 ^ j : ℤ)) = ⌊θ * 2 ^ j⌋ :=
    mod_cast Int.mul_ediv_add_emod ⌊θ * 2 ^ j⌋ (2 ^ j)
  refine ⟨⌊θ * 2 ^ j⌋ / 2 ^ j, ?_⟩
  rw [turnDigits, Bits.val_ofNat, Nat.mod_eq_of_lt lt, ← Int.cast_natCast, Int.toNat_of_nonneg h₀,
    ← cast_toPlaces, toPlaces]
  push_cast at e ⊢
  rw [← e]
  field

/-- `θ` is computed modulo `1` within `2^(-j)`. -/
theorem abs_turnDigits_sub_le (j : ℕ) (θ : ℚ) : ∃ n : ℤ, |((turnDigits j θ).val / 2 ^ j : ℝ) + n - θ| ≤ 1 / 2 ^ j :=
  (exists_val_turnDigits j θ).imp fun _ e => by rw [e, one_div, ← inv_pow]; exact abs_toPlaces_sub_le ..

/-- An error `δ` in `θ` modulo `1` changes the phase by at most `2π δ`. -/
theorem norm_turn_sub_le (θ θ' : ℝ) (n : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * θ) - Complex.exp (2 * π * Complex.I * θ')‖ ≤ 2 * π * |θ - θ' - n| := by
  have e : Complex.exp (2 * π * Complex.I * θ) = Complex.exp ((2 * π * (θ - n) : ℝ) * .I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩
  have e' : Complex.exp (2 * π * Complex.I * θ') = Complex.exp ((2 * π * θ' : ℝ) * .I) := by
    congr 1
    push_cast
    ring
  rw [e, e']
  refine (Complex.norm_exp_mul_I_sub_le ..).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos two_pi_pos, sub_right_comm]

/-- The text after Construction B.1: for the phase shift in operation 1, `θ = ⟨c, z⟩` is computed modulo `1` within
`ε/2⁸`. -/
theorem turnDigits_error {q β : ℕ} {ε : ℝ} (hq : β + 8 ≤ q) (hε : (2 ^ β)⁻¹ ≤ ε) (θ : ℚ) :
    ∃ n : ℤ, |((turnDigits (q + 1) θ).val / 2 ^ (q + 1) : ℝ) + n - θ| ≤ ε / 2 ^ 8 :=
  (abs_turnDigits_sub_le _ θ).imp fun _ le => le.trans (calc
    _ ≤ (1 / 2 ^ (β + 8) : ℝ) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    _ = (2 ^ β)⁻¹ / 2 ^ 8 := by rw [pow_add]; field_simp
    _ ≤ _ := by gcongr)

/-- After Construction B.1: an error `ε/2⁸` in `⟨c, z⟩` modulo `1` changes the phase by at most `ε/2⁵`. -/
theorem norm_phase_sub_le {θ θ' δ : ℝ} (n : ℤ) (h : |θ - θ' - n| ≤ δ / 2 ^ 8) :
    ‖Complex.exp (2 * π * Complex.I * θ) - Complex.exp (2 * π * Complex.I * θ')‖ ≤ δ / 2 ^ 5 :=
  calc _ ≤ 2 * π * |θ - θ' - n| := norm_turn_sub_le ..
    _ ≤ 2 * 4 * (δ / 2 ^ 8) := by gcongr; exact pi_le_four
    _ = _ := by ring

/-- The angle in `[0, π/2]` whose sine has the square `p`, for `0 ≤ p ≤ 1`. -/
@[expose] noncomputable def angleOf (p : ℚ) : ℝ := arcsin √p

/-- The digits of a number `k` such that `2π k / 2^j` approximates `angleOf p`. -/
@[expose] noncomputable def digits (j : ℕ) (p : ℚ) : Bits j := turnDigits j (turnsOf j p)

/-- The angle that these digits stand for. -/
@[expose] noncomputable def computed (j : ℕ) (p : ℚ) : ℝ := 2 * π * toPlaces j (turnsOf j p : ℝ)

theorem rotBy_digits (j : ℕ) (p : ℚ) : rotBy (2 * π * ((digits j p).val / 2 ^ j)) = rotBy (computed j p) := by
  obtain ⟨n, e⟩ := exists_val_turnDigits j (turnsOf j p)
  rw [computed, ← e, mul_add, mul_comm _ (n : ℝ), rotBy_add_int_mul, digits]

/-- The error in the angle. -/
theorem abs_computed_sub_le (j : ℕ) (p : ℚ) : |computed (j + 1) p - angleOf p| ≤ 2 * π / 2 ^ j := by
  have turns : |turnsOf (j + 1) p - angleOf p / (2 * π)| ≤ 2⁻¹ ^ (j + 1) := by
    rw [turnsOf]
    split_ifs with zero
    · simp [angleOf, zero]
    · exact app_spec ..
  calc _ = 2 * π * |toPlaces (j + 1) (turnsOf (j + 1) p : ℝ) - angleOf p / (2 * π)| := by
        rw [← abs_of_pos two_pi_pos, ← abs_mul, abs_of_pos two_pi_pos, mul_sub, mul_div_cancel₀ _ two_pi_pos.ne',
          computed]
    _ ≤ 2 * π * 2⁻¹ ^ j := by
        gcongr
        exact abs_toPlaces_succ_sub_le turns
    _ = _ := by rw [inv_pow, div_eq_mul_inv]

private theorem err_le (q : ℕ) : 2⁻¹ ^ q + 2 * π / 2 ^ q ≤ 16 / 2 ^ q := by
  rw [inv_pow, inv_eq_one_div, ← add_div]
  gcongr
  linarith [pi_le_four]

section
variable {A : Type} [Fintype A] [DecidableEq A] (q : ℕ)

/-- The rotation by `angleOf (p a)`, carried out as the rotation by the computed angle. -/
@[expose] noncomputable def rotTo (p : A → ℚ) : Apx (A × ZMod 2) (A × ZMod 2) Spare :=
  (rotReg q (q + 1) fun a => digits (q + 1) (p a)).aim (ctl fun a => rotBy (angleOf (p a)))

/-- The phase shift by the angle `2π θ(a)`, carried out as the phase shift by the computed angle. -/
@[expose] noncomputable def turnTo (θ : A → ℚ) : Apx A A Spare :=
  (shiftReg q (q + 1) (fun a => turnDigits (q + 1) (θ a)) fun _ => True).aim
    (diagonal fun a => Complex.exp (2 * π * Complex.I * θ a))

theorem mat_rotation (p : A → ℚ) : (Ket.ctl fun a => (rotation q (turnsOf (q + 1) (p a))).mat).submatrix
    (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) = (rotTo q p).op := by
  simpa only [rotation, mat_given] using! mat_rotateBy q (q + 1) fun a => digits (q + 1) (p a)

theorem mat_phaseShift (θ : A → ℚ) : (Ket.ctl fun a => (phaseShift q (θ a)).mat) = (turnTo q θ).op := by
  simpa [phaseShift] using! mat_shiftBy q (q + 1) (fun a => turnDigits (q + 1) (θ a)) 1

/-- The error of the circuit of A.10 (b) and the error in the angle. -/
theorem good_rotTo (p : A → ℚ) : (rotTo q p).Good (16 / 2 ^ q) := by
  refine ((good_rotReg ..).aim (isUnitary_ctl fun _ => isUnitary_rotBy _) ?_).mono (err_le q)
  rw [ideal_rotReg]
  refine norm_ctl_sub_le (by positivity) fun a => ?_
  grw [rotBy_digits, norm_rotBy_sub_le, abs_computed_sub_le]

/-- The error of the circuit of A.10 (b) and the error `δ` of the phases. -/
theorem good_turnTo_of_norm_le {θ : A → ℚ} {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ a, ‖Complex.exp (2 * π * Complex.I * ((turnDigits (q + 1) (θ a)).val / 2 ^ (q + 1) : ℝ)) -
      Complex.exp (2 * π * Complex.I * (θ a : ℝ))‖ ≤ δ) : (turnTo q θ).Good (2⁻¹ ^ q + δ) := by
  refine (good_shiftReg ..).aim (isUnitary_diagonal fun a => by simp [Complex.norm_exp]) ?_
  rw [ideal_shiftReg, diagonal_sub, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun a => ?_
  rw [ite_eq_left trivial]
  convert h a using 3
  push_cast
  ring_nf

theorem good_turnTo (θ : A → ℚ) : (turnTo q θ).Good (16 / 2 ^ q) := by
  refine (good_turnTo_of_norm_le q (by positivity) fun a => ?_).mono (err_le q)
  obtain ⟨n, hn⟩ := abs_turnDigits_sub_le (q + 1) (θ a)
  grw [norm_turn_sub_le _ _ (-n), Int.cast_neg, sub_neg_eq_add, ← add_sub_right_comm, hn, mul_one_div]
  gcongr
  exacts [one_le_two, q.le_succ]

/-- Operation 1 of Construction B.1: the phase shift is carried out within `ε/2⁴`. -/
theorem good_turnTo_of_le {β : ℕ} {ε : ℝ} (hq : β + 8 ≤ q) (hε : (2 ^ β)⁻¹ ≤ ε) (θ : A → ℚ) :
    (turnTo q θ).Good (ε / 2 ^ 4) := by
  have pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have circ : (2⁻¹ : ℝ) ^ q ≤ ε / 2 ^ 5 := by logs
  refine (good_turnTo_of_norm_le q (δ := ε / 2 ^ 5) (by positivity) fun a => ?_).mono (by linarith)
  obtain ⟨n, hn⟩ := turnDigits_error hq hε (θ a)
  exact norm_phase_sub_le (-n) (by rwa [Int.cast_neg, sub_neg_eq_add, ← add_sub_right_comm])

end

/-! ## The circuits -/

variable [Extra]

section
variable {Q : QCtx} {e j : Q.par.ι → ℕ} (hQ : Q.Ok) (he : PolyU Q.par e) (hj : PolyU Q.par j)

section
omit [Extra]

theorem polyU_sharp {Γ : Ctx} {e j : Γ.ι → ℕ} (he : PolyU Γ e) (hj : PolyU Γ j) : PolyU Γ fun i => sharp (e i) (j i) :=
  (he.un_add (.const (UnaryNumber.mk 1))).un_add ((Poly.const 2).un_clog hj.toPoly)

private theorem poly_fixedAngle (hj : PolyU Q.par j) : Poly (Q.round j).par fun p => (2 ^ p.2.1.n / 2 ^ j p.1 : ℚ) :=
  ((Poly.const 2).rat_pow .var).rat_div ((Poly.const 2).rat_pow hj.weaken)

private theorem poly_bit {κ : ∀ i, Bits (j (Q.π i))} (hκ : Poly Q.all κ) :
    Poly (Q.round j).all fun p => κ p.1 ⟨p.2.1.n, p.2.2⟩ := (hκ.weaken.app Poly.var.un_n.toPoly.fin_mk).bit_small

end

variable {rev : Prop} {κ : ∀ i, Bits (j (Q.π i))} (hκ : Poly Q.all κ)
include hQ he hj hκ

/-- P01 Fact A.10 (b), the rotation of a qubit. -/
theorem stg_rotateBy : QStg Q rev ⊤ ⊤ fun i => rotateBy (e (Q.π i)) (j (Q.π i)) (κ i) := by
  have factor := stg_twisted (rev := rev) (hQ.round j)
    (poly_halfRotationWord (polyU_sharp he hj).weaken (poly_fixedAngle hj)) (poly_bit hκ)
  staged [rotateBy]

/-- P01 Fact A.10 (b), the phase shift and the controlled phase shift. -/
theorem stg_shiftBy {c : Q.all.ι → ZMod 2} (hc : Poly Q.all c) :
    QStg Q rev ⊤ ⊤ fun i => shiftBy (e (Q.π i)) (j (Q.π i)) (κ i) (c i) := by
  have factor := stg_twisted (rev := rev) (hQ.round j)
    (poly_zeroShiftWord (polyU_sharp he hj).weaken (poly_fixedAngle hj)) ((poly_bit hκ).zmod_mul hc.weaken)
  staged [shiftBy]
  exact .bijection (fun _ y _ => y) (fun _ _ => funext fun _ => congrArg _ (Subsingleton.elim ..)) (fun _ _ => rfl)
    Poly.var.only Poly.var.single

end

section
omit [Extra]

theorem poly_turnDigits {Γ : Ctx} {j : Γ.ι → ℕ} {θ : Γ.ι → ℚ} (hj : PolyU Γ j) (hθ : Poly Γ θ) :
    Poly Γ fun i => turnDigits (j i) (θ i) :=
  .bits_ofNat hj ((hθ.rat_mul ((Poly.const 2).rat_pow hj)).rat_floor.int_mod ((Poly.const 2).int_pow hj)).int_toNat

theorem poly_turnsOf {Γ : Ctx} {j : Γ.ι → ℕ} {p : Γ.ι → ℚ} (hj : PolyU Γ j) (hp : Poly Γ p) :
    Poly Γ fun i => turnsOf (j i) (p i) :=
  have turn := (PolyA.ofNat (Γ := Γ) 2).mul_pi.inv_of_one_le fun _ => by linarith [pi_gt_three]
  .ite' (hp.eq (.const 0)) (.const 0) (((PolyA.sqrtRat hp).arcsin.div turn).at hj)

theorem poly_digits {Γ : Ctx} {j : Γ.ι → ℕ} {p : Γ.ι → ℚ} (hj : PolyU Γ j) (hp : Poly Γ p) :
    Poly Γ fun i => digits (j i) (p i) := poly_turnDigits hj (poly_turnsOf hj hp)

end

variable {Q : QCtx} {q : Q.par.ι → ℕ} (hQ : Q.Ok) (hq : PolyU Q.par q)
include hQ hq

theorem stg_rotation {rev : Prop} {θ : Q.all.ι → ℚ} (hθ : Poly Q.all θ) :
    QStg Q rev ⊤ ⊤ fun i => rotation (q (Q.π i)) (θ i) := by
  staged [rotation, stg_rotateBy, poly_turnDigits]

theorem stg_phaseShift {rev : Prop} {θ : Q.all.ι → ℚ} (hθ : Poly Q.all θ) :
    QStg Q rev ⊤ ⊤ fun i => phaseShift (q (Q.π i)) (θ i) := by
  staged [phaseShift, stg_shiftBy, poly_turnDigits]

end QL.ByBits

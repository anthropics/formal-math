/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Decoder.Algorithms
public import QL.P02.Q.Unit
import QL.Quantum.Stages.Rules.Forms
import QL.P02.Q.Step
public import QL.Quantum.Built.Prepare.Regev.Erasing
public import QL.Quantum.Listing.Once.Run

/-! # The circuit of the finite-precision version of QSample: what it computes -/

public section

namespace QL.P02.QS

open Real Matrix Crypto Crypto.Quantum Ket
open scoped Kronecker ENNReal

variable {k l W w : ℕ} {N N' : Type} (x₀ : Coefficients k)

/-- The coset of the error vector, shifted by `x₀`, is written into the input register. -/
@[expose] def load (l : ℕ) (y : Coset k W × N) : Regs k l W N :=
  (residueOf (2 ^ l) (centeredCoset y.1) + residueOf (2 ^ l) x₀, y)

theorem sub_injective (o : Fin (k * w) → Bool) : (sub (l := l) (W := W) (N := N) x₀ · o).Injective := fun _ _ e => by
  simp only [sub] at e
  grind

private theorem restore_injective : (restore (l := l) (W := W) (N := N) x₀).Injective := fun _ _ e => by
  simp only [restore] at e
  grind

variable [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] [Zero N'] (β : HBox (k * l) (k * w))
  (X : Matrix (Coset k W × N) (Coset k W × N) ℂ) (F : Matrix (Coset k l × N') (Coset k l × N') ℂ)

/-- The Gaussian state is prepared by `X`, and the input of the decoder is computed. -/
@[expose] noncomputable def before (l : ℕ) : Matrix (Regs k l W N) (Coset k W × N) ℂ := funMatrix (load x₀ l) * X

/-- The input is restored, and the Fourier transform `F` is applied. -/
@[expose] noncomputable def after (W : ℕ) (N : Type) [Fintype N] [DecidableEq N] :
    Matrix ((Coset k l × N') × Coset k W × N) (Regs k l W N) ℂ :=
  (F * funMatrix fun c : Coset k l => (c, (0 : N'))) ⊗ₖ (1 : Matrix (Coset k W × N) _ ℂ) *
    funMatrix (restore x₀)

/-- Steps 2 and 3. -/
@[expose] noncomputable def op : Matrix (((Coset k l × N') × Coset k W × N) × (Fin (k * w) → Bool) × β.W)
    ((Coset k W × N) × (Fin (k * w) → Bool) × β.W) ℂ :=
  around (after x₀ F W N) (fun r => β.V (vecBits _ r.1)) (fun r z => sub x₀ r z.1) (before x₀ X l)

/-- The same as a template with two calls of the box. -/
@[expose] noncomputable def template [Zero N] :
    Matrix ((((Coset k l × N') × Coset k W × N) × (Fin (k * w) → Bool)) × β.W) (Unit × β.W) ℂ :=
  β.around (after x₀ F W N) (fun r => vecBits _ r.1) (sub x₀) (before x₀ X l) 0

private theorem mat_prepare [Zero N] (C : Staged (Coset k W × N) (Coset k W × N)) :
    (prepare (l := l) (w := w) x₀ C).mat =
    funMatrix (·, fun _ => false) * (before x₀ C.mat l).submatrix id fun _ => 0 := by
  ext ⟨r, y⟩
  by_cases blank : y = fun _ => false <;>
    simp [prepare, shift, before, load, mul_apply, funMatrix_apply, Fintype.sum_prod_type, Prod.ext_iff, ite_and, blank]
  rfl

private theorem mat_between [Enc N] :
    (between (l := l) (W := W) (w := w) (N := N) x₀).mat = funMatrix fun p => (sub x₀ p.1 p.2, p.2) := by
  simp only [between, Staged.mat_tidy, Staged.mat_seq, Staged.mat_writes, funMatrix_mul]
  exact congrArg _ (funext fun p => by simp [shift, sub, restore])

private theorem mat_transform [Turns] (q : ℕ) :
    (transform (l := l) (W := W) (N := N) x₀ q).mat = after x₀ (ByBits.fourierBy (shiftDigit q)).mat W N := by
  have idle {A B H : Type} [DecidableEq H] (D : Staged A B) : (Staged.onFst fun _ : H => D).mat = D.mat ⊗ₖ 1 :=
    Staged.mat_beside D
  simp only [transform, idle, Staged.mat_seq, Staged.mat_writes, Staged.mat_map, after]

/-- The operator of the printed circuit. -/
theorem mat_steps [Turns] [Zero N] [Enc N] {β : HBox (k * l) (k * w)} (C : Staged (Coset k W × N) (Coset k W × N))
    (q : ℕ) : (steps x₀ ((Plug.single β).socket _ _) C q).circuit.mat =
      Hole.atReg 0 (template x₀ β C.mat (ByBits.fourierBy (shiftDigit q)).mat) :=
  (Staged.mat_settled _).trans (β.mat_erasing _ (mat_prepare x₀ C) (mat_between x₀) (mat_transform x₀ q))

variable {X F}

private theorem iso_before (hX : Xᴴ * X = 1) : (before x₀ X l)ᴴ * before x₀ X l = 1 :=
  mul_isometry (funMatrix_isometry fun _ _ e => congrArg Prod.snd e) hX

private theorem iso_after (hF : Fᴴ * F = 1) : (after x₀ F W N)ᴴ * after x₀ F W N = 1 :=
  mul_isometry (isometry_kronecker_one (mul_isometry hF (funMatrix_isometry (Prod.mk_left_injective 0))))
    (funMatrix_isometry (restore_injective x₀))

private theorem iso_middle :
    IsUnitary (erase (fun r : Regs k l W N => β.V (vecBits _ r.1)) fun r z => sub x₀ r z.1) :=
  isUnitary_erase (fun _ => β.unitary _) fun z => sub_injective x₀ z.1

theorem iso_op (hX : Xᴴ * X = 1) (hF : Fᴴ * F = 1) : (op x₀ β X F)ᴴ * op x₀ β X F = 1 :=
  isometry_around (iso_after x₀ hF) (iso_middle x₀ β) (iso_before x₀ hX)

/-- Global phases come out. -/
theorem op_smul (z z' : ℂ) : op x₀ β (z • X) (z' • F) = (z' * z) • op x₀ β X F := by
  simp only [op, around, before, after, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, smul_smul, mul_comm]

/-- The law of the coset that the printed circuit leaves in the input register. -/
theorem hasLaw_steps [Turns] [Zero N] [Enc N] {C : Staged (Coset k W × N) (Coset k W × N)} {q : ℕ}
    (hC : C.matᴴ * C.mat = 1)
    (hF : (ByBits.fourierBy (shiftDigit (k := k) (l := l) q)).matᴴ * (ByBits.fourierBy (shiftDigit q)).mat = 1) :
    Caller.HasLaw ⟨_, (steps (w := w) x₀ ((Plug.single β).socket _ _) C q).circuit, fun t => t.1.1.1⟩ β.adv
      ((born (op x₀ β C.mat (ByBits.fourierBy (shiftDigit q)).mat *ᵥ tensorOfTwo (ket 0) β.ready)).map
        (·.1.1.1)) :=
  β.hasLaw_erasing _ (mat_prepare x₀ C) (mat_between x₀) (mat_transform x₀ q) (iso_before x₀ hC) (sub_injective x₀)
    (iso_after x₀ hF) (·.1.1)

/-- The decoder and its inverse cancel on the counter. -/
theorem template_counter [Zero N] {E p} (h : template x₀ (.counter (k * l) (k * w) E) X F p ((), 0) ≠ 0) :
    p.2 = 0 := by
  have call : (ctl fun r : Regs k l W N => (HBox.counter (k * l) (k * w) E).V (vecBits _ r.1)) =
      funMatrix fun p => (p.1, p.2.1, p.2.2 + 1) := by
    ext
    simp [ctl, funMatrix_apply, one_apply, Prod.ext_iff, ite_and]
    split_ifs <;> rfl
  have middle : erase (fun r : Regs k l W N => (HBox.counter (k * l) (k * w) E).V (vecBits _ r.1))
      (fun r z => sub x₀ r z.1) = funMatrix fun p => (sub x₀ p.1 p.2.1, p.2) := by
    ext ⟨r, y, s⟩ ⟨r', y', s'⟩
    rw [erase, call, Matrix.mul_assoc]
    simp only [mul_apply, conjTranspose_apply, funMatrix_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp [Prod.ext_iff, eq_comm, apply_ite star]
  have entry := congrFun ((HBox.counter (k * l) (k * w) E).around_mulVec (after x₀ F W N) (fun r => vecBits _ r.1)
    (sub x₀) (before x₀ X l) 0 (HBox.counter (k * l) (k * w) E).adv) p
  contrapose! h
  refine .trans (by simp [template, mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply]) (entry.trans ?_)
  rw [Function.comp, around, middle, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, one_mulVec,
    kronecker_one_mulVec_apply]
  refine (congrArg (_ *ᵥ · <| _) (funext fun r => Finset.sum_eq_zero fun z _ => ?_)).trans (congrFun (mulVec_zero _) _)
  by_cases same : z.2 = (p.1.2, p.2) <;> simp [funMatrix_apply, tensorOfTwo_apply, same, h, eq_comm]

private theorem sub_kronecker {A B C : Type} (M M' : Matrix B A ℂ) (K : Matrix C C ℂ) :
    (M - M') ⊗ₖ K = M ⊗ₖ K - M' ⊗ₖ K := by
  ext
  simp [sub_mul]

open scoped Matrix.Norms.L2Operator in
/-- An approximate Fourier transform. -/
private theorem knorm_op_sub_le {F₀ : Matrix (Coset k l) (Coset k l) ℂ} {ε : ℝ} (h0 : 0 ≤ ε) (h : Ket.Near F F₀ ε)
    (hX : Xᴴ * X = 1) (ξ) : knorm (op x₀ β X F *ᵥ ξ - op x₀ β X (F₀ ⊗ₖ 1) *ᵥ ξ) ≤ ε * knorm ξ := by
  have gate : ‖F * funMatrix (fun c => (c, (0 : N'))) -
      F₀ ⊗ₖ (1 : Matrix N' N' ℂ) * funMatrix fun c => (c, (0 : N'))‖ ≤ ε := (norm_le_iff_knorm h0).2 fun φ => by
    simpa only [sub_mulVec, ← mulVec_mulVec, ← tensorOfTwo_ket, kronecker_mulVec_tensorOfTwo, one_mulVec] using h φ
  rw [← sub_mulVec]
  refine knorm_le_of_norm_le ?_ ξ
  grw [op, op, around, around, ← Matrix.sub_mul, norm_mul_isometry_le (isometry_kronecker_one (iso_before x₀ hX)),
    ← Matrix.sub_mul, norm_mul_isometry_le (iso_middle x₀ β), ← sub_kronecker, norm_kronecker_one_le, after, after,
    ← Matrix.sub_mul, norm_mul_isometry_le (funMatrix_isometry (restore_injective x₀)), ← sub_kronecker,
    norm_kronecker_one_le, gate]

theorem red_cent (c : Coset k l) : residueOf (2 ^ l) (centeredCoset c) = c := funext fun j => by
  have : ((2 : ℤ) ^ l : ZMod (2 ^ l)) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ l)
  simp only [residueOf, centeredCoset, centered]
  split <;> simp_all

theorem cent_red {v : Coefficients k} (h : ∀ j, 2 * |v j| < 2 ^ l) : centeredCoset (residueOf (2 ^ l) v) = v :=
  funext fun j => centered_intCast (h j)

theorem abs_cent_le (c : Coset k l) (j) : 2 * |centeredCoset c j| ≤ 2 ^ l := by
  have lt : ((c j).val : ℤ) < 2 ^ l := mod_cast (c j).val_lt
  simp only [centeredCoset, centered, ← Nat.cast_lt (α := ℤ)]
  push_cast
  grind

/-- PAPER. P02 Appendix B.1: for the width `W` of `stepsP`, distinct differences of a point with coefficients in the
intervals of Lemma B.1 and an output of `U_(x₀)` have distinct residues. -/
theorem sub_eq_of_red_eq {d n l W w : ℕ} {B : List (QVec d)} {sq : ℚ} (wide : w < W) (roomy : Roomy B n l sq (W - 1))
    (x₀ : Coefficients B.length) {z z' : Coefficients B.length} (o o' : Fin (B.length * w) → Bool)
    (inside : ∀ y ∈ [z, z'], ∀ j,
      |y j + kleinCenter (fineGram B l) y j| ≤ 2 ^ (Prep.depth n (sq / gsSq (fineGram B l) j) + 1))
    (same : residueOf (2 ^ W) (z - (coefOf _ w o - x₀)) = residueOf (2 ^ W) (z' - (coefOf _ w o' - x₀))) :
    z - (coefOf _ w o - x₀) = z' - (coefOf _ w o' - x₀) := by
  obtain ⟨W, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt wide)
  have small {y} (hy : y ∈ [z, z']) (o : Fin (B.length * w) → Bool) :
      centeredCoset (residueOf (2 ^ (W + 1)) (y - coefOf _ w o)) = y - coefOf _ w o := cent_red fun j => by
    have output : (2 : ℤ) ^ w ≤ 2 ^ W := pow_le_pow_right₀ one_le_two (by omega)
    rw [Pi.sub_apply, pow_succ]
    linarith [show 2 * |y j| < 2 ^ W from roomy y j fun j _ => inside y hy j, abs_coefOf_le o j,
      abs_sub (y j) (coefOf _ w o j)]
  simp only [← sub_add, Lwe.red_add, add_left_inj] at same ⊢
  rw [← small (y := z) (by simp), same, small (by simp)]

variable {ψ : Coefficients k → ℂ} {w₀ : ℕ} (supp : ∀ e, ψ e ≠ 0 → ∀ c, 2 * |e c| < 2 ^ w₀) (h₀ : w₀ < W) (hw : w < W)
include supp h₀ hw

/-- Distinct differences of a point in the support and an output of the decoder have distinct residues. -/
private theorem cent_red_sub {v : Coefficients k} (hv : ψ v ≠ 0) (o : Fin (k * w) → Bool) :
    centeredCoset (residueOf (2 ^ W) (v - coefOf k w o)) = v - coefOf k w o ∧
      centeredCoset (residueOf (2 ^ W) v) = v := by
  have a : 2 * (2 : ℤ) ^ w₀ ≤ 2 ^ W := pow_succ' (2 : ℤ) w₀ ▸ pow_le_pow_right₀ one_le_two h₀
  have b : 2 * (2 : ℤ) ^ w ≤ 2 ^ W := pow_succ' (2 : ℤ) w ▸ pow_le_pow_right₀ one_le_two hw
  refine ⟨cent_red fun j => ?_, cent_red fun j => ?_⟩
  · rw [Pi.sub_apply]
    linarith [supp v hv j, abs_coefOf_le o j, abs_sub (v j) (coefOf k w o j)]
  · linarith [supp v hv j, abs_nonneg (v j)]

variable [Zero N]

private theorem erase_mulVec (e : Coset k W) (ν : N) (c : Coset k l) (z) :
    (erase (fun r : Regs k l W N => β.V (vecBits _ r.1)) (fun r z => sub x₀ r z.1) *ᵥ
      tensorOfTwo (funMatrix (load x₀ l) *ᵥ tensorOfTwo (fun e => ψ (centeredCoset e)) (ket 0)) β.ready)
      ((c + residueOf (2 ^ l) x₀, e, ν), z) =
      ket 0 ν * (boxDecoder β).state ψ x₀ (centeredCoset (e - residueOf (2 ^ W) x₀) + x₀, c, z) := by
  have loaded (φ : Coset k W × N → ℂ) (y t) : (funMatrix (load x₀ l) *ᵥ φ) (t, y) = φ y * ket (load x₀ l y).1 t := by
    refine (Fintype.sum_eq_single y fun x ne => ?_).trans ?_ <;>
      simp [funMatrix_apply, load, Pi.single_apply, *, Ne.symm]
  rw [erase, ← mulVec_mulVec, ← mulVec_mulVec, ctl_mulVec_tensorOfTwo, Decoder.state_apply, boxDecoder,
    ctl_conjTranspose, ctl_conjTranspose, ctl_mulVec, ctl_mulVec, funMatrix_mulVec
      (g := fun p => ((p.1.1, p.1.2.1 + residueOf (2 ^ W) (coefOf k w p.2.1 - x₀), p.1.2.2), p.2))
      (fun _ => by simp [sub]) (fun _ => by simp [sub]), ← smul_eq_mul (ket 0 ν), ← Pi.smul_apply]
  beta_reduce
  rw [← mulVec_smul]
  refine congrFun (congrArg _ (funext fun z => ?_)) _
  simp only [loaded, load, Decoder.subtracted, ctl_mulVec_tensorOfTwo_ket, Pi.smul_apply, smul_eq_mul,
    tensorOfTwo_apply]
  set u := centeredCoset (e - residueOf (2 ^ W) x₀)
  set v := centeredCoset (e + residueOf (2 ^ W) (coefOf k w z.1 - x₀))
  have shifted : u + x₀ + (coefOf k w z.1 - x₀) = u + coefOf k w z.1 := by abel
  have residue : residueOf (2 ^ W) v = residueOf (2 ^ W) (u + coefOf k w z.1) := by
    simp only [u, v, Lwe.red_add, Lwe.red_sub, red_cent]
    abel
  have same : ψ v ≠ 0 ∨ ψ (u + coefOf k w z.1) ≠ 0 → v = u + coefOf k w z.1 := by
    rintro (h | h)
    · rw [← sub_eq_iff_eq_add, ← (cent_red_sub supp h₀ hw h z.1).1, Lwe.red_sub, residue, ← Lwe.red_sub,
        add_sub_cancel_right, red_cent]
    · rw [← (cent_red_sub supp h₀ hw h z.1).2, ← residue, red_cent]
  rw [shifted]
  by_cases hv : ψ v ≠ 0 ∨ ψ (u + coefOf k w z.1) ≠ 0
  · rw [← same hv]
    by_cases hc : c + residueOf (2 ^ l) x₀ = residueOf (2 ^ l) v + residueOf (2 ^ l) x₀
    · simp [← hc, HBox.ready, mul_assoc, mul_left_comm]
    · simp [hc]
  · simp only [not_or, not_not] at hv
    simp [hv.1, hv.2]

/-- With the exact operations, the circuit has the distribution of steps 2 and 3 of QSample. -/
private theorem law_op [Nonempty N'] (hψ : HasSum (fun e => ‖ψ e‖ ^ 2) 1)
    (unit : nsq (fun e : Coset k W => ψ (centeredCoset e)) = 1) :
    ((born (op x₀ β 1 (fourierMatrix (2 ^ l) (Fin k) ⊗ₖ (1 : Matrix N' N' ℂ)) *ᵥ
      tensorOfTwo (tensorOfTwo (fun e : Coset k W => ψ (centeredCoset e)) (ket (0 : N))) β.ready)).map
        fun p => p.1.1.1).map
        centeredCoset =
        (boxDecoder β).measured ψ x₀ := by
  obtain ⟨μ, outcome, measured⟩ := (boxDecoder β).exists_outcome ψ x₀ hψ
  have iso :=
    iso_op (W := W) (N := N) x₀ β IsUnitary.one (isometry_kronecker_one (B := N') (fourierMatrix_isometry (2 ^ l)))
  refine (congrArg (PMF.map centeredCoset) (PMF.ext_real fun y => ?_)).trans measured.symm
  rw [← PMF.pr_singleton, PMF.pr_map, pr_born (by rw [nsq_mulVec_of_isometry _ iso]; simp [unit, β.nsq_ready])]
  have lift : Function.Injective fun e : Coset k W => centeredCoset (e - residueOf (2 ^ W) x₀) + x₀ := fun e e' h => by
    simpa [red_cent] using congrArg (residueOf (2 ^ W)) (add_right_cancel h)
  have restored (φ : Regs k l W N → ℂ) :
      funMatrix (restore x₀) *ᵥ φ = fun p => φ (p.1 + residueOf (2 ^ l) x₀, p.2) :=
    funMatrix_mulVec (g := fun p : Coset k l × _ => (p.1 + residueOf (2 ^ l) x₀, p.2)) (fun _ => by simp [restore])
      (fun _ => by simp [restore]) φ
  have e : (boxDecoder β).outcome ψ x₀ y = _ := (lift.tsum_eq fun a ha => ?_).symm
  · rw [PMF.real, outcome, e, tsum_fintype, ENNReal.toReal_sum fun _ _ => by simp]
    simp only [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, weight, Finset.sum_filter, op, around, after,
      before, Matrix.mul_one, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, one_mulVec, Fintype.sum_prod_type,
      kronecker_one_mulVec_apply, restored, erase_mulVec x₀ β supp h₀ hw, ← tensorOfTwo_ket,
      Decoder.transformed, Decoder.onRegisters]
    have pull (a : ℂ) (f : Coset k l → ℂ) : (fun c => a * f c) = a • f := rfl
    have real (f : _ → _ → ℂ) : (ENNReal.ofReal (∑ o : Fin (k * w) → Bool, ∑ h : β.W, ‖f o h‖ ^ 2)).toReal = _ :=
      ENNReal.toReal_ofReal (by positivity)
    have pull' (a : ℂ) (f : Coset k l → ℂ) : (fun c => f c * a) = a • f := funext fun _ => mul_comm ..
    simp only [tensorOfTwo_apply, pull, pull', mulVec_smul, real]
    simp [Pi.single_apply, apply_ite, ite_apply]
  · by_contra no
    refine ha (Finset.sum_eq_zero fun z _ => ?_)
    have : (boxDecoder β).subtracted ψ x₀ a = 0 := funext fun x => mul_eq_zero_of_left (by_contra fun h => no ?_) _
    · simp [Decoder.transformed, Decoder.onRegisters, Decoder.state_apply, this, ← Pi.zero_def]
    · have := (cent_red_sub supp h₀ hw h x.2.1).1
      rw [show a + ((boxDecoder β).out x.2 - x₀) - coefOf k w x.2.1 = a - x₀ by simp [boxDecoder]; abel] at this
      exact ⟨residueOf (2 ^ W) a, by simp only [← Lwe.red_sub, this, sub_add_cancel]⟩

/-- The errors of the gates. -/
theorem tv_op_le [Nonempty N'] (hψ : HasSum (fun e => ‖ψ e‖ ^ 2) 1) {X : Apx (Coset k W) (Coset k W) N}
    {F : Apx (Coset k l) (Coset k l) N'} {ε ε' : ℝ} (hX : X.Good ε) (hF : F.Good ε')
    (eX : ∀ c, (X.ideal *ᵥ ket 0) c = ψ (centeredCoset c)) (eF : F.ideal = fourierMatrix (2 ^ l) (Fin k)) :
    (((born (op x₀ β X.op F.op *ᵥ tensorOfTwo (ket 0) β.ready)).map fun p => p.1.1.1).map
      centeredCoset).totalVariation
      ((boxDecoder β).measured ψ x₀) ≤ ε + ε' := by
  have gauss : X.ideal *ᵥ ket 0 = fun e => ψ (centeredCoset e) := funext eX
  have unit : nsq (fun e : Coset k W => ψ (centeredCoset e)) = 1 := by
    rw [← gauss, nsq_mulVec_of_isometry _ hX.ideal, nsq_ket]
  have iso {G : Matrix (Coset k l × N') (Coset k l × N') ℂ} := iso_op (W := W) (N := N) (F := G) x₀ β IsUnitary.one
  have prepared :
      op x₀ β X.op F.op *ᵥ tensorOfTwo (ket 0) β.ready =
        op x₀ β 1 F.op *ᵥ tensorOfTwo (X.op *ᵥ ket 0) β.ready := by
    simp only [op, around, before, Matrix.mul_one, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo]
  set ξ := tensorOfTwo (tensorOfTwo (fun e : Coset k W => ψ (centeredCoset e)) (ket (0 : N))) β.ready
  have one : nsq ξ = 1 := by simp [ξ, unit, β.nsq_ready]
  have first : knorm (tensorOfTwo (X.op *ᵥ ket 0) β.ready - ξ) ≤ ε := by
    rw [knorm_tensorOfTwo_sub, knorm_eq_sqrt β.ready, β.nsq_ready, sqrt_one, mul_one]
    have near := hX.near (ket 0)
    rwa [tensorOfTwo_single, gauss, knorm_eq_sqrt (ket _), nsq_ket, sqrt_one, mul_one] at near
  have third := knorm_op_sub_le x₀ β hF.nonneg hF.near IsUnitary.one ξ
  rw [eF, knorm_eq_sqrt ξ, one, sqrt_one, mul_one] at third
  rw [← law_op (N := N) (N' := N') x₀ β supp h₀ hw hψ unit, prepared]
  refine (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans ((Ket.tv_born_le ?_ ?_).trans
    ((knorm_sub_le _ (op x₀ β 1 F.op *ᵥ ξ) _).trans (add_le_add ?_ third))))
  · rw [nsq_mulVec_of_isometry _ (iso hF.op), nsq_tensorOfTwo, nsq_mulVec_of_isometry _ hX.op, nsq_ket, β.nsq_ready,
      one_mul]
  · rw [nsq_mulVec_of_isometry _ (iso (isometry_kronecker_one (fourierMatrix_isometry _))), one]
  · rwa [← mulVec_sub, knorm_mulVec_of_isometry _ (iso hF.op)]

end QL.P02.QS

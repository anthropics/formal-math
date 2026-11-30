/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Near
public import QL.Quantum.Registers.Binary
public import QL.Quantum.GateSets.Solovay.Net
import QL.Quantum.Built.Prepare.Word
public import QL.Quantum.Uniform.Staged.QAll
import QL.Data.Real.Complex
import QL.Num.ZMod.Basic
public import QL.Data.Real.Trig
public import QL.Analysis.Fourier.Exp

/-! # One controlled rotation or phase shift by a fixed angle (P01 Fact A.10 (b))

The algorithm of [vMW12] Theorem 4.3 turns an operator `U` on one qubit into a word `W` in H, T and T⁻¹, up to a phase.
The phase cancels in `W X W⁻¹ X`, where `X` is a controlled NOT; this product is the controlled operation. -/

public section

namespace QL

open Crypto Quantum Matrix Ket Real VMW12
open scoped Matrix.Norms.L2Operator

open OneQubit

/-! ## The controlled operation -/

namespace Ket

variable (P : Prop) [Decidable P]

/-- The NOT gate, controlled by `P`. -/
@[expose] def notIf : Matrix (ZMod 2) (ZMod 2) ℂ := funMatrix (· + if P then 1 else 0)

/-- `V X V⁻¹ X`, where `X` is the NOT gate that is controlled by `P`. -/
@[expose] def twist (V : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ := V * notIf P * Vᴴ * notIf P

variable {U V : Matrix (ZMod 2) (ZMod 2) ℂ} {ε : ℝ}

theorem twist_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : twist P V = twist Q V := by
  simp only [twist, notIf, h]

theorem isUnitary_notIf : IsUnitary (notIf P) := funMatrix_isometry (add_left_injective _)

theorem isUnitary_twist (h : IsUnitary V) : IsUnitary (twist P V) :=
  ((h.mul (isUnitary_notIf P)).mul h.adj).mul (isUnitary_notIf P)

/-- The global phase cancels. -/
private theorem norm_twist_sub_le (hU : IsUnitary U) (hV : IsUnitary V) (h : NearUpToPhase ε U V) :
    ‖twist P V - twist P U‖ ≤ 2 * ε := by
  obtain ⟨c, hc, near⟩ := h
  have mem {W : Matrix (ZMod 2) (ZMod 2) ℂ} (h : IsUnitary W) : W ∈ unitary _ := mem_unitaryGroup_iff'.2 h
  have cancel : twist P (c • V) = twist P V := by
    simp [twist, smul_smul, Complex.conj_mul', hc]
  have split : twist P (c • V) - twist P U =
      (c • V - U) * (notIf P * (c • V)ᴴ * notIf P) + U * notIf P * (star (c • V - U) * notIf P) := by
    simp only [twist, star_eq_conjTranspose, conjTranspose_sub]
    noncomm_ring
  have hX := mem (isUnitary_notIf P)
  have right : notIf P * (c • V)ᴴ * notIf P ∈ unitary _ :=
    mul_mem (mul_mem hX (Unitary.star_mem (smul_mem_unitaryGroup hc (mem hV)))) hX
  calc ‖twist P V - twist P U‖ ≤ ‖c • V - U‖ + ‖c • V - U‖ := by
        rw [← cancel, split]
        refine (norm_add_le ..).trans_eq ?_
        rw [CStarRing.norm_mul_mem_unitary _ right, CStarRing.norm_mem_unitary_mul _ (mul_mem (mem hU) hX),
          CStarRing.norm_mul_mem_unitary _ hX, norm_star]
    _ ≤ 2 * ε := by rw [norm_sub_rev]; linarith

end Ket

theorem ByBits.mat_twisted (W : List Letter) (c : ZMod 2) : (ByBits.twisted W c).mat = twist (c = 1) (wordOp W) := by
  have flip : funMatrix (· + c) = notIf (c = 1) := by obtain rfl | rfl := ZMod.two_cases c <;> simp [notIf]
  simp only [ByBits.twisted, Staged.writes, twist, Staged.mat_seq, Staged.mat_holds, Staged.mat_adj, Staged.mat_map,
    Staged.mat_step, flip, one_mul, mul_one]

/-- The four stages of a controlled factor. -/
theorem ByBits.stg_twisted [Extra] {Q : QCtx} {rev : Prop} (hQ : Q.Ok) {w : Q.par.ι → List Letter} (hw : Poly Q.par w)
    {c : Q.all.ι → ZMod 2} (hc : Poly Q.all c) : QStg Q rev ⊤ ⊤ fun j => ByBits.twisted (w (Q.π j)) (c j) := by
  have flip : QStg Q rev ⊤ ⊤ fun j => .map (· + c j) :=
    .bijection (fun j => (· + -c j)) (fun _ _ => add_neg_cancel_right ..) (fun _ _ => neg_add_cancel_right ..)
      (Poly.var.bit_small.zmod_add hc.weaken) (Poly.var.bit_small.zmod_add hc.weaken.zmod_neg)
  have not : QStg Q rev ⊤ ⊤ fun j => .seq (.holds enc) (.writes (· + c j) id) :=
    (QStg.holds hQ flip.src [] fun _ _ _ => rfl).seq (flip.writes [] fun _ _ _ => rfl)
  have word : QStg Q True ⊤ ⊤ fun j => .step (wordOp (w (Q.π j))) :=
    .unitary (qop_wordOp hQ hw) fun _ => mul_eq_one_comm.1 (isUnitary_wordOp _)
  staged [ByBits.twisted]

namespace ByBits

/-- The rotation of a qubit by the angle `α`. -/
noncomputable abbrev rotBy (α : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ := rot (cos α) (sin α)

/-- Rotations commute, and their angles add. -/
theorem rotBy_mul (α β : ℝ) : rotBy α * rotBy β = rotBy (α + β) := by
  ext x y
  rw [mul_apply, ZMod.sum_univ_two]
  obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
    simp [rot, Complex.cos_add, Complex.sin_add] <;> ring

theorem rotBy_zero : rotBy 0 = 1 := by
  ext x y
  simp [rot, one_apply]

theorem isUnitary_rotBy (α : ℝ) : IsUnitary (rotBy α) := by
  have e : (rotBy α)ᴴ = rotBy (-α) := by
    ext x y
    obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
      simp [rot, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [IsUnitary, e, rotBy_mul, neg_add_cancel, rotBy_zero]

/-- Proof of Fact A.10 (b): a controlled rotation is `U X U⁻¹ X` for the rotation `U` by half the angle. -/
theorem twist_rotBy (P : Prop) [Decidable P] (α : ℝ) : twist P (rotBy (α / 2)) = if P then rotBy α else 1 := by
  split
  · have flip : notIf P * (rotBy (α / 2))ᴴ * notIf P = rotBy (α / 2) := by
      ext x y
      obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
        simp [notIf, rot, mul_apply, ZMod.sum_univ_two, funMatrix_apply, CharTwo.add_self_eq_zero, *,
          -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [twist, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (notIf P), flip, rotBy_mul, add_halves]
  · simp [twist, notIf, mul_eq_one_comm.1 (isUnitary_rotBy _), *]

theorem reg_anc (Q : QCtx) : Q.Reg fun _ => Spare := .bits (.const 1)

theorem poly_anc_zero {Γ : Ctx} : Poly Γ fun _ => (0 : Spare) := .const _

/-- An operator on one qubit is applied to the ancilla qubit. -/
theorem _root_.QL.QOp.onAnc [Extra] {Q : QCtx} {U : Q.all.ι → Matrix (ZMod 2) (ZMod 2) ℂ} (h : QOp Q U) :
    QOp Q fun j => (U j).submatrix (Equiv.funUnique (Fin 1) _) (Equiv.funUnique (Fin 1) _) :=
  h.conj (reg_anc Q) (e := fun _ => Equiv.funUnique ..) Poly.var.only Poly.var.single

/-- The phase shift of `|0⟩` by the angle `2π θ`. -/
@[expose] noncomputable def shiftZero (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  diagonal fun x => if x = 0 then ee θ else 1

theorem isUnitary_shiftZero (θ : ℝ) : IsUnitary (shiftZero θ) := isUnitary_diagonal fun x => by
  split
  exacts [norm_ee θ, norm_one]

private theorem twist_shiftZero_mulVec (P : Prop) [Decidable P] (θ : ℝ) :
    twist P (shiftZero θ) *ᵥ ket 0 = (if P then ee θ else 1) • ket 0 := by
  have unit : ee θ * starRingEnd ℂ (ee θ) = 1 := by
    rw [conj_ee, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  funext x
  by_cases h : P <;> obtain rfl | rfl := ZMod.two_cases x <;>
    simp [twist, notIf, shiftZero, mul_apply, funMatrix_apply, CharTwo.add_self_eq_zero, h, unit,
      diagonal_apply]

/-- The word for the rotation by the angle `π θ`. -/
noncomputable def halfRotationWord (n : ℕ) (θ : ℚ) : List Letter :=
  let c : QI := cosQ (places n + 2) (θ / 2)
  let s : QI := sinQ (places n + 2) (θ / 2)
  compile n !![c, -s; s, c]

/-- The word for the phase shift of `|0⟩` by the angle `2π θ`. -/
noncomputable def zeroShiftWord (n : ℕ) (θ : ℚ) : List Letter :=
  compile n !![phaseQ (places n + 2) θ, 0; 0, 1]

/-- The operator of the word for the rotation by the angle `π θ`, with the error `2^(-n)` up to a phase. -/
@[expose] noncomputable def halfRotation (n : ℕ) (θ : ℚ) : Matrix (ZMod 2) (ZMod 2) ℂ := wordOp (halfRotationWord n θ)

/-- The operator of the word for the phase shift of `|0⟩` by the angle `2π θ`. -/
@[expose] noncomputable def zeroShift (n : ℕ) (θ : ℚ) : Matrix (ZMod 2) (ZMod 2) ℂ := wordOp (zeroShiftWord n θ)

private theorem near_halfRotation (n : ℕ) (θ : ℚ) :
    let c : QI := cosQ (places n + 2) (θ / 2)
    let s : QI := sinQ (places n + 2) (θ / 2)
    ‖val !![c, -s; s, c] - (show OneQubit.Op from rotBy (2 * π * θ / 2))‖ ≤ 2⁻¹ ^ places n := by
  have half : 2 * π * θ / 2 = 2 * π * (θ / 2 : ℚ) := by push_cast; ring
  have weaken {a : ℚ} {x : ℝ} (h : |a - x| ≤ 2⁻¹ ^ (places n + 2)) : ‖(a : ℂ) - x‖ ≤ 2 * 2⁻¹ ^ (places n + 2) :=
    mod_cast h.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have cosine := weaken (half ▸ abs_cosQ_sub_le (places n + 2) (θ / 2))
  have sine := weaken (half ▸ abs_sinQ_sub_le (places n + 2) (θ / 2))
  have entries (c s : ℝ) : (show OneQubit.Op from rot c s) = !![(c : ℂ), -s; s, c] := by
    ext j k
    fin_cases j <;> fin_cases k <;> rfl
  refine (congrArg (‖val _ - ·‖) (entries ..)).trans_le (norm_val_sub_le fun j k => ?_)
  fin_cases j <;> fin_cases k
  · simpa using cosine
  · simpa [neg_add_eq_sub, norm_sub_rev] using sine
  · simpa using sine
  · simpa using cosine

private theorem near_zeroShift (n : ℕ) (θ : ℚ) :
    ‖val !![phaseQ (places n + 2) θ, 0; 0, 1] - (show OneQubit.Op from shiftZero θ)‖ ≤ 2⁻¹ ^ places n := by
  have entries : (show OneQubit.Op from shiftZero θ) = !![ee θ, 0; 0, 1] := by
    ext j k
    fin_cases j <;> fin_cases k <;> rfl
  refine (congrArg (‖val _ - ·‖) entries).trans_le (norm_val_sub_le fun j k => ?_)
  fin_cases j <;> fin_cases k
  · exact norm_phaseQ_sub_le (places n + 2) θ
  all_goals simp

/-- The error of the words, by [vMW12] Theorem 4.3. -/
theorem halfRotation_near (n : ℕ) (θ : ℚ) : NearUpToPhase (2⁻¹ ^ n) (rotBy (2 * π * θ / 2)) (halfRotation n θ) := by
  rw [halfRotation, wordOp_eq]
  exact near_compile (U := ⟨_, mem_unitaryGroup_iff'.2 (isUnitary_rotBy _)⟩) (near_halfRotation n θ)

theorem zeroShift_near (n : ℕ) (θ : ℚ) : NearUpToPhase (2⁻¹ ^ n) (shiftZero θ) (zeroShift n θ) := by
  rw [zeroShift, wordOp_eq]
  exact near_compile (U := ⟨_, mem_unitaryGroup_iff'.2 (isUnitary_shiftZero _)⟩) (near_zeroShift n θ)

/-- The length of the words, by [vMW12] Theorem 4.3. -/
theorem length_halfRotationWord_le (n : ℕ) (θ : ℚ) : (halfRotationWord n θ).length ≤ 9 * (n + 1) ^ 6 * 193546 :=
  length_compile_le ..

theorem length_zeroShiftWord_le (n : ℕ) (θ : ℚ) : (zeroShiftWord n θ).length ≤ 9 * (n + 1) ^ 6 * 193546 :=
  length_compile_le ..

variable {Γ : Ctx} {n : Γ.ι → ℕ} {θ : Γ.ι → ℚ} (hn : PolyU Γ n) (hθ : Poly Γ θ)
include hn hθ

theorem poly_halfRotationWord : Poly Γ fun i => halfRotationWord (n i) (θ i) := by
  have point : Poly Γ fun i => phaseQ (places (n i) + 2) (θ i / 2) := by poly [polyU_places hn]
  have rotation := point.let_ (f := fun _ z => (!![z.re, -z.im; z.im, z.re] : Mat (Fin 2))) (by poly)
  exact poly_compile hn rotation (U := fun _ => ⟨_, mem_unitaryGroup_iff'.2 (isUnitary_rotBy _)⟩)
    fun _ => near_halfRotation ..

theorem poly_zeroShiftWord : Poly Γ fun i => zeroShiftWord (n i) (θ i) :=
  poly_compile hn (by poly [polyU_places hn]) (U := fun _ => ⟨_, mem_unitaryGroup_iff'.2 (isUnitary_shiftZero _)⟩)
    fun _ => near_zeroShift ..

end ByBits

open ByBits

namespace Apx

variable {A : Type} [DecidableEq A] (n : ℕ) (θ : ℚ) (P : A → Prop) [DecidablePred P]

/-- The rotation of a qubit by the fixed angle `2π θ`, controlled by `P`. -/
@[expose] noncomputable def rotation : Apx (A × ZMod 2) (A × ZMod 2) Spare :=
  (exact (Ket.ctl fun a => twist (P a) (halfRotation n θ))).aim
    (Ket.ctl fun a => if P a then rotBy (2 * π * θ) else 1)

/-- The phase shift by the fixed angle `2π θ` of the states in `P`; it is applied to the ancilla qubit. -/
@[expose] noncomputable def turn : Apx A A Spare :=
  ⟨Ket.ctl fun a => (twist (P a) (zeroShift n θ)).submatrix (Equiv.funUnique ..) (Equiv.funUnique ..),
    diagonal fun a => if P a then Complex.exp (2 * π * .I * θ) else 1⟩

variable [Fintype A]

/-- One factor in the proof of Fact A.10 (b), rotations: the error, by [vMW12] Theorem 4.3. -/
theorem good_rotation : (rotation n θ P).Good (2 * 2⁻¹ ^ n) := by
  have near := halfRotation_near n θ
  have circuit : IsUnitary (Ket.ctl fun a => twist (P a) (halfRotation n θ)) :=
    isUnitary_ctl fun _ => isUnitary_twist _ (isUnitary_wordOp _)
  have ideal : IsUnitary (Ket.ctl fun a => if P a then rotBy (2 * π * θ) else 1) :=
    isUnitary_ctl fun a => twist_rotBy (P a) _ ▸ isUnitary_twist _ (isUnitary_rotBy _)
  refine ((Good.exact circuit).aim ideal (norm_ctl_sub_le (by positivity) fun a => ?_)).mono (zero_add _).le
  exact twist_rotBy (P a) _ ▸ norm_twist_sub_le _ (isUnitary_rotBy _) (isUnitary_wordOp _) near

/-- One factor in the proof of Fact A.10 (b), phase shifts: the error, by [vMW12] Theorem 4.3. -/
theorem good_turn : (turn n θ P).Good (2 * 2⁻¹ ^ n) := by
  have near := zeroShift_near n θ
  refine ⟨isUnitary_ctl fun _ => (isUnitary_twist _ (isUnitary_wordOp _)).submatrix _,
    isUnitary_diagonal fun a => by split; exacts [ee_eq_exp θ ▸ norm_ee θ, norm_one], by positivity, fun φ => ?_⟩
  let e := Equiv.funUnique (Fin 1) (ZMod 2)
  have kick (a) : (twist (P a) (shiftZero θ)).submatrix e e *ᵥ ket 0 = (if P a then ee θ else 1) • ket 0 := by
    have basis : ket (0 : Spare) = ket 0 ∘ e := funext fun x => by simp [e, Pi.single_apply, funext_iff]
    rw [basis, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id, twist_shiftZero_mulVec]
    rfl
  have ideal : tensorOfTwo ((turn n θ P).ideal *ᵥ φ) (ket 0) =
      (Ket.ctl fun a => (twist (P a) (shiftZero θ)).submatrix e e) *ᵥ tensorOfTwo φ (ket 0) := by
    funext ⟨a, x⟩
    simp [ctl_mulVec_tensorOfTwo, kick, turn, ee_eq_exp, tensorOfTwo_apply, mulVec_diagonal, mul_comm, mul_assoc]
  rw [ideal, ← sub_mulVec, ← show knorm (tensorOfTwo φ (ket (0 : Spare))) = knorm φ by simp [knorm]]
  refine knorm_le_of_norm_le (norm_ctl_sub_le (by positivity) fun a => ?_) _
  exact norm_submatrix_sub_le (norm_twist_sub_le (P a) (isUnitary_shiftZero θ) (isUnitary_wordOp _) near) e.injective
    e.injective

end Apx

/-- One factor in the proof of Fact A.10 (b), phase shifts: the circuit. -/
theorem QOp.apx_turn [Extra] {Q : QCtx} {A : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)]
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {n : Q.par.ι → ℕ} {θ : Q.par.ι → ℚ} {P : ∀ j, A j → Prop} [∀ j, DecidablePred (P j)] (hQ : Q.Ok)
    (hn : PolyU Q.par n) (hθ : Poly Q.par θ) (hA : Q.Reg A) (hP : Poly (Q.on A) fun p => P p.1 p.2.1) :
    QOp Q fun j => (Apx.turn (n (Q.π j)) (θ (Q.π j)) (P j)).op :=
  have staged := stg_twisted (rev := False) (hQ.ext hA) (poly_zeroShiftWord hn hθ)
    (c := fun p => if P p.1 p.2.1 then 1 else 0) (.ite' hP (.const 1) (.const 0))
  ctl (U := fun j a => (Ket.twist (P j a) (zeroShift (n (Q.π j)) (θ (Q.π j)))).submatrix _ _) hQ hA
    ((staged.qop staged.tgt.small).congr fun _ => (mat_twisted ..).trans (twist_congr (by simp))).onAnc

end QL

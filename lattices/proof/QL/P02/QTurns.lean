/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Fourier
public import QLStatement.Base.Routines.Chain
import QL.Quantum.Stages.Rules.Forms
import QL.Num.ZMod.Basic

/-! # Paper 2, Appendix B.1: each controlled rotation and each controlled phase shift is approximated once

The operators of `Turns` are close to the gates up to a global phase. With the phase divided out they are
approximations in the sense of `Apx`, and a circuit differs from the product of these by the product of the phases. -/

public section

namespace QL

open Crypto Matrix Ket Real Staged

/-! ## Phases and sums of errors -/

variable {A B K N : Type}

theorem Ket.ctl_smul [DecidableEq K] (c : ℂ) (U : K → Matrix B A ℂ) : (Ket.ctl fun k => c • U k) = c • Ket.ctl U := by
  ext
  simp [Ket.ctl]

variable [DecidableEq A]

theorem isometry_smul [Fintype B] {z : ℂ} (hz : ‖z‖ = 1) {U : Matrix B A ℂ} (h : Uᴴ * U = 1) :
    (z • U)ᴴ * (z • U) = 1 := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, Complex.star_def, Complex.conj_mul', hz]
  simp

theorem prodRev_smul [Fintype A] {r : ℕ} (c : Fin r → ℂ) (U : Fin r → Matrix A A ℂ) :
    prodRev (fun l => c l • U l) = (∏ l, c l) • prodRev U := by
  induction r with
  | zero => simp
  | succ r ih => rw [prodRev_succ, prodRev_succ, ih, Fin.prod_univ_succ, smul_mul_smul_comm, mul_comm]

/-- The operator `U` without the phase `z`, as an approximation of `U₀`. -/
theorem Approximates.good [Fintype A] [Fintype N] [DecidableEq N] [Zero N] {U : Matrix (A × N) (A × N) ℂ}
    {U₀ : Matrix A A ℂ} {z : ℂ} {δ : ℝ} (hz : ‖z‖ = 1) (h : Approximates U (z • U₀) δ) (unitary : IsUnitary U₀)
    (pos : 0 ≤ δ) : (Apx.mk (z⁻¹ • U) U₀).Good δ := by
  have inverse : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have near := (approximates_iff.1 h).2.smul inverse
  rw [inv_smul_smul₀ (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))] at near
  exact ⟨isometry_smul inverse h.1, unitary, pos, near⟩

namespace P02

open ByBits (rotBy)

theorem ctlRot_eq (d : ℕ) : ctlRot d = Ket.ctl fun c : ZMod 2 => if c = 1 then rotBy (2 * π / 2 ^ d) else 1 := by
  ext y x
  by_cases same : y.1 = x.1 <;> simp [ctlRot, Ket.ctl, same]

theorem isUnitary_ctlRot (d : ℕ) : IsUnitary (ctlRot d) := by
  rw [ctlRot_eq]
  refine isUnitary_ctl fun c => ?_
  split
  exacts [ByBits.isUnitary_rotBy _, .one]

theorem isUnitary_ctlShift (d : ℕ) : IsUnitary (ctlShift d) := isUnitary_diagonal fun x => by
  split
  · rw [show -(2 * π * Complex.I / 2 ^ d) = (-(2 * π / 2 ^ d) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · exact norm_one

section
variable [Turns] (e d : ℕ) {j k l : ℕ}

namespace Turns

open Classical in
/-- A bound for the error of the circuit for a rotation. -/
noncomputable def rotError : ℝ := if Exact then 0 else 2⁻¹ ^ e

theorem rotError_nonneg : 0 ≤ rotError e := by
  unfold rotError
  positivity

theorem rotError_le : rotError e ≤ 2⁻¹ ^ e := by
  unfold rotError
  split
  exacts [by positivity, le_rfl]

theorem Exact.rotError_eq (h : Exact) : rotError e = 0 := ite_eq_left h

open Classical in
/-- The global phase of the circuit for a rotation. -/
noncomputable def rotPhase : ℂ := if Exact then 1 else (rot_near e d).choose

theorem Exact.rotPhase_eq (h : Exact) : rotPhase e d = 1 := ite_eq_left h

/-- The global phase of the circuit for a phase shift. -/
@[expose] noncomputable def shiftPhase : ℂ := (shift_near e d).choose

theorem norm_rotPhase : ‖rotPhase e d‖ = 1 := by
  unfold rotPhase
  split
  exacts [norm_one, (rot_near e d).choose_spec.1]

theorem norm_shiftPhase : ‖shiftPhase e d‖ = 1 := (shift_near e d).choose_spec.1

/-- The circuit for a rotation, without its phase. -/
@[expose] noncomputable def rotOp : Apx Two Two Further := ⟨(rotPhase e d)⁻¹ • rot e d, ctlRot d⟩

/-- The circuit for a phase shift, without its phase. -/
@[expose] noncomputable def shiftOp : Apx Two Two Further := ⟨(shiftPhase e d)⁻¹ • shift e d, ctlShift d⟩

theorem rot_eq : rot e d = rotPhase e d • (rotOp e d).op :=
  (smul_inv_smul₀ (norm_ne_zero_iff.1 ((norm_rotPhase e d).trans_ne one_ne_zero)) _).symm

theorem shift_eq : shift e d = shiftPhase e d • (shiftOp e d).op :=
  (smul_inv_smul₀ (norm_ne_zero_iff.1 ((norm_shiftPhase e d).trans_ne one_ne_zero)) _).symm

theorem good_rotOp : (rotOp e d).Good (rotError e) := by
  by_cases exact : Exact
  · rw [rotOp, exact.rotPhase_eq, exact.rotError_eq, inv_one, one_smul, exact]
    exact .exact (isUnitary_ctlRot d)
  · rw [rotOp, rotPhase, rotError, ite_eq_right exact, ite_eq_right exact]
    exact (rot_near e d).choose_spec.2.good (rot_near e d).choose_spec.1 (isUnitary_ctlRot d) (by positivity)

theorem good_shiftOp : (shiftOp e d).Good (2⁻¹ ^ e) :=
  (shift_near e d).choose_spec.2.good (norm_shiftPhase e d) (isUnitary_ctlShift d) (by positivity)

end Turns

open Turns

/-! ## The rotation by a computed angle -/

/-- The bit `b` of the angle and the qubit are set apart. -/
@[expose] def dialSplit (b : Fin j) : ZMod 2 × Bits j ≃ {x : Bits j // x b = 0} × Two where
  toFun x := (⟨Function.update x.2 b 0, Function.update_self ..⟩, x.2 b, x.1)
  invFun p := (p.2.2, Function.update p.1.1 b p.2.1)
  left_inv x := by simp
  right_inv p := by simp [← p.1.2]

/-- The rotation that the bit `b` of the angle controls. -/
@[expose] noncomputable def dialOp (b : Fin j) : Apx (ZMod 2 × Bits j) (ZMod 2 × Bits j) Further :=
  (Apx.ctl fun _ => rotOp e (j - b)).conj (dialSplit b)

/-- The bits `κ` are added to those of the angle. -/
@[expose] noncomputable def dialAdd (κ : Bits j) : Apx (ZMod 2 × Bits j) (ZMod 2 × Bits j) Further :=
  .exact (funMatrix fun x => (x.1, x.2 + κ))

/-- The rotation by `2π κ / 2^j`. -/
@[expose] noncomputable def turnOp (κ : Bits j) : Apx (ZMod 2) (ZMod 2) (Dial j) :=
  ((dialAdd κ).mul ((Apx.prod (dialOp e)).mul (dialAdd κ))).inside (rotBy (2 * π * (κ.val / 2 ^ j)))

variable (j) in
/-- Its phase does not depend on the angle. -/
@[expose] noncomputable def turnPhase : ℂ := ∏ b : Fin j, rotPhase e (j - b)

theorem norm_turnPhase : ‖turnPhase e j‖ = 1 := by simp [turnPhase, norm_rotPhase]

theorem mat_turnBy (κ : Bits j) : (turnBy e κ).mat = turnPhase e j • (turnOp e κ).op := by
  let E := (Equiv.prodAssoc (ZMod 2) (Bits j) Further).symm
  have add : funMatrix (fun x : ZMod 2 × Dial j => (x.1, x.2.1 + κ, x.2.2)) = (dialAdd κ).op.submatrix E E := by
    ext
    simp [dialAdd, Apx.exact, funMatrix_apply, one_apply, Prod.ext_iff, ← ite_and, and_comm, and_assoc, E]
  have gate (b : Fin j) : (Ket.ctl fun _ : Bits j => Turns.rot e (j - b)).submatrix
      (fun x : ZMod 2 × Dial j => (Function.update x.2.1 b 0, (x.2.1 b, x.1), x.2.2))
      (fun x => (Function.update x.2.1 b 0, (x.2.1 b, x.1), x.2.2)) =
      rotPhase e (j - b) • (dialOp e b).op.submatrix E E := by
    rw [rot_eq, Ket.ctl_smul]
    ext
    simp [dialOp, Apx.conj, Apx.ctl, Ket.ctl, dialSplit, Subtype.ext_iff, E]
  simp only [turnBy, mat_seq, mat_writes, mat_map, mat_rounds, mat_through, mat_onSnd, mat_step, add, gate,
    prodRev_smul, ← prodRev_submatrix, Matrix.smul_mul, Matrix.mul_smul, submatrix_mul_equiv]
  rw [Matrix.mul_assoc]
  rfl

private theorem ideal_dialOp (b : Fin j) : (dialOp e b).ideal =
    (Ket.ctl fun x : Bits j => rotBy (2 * π * ByBits.step j b (x b))).submatrix (Equiv.prodComm ..)
      (Equiv.prodComm ..) := by
  have angle : 2 * π / 2 ^ (j - b) = 2 * π * (2 ^ b.1 / 2 ^ j) := by
    rw [pow_sub₀ _ two_ne_zero b.2.le]
    field_simp
  have same (x y : Bits j) : x = y ↔ Function.update x b 0 = Function.update y b 0 ∧ x b = y b := by
    simp only [funext_iff, Function.update_apply]
    grind
  ext ⟨t, y⟩ ⟨s, x⟩
  by_cases one : y b = 1 <;>
    simp [dialOp, rotOp, ctlRot_eq, Apx.conj, Apx.ctl, Ket.ctl, dialSplit, Subtype.ext_iff, same y x, ← ite_and,
      ByBits.step, angle, one, ByBits.rotBy_zero]

theorem good_turnOp (κ : Bits j) : (turnOp e κ).Good (j * rotError e) := by
  have add : (dialAdd κ).Good 0 :=
    .exact (funMatrix_isometry (Function.injective_id.prodMap (add_left_injective κ)))
  have gates := Apx.Good.prod (X := dialOp (j := j) e) fun b =>
    (Apx.Good.ctl (rotError_nonneg e) fun _ => good_rotOp e (j - b)).conj _
  refine ((add.mul (gates.mul add)).mono (by simp)).inside (ByBits.isUnitary_rotBy _) fun φ => ?_
  simp only [Apx.mul, Apx.prod, ideal_dialOp, ← prodRev_submatrix, prodRev_ctl, ByBits.prodRev_rotBy, ← Finset.mul_sum,
    ← Rat.cast_sum, ByBits.sum_step, dialAdd, Apx.exact, ← mulVec_mulVec]
  have moved (ψ) (y : Bits j) : funMatrix (fun x : ZMod 2 × Bits j => (x.1, x.2 + κ)) *ᵥ tensorOfTwo ψ (ket y) =
      tensorOfTwo ψ (ket (y + κ)) := by rw [tensorOfTwo_ket, tensorOfTwo_ket, mulVec_mulVec, funMatrix_mul]
  have turned (U : Bits j → Matrix (ZMod 2) (ZMod 2) ℂ) : (Ket.ctl U).submatrix (Equiv.prodComm ..)
      (Equiv.prodComm ..) *ᵥ tensorOfTwo φ (ket κ) = tensorOfTwo (U κ *ᵥ φ) (ket κ) := by
    have swapped (ψ : ZMod 2 → ℂ) : tensorOfTwo ψ (ket κ) = tensorOfTwo (ket κ) ψ ∘ Equiv.prodComm .. :=
      funext fun _ => mul_comm ..
    rw [swapped, swapped, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      ctl_mulVec_tensorOfTwo_ket]
  rw [moved, zero_add, turned, moved, Bits.add_eq_zero.2 rfl]
  push_cast
  rfl

/-! ## The Fourier transform -/

/-- The digits `b` and `a` of the coordinate `i` are set apart. -/
@[expose] def digitSplit {a b : Fin l} (ne : b ≠ a) (i : Fin k) :
    (Fin l → Fin k → ZMod 2) ≃ {x : Fin l → Fin k → ZMod 2 // x a i = 0 ∧ x b i = 0} × Two where
  toFun x := (⟨fun c j => if j = i ∧ (c = a ∨ c = b) then 0 else x c j, by simp⟩, x b i, x a i)
  invFun p c j := if j = i ∧ c = a then p.2.2 else if j = i ∧ c = b then p.2.1 else p.1.1 c j
  left_inv x := by
    ext c j
    dsimp only
    grind
  right_inv p := by
    obtain ⟨⟨x, top, low⟩, u, v⟩ := p
    refine Prod.ext (Subtype.ext (funext₂ fun c j => ?_)) (by simp [ne])
    dsimp only
    grind

omit [Turns] in
theorem castLE_ne {a : Fin l} (b : Fin a) : b.castLE a.2.le ≠ a := Fin.ne_of_val_ne b.2.ne

/-- The phase shifts of the digit `a` of the coordinate `i`. -/
@[expose]
noncomputable def digitOp (a : Fin l) (i : Fin k) : Apx (Fin l → Fin k → ZMod 2) (Fin l → Fin k → ZMod 2) Further :=
  .prod fun b : Fin a => (Apx.ctl fun _ => shiftOp e (a + 1 - b)).conj (digitSplit (castLE_ne b) i)

variable (l k) in
/-- The Fourier transform over `ℤ_R^k`. -/
@[expose] noncomputable def fourierOp : Apx (Coset k l) (Coset k l) Further := ByBits.fourierOf (digitOp e)

private theorem mat_shiftDigit (a : Fin l) (i : Fin k) :
    (shiftDigit e a i).mat = (∏ b : Fin a, shiftPhase e (a + 1 - b)) • (digitOp e a i).op := by
  simp only [shiftDigit, mat_rounds, mat_through, mat_onSnd, mat_step, digitOp, Apx.prod, ← prodRev_smul]
  refine congrArg prodRev (funext fun b => ?_)
  rw [shift_eq, Ket.ctl_smul]
  ext
  simp [Apx.conj, Apx.ctl, Ket.ctl, digitSplit, Subtype.ext_iff]

theorem mat_fourierBy :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (ByBits.fourierBy (shiftDigit e)).mat = z • (fourierOp e k l).op := by
  refine ⟨∏ s : Fin l, ∏ _t : Fin (Enumeration.card (Fin k)), ∏ b : Fin s.rev, shiftPhase e (s.rev + 1 - b),
    by simp [norm_shiftPhase], ?_⟩
  rw [ByBits.mat_fourierBy (T := fun a i => ⟨_, (digitOp e a i).ideal⟩) (mat_shiftDigit e)]
  simp only [fourierOp, ByBits.fourierOf, ByBits.fourierRound, Apx.conj, Apx.mul, Apx.prod, prodRev_smul,
    Matrix.smul_mul, Matrix.mul_smul, submatrix_smul, Pi.smul_apply]

theorem ideal_fourierOp : (fourierOp e k l).ideal = fourierMatrix (2 ^ l) (Fin k) := by
  refine ByBits.ideal_fourierOf fun a i => ?_
  have one (b : Fin a) : ((Apx.ctl fun _ => shiftOp e (a + 1 - b)).conj (digitSplit (castLE_ne b) i)).ideal =
      diagonal fun x => Complex.exp (2 * π * .I *
        (-((x a i).val * ((x (b.castLE a.2.le) i).val * 2 ^ b.1) : ℕ) / 2 ^ (a + 1 : ℕ))) := by
    have angle : -(2 * π * Complex.I / 2 ^ (a + 1 - b : ℕ)) = 2 * π * .I * (-(2 ^ b.1 : ℕ) / 2 ^ (a + 1 : ℕ)) := by
      rw [pow_sub₀ _ two_ne_zero (by omega)]
      push_cast
      field_simp
    have idle {X : Type} [DecidableEq X] (u : Two → ℂ) :
        (Ket.ctl fun _ : X => diagonal u) = diagonal fun p => u p.2 := by
      ext
      simp [Ket.ctl, diagonal_apply, Prod.ext_iff (α := X), ite_and]
    refine (congrArg (submatrix · _ _) (idle _)).trans ((submatrix_diagonal_equiv ..).trans
      (congrArg diagonal (funext fun x => ?_)))
    obtain high | high := ZMod.two_cases (x a i) <;> obtain low | low := ZMod.two_cases (x (b.castLE a.2.le) i) <;>
      simp [digitSplit, high, low, angle, ZMod.val_one]
  simp only [digitOp, Apx.prod, one, prodRev_diagonal, ← Complex.exp_sum, ← Finset.mul_sum]
  refine congrArg diagonal (funext fun x => ?_)
  have lower : Bits.val (fun b => x b i) % 2 ^ a.1 = ∑ b : Fin a, (x (b.castLE a.2.le) i).val * 2 ^ b.1 := by
    rw [← Bits.val_ofNat, Bits.val]
    exact Finset.sum_congr rfl fun b _ => by rw [Bits.val_ofNat_apply, Bits.val_apply (fun b => x b i)]; rfl
  rw [lower, Finset.mul_sum _ _ (x a i).val, Nat.cast_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem good_fourierOp : (fourierOp e k l).Good (k * l.choose 2 * 2⁻¹ ^ e) := by
  have digit (a : Fin l) (i : Fin k) : (digitOp e a i).Good (a * 2⁻¹ ^ e) :=
    .prod fun b => (Apx.Good.ctl (by positivity) fun _ => good_shiftOp e _).conj _
  have pairs : ∑ a : Fin l, (a : ℕ) = l.choose 2 := by
    rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]
  refine (ByBits.good_fourierOf digit).mono (le_of_eq ?_)
  simp [← pairs, Finset.sum_mul, mul_assoc]

/-! ## The circuits are uniform -/

/-- Uniform circuits apply the operators. -/
class Turns.Uniform [Phase] [Extra] : Prop where
  spare : PolyU.Constant Turns.spare
  rot {Q : QCtx} {e d : Q.par.ι → ℕ} : Q.Ok → PolyU Q.par e → PolyU Q.par d →
    QStg Q False ⊤ ⊤ fun j => .step (Turns.rot (e (Q.π j)) (d (Q.π j)))
  shift {Q : QCtx} {e d : Q.par.ι → ℕ} : Q.Ok → PolyU Q.par e → PolyU Q.par d →
    QStg Q True ⊤ ⊤ fun j => .step (Turns.shift (e (Q.π j)) (d (Q.π j)))

variable [Phase] [Extra] [Turns.Uniform] {Q : QCtx} (hQ : Q.Ok) {e j k l : Q.par.ι → ℕ}
include hQ

theorem reg_further : Q.Reg fun _ => Further := .bits (hQ.pbd Uniform.spare.bd)

omit hQ in
theorem poly_further_zero {Γ : Ctx} : Poly Γ fun _ => (0 : Further) := .pi_zero (.fin Uniform.spare) (.const 0)

theorem reg_dial (hj : PolyU Q.par j) : Q.Reg fun i => Dial (j (Q.π i)) :=
  (QCtx.Reg.bits (hQ.pbd hj.bd)).prod (reg_further hQ)

variable (he : PolyU Q.par e)
include he

theorem stg_turnBy (hj : PolyU Q.par j) {κ : ∀ i, Bits (j (Q.π i))} (hκ : Poly Q.all κ) :
    QStg Q False ⊤ ⊤ fun i => turnBy (e (Q.π i)) (κ i) := by
  have dial := reg_dial hQ hj
  have add : QStg Q False ⊤ ⊤ fun i => .map fun x : ZMod 2 × Dial (j (Q.π i)) => (x.1, x.2.1 + κ i, x.2.2) :=
    .involution hQ (by staged)
      (by poly) fun i x => by simp only [add_assoc, Bits.add_eq_zero.2 rfl, add_zero]
  let R := Q.round j
  let b (p : R.all.ι) : Fin (j (Q.π p.1)) := ⟨p.2.1.n, p.2.2⟩
  have hb : Poly R.all b := (PolyU.toPoly .var).fin_mk
  have rest : R.Occ (fun p => Bits (j (Q.π p.1))) fun p x => x (b p) = 0 := by staged
  have gate := Uniform.rot (Q := R) (d := fun p => j p.1 - p.2.1.n) (hQ.round j) he.weaken (hj.weaken.un_sub .var)
  let back (p : R.all.ι) (x : Bits (j (Q.π p.1)) × Two × Further) : ZMod 2 × Dial (j (Q.π p.1)) :=
    (x.2.1.2, Function.update x.1 (b p) x.2.1.1, x.2.2)
  refine .seq (.writesCopy add Poly.var.snd.fst)
    (.seq (.rounds hQ hj add.src (.through ?_ (gate.second rest))) add)
  refine .map (hQ.round j) (by staged) (rest.prod gate.src) back
    (by poly) (by poly) (fun _ _ _ => by simp [back, b]) (fun _ _ _ => by simp [b]) ?_
  rintro - p x ⟨blank, -⟩
  refine ⟨back p x, trivial, fun y => ⟨?_, ?_⟩⟩
  · rintro rfl
    simp [back, b]
  · rintro rfl
    simp [back, b, ← blank]

theorem stg_fourier (hk : PolyU Q.par k) (hl : PolyU Q.par l) : QStg Q True ⊤ ⊤ fun i =>
    ByBits.fourierBy (shiftDigit (k := k (Q.π i)) (l := l (Q.π i)) (e (Q.π i))) := by
  refine ByBits.stg_fourierBy hQ hl (.fin hk) (reg_further hQ) ?_
  let P := Q.extPar (fun i => Fin (l i) × Fin (k i)) ⊤
  have hP : P.Ok := hQ.extPar ..
  have high : PolyU P.par fun p => (p.2.1.1 : ℕ) := Poly.var.fst.un_fin_val hl.bd.weaken
  let R := P.round fun p => (p.2.1.1 : ℕ)
  have hR : R.Ok := hP.round _
  have further := reg_further hQ
  have gate := Uniform.shift (Q := R) (d := fun p => p.1.2.1.1 + 1 - p.2.1.n) hR he.weaken⁺
    (high.weaken.un_succ.un_sub .var)
  refine .rounds hP high (by staged) ?_
  let a (p : R.par.ι) : Fin (l p.1.1) := p.1.2.1.1
  let b (p : R.par.ι) : Fin (l p.1.1) := (⟨p.2.1.n, p.2.2⟩ : Fin (a p)).castLE (a p).2.le
  let i (p : R.par.ι) : Fin (k p.1.1) := p.1.2.1.2
  have place : Poly R.par fun p => p.1.2.1 := Poly.weaken .var
  have ha : Poly R.all fun p => a (R.π p) := hR.poly place.fst
  have hb : Poly R.all fun p => b (R.π p) := (PolyU.toPoly .var).fin_mk
  have hi : Poly R.all fun p => i (R.π p) := hR.poly place.snd
  have columns : PolyU R.all fun p => k (R.π p).1.1 := hR.poly hk.weaken⁺
  have ne (p : R.all.ι) : b (R.π p) ≠ a (R.π p) := castLE_ne _
  have rest : R.Occ (fun p => Fin (l (R.π p).1.1) → Fin (k (R.π p).1.1) → ZMod 2) fun p x =>
      x (a (R.π p)) (i (R.π p)) = 0 ∧ x (b (R.π p)) (i (R.π p)) = 0 := by staged
  let back (p : R.all.ι) (x : (Fin (l (R.π p).1.1) → Fin (k (R.π p).1.1) → ZMod 2) × Two × Further) :=
    (fun c j => if j = i (R.π p) ∧ c = a (R.π p) then x.2.1.2 else
      if j = i (R.π p) ∧ c = b (R.π p) then x.2.1.1 else x.1 c j, x.2.2)
  refine .through (.map hR (by staged) (rest.prod gate.src) back (by poly)
    (by poly [back]) (fun p x _ => Prod.ext ((digitSplit (ne p) _).left_inv x.1) rfl)
    (fun p x _ => ⟨(digitSplit (ne p) _ x.1).1.2, trivial⟩) ?_) (gate.second rest)
  rintro - p x ⟨blank, -⟩
  have there := (digitSplit (ne p) (i (R.π p))).right_inv (⟨x.1, blank⟩, x.2.1)
  refine ⟨back p x, trivial, fun y => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact Prod.ext ((digitSplit (ne p) _).left_inv y.1).symm rfl
  · rintro rfl
    exact Prod.ext (congrArg (·.1.1) there) (Prod.ext (congrArg (·.2) there) rfl)

end

/-! ## Circuits over the gates of the machine -/

theorem ideal_rotation (e d : ℕ) :
    (Apx.rotation (e + 1) (1 / 2 ^ d) fun c : ZMod 2 => c = 1).ideal = (1 : ℂ) • ctlRot d := by
  simp [ctlRot_eq, Apx.rotation, Apx.aim, div_eq_mul_inv]

theorem ideal_turn (e d : ℕ) :
    (Apx.turn (e + 1) (1 / 2 ^ d) fun x : Two => x = (1, 1)).adj.ideal = (1 : ℂ) • ctlShift d := by
  rw [one_smul, Apx.adj, Apx.turn, diagonal_conjTranspose]
  refine congrArg diagonal (funext fun x => ?_)
  by_cases both : x = (1, 1) <;> simp [both, ← Complex.exp_conj, div_eq_mul_inv, map_ofNat]

/-- Both gates are made of `U X U⁻¹ X`, with a controlled NOT gate `X` and a word `U` in H and T; for the phase shift
this acts on one further qubit. -/
@[expose, reducible] noncomputable def Turns.machine : Turns where
  spare := 1
  rot e d := (Apx.rotation (e + 1) (1 / 2 ^ d) fun c : ZMod 2 => c = 1).op
  shift e d := (Apx.turn (e + 1) (1 / 2 ^ d) fun x : Two => x = (1, 1)).adj.op
  rot_near e d := ⟨1, norm_one, by
    exact ideal_rotation e d ▸ ((Apx.good_rotation ..).mono (le_of_eq (by ring))).approximates⟩
  shift_near e d := ⟨1, norm_one, by
    exact ideal_turn e d ▸ ((Apx.good_turn ..).adj.mono (le_of_eq (by ring))).approximates⟩

attribute [local instance] Turns.machine in
instance Turns.uniform_machine : Turns.Uniform where
  spare := .un_const 1
  rot {Q e d} hQ he hd := by
    have bit : Q.Reg fun _ => ZMod 2 := .zmod (.const 2)
    have angle : Poly Q.par fun i => (1 / 2 ^ d i : ℚ) := (Poly.const 1).rat_div ((Poly.const 2).rat_pow hd)
    have staged := ByBits.stg_twisted (rev := False) (hQ.ext bit) (ByBits.poly_halfRotationWord he.un_succ angle) .var
    have factor : QOp (Q.reg fun _ => ZMod 2) fun p =>
        twist (p.2.1 = 1) (ByBits.halfRotation (e (Q.π p.1) + 1) (1 / 2 ^ d (Q.π p.1))) :=
      (staged.qop staged.tgt.small).congr fun _ => ByBits.mat_twisted ..
    exact .step ((QOp.ctl (U := fun j c => twist (c = 1) (ByBits.halfRotation (e (Q.π j) + 1) (1 / 2 ^ d (Q.π j))))
      hQ bit factor).kronecker_one (ByBits.reg_anc Q))
  shift {Q e d} hQ he hd := by
    have bit : Q.Reg fun _ => ZMod 2 := .zmod (.const 2)
    have angle : Poly Q.par fun i => (1 / 2 ^ d i : ℚ) := (Poly.const 1).rat_div ((Poly.const 2).rat_pow hd)
    have turn := QOp.apx_turn (P := fun _ (x : Two) => x = (1, 1)) hQ he.un_succ angle (bit.prod bit)
      (Poly.var.eq (.const (1, 1)))
    have staged := QStg.unitary (rev := True) turn fun _ => mul_eq_one_comm.1 (Apx.good_turn ..).op
    exact staged.adj.congr fun _ => congrArg Staged.step rfl

end P02

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Gate
import QL.Quantum.GateSets.Solovay.Euler
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Niven

/-! # The Hadamard, T and controlled-NOT gates are universal

A word in H and T rotates a qubit by an irrational angle, so that H and T give all phase shifts in the limit; phase
shifts and controlled-NOT gates give all diagonal operators, Hadamard gates turn them into rotations in coordinate
planes, and these generate the unitary group. -/

namespace QL.Gates

open Crypto hiding Op
open Quantum Matrix Ket Complex OneQubit

/-! ## Diagonal operators and rotations in coordinate planes generate the unitary group -/

section Givens

variable {N : Type} [DecidableEq N] {a b c : N}

/-- The diagonal operator with the phases `f`. -/
noncomputable def phases (f : N → ℝ) : Matrix N N ℂ := diagonal fun x => exp (f x * I)

/-- `exp (i θ X)` in the plane of `|a⟩` and `|b⟩`. -/
noncomputable def plane (a b : N) (θ : ℝ) : Matrix N N ℂ :=
  1 + (Real.cos θ - 1 : ℝ) • (single a a 1 + single b b 1) + (I * Real.sin θ) • (single a b 1 + single b a 1)

theorem plane_comm (θ : ℝ) : plane a b θ = plane b a θ := by simp only [plane, add_comm]

theorem phases_zero : phases (0 : N → ℝ) = 1 := by simp [phases]

theorem exp_neg_arg_mul (z : ℂ) : exp ((-z.arg : ℝ) * I) * z = ‖z‖ := by
  nth_rw 2 [← norm_mul_exp_arg_mul_I z]
  rw [mul_left_comm, ← exp_add]
  simp

variable [Fintype N] {M : Submonoid (Matrix N N ℂ)} {s : Finset N} {U V : Matrix N N ℂ}

theorem phases_add (f g : N → ℝ) : phases (f + g) = phases f * phases g := by
  simp [phases, diagonal_mul_diagonal, add_mul, exp_add]

theorem phases_add_mem {f g : N → ℝ} (hf : phases f ∈ M) (hg : phases g ∈ M) : phases (f + g) ∈ M :=
  phases_add f g ▸ M.mul_mem hf hg

theorem phases_sum_mem {J : Type} (t : Finset J) {g : J → N → ℝ} (h : ∀ j, phases (g j) ∈ M) :
    phases (∑ j ∈ t, g j) ∈ M :=
  Finset.sum_induction _ (phases · ∈ M) (fun _ _ => phases_add_mem) (by simp [phases_zero]) fun j _ => h j

theorem phases_mulVec (f : N → ℝ) (v : N → ℂ) (x : N) : (phases f *ᵥ v) x = exp (f x * I) * v x := mulVec_diagonal ..

theorem plane_mulVec (h : a ≠ b) (θ : ℝ) (v : N → ℂ) (x : N) : (plane a b θ *ᵥ v) x =
    if x = a then Real.cos θ * v a + I * Real.sin θ * v b else
      if x = b then Real.cos θ * v b + I * Real.sin θ * v a else v x := by
  simp only [plane, add_mulVec, smul_mulVec, one_mulVec, single_mulVec, Pi.add_apply, Pi.smul_apply,
    Function.update_apply]
  split_ifs <;> simp_all <;> ring

/-- The operator acts on the coordinates `s` only. -/
structure Local (U : Matrix N N ℂ) (s : Finset N) : Prop where
  keeps : ∀ v, ∀ x ∉ s, (U *ᵥ v) x = v x
  fixes : ∀ j ∉ s, U *ᵥ ket j = ket j

theorem Local.mul (hU : Local U s) (hV : Local V s) : Local (U * V) s where
  keeps v x hx := by rw [← mulVec_mulVec, hU.keeps _ x hx, hV.keeps v x hx]
  fixes j hj := by rw [← mulVec_mulVec, hV.fixes j hj, hU.fixes j hj]

theorem local_phases {f : N → ℝ} (h : ∀ x ∉ s, f x = 0) : Local (phases f) s where
  keeps v x hx := by simp [phases_mulVec, h x hx]
  fixes j hj := funext fun x => by by_cases e : x = j <;> simp [phases_mulVec, e, h j hj]

theorem local_plane (ne : a ≠ b) (θ : ℝ) : Local (plane a b θ) {a, b} where
  keeps v x hx := by simp_all [plane_mulVec ne]
  fixes j hj := by
    funext x
    rw [plane_mulVec ne]
    split_ifs <;> simp_all [eq_comm]

variable (hd : ∀ f, phases f ∈ M) (hp : ∀ a b, a ≠ b → ∀ θ, plane a b θ ∈ M)
include hd

/-- Rotations in two planes with a common coordinate give the rotations in the third plane. -/
theorem plane_trans (h : a ≠ b → ∀ θ, plane a b θ ∈ M) (h' : b ≠ c → ∀ θ, plane b c θ ∈ M) (ac : a ≠ c) (θ : ℝ) :
    plane a c θ ∈ M := by
  obtain rfl | ab := eq_or_ne a b
  · exact h' ac θ
  obtain rfl | bc := eq_or_ne b c
  · exact h ab θ
  have quarter : exp (-(Real.pi / 2 * I)) = -I := by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
  have conj : plane a c θ = phases (Pi.single c (-(Real.pi / 2))) * plane b c (Real.pi / 2) * plane a b θ *
      plane b c (-(Real.pi / 2)) * phases (Pi.single c (Real.pi / 2)) := by
    refine ext_iff_mulVec.2 fun v => funext fun x => ?_
    clear h h'
    have ⟨ba, cb, ca⟩ : b ≠ a ∧ c ≠ b ∧ c ≠ a := ⟨ab.symm, bc.symm, ac.symm⟩
    by_cases xa : x = a; swap; by_cases xb : x = b; swap; by_cases xc : x = c
    all_goals simp [← mulVec_mulVec, phases_mulVec, plane_mulVec, *] <;> grind [I_mul_I]
  rw [conj]
  exact M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem (hd _) (h' bc _)) (h ab θ)) (h' bc _)) (hd _)

include hp

/-- The coordinate `b` of a vector is rotated into the coordinate `a`. -/
theorem exists_clear (ne : a ≠ b) (v : N → ℂ) : ∃ g ∈ M, Local g {a, b} ∧ (g *ᵥ v) b = 0 := by
  let D := phases (Pi.single a (-(v a).arg) + Pi.single b (Real.pi / 2 - (v b).arg))
  let z : ℂ := ⟨‖v a‖, ‖v b‖⟩
  have at_a : (D *ᵥ v) a = ‖v a‖ := by simpa [D, phases_mulVec, ne] using exp_neg_arg_mul (v a)
  have at_b : (D *ᵥ v) b = I * ‖v b‖ := by
    rw [← exp_neg_arg_mul, ← mul_assoc, ← exp_pi_div_two_mul_I, ← exp_add]
    simp [D, phases_mulVec, ne.symm, sub_eq_add_neg, add_mul]
  have cos : (‖v a‖ : ℂ) = ‖z‖ * Real.cos z.arg := mod_cast (norm_mul_cos_arg z).symm
  have sin : (‖v b‖ : ℂ) = ‖z‖ * Real.sin z.arg := mod_cast (norm_mul_sin_arg z).symm
  refine ⟨plane a b (-z.arg) * D, M.mul_mem (hp a b ne _) (hd _),
    (local_plane ne _).mul (local_phases (by simp +contextual)), ?_⟩
  rw [← mulVec_mulVec, plane_mulVec ne, ite_eq_right ne.symm, ite_eq_left rfl, at_a, at_b, cos, sin, Real.cos_neg,
    Real.sin_neg]
  push_cast
  ring

/-- A vector with the coordinates `t` and `a` is turned into a nonnegative multiple of `|a⟩`. -/
theorem exists_column (ha : a ∈ s) (t : Finset N) (ht : t ⊆ s) (v : N → ℂ) (hv : ∀ x ≠ a, x ∉ t → v x = 0) :
    ∃ g ∈ M, (∀ j ∉ s, g *ᵥ ket j = ket j) ∧ ∃ r : ℝ, 0 ≤ r ∧ g *ᵥ v = (r : ℂ) • ket a := by
  induction t using Finset.induction_on generalizing v with
  | empty =>
    have outside : ∀ x ∉ s, Pi.single (M := fun _ => ℝ) a (-(v a).arg) x = 0 :=
      fun x hx => Pi.single_eq_of_ne (ne_of_mem_of_not_mem ha hx).symm _
    refine ⟨_, hd _, (local_phases outside).fixes, ‖v a‖, norm_nonneg _, funext fun x => ?_⟩
    by_cases e : x = a
    · simpa [phases_mulVec, e] using exp_neg_arg_mul (v a)
    · simp [phases_mulVec, e, hv x e]
  | insert b t hb ih =>
    obtain ⟨mem, sub⟩ := Finset.insert_subset_iff.1 ht
    obtain rfl | ne := eq_or_ne a b
    · exact ih sub v fun x hx h => hv x hx (by simp [hx, h])
    obtain ⟨g, hg, near, clear⟩ := exists_clear hd hp ne v
    have support (x) (hx : x ≠ a) (h : x ∉ t) : (g *ᵥ v) x = 0 := by
      obtain rfl | xb := eq_or_ne x b
      · exact clear
      · rw [near.keeps v x (by simp [hx, xb]), hv x hx (by simp [xb, h])]
    obtain ⟨g', hg', fixes, r, hr, column⟩ := ih sub (g *ᵥ v) support
    refine ⟨g' * g, M.mul_mem hg' hg, fun j hj => ?_, r, hr, by rw [← mulVec_mulVec, column]⟩
    rw [← mulVec_mulVec, near.fixes j (by grind), fixes j hj]

/-- The columns of a unitary operator are cleared one after the other. -/
theorem mem_of_isUnitary (un : ∀ V ∈ M, IsUnitary V) (adj : ∀ V ∈ M, Vᴴ ∈ M) (hU : IsUnitary U) : U ∈ M := by
  suffices ∀ (s : Finset N) U, IsUnitary U → (∀ j ∉ s, U *ᵥ ket j = ket j) → U ∈ M from this .univ U hU (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U _ fixes
    have one : U = 1 := ext_of_mulVec_single fun j => by rw [fixes j (by simp), one_mulVec]
    exact one ▸ M.one_mem
  | insert a s _ ih =>
    intro U hU fixes
    have support (x) (hx : x ≠ a) (h : x ∉ insert a s) : (U *ᵥ ket a) x = 0 := by
      simpa [fixes x h, braket, hx] using (braket_unitary hU (ket x) (ket a)).trans (braket_ket ..)
    obtain ⟨g, hg, fixes', r, hr, column⟩ := exists_column hd hp (Finset.mem_insert_self a s) _ le_rfl _ support
    have unitary : IsUnitary (g * U) := (un g hg).mul hU
    have sq_eq : r ^ 2 = 1 ^ 2 := by
      have norm : nsq ((g * U) *ᵥ ket a) = 1 := by rw [nsq_mulVec_of_isometry _ unitary, nsq_ket]
      rw [← mulVec_mulVec, column, nsq_smul] at norm
      simpa using norm
    have fixed (j) (hj : j ∉ s) : (g * U) *ᵥ ket j = ket j := by
      rw [← mulVec_mulVec]
      obtain rfl | ne := eq_or_ne j a
      · rw [column, (sq_eq_sq₀ hr zero_le_one).1 sq_eq, ofReal_one, one_smul]
      · rw [fixes j (by simp [*]), fixes' j (by simp [*])]
    have cancel : gᴴ * (g * U) = U := by rw [← Matrix.mul_assoc, un g hg, Matrix.one_mul]
    exact cancel ▸ M.mul_mem (adj g hg) (ih _ unitary fixed)

end Givens

/-! ## One qubit -/

/-- A closed monoid of operators that is stable under adjoints and under scalars of modulus one. -/
structure Full {N : Type} [Fintype N] [DecidableEq N] (M : Submonoid (Matrix N N ℂ)) : Prop where
  closed : IsClosed (M : Set (Matrix N N ℂ))
  adj : ∀ V ∈ M, Vᴴ ∈ M
  smul : ∀ c : ℂ, ‖c‖ = 1 → ∀ V ∈ M, c • V ∈ M

/-- Twice the cosine of a rational multiple of `π` is an algebraic integer, but `(2 cos (2 angle) + 1)² = 1/2`. -/
theorem irrational_angle : Irrational (angle / Real.pi) := by
  rintro ⟨q, hq⟩
  have multiple : 2 * angle = (2 * q : ℚ) * Real.pi := by
    push_cast
    rw [hq]
    field_simp
  have integral : IsIntegral ℤ ((2 * Real.cos (2 * angle) + 1) ^ 2) :=
    multiple ▸ ((Real.isIntegral_two_mul_cos_rat_mul_pi _).add isIntegral_one).pow 2
  have half : (2 * Real.cos (2 * angle) + 1) ^ 2 = (1 / 2 : ℚ) := by
    rw [cos_two_mul_angle]
    push_cast
    linear_combination Real.sq_sqrt zero_le_two / 4
  obtain ⟨k, hk⟩ := (IsIntegral.exists_int_iff_exists_rat integral).1 ⟨_, half⟩
  have odd : (2 * k : ℤ) = 1 := by
    rw [half] at hk
    exact_mod_cast (show (2 * k : ℝ) = 1 by rw [← hk]; norm_num)
  omega

section OneQubit

variable {M : Submonoid Op} (hM : Full M)
include hM

/-- The angles of the rotations about one axis in `M` form a closed group, which is dense. -/
theorem turn_mem {x z : ℝ} (unit : x ^ 2 + z ^ 2 = 1) (h : turn (axis x z) angle ∈ M) (t : ℝ) :
    turn (axis x z) t ∈ M := by
  have adj (t) : (turn (axis x z) t)ᴴ = turn (axis x z) (-t) := by
    simp [turn, conjTranspose_axis, -ofReal_cos, -ofReal_sin]
  let S : AddSubgroup ℝ :=
    { carrier := {t | turn (axis x z) t ∈ M}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simpa [turn_add (axis_mul_self unit)] using M.mul_mem ha hb
      neg_mem' := fun ha => by simpa [adj] using hM.adj _ ha }
  have half_turn : turn (axis x z) Real.pi ∈ M := by simpa [turn] using hM.smul (-1) (by simp) 1 M.one_mem
  have le : AddSubgroup.closure {angle, Real.pi} ≤ S :=
    (AddSubgroup.closure_le _).2 (Set.pair_subset h half_turn)
  have dense : Dense (S : Set ℝ) := (dense_addSubgroupClosure_pair_iff.2 irrational_angle).mono le
  have cont : Continuous (turn (axis x z)) := by
    unfold turn
    fun_prop
  exact (hM.closed.preimage cont).closure_subset (dense t)

/-- The word `T H T³ H T` and its conjugate give the rotations about two orthogonal axes, hence `SU(2)`. -/
theorem mem_of_mem_specialUnitaryGroup (hh : had ∈ M) (ht : tee ∈ M) {U : Op}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : U ∈ M := by
  have word : tee * had * tee ^ 3 * had * tee ∈ M :=
    M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem ht hh) (M.pow_mem ht 3)) hh) ht
  have first : ∀ t, turn (axis axisX axisZ) t ∈ M := by
    refine turn_mem hM axisX_sq_add_axisZ_sq ?_
    simpa [word_eq_turn, smul_smul, ← exp_add] using hM.smul (exp (-(5 * Real.pi / 8 * I))) (by simp [norm_exp]) _ word
  have second (t) : turn (axis axisZ (-axisX)) t ∈ M := by
    rw [← conj_axis, ← conj_turn conj_mul_inv]
    exact M.mul_mem (M.mul_mem (M.mul_mem hh (M.pow_mem ht 4)) (first t)) (M.mul_mem (M.pow_mem ht 4) hh)
  obtain ⟨α, β, γ, rfl⟩ := exists_euler axisX_sq_add_axisZ_sq hU
  exact M.mul_mem (M.mul_mem (first α) (second β)) (first γ)

theorem shift_mem (hh : had ∈ M) (ht : tee ∈ M) (θ : ℝ) : phases ![0, θ] ∈ M := by
  have special : phases ![-(θ / 2), θ / 2] ∈ specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨mem_unitaryGroup_iff'.2 (isUnitary_diagonal fun _ => norm_exp_ofReal_mul_I _), ?_⟩
    simp [phases, ← exp_add]
  have shift : phases ![0, θ] = exp ((θ / 2 : ℝ) * I) • phases ![-(θ / 2), θ / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phases, ← exp_add, ← add_mul]
  exact shift ▸ hM.smul _ (norm_exp_ofReal_mul_I _) _ (mem_of_mem_specialUnitaryGroup hM hh ht special)

end OneQubit

/-! ## Qubits -/

section Qubits

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Submonoid (Matrix (ι → Bool) (ι → Bool) ℂ)}

/-- The controlled-NOT gate with the control `j` and the target `i`. -/
@[expose] public def cnot (j i : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  funMatrix fun x => Function.update x i (x i ^^ x j)

/-- The qubit `i`, with the basis states `0` and `1`. -/
def bit (i : ι) : Lens (ι → Bool) (Fin 2) where
  get x := finTwoEquiv.symm (x i)
  put x u := Function.update x i (finTwoEquiv u)
  get_put := by simp
  put_get := by simp
  put_put := by simp

/-- An operator on one qubit as an operator on all. -/
noncomputable def onBit (i : ι) : Op →* Matrix (ι → Bool) (ι → Bool) ℂ :=
  ⟨⟨(bit i).lift, (bit i).lift_one⟩, (bit i).lift_mul⟩

theorem onBit_apply (i : ι) (U : Op) (y x : ι → Bool) : onBit i U y x =
    if ∀ j ≠ i, y j = x j then U (finTwoEquiv.symm (y i)) (finTwoEquiv.symm (x i)) else 0 :=
  if_congr (by simp [bit, Function.eq_update_iff]) rfl rfl

theorem Full.comap_onBit (hM : Full M) (i : ι) : Full (M.comap (onBit i)) where
  closed := hM.closed.preimage (continuous_matrix fun y x => by simp only [onBit_apply]; split <;> fun_prop)
  adj V hV := by simpa [onBit] using hM.adj _ hV
  smul c hc V hV := by
    have smul : onBit i (c • V) = c • onBit i V := by
      ext y x
      simp [onBit_apply]
    exact Submonoid.mem_comap.2 (smul ▸ hM.smul c hc _ hV)

/-- The phase shift of the qubit `i`. -/
noncomputable def shiftBy (i : ι) (θ : ℝ) : Matrix (ι → Bool) (ι → Bool) ℂ := phases fun x => if x i then θ else 0

theorem shiftBy_mem (hM : Full M) {i : ι} (hh : (Gate.h i).op ∈ M) (ht : (Gate.t i).op ∈ M) (θ : ℝ) :
    shiftBy i θ ∈ M := by
  have had : onBit i had = (Gate.h i).op := by
    ext y x
    cases hy : y i <;> cases hx : x i <;> simp [onBit_apply, Gate.op, had, hy, hx, finTwoEquiv]
  have shift (θ : ℝ) : onBit i (phases ![0, θ]) = shiftBy i θ := by
    refine (Lens.lift_diagonal ..).trans (congrArg diagonal (funext fun x => ?_))
    cases hx : x i <;> simp [bit, hx, finTwoEquiv]
  have tee : onBit i tee = (Gate.t i).op := by
    rw [show OneQubit.tee = diagonal ![1, Lang.ω₈] by ext i j; fin_cases i <;> fin_cases j <;> simp [OneQubit.tee]]
    refine (Lens.lift_diagonal ..).trans (congrArg diagonal (funext fun x => ?_))
    cases hx : x i <;> simp [bit, hx, finTwoEquiv]
  exact shift θ ▸ shift_mem (hM.comap_onBit i) (Submonoid.mem_comap.2 (had ▸ hh)) (Submonoid.mem_comap.2 (tee ▸ ht)) θ

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by cases a <;> cases b <;> simp [sign]

/-- The character of `(ℤ/2)^ι` that belongs to the set `S`. -/
def character (S : Finset ι) (x : ι → Bool) : ℝ := ∏ j ∈ S, sign (x j)

omit [DecidableEq ι] in
theorem sum_character [DecidableEq (ι → Bool)] (y x : ι → Bool) :
    ∑ S, character S y * character S x = if y = x then 2 ^ Fintype.card ι else 0 := by
  have factor (j) : 1 + sign (y j) * sign (x j) = 2 * if y j = x j then 1 else 0 := by
    cases y j <;> cases x j <;> norm_num [sign]
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  simp only [factor, Finset.prod_mul_distrib, Finset.prod_boole]
  simp [funext_iff]

section
variable (scalar : ∀ θ, phases (fun _ => θ) ∈ M) (shift : ∀ i θ, shiftBy i θ ∈ M)
  (hc : ∀ j i, j ≠ i → cnot j i ∈ M)
include scalar shift hc

/-- Controlled-NOT gates add the bits of `S` to the bit `i`. -/
theorem phases_sign_mul_mem (S : Finset ι) {i : ι} (hi : i ∉ S) (θ : ℝ) :
    phases (fun x => θ * (sign (x i) * character S x)) ∈ M := by
  induction S using Finset.induction_on with
  | empty =>
    have sum : (fun x : ι → Bool => θ * (sign (x i) * character ∅ x)) =
        (fun _ => θ) + fun x => if x i then -2 * θ else 0 := by
      funext x
      cases h : x i <;> simp [h, sign, character]
      ring
    exact sum ▸ phases_add_mem (scalar θ) (shift i _)
  | insert j S hj ih =>
    obtain ⟨ne, hi⟩ := not_or.1 (mt Finset.mem_insert.2 hi)
    let add (x : ι → Bool) := Function.update x i (x i ^^ x j)
    have involutive : add.Involutive := fun x => by simp [add, Ne.symm ne]
    have same (x) : character S (add x) = character S x :=
      Finset.prod_congr rfl fun k hk => by simp [add, ne_of_mem_of_not_mem hk hi]
    have conj : phases (fun x => θ * (sign (x i) * character (insert j S) x)) =
        funMatrix add * phases (fun x => θ * (sign (x i) * character S x)) * funMatrix add := by
      refine ext_iff_mulVec.2 fun v => funext fun x => ?_
      simp only [← mulVec_mulVec, funMatrix_mulVec involutive.leftInverse involutive.rightInverse, phases_mulVec,
        involutive x, same]
      simp [add, character, hj, sign_xor, mul_assoc]
    rw [conj]
    exact M.mul_mem (M.mul_mem (hc j i (Ne.symm ne)) (ih hi)) (hc j i (Ne.symm ne))

theorem phases_character_mem (S : Finset ι) (θ : ℝ) : phases (fun x => θ * character S x) ∈ M := by
  induction S using Finset.induction_on with
  | empty => simpa [character] using scalar θ
  | insert i S hi => simpa [character, hi] using phases_sign_mul_mem scalar shift hc S hi θ

/-- Every function is a combination of characters. -/
theorem phases_mem (f : (ι → Bool) → ℝ) : phases f ∈ M := by
  have expansion : f = ∑ y, ∑ S, fun x => f y / 2 ^ Fintype.card ι * character S y * character S x := by
    funext x
    simp [mul_assoc, ← Finset.mul_sum, sum_character]
  rw [expansion]
  exact phases_sum_mem _ fun y => phases_sum_mem _ fun S => phases_character_mem scalar shift hc S _

end

variable (hd : ∀ f, phases f ∈ M) (hh : ∀ i, (Gate.h i).op ∈ M)
include hd hh

/-- Hadamard gates turn opposite phases on the ends of an edge of the cube into a rotation. -/
theorem plane_edge_mem (y : ι → Bool) (i : ι) (θ : ℝ) :
    plane (Function.update y i false) (Function.update y i true) θ ∈ M := by
  have ne : Function.update y i false ≠ Function.update y i true := fun e => by simpa using congrFun e i
  have half := Crypto.inv_sqrt_two_mul_self
  have conj : plane (Function.update y i false) (Function.update y i true) θ = (Gate.h i).op *
      phases (Pi.single (Function.update y i false) θ - Pi.single (Function.update y i true) θ) * (Gate.h i).op := by
    refine ext_iff_mulVec.2 fun v => funext fun x => ?_
    have ends (u w : Bool) : Function.update x i u = Function.update y i w ↔ u = w ∧ ∀ j ≠ i, x j = y j := by
      simp +contextual [Function.update_eq_iff]
    have at_end (w : Bool) : x = Function.update y i w ↔ x i = w ∧ ∀ j ≠ i, x j = y j := Function.eq_update_iff
    simp only [← mulVec_mulVec, Gate.op_h_mulVec, phases_mulVec, plane_mulVec ne, Function.update_idem,
      Function.update_self, Pi.sub_apply, Pi.single_apply, ends, at_end]
    by_cases h : ∀ j ≠ i, x j = y j
    · have on_edge (u) : Function.update x i u = Function.update y i u := (ends u u).2 ⟨rfl, h⟩
      simp only [on_edge]
      cases x i <;> simp [exp_mul_I, -neg_mul] <;> grind
    · simp only [h]
      conv_lhs => rw [← Function.update_eq_self i x]
      cases x i <;> simp <;> grind
  rw [conj]
  exact M.mul_mem (M.mul_mem (hh i) (hd _)) (hh i)

theorem plane_update_mem {y : ι → Bool} {i : ι} {u : Bool} (h : y ≠ Function.update y i u) (θ : ℝ) :
    plane y (Function.update y i u) θ ∈ M := by
  have edge := plane_edge_mem hd hh y i θ
  have differs : u ≠ y i := fun e => h (Function.update_eq_self_iff.2 e).symm
  have here : Function.update y i (!u) = y := Function.update_eq_self_iff.2 (Bool.not_eq.2 differs)
  cases u
  · rwa [plane_comm, show Function.update y i true = y from here] at edge
  · rwa [show Function.update y i false = y from here] at edge

/-- Two corners of the cube are joined by a path of edges. -/
theorem plane_mem (a b : ι → Bool) : a ≠ b → ∀ θ, plane a b θ ∈ M := by
  suffices ∀ s : Finset ι, a ≠ s.piecewise b a → ∀ θ, plane a (s.piecewise b a) θ ∈ M by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.piecewise_insert]
    exact plane_trans hd ih (plane_update_mem hd hh)

omit hd hh

/-! ## Universality -/

/-- The Hadamard, T and controlled-NOT gates on any qubits, and the scalars of modulus one. -/
inductive Generator : Matrix (ι → Bool) (ι → Bool) ℂ → Prop
  | h (i : ι) : Generator (Gate.h i).op
  | t (i : ι) : Generator (Gate.t i).op
  | cnot {j i : ι} (ne : j ≠ i) : Generator (cnot j i)
  | scalar {c : ℂ} (hc : ‖c‖ = 1) : Generator (c • 1)

/-- The products of generators. -/
noncomputable def products : Submonoid (Matrix (ι → Bool) (ι → Bool) ℂ) := .closure {V | Generator V}

theorem Generator.mem {V : Matrix (ι → Bool) (ι → Bool) ℂ} (h : Generator V) : V ∈ products :=
  Submonoid.subset_closure h

/-- A generator is unitary, and its adjoint is a power of it or a scalar. -/
theorem Generator.unitary {V : Matrix (ι → Bool) (ι → Bool) ℂ} (h : Generator V) : IsUnitary V ∧ Vᴴ ∈ products := by
  have power {V : Matrix (ι → Bool) (ι → Bool) ℂ} (h : Generator V) (hV : IsUnitary V) {n : ℕ}
      (order : V ^ (n + 1) = 1) : IsUnitary V ∧ Vᴴ ∈ products := by
    have adj : Vᴴ = V ^ n := by rw [← Matrix.mul_one Vᴴ, ← order, pow_succ', ← Matrix.mul_assoc, hV, Matrix.one_mul]
    exact ⟨hV, adj ▸ products.pow_mem h.mem n⟩
  cases h with
  | h i => exact ⟨(show (Gate.h i).WF from trivial).isUnitary, (Gate.op_h_conjTranspose i).symm ▸ (Generator.h i).mem⟩
  | t i =>
    refine power (.t i) (show (Gate.t i).WF from trivial).isUnitary (n := 7) ?_
    rw [Gate.op, diagonal_pow, ← diagonal_one]
    refine congrArg diagonal (funext fun x => ?_)
    cases h : x i <;> simp [h, pow_mul _ 4 2]
  | @cnot j i ne =>
    have involutive : Function.Involutive fun x : ι → Bool => Function.update x i (x i ^^ x j) :=
      fun x => by simp [ne]
    exact ⟨funMatrix_isometry involutive.injective,
      (funMatrix_conjTranspose involutive.leftInverse involutive.rightInverse).symm ▸ (Generator.cnot ne).mem⟩
  | @scalar c hc =>
    exact ⟨by simp [IsUnitary, smul_smul, mul_conj', hc], by
      simpa using (Generator.scalar (c := star c) (by simpa)).mem⟩

theorem unitary_of_mem_products : ∀ V ∈ products (ι := ι), IsUnitary V ∧ Vᴴ ∈ products := by
  intro V hV
  induction hV using Submonoid.closure_induction with
  | mem V hV => exact Generator.unitary hV
  | one => simp [IsUnitary]
  | mul V W _ _ hV hW => exact ⟨hV.1.mul hW.1, conjTranspose_mul V W ▸ products.mul_mem hW.2 hV.2⟩

theorem full_limits : Full (products (ι := ι)).topologicalClosure where
  closed := isClosed_closure
  adj V hV := map_mem_closure (f := conjTranspose) (by fun_prop) hV fun W hW => (unitary_of_mem_products W hW).2
  smul c hc V hV := by
    simpa using Submonoid.mul_mem _ (products.le_topologicalClosure (Generator.scalar hc).mem) hV

/-- Every unitary operator is a limit of products of generators. -/
theorem mem_limits {U : Matrix (ι → Bool) (ι → Bool) ℂ} (hU : IsUnitary U) : U ∈ products.topologicalClosure := by
  have generator {V : Matrix (ι → Bool) (ι → Bool) ℂ} (h : Generator V) := products.le_topologicalClosure h.mem
  have unitary : ∀ V ∈ (products (ι := ι)).topologicalClosure, IsUnitary V :=
    closure_minimal (fun V hV => (unitary_of_mem_products V hV).1) (isClosed_eq (by fun_prop) continuous_const)
  have scalars (θ : ℝ) : phases (fun _ => θ) ∈ (products (ι := ι)).topologicalClosure := by
    simpa [phases, smul_one_eq_diagonal] using generator (.scalar (norm_exp_ofReal_mul_I θ))
  have diagonals := phases_mem scalars (fun i => shiftBy_mem full_limits (generator (.h i)) (generator (.t i)))
    fun _ _ ne => generator (.cnot ne)
  exact mem_of_isUnitary diagonals (plane_mem diagonals fun i => generator (.h i)) unitary full_limits.adj hU

/-- The multiples of the elements of `W` by scalars of modulus one. -/
@[expose] public def upToPhase {N : Type} (W : Set (Matrix N N ℂ)) : Set (Matrix N N ℂ) :=
  {V | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ V' ∈ W, V = c • V'}

/-- A monoid with the Hadamard, T and controlled-NOT gates is dense in the unitary group up to a phase. -/
public theorem mem_closure_upToPhase (hh : ∀ i, (Gate.h i).op ∈ M) (ht : ∀ i, (Gate.t i).op ∈ M)
    (hc : ∀ j i, j ≠ i → cnot j i ∈ M) {U : Matrix (ι → Bool) (ι → Bool) ℂ} (hU : IsUnitary U) :
    U ∈ closure (upToPhase M) := by
  have of_mem {V} (h : V ∈ M) : V ∈ upToPhase (M : Set _) := ⟨1, norm_one, V, h, (one_smul ..).symm⟩
  refine closure_mono (fun V hV => ?_) (mem_limits hU)
  induction hV using Submonoid.closure_induction with
  | mem V hV =>
    cases hV with
    | h i => exact of_mem (hh i)
    | t i => exact of_mem (ht i)
    | cnot ne => exact of_mem (hc _ _ ne)
    | scalar hc => exact ⟨_, hc, 1, M.one_mem, rfl⟩
  | one => exact of_mem M.one_mem
  | mul V W _ _ hV hW =>
    obtain ⟨c, hc, V, hV, rfl⟩ := hV
    obtain ⟨d, hd, W, hW, rfl⟩ := hW
    exact ⟨c * d, by rw [norm_mul, hc, hd, one_mul], V * W, M.mul_mem hV hW, smul_mul_smul_comm ..⟩

end Qubits

end QL.Gates

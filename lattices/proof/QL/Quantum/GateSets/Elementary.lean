/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Further
public import QL.Quantum.GateSets.Words.Machine
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import QL.Quantum.Ops.Typed.Elementary

/-! # The sets of gates of P01 Definition A.8

Universality as printed; such sets exist, and the gates of the machine are short products of their gates. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Part1 Elem

/-! ## Universality -/

open scoped Matrix.Norms.L2Operator in
/-- The center of the unitary group consists of the global phases. -/
private theorem mem_center_iff {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {Z : unitaryGroup N ℂ} :
    Z ∈ Subgroup.center _ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ Z.1 = c • 1 := by
  constructor
  · intro central
    have commutes (X : Matrix N N ℂ) : Commute X Z.1 := by
      have spanned : X ∈ Submodule.span ℂ (unitary (Matrix N N ℂ) : Set _) :=
        CStarAlgebra.span_unitary (Matrix N N ℂ) ▸ trivial
      induction spanned using Submodule.span_induction with
      | mem X hX => exact congrArg Subtype.val (Subgroup.mem_center_iff.1 central ⟨X, hX⟩)
      | zero => exact .zero_left _
      | add _ _ _ _ first second => exact first.add_left second
      | smul c _ _ h => exact h.smul_left c
    obtain ⟨c, scalar⟩ := mem_range_scalar_iff_commute_single'.2 fun _ _ => commutes _
    have smul : Z.1 = c • 1 := by rw [← scalar, scalar_apply, smul_one_eq_diagonal]
    obtain ⟨x⟩ := ‹Nonempty N›
    have unit : star c * c = 1 := by simpa [smul, mul_comm] using congrFun₂ (mem_unitaryGroup_iff'.1 Z.2) x x
    exact ⟨c, CStarRing.norm_of_mem_unitary ⟨unit, (mul_comm ..).trans unit⟩, smul⟩
  · rintro ⟨c, -, scalar⟩
    refine Subgroup.mem_center_iff.2 fun X => Subtype.ext ?_
    simp only [Submonoid.coe_mul, scalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- The image in the projective unitary group is dense if and only if every unitary operator is a limit up to phases. -/
private theorem dense_iff_upToPhase {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    {H : Subgroup (unitaryGroup N ℂ)} :
    Dense (QuotientGroup.mk (s := Subgroup.center _) '' (H : Set (unitaryGroup N ℂ))) ↔ ∀ U, IsUnitary U →
      U ∈ closure (Gates.upToPhase (H.toSubmonoid.map (unitaryGroup N ℂ).subtype : Set (Matrix N N ℂ))) := by
  have saturated : Subtype.val '' (QuotientGroup.mk ⁻¹'
      (QuotientGroup.mk (s := Subgroup.center _) '' (H : Set (unitaryGroup N ℂ)))) =
      Gates.upToPhase (H.toSubmonoid.map (unitaryGroup N ℂ).subtype : Set (Matrix N N ℂ)) := by
    ext V
    constructor
    · rintro ⟨V, ⟨W, hW, same⟩, rfl⟩
      obtain ⟨c, hc, scalar⟩ := mem_center_iff.1 (QuotientGroup.eq.1 same)
      refine ⟨c, hc, W, ⟨W, hW, rfl⟩, ?_⟩
      rw [← mul_inv_cancel_left W V, Submonoid.coe_mul, scalar, Matrix.mul_smul, Matrix.mul_one]
    · rintro ⟨c, hc, _, ⟨W, hW, rfl⟩, rfl⟩
      have unit : c ∈ unitary ℂ := by simp [Unitary.mem_iff, Complex.mul_conj', Complex.conj_mul', hc]
      exact ⟨⟨_, Unitary.smul_mem_of_mem unit W.2⟩,
        ⟨W, hW, QuotientGroup.eq.2 (mem_center_iff.2 ⟨c, hc, by simp⟩)⟩, rfl⟩
  rw [← QuotientGroup.isOpenQuotientMap_mk.dense_preimage_iff, ← saturated]
  exact Subtype.dense_iff.trans <| forall_congr' fun U => imp_congr_left mem_unitaryGroup_iff'

namespace GateSet

variable {𝒢 : GateSet} {k n : ℕ}

/-- For a set that is closed under inverses, the generated group consists of the operators of the circuits. -/
private theorem mem_closure_iff (inverse : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ) {V : unitaryGroup (BitVec n) ℂ} :
    V ∈ Subgroup.closure (Set.range (Placed.unitary (G := 𝒢.Gate))) ↔ ∃ C : List (Placed n 𝒢.Gate),
      V = circuitOperator C := by
  constructor
  · intro hV
    induction hV using Subgroup.closure_induction'' with
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ first second =>
      obtain ⟨⟨C, hC⟩, D, hD⟩ := And.intro first second
      exact ⟨D ++ C, by rw [circuitOp_append, ← hC, ← hD, Submonoid.coe_mul]⟩
    | mem _ gate => exact gate.elim fun p same => ⟨[p], same ▸ (Matrix.one_mul _).symm⟩
    | inv_mem _ gate =>
      obtain ⟨p, rfl⟩ := gate
      obtain ⟨p', back⟩ := (inverse p.gate).exists_placed p.distinct
      exact ⟨[p'], ((Matrix.one_mul _).trans (back.trans (onQubits_conjTranspose ..).symm)).symm⟩
  · rintro ⟨C, same⟩
    rw [show V = wordProd Placed.unitary C from Subtype.ext (same.trans (word_unitary C).symm)]
    clear same
    induction C with
    | nil => exact one_mem _
    | cons p C ih =>
      rw [wordProd_cons]
      exact mul_mem ih (Subgroup.subset_closure ⟨p, rfl⟩)

/-- PAPER. P01 Definition A.8, universality as printed: the gates, applied to `n` qubits, generate a subgroup of the
unitary group whose image in the projective unitary group is dense. -/
theorem universalOn_iff {𝒢 : GateSet} {n : ℕ} (inverse : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ) : 𝒢.UniversalOn n ↔
    Dense (QuotientGroup.mk (s := Subgroup.center _) ''
      SetLike.coe (Subgroup.closure {U : unitaryGroup (BitVec n) ℂ | ∃ p : Placed n 𝒢.Gate, p.operator = U})) := by
  have gates : {U : unitaryGroup (BitVec n) ℂ | ∃ p : Placed n 𝒢.Gate, p.operator = U} =
      Set.range (Placed.unitary (G := 𝒢.Gate)) :=
    Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p, Subtype.ext e⟩, fun ⟨p, e⟩ => ⟨p, congrArg Subtype.val e⟩⟩
  rw [gates]
  simp only [dense_iff_upToPhase, Gates.mem_closure_upToPhase_iff_entries]
  refine forall_congr' fun _ => imp_congr mem_unitaryGroup_iff' <| forall₂_congr fun _ _ =>
    ⟨fun ⟨C, near⟩ => ⟨_, ⟨_, (mem_closure_iff inverse).2 ⟨C, word_unitary C⟩, word_unitary C⟩, near⟩,
      fun ⟨_, ⟨V, hV, same⟩, near⟩ => ?_⟩
  obtain ⟨C, circuit⟩ := (mem_closure_iff inverse).1 hV
  exact ⟨C, (same.symm.trans circuit) ▸ near⟩

/-! ## The named gates -/

theorem has_iff_mem {U : Matrix (BitVec k) (BitVec k) ℂ} : 𝒢.Has U ↔ gateOf U ∈ gateSet 𝒢.Gate := by
  constructor
  · rintro ⟨g, rfl, same⟩
    exact ⟨g, congrArg gateOf (Matrix.ext same)⟩
  · rintro ⟨g, same⟩
    obtain rfl : 𝒢.arity g = k := congrArg QGate.k same
    exact ⟨g, rfl, congrFun₂ (gateOf_injective same)⟩

theorem adjoint_controlledHadamard : controlledHadamardᴴ = controlledHadamard := by
  ext x y
  simp [controlledHadamard, Crypto.Gate.mat, apply_ite (starRingEnd ℂ), and_comm, eq_comm (a := y)]

private theorem isUnitary_controlledHadamard : IsUnitary controlledHadamard := by
  have four (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide +revert
  have all : (Finset.univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} := by decide
  ext x y
  rw [adjoint_controlledHadamard, mul_apply, all]
  obtain rfl | rfl | rfl | rfl := four x <;> obtain rfl | rfl | rfl | rfl := four y <;>
    simp +decide [controlledHadamard, Crypto.Gate.mat, Crypto.inv_sqrt_two_mul_self] <;> norm_num

theorem Elementary.adjoint (h : 𝒢.Elementary) {U : Matrix (BitVec k) (BitVec k) ℂ} (has : 𝒢.Has U) : 𝒢.Has Uᴴ := by
  obtain ⟨g, rfl, same⟩ := has
  exact (Matrix.ext same : 𝒢.mat g = U) ▸ h.inverse g

/-! ## An explicit set -/

/-- The gates of `nine`, each with its number of qubits. -/
@[expose] noncomputable def nineGate : Fin 9 → Σ k, Matrix (BitVec k) (BitVec k) ℂ :=
  ![⟨_, Crypto.Gate.x.mat⟩, ⟨_, Crypto.Gate.h.mat⟩, ⟨_, Crypto.Gate.t.mat⟩, ⟨_, Crypto.Gate.cnot.mat⟩,
    ⟨_, Crypto.Gate.ccx.mat⟩, ⟨_, controlledHadamard⟩, ⟨_, phase16⟩, ⟨_, Crypto.Gate.t.matᴴ⟩, ⟨_, phase16ᴴ⟩]

/-- The six gates that Definition A.8 names, the T gate, and the two inverses that are further gates. -/
@[expose] noncomputable def nine : GateSet where
  card := 9
  arity i := (nineGate i).1
  mat i := (nineGate i).2
  unitary i := mem_unitaryGroup_iff'.2 <| by
    have machine (g : Crypto.Gate) : IsUnitary g.mat := (Gates.Lawful.unitary g).1
    have phase : IsUnitary phase16 := isUnitary_diagonal fun x => by split <;> simp [Complex.norm_exp]
    fin_cases i
    exacts [machine .x, machine .h, machine .t, machine .cnot, machine .ccx, isUnitary_controlledHadamard, phase,
      IsUnitary.adj (machine .t), phase.adj]

section
open Complex

private theorem isAlgebraic_ite {p : Prop} {_ : Decidable p} {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (if p then a else b) := by split <;> assumption

private theorem isAlgebraic_omega : IsAlgebraic ℚ Lang.ω₈ :=
  .of_pow four_pos (Lang.ω₈_pow_four ▸ isAlgebraic_one.neg)

private theorem isAlgebraic_inv_sqrt_two : IsAlgebraic ℚ (√2 : ℂ)⁻¹ := by
  refine .inv (.of_pow two_pos ?_)
  rw [← ofReal_pow, Real.sq_sqrt zero_le_two]
  exact isAlgebraic_natCast 2

private theorem isAlgebraic_root : IsAlgebraic ℚ (exp (2 * Real.pi * I / 16)) := by
  refine .of_pow (n := 16) (by decide) ?_
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num), exp_two_pi_mul_I]
  exact isAlgebraic_one

private theorem algebraic_nine (g : Fin 9) (y x) : IsAlgebraic ℚ (nine.mat g y x) := by
  have bit {p : Prop} {_ : Decidable p} : IsAlgebraic ℚ (if p then 1 else 0 : ℂ) :=
    isAlgebraic_ite isAlgebraic_one isAlgebraic_zero
  have hadamard y x : IsAlgebraic ℚ (Crypto.Gate.h.mat y x) :=
    isAlgebraic_ite isAlgebraic_inv_sqrt_two.neg isAlgebraic_inv_sqrt_two
  have tee y x : IsAlgebraic ℚ (Crypto.Gate.t.mat y x) :=
    isAlgebraic_ite isAlgebraic_zero (isAlgebraic_ite isAlgebraic_omega isAlgebraic_one)
  have phase y x : IsAlgebraic ℚ (phase16 y x) :=
    isAlgebraic_ite (isAlgebraic_ite isAlgebraic_root isAlgebraic_one) isAlgebraic_zero
  have conj {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (star z) := h.algHom (conjAe.restrictScalars ℚ).toAlgHom
  fin_cases g
  exacts [bit, hadamard .., tee .., bit, bit, isAlgebraic_ite (hadamard ..) bit, phase .., conj (tee ..),
    conj (phase ..)]

end

/-- The number of the inverse of a gate of `nine`. -/
@[expose] def nineInv : Fin 9 → Fin 9 := ![0, 1, 7, 3, 4, 5, 8, 2, 6]

theorem nine_adjoint (g : Fin 9) : ∃ e : nine.arity (nineInv g) = nine.arity g,
    ∀ x y, nine.mat (nineInv g) x y = (nine.mat g)ᴴ (x.cast e) (y.cast e) := by
  fin_cases g
  exacts [⟨rfl, congrFun₂ (adjoint_basic .x).symm⟩, ⟨rfl, congrFun₂ (adjoint_basic .h).symm⟩, ⟨rfl, fun _ _ => rfl⟩,
    ⟨rfl, congrFun₂ (adjoint_basic .cnot).symm⟩, ⟨rfl, congrFun₂ (adjoint_basic .ccx).symm⟩,
    ⟨rfl, congrFun₂ adjoint_controlledHadamard.symm⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => (star_star _).symm⟩,
    ⟨rfl, fun _ _ => (star_star _).symm⟩]

/-- The notion of Definition A.8 is not empty. -/
theorem elementary_nine : nine.Elementary := by
  have has (i : Fin 9) : nine.Has (nineGate i).2 := ⟨i, rfl, fun _ _ => rfl⟩
  refine ⟨algebraic_nine, fun g => ⟨nineInv g, nine_adjoint g⟩, ?_,
    has 5, has 6, fun n _ => universalOn_of_has ?_ n⟩ <;>
    simp only [List.forall_mem_cons]
  exacts [⟨has 0, has 1, has 3, has 4, nofun⟩, ⟨has 1, has 2, has 3, nofun⟩]

/-! ## The gates of the machine -/

/-- For each gate of the machine a word of at most ten gates of the set, on one more qubit in any state; the gate of
order 16; the controlled Hadamard gate; the inverse of each gate. -/
structure Wording (𝒢 : GateSet) : Type where
  word : ∀ g : Crypto.Gate, List (Placed (g.numQubits + 1) 𝒢.Gate)
  short : ∀ g, (word g).length ≤ 10
  exact : ∀ g, circuitOperator (word g) = onQubits g.mat Fin.castSucc
  /-- The controls of the gate are controls in its word. -/
  target : ∀ g, ∀ p ∈ word g, ∀ j : Fin g.numQubits, j.castSucc ∈ Common.target p → Gates.control g j = false
  phase : 𝒢.Gate
  phase_arity : 𝒢.arity phase = 2
  phase_mat : ∀ y x, 𝒢.mat phase (Common.word _ y) (Common.word _ x) = phase16 (Common.word 2 y) (Common.word 2 x)
  had : 𝒢.Gate
  had_arity : 𝒢.arity had = 2
  had_mat : ∀ y x, 𝒢.mat had (Common.word _ y) (Common.word _ x) =
    controlledHadamard (Common.word 2 y) (Common.word 2 x)
  inv : 𝒢.Gate → 𝒢.Gate
  inverts : ∀ γ, 𝒢.Inverts γ (inv γ)
  /-- The NOT gate is a gate of the set. -/
  single : (word .x).length = 1

private theorem Has.exists_words {U : Matrix (BitVec k) (BitVec k) ℂ} (h : 𝒢.Has U) :
    ∃ γ : 𝒢.Gate,
      𝒢.arity γ = k ∧ ∀ y x, 𝒢.mat γ (Common.word _ y) (Common.word _ x) = U (Common.word k y) (Common.word k x) := by
  obtain ⟨γ, rfl, same⟩ := h
  exact ⟨γ, rfl, fun _ _ => same ..⟩

/-- A gate with the matrix `U`; its targets are qubits that `U` changes. -/
private theorem Has.exists_tight {U : Matrix (BitVec k) (BitVec k) ℂ} (h : 𝒢.Has U) {q : Fin k → Fin n}
    (hq : q.Injective) : ∃ p : Placed n 𝒢.Gate, p.operator = onQubits U q ∧
      ∀ i ∈ Common.target p, ∃ j, q j = i ∧ ¬∀ x y, U x y ≠ 0 → x[j] = y[j] := by
  obtain ⟨g, rfl, same⟩ := h
  obtain rfl : 𝒢.mat g = U := Matrix.ext same
  refine ⟨⟨g, q, hq⟩, rfl, ?_⟩
  rintro _ ⟨j, changes, rfl⟩
  exact ⟨j, rfl, @of_decide_eq_false _ (_) changes⟩

/-- The phase `e^(2πi m/16)` on qubit 0: it is applied once with either content of the borrowed qubit 1. -/
private theorem Elementary.exists_phase (h : 𝒢.Elementary) (m : ℕ) : ∃ C : List (Placed 2 𝒢.Gate),
    C.length = 2 * m + 2 ∧ (circuitOperator C = onQubits (diagonal fun u : BitVec 1 =>
      if u = 1#1 then Complex.exp (2 * Real.pi * Complex.I / 16) ^ m else 1) Fin.castSucc) ∧
      ∀ p ∈ C, 0 ∉ Common.target p := by
  obtain ⟨turn, op_turn, target_turn⟩ := h.phase16.exists_tight (q := id) Function.injective_id
  obtain ⟨flip, op_flip, target_flip⟩ := (h.basic .x (by simp)).exists_tight (n := 2) (q := fun _ => 1)
    (Function.injective_of_subsingleton (α := Fin 1) _)
  have flips : flip.operator = funMatrix fun x : BitVec 2 => x ^^^ 2#2 := by
    rw [op_flip, onQubits_gateMap (by simp) (Function.injective_of_subsingleton (α := Fin 1) _)]
    exact congrArg classicalU (funext (by decide))
  have turn_keeps : 0 ∉ Common.target turn := fun mem =>
    have ⟨j, _, changes⟩ := target_turn _ mem
    changes fun x y ne => congrArg (·[j]) (by_contra fun e => ne (diagonal_apply_ne _ e))
  have flip_keeps : 0 ∉ Common.target flip := fun mem => by simpa using target_flip _ mem
  refine ⟨.replicate m turn ++ [flip] ++ .replicate m turn ++ [flip], by simp [two_mul, add_assoc], ?_,
    by simp +contextual [or_imp, turn_keeps, flip_keeps]⟩
  simp only [circuitOp_append, circuitOp_replicate, circuitOperator, Matrix.one_mul, op_turn, onQubits_id, flips,
    GateSet.phase16, diagonal_pow, onQubits_diagonal]
  ext x y
  have twice : y ^^^ 2#2 ^^^ 2#2 = y := by decide +revert
  have four : y = 0#2 ∨ y = 1#2 ∨ y = 2#2 ∨ y = 3#2 := by decide +revert
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_diagonal, mul_funMatrix_apply, mul_diagonal, funMatrix_apply, twice]
  obtain rfl | ne := eq_or_ne x y
  · obtain rfl | rfl | rfl | rfl := four <;> simp +decide
  · simp [ne]

private theorem Elementary.exists_word (h : 𝒢.Elementary) (g : Crypto.Gate) :
    ∃ C : List (Placed (g.numQubits + 1) 𝒢.Gate), C.length ≤ 10 ∧ circuitOperator C = onQubits g.mat Fin.castSucc ∧
      (∀ p ∈ C, ∀ j : Fin g.numQubits, j.castSucc ∈ Common.target p → Gates.control g j = false) ∧
        (g = .x → C.length = 1) := by
  by_cases basic : g ∈ [Crypto.Gate.x, .h, .cnot, .ccx]
  · obtain ⟨p, op, target⟩ := (h.basic g basic).exists_tight (Fin.castSucc_injective _)
    refine ⟨[p], by simp, (Matrix.one_mul _).trans op, List.forall_mem_singleton.2 fun j hj => ?_, fun _ => rfl⟩
    obtain ⟨_, same, changes⟩ := target _ hj
    obtain rfl := Fin.castSucc_injective _ same
    exact Bool.eq_false_iff.2 fun control => changes fun x y => Gates.Lawful.keeps g _ x y control
  have root : Complex.exp (2 * Real.pi * Complex.I / 16) ^ 2 = Lang.ω₈ := (sq _).trans QGate.root_mul_root
  cases g with
  | s =>
    obtain ⟨C, length, op, keeps⟩ := h.exists_phase 4
    refine ⟨C, length.le, op.trans (congrArg (onQubits · _) (Matrix.ext fun u v => ?_)),
      fun p hp j mem => (keeps p hp (Fin.fin_one_eq_zero j ▸ mem :)).elim, nofun⟩
    rw [show 4 = 2 * 2 from rfl, pow_mul, root, Lang.ω₈_sq]
    simp [Crypto.Gate.mat, diagonal_apply]
  | t =>
    obtain ⟨C, length, op, keeps⟩ := h.exists_phase 2
    refine ⟨C, by omega, op.trans (congrArg (onQubits · _) (Matrix.ext fun u v => ?_)),
      fun p hp j mem => (keeps p hp (Fin.fin_one_eq_zero j ▸ mem :)).elim, nofun⟩
    simp [root, Crypto.Gate.mat, diagonal_apply, Lang.ω₈]
  | _ => simp at basic

theorem Elementary.nonempty_wording (h : 𝒢.Elementary) : Nonempty 𝒢.Wording := by
  choose word short exact target single using h.exists_word
  obtain ⟨phase, arity, mat⟩ := h.phase16.exists_words
  obtain ⟨had, had_arity, had_mat⟩ := h.controlledHadamard.exists_words
  choose inv inverts using fun γ => (h.inverse γ).exists_words
  exact ⟨word, short, exact, target, phase, arity, mat, had, had_arity, had_mat, inv, inverts, single _ rfl⟩

/-- PAPER. The text after P01 Definition A.8, «conversely»: each gate of the machine is a product of at most ten gates
of any set as in the definition, on one more qubit in any state. The other direction is
`GateSet.exists_machine_words`. -/
theorem Elementary.exists_product {𝒢 : GateSet} (h : 𝒢.Elementary) (g : Crypto.Gate) :
    ∃ C : List (Placed (g.numQubits + 1) 𝒢.Gate), C.length ≤ 10 ∧ circuitOperator C = onQubits g.mat Fin.castSucc :=
  have ⟨W⟩ := h.nonempty_wording
  ⟨W.word g, W.short g, W.exact g⟩

end GateSet

end QL

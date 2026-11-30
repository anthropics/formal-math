/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Access
public import QLStatement.Base.Tie.Party.Marks
public import QL.Quantum.Density.Families
public import QL.Ket.Measure.Mixed
public import QL.Quantum.Ops.Words
public import QL.Quantum.Ops.Placed
import QL.Prob.Laws.Avg
import QL.Prob.Pmf.Weighted
import QL.Text.Party.Near

/-! # States as families of vectors; purification -/

public section

namespace QL

open Density

open Crypto Crypto.Quantum Matrix Ket Elem QL.Cryptography
open scoped ComplexOrder

variable {w a : ℕ} {H : Type} [Fintype H] {φ : H → (Fin w → Bool) → ℂ}

/-! ## States as families of vectors: gates, measurements, writing, fresh qubits, copies -/

namespace Density

/-- The operator `∑ |φ h⟩⟨φ h|`. -/
@[expose] noncomputable def dens (φ : H → (Fin w → Bool) → ℂ) : Crypto.QState w := mixed fun h x => φ h (bitsEquiv _ x)

theorem dens_apply (x y) : dens φ x y = ∑ h, φ h (bitsEquiv _ x) * star (φ h (bitsEquiv _ y)) := rfl

theorem trace_dens : (dens φ).trace = (∑ h, nsq (φ h) : ℝ) :=
  trace_mixed.trans (congrArg _ (Finset.sum_congr rfl fun h _ => (bitsEquiv w).sum_comp fun u => ‖φ h u‖ ^ 2))

theorem posSemidef_dens : (dens φ).PosSemidef := posSemidef_mixed

/-- A positive operator is the reduced operator of a vector on more qubits. -/
theorem exists_dens {σ : Crypto.QState a} (h : σ.PosSemidef) : ∃ φ : BitVec a → (Fin a → Bool) → ℂ, dens φ = σ := by
  obtain ⟨φ, rfl⟩ := exists_mixed h
  refine ⟨fun k u => φ k ((bitsEquiv a).symm u), congrArg mixed (funext₂ fun k x => ?_)⟩
  exact congrArg (φ k) ((bitsEquiv a).symm_apply_apply x)

theorem dens_mulVec (U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
    QState.conj (U.submatrix (bitsEquiv _) (bitsEquiv _)) (dens φ) = dens fun h => U *ᵥ φ h := by
  refine (mixed_mulVec _).symm.trans (congrArg mixed (funext fun h => ?_))
  exact (submatrix_mulVec_equiv U _ _ (bitsEquiv w)).trans
    (congrArg (fun v => (U *ᵥ v) ∘ bitsEquiv _) (funext fun u => congrArg (φ h) ((bitsEquiv w).apply_symm_apply u)))

/-! ### Gates -/

private theorem act_gate (g : Placed w) : (Step.gate g).act (dens φ) = dens fun h => (gatesOf g).act (φ h) := by
  simp only [Step.act, onQubits_eq, dens_mulVec, (wf_gatesOf g).gatesOp_mulVec]

/-! ### Measurements -/

theorem read_cons (i : Fin w) (l) (x : Fin (l.length + 1) → Bool) (σ : Crypto.QState w) :
    read (i :: l) x σ = read l (Fin.tail x) (σ.measured i (x 0)) := by
  simp only [read, List.length_cons, List.finRange_succ, List.foldl_cons, List.foldl_map]
  rfl

theorem read_apply (l : List (Fin w)) (q : Fin l.length → Bool) (σ : Crypto.QState w) (x y : BitVec w) :
    read l q σ x y =
      if l.map (bitsEquiv _ x) = .ofFn q ∧ l.map (bitsEquiv _ y) = .ofFn q then σ x y else 0 := by
  induction l generalizing σ with
  | nil => simp [read]
  | cons i l ih =>
    rw [read_cons, ih]
    simp only [Crypto.QState.measured, of_apply, List.map_cons, List.ofFn_succ, List.cons.injEq, ← ite_and]
    exact if_congr ⟨fun h => ⟨⟨h.2.1, h.1.1⟩, h.2.2, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2.2⟩, h.1.1, h.2.1⟩⟩ rfl rfl

theorem read_dens (l : List (Fin w)) (x : Fin l.length → Bool) :
    read l x (dens φ) = dens fun h u => if l.map u = List.ofFn x then φ h u else 0 := by
  ext y z
  rw [read_apply]
  by_cases l.map (bitsEquiv _ y) = .ofFn x <;> by_cases l.map (bitsEquiv _ z) = .ofFn x <;> simp [dens_apply, *]

theorem trace_read (l : List (Fin w)) (x : Fin l.length → Bool) :
    (read l x (dens φ)).trace.re = ∑ h, weight (φ h) {u | l.map u = List.ofFn x} := by
  rw [read_dens, trace_dens, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [nsq, weight, Finset.sum_filter, Set.mem_ofPred_eq]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

/-! ### Writing, fresh qubits, copies -/

/-- The bits `y` are added to the wires `l`. -/
@[expose] def added (l : List (Fin w)) (y : List Bool) (u : Fin w → Bool) : Fin w → Bool :=
  fun i => u i ^^ ((l.zip y).count (i, true)).bodd

theorem write_dens (l : List (Fin w)) (y : List Bool) : write l y (dens φ) = dens fun h u => φ h (added l y u) := by
  unfold write added
  generalize l.zip y = s
  induction s generalizing φ with
  | nil => simp
  | cons p s ih =>
    obtain ⟨i, _ | _⟩ := p
    · simp [ih]
    · have := act_gate (φ := φ) ⟨.x, fun _ => i, fun _ _ _ => Subsingleton.elim (α := Fin 1) ..⟩
      change (onQubits Gate.x.mat fun _ => i).conj _ = _ at this
      simp only [List.foldl_cons, ite_true, this, ih]
      congr 1; funext h u
      simp only [gatesOf, Circ.act_cons, Circ.act_nil, Gate.act_ccx]
      congr 1; funext j
      by_cases e : j = i <;> simp [e, eq_comm (a := i)]

/-- The block `j` of `a` wires. -/
@[expose] def block {k : ℕ} (u : Fin (a * k) → Bool) (j : Fin k) (i : Fin a) : Bool :=
  u ⟨a * j + i, (Nat.add_lt_add_left i.2 _).trans_le (Nat.mul_le_mul_left a j.2)⟩

theorem copies_dens (φ : H → (Fin a → Bool) → ℂ) (k : ℕ) :
    copies (dens φ) k = dens fun (hs : Fin k → H) u => ∏ j, φ (hs j) (block u j) := by
  ext x y
  have e (x : BitVec (a * k)) (j) : bitsEquiv _ (blocks x j) = block (bitsEquiv _ x) j :=
    funext fun i => by simp [blocks, block, ← BitVec.getLsbD_eq_getElem]
  simp only [copies, of_apply, dens_apply, e, Finset.prod_univ_sum, Fintype.piFinset_univ, star_prod,
    Finset.prod_mul_distrib]

end Density

/-! ## Purification -/

variable {G : Type} [Gates G] [Gates.Matrices G]

namespace Density

/-- A state is the reduced state of a pure state on more qubits. -/
theorem IsState.exists_dens {σ : Crypto.QState a} (h : IsState σ) :
    ∃ φ : BitVec a → (Fin a → Bool) → ℂ, ∑ h, Quantum.nsq (φ h) = 1 ∧ dens φ = σ := by
  obtain ⟨φ, rfl⟩ := Density.exists_dens h.1
  exact ⟨φ, by exact_mod_cast trace_dens.symm.trans h.2, rfl⟩

theorem isState_zero (a : ℕ) : IsState (QState.basis (0 : BitVec a)) :=
  ⟨proj_single (0 : BitVec a) ▸ posSemidef_vecMulVec_self_star _, by simp [trace, QState.basis]⟩

/-- A purification of the state. -/
@[expose] noncomputable def IsState.advice {σ : Crypto.QState a} (h : IsState σ) : Advice where
  A := Fin a → Bool
  H := BitVec a
  ψ := h.exists_dens.choose
  unit := h.exists_dens.choose_spec.1

theorem IsState.dens_advice {σ : Crypto.QState a} (h : IsState σ) : dens h.advice.ψ = σ := h.exists_dens.choose_spec.2

/-! ### Positive operators stay positive, and traces are kept -/

section
variable [Gates.Lawful G] {σ : Crypto.QState w}

theorem measured_pos (i : Fin w) (m) (h : σ.PosSemidef) : (σ.measured i m).PosSemidef :=
  measured_eq_conj i m σ ▸ h.mul_mul_conjTranspose_same _

theorem trace_measured_add (i : Fin w) : (σ.measured i false + σ.measured i true).trace = σ.trace := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [QState.measured, diag_apply, Matrix.add_apply, of_apply, and_self]
  by_cases e : x[i] = true <;> simp_all

theorem conj_pos {U : Crypto.QState w} (hU : Ket.IsUnitary U) (h : σ.PosSemidef) :
    (U.conj σ).PosSemidef ∧ (U.conj σ).trace = σ.trace :=
  ⟨h.mul_mul_conjTranspose_same U, by rw [QState.conj, trace_mul_cycle, hU, Matrix.one_mul]⟩

theorem Step.act_pos (s : Step w G) (h : σ.PosSemidef) : (s.act σ).PosSemidef ∧ (s.act σ).trace = σ.trace := by
  cases s with
  | gate g => exact conj_pos g.isUnitary h
  | inverse g => exact conj_pos g.isUnitary.adj h
  | measure i => exact ⟨(measured_pos i false h).add (measured_pos i true h), trace_measured_add i⟩

theorem StepList.act_pos (C : StepList w G) (h : σ.PosSemidef) : (C.act σ).PosSemidef ∧ (C.act σ).trace = σ.trace := by
  induction C generalizing σ with
  | nil => exact ⟨h, rfl⟩
  | cons s C ih => exact (ih (s.act_pos h).1).imp_right (·.trans (s.act_pos h).2)

theorem read_pos (l : List (Fin w)) (x) (h : σ.PosSemidef) : (read l x σ).PosSemidef := by
  obtain ⟨φ, rfl⟩ := exists_dens h
  rw [read_dens]; exact posSemidef_dens

theorem sum_trace_read (l : List (Fin w)) (h : σ.PosSemidef) : ∑ x, (read l x σ).trace.re = σ.trace.re := by
  obtain ⟨φ, rfl⟩ := exists_dens h
  simp only [trace_read, trace_dens, Complex.ofReal_re, Ket.weight, Finset.sum_filter, Quantum.nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
  simp only [Set.mem_ofPred_eq, ← List.ofFn_getElem_eq_map, List.ofFn_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem trace_re_nonneg (h : σ.PosSemidef) : 0 ≤ σ.trace.re := (Complex.le_def.1 h.trace_nonneg).1

theorem IsState.extend {σ : Crypto.QState a} (h : IsState σ) (b : ℕ) : IsState (σ.extend b) := by
  rw [Quantum.extend_eq_conj]
  exact ⟨h.1.mul_mul_conjTranspose_same _, by rw [trace_mul_cycle, Quantum.extendK_isometry, Matrix.one_mul, h.2]⟩

end

section
variable {σ : Crypto.QState w}

theorem mul_real_results (h : σ.PosSemidef) (l : List (Fin w)) (x) :
    σ.trace.re * (results l σ).real x = (read l x σ).trace.re := by
  rw [← sum_trace_read l h]; exact PMF.sum_mul_real_weighted (fun x => trace_re_nonneg (read_pos l x h)) x

end

end Density

end QL

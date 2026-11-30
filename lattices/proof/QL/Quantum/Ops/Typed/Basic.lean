/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Typed.Qubits
public import QL.Ket.Measure.Born
public import QL.Ket.Method.Rotate

/-! # Circuits with measurements on typed qubits

A circuit is a list of gates and measurements of single qubits. States are not normalized: a measurement cuts the state
into its two projections, and the squared norm of a state is the probability of the outcomes that lead to it. -/

public section

namespace QL.Part1

open Crypto Crypto.Quantum Matrix Ket

variable {ι κ : Type} {𝒢 : Set QGate}

/-- The elementary operations: a gate of `𝒢` on distinct qubits, or the measurement of a qubit in the computational
basis. -/
inductive Elem (𝒢 : Set QGate) (ι : Type) : Type
  | gate (g : 𝒢) (e : Fin g.1.k ↪ ι)
  | measure (i : ι)

namespace Elem

/-- The qubit that is measured. -/
@[expose] def measured : Elem 𝒢 ι → Option ι
  | gate .. => none
  | measure i => some i

/-- The operation on other qubits. -/
@[expose] def map (f : ι ↪ κ) : Elem 𝒢 ι → Elem 𝒢 κ
  | gate g e => gate g (e.trans f)
  | measure i => measure (f i)

theorem measured_map (f : ι ↪ κ) (o : Elem 𝒢 ι) : (o.map f).measured = o.measured.map f := by cases o <;> rfl

end Elem

/-- A measurement of a list of operations may be followed by anything if the list has no measurements. -/
theorem pairwise_of_measured {R : Elem 𝒢 ι → ι → Prop} {l : List (Elem 𝒢 ι)} (h : ∀ o ∈ l, o.measured = none) :
    l.Pairwise fun o o' => ∀ i ∈ o.measured, R o' i :=
  List.pairwise_of_forall_mem_list fun o ho _ _ i hi => by simp [h o ho] at hi

variable [Fintype ι] [DecidableEq ι]

namespace Elem

/-- The operation uses the qubit `i` only as a control; a measurement does not change a bit. -/
@[expose] def Controls : Elem 𝒢 ι → ι → Prop
  | gate g e, i => Part1.Controls (g.1.on e) i
  | measure _, _ => True

/-- The product of the gates, the first gate first. -/
@[expose] noncomputable def prod : List (Elem 𝒢 ι) → Matrix (ι → Bool) (ι → Bool) ℂ
  | [] => 1
  | gate g e :: l => prod l * g.1.on e
  | measure _ :: l => prod l

/-- The operations one after the other on the state `ψ`: the sum of `F o φ` over the outcomes `o` of the measurements,
where `φ` is the final state. -/
@[expose] noncomputable def total :
    List (Elem 𝒢 ι) → (List Bool → ((ι → Bool) → ℂ) → ℝ) → ((ι → Bool) → ℂ) → ℝ
  | [], F, ψ => F [] ψ
  | gate g e :: l, F, ψ => total l F (g.1.on e *ᵥ ψ)
  | measure i :: l, F, ψ => ∑ b, total l (fun o => F (b :: o)) (sift (· i) b ψ)

end Elem

/-- Circuits as in P01 Definition A.8 on the qubits `ι`, with gates from `𝒢`; the output register is named where it is
read. -/
structure Circuit (𝒢 : Set QGate) (ι : Type) [Fintype ι] [DecidableEq ι] : Type where
  /-- the elementary operations -/
  ops : List (Elem 𝒢 ι)
  /-- the input register -/
  input : Finset ι
  input_control : ∀ o ∈ ops, ∀ i ∈ input, o.Controls i
  measured_control : ops.Pairwise fun o o' => ∀ i ∈ o.measured, o'.Controls i

/-! ## Lists of operations -/

namespace Elem

variable {i : ι} {l : List (Elem 𝒢 ι)}

theorem prod_append : ∀ l l' : List (Elem 𝒢 ι), prod (l ++ l') = prod l' * prod l
  | [], _ => (Matrix.mul_one _).symm
  | gate _ _ :: l, l' => by rw [List.cons_append, prod, prod, prod_append l l', Matrix.mul_assoc]
  | measure _ :: l, l' => prod_append l l'

theorem controls_map_of_ne {f : κ ↪ ι} (h : ∀ k, f k ≠ i) : ∀ o : Elem 𝒢 κ, (o.map f).Controls i
  | gate g e => controls_lift_of_ne g.1.U fun k => h (e k)
  | measure _ => trivial

section
variable {F : List Bool → ((ι → Bool) → ℂ) → ℝ} {ψ : (ι → Bool) → ℂ}

theorem total_append (l' : List (Elem 𝒢 ι)) :
    total (l ++ l') F ψ = total l (fun o => total l' fun o' => F (o ++ o')) ψ := by
  induction l generalizing F ψ with
  | nil => rfl
  | cons o l ih => cases o <;> simp only [List.cons_append, total, ih]

/-- Gates at the beginning apply their product. -/
theorem total_gates (h : ∀ o ∈ l, o.measured = none) (l' : List (Elem 𝒢 ι)) :
    total (l ++ l') F ψ = total l' F (prod l *ᵥ ψ) := by
  induction l generalizing ψ with
  | nil => simp [prod]
  | cons o l ih =>
    cases o with
    | gate g e => rw [List.cons_append, total, ih fun o ho => h o (.tail _ ho), mulVec_mulVec, prod]
    | measure => cases h _ (.head _)

theorem total_zero (zero : ∀ o, F o 0 = 0) : total l F 0 = 0 := by
  induction l generalizing F with
  | nil => exact zero _
  | cons o l ih =>
    cases o <;> simp [total, ih,
      zero, show ∀ χ b, sift (A := ι → Bool) χ b 0 = 0 from fun _ _ => funext fun _ => ite_self _]

end

variable [Fintype κ] [DecidableEq κ]

theorem prod_map (f : ι ↪ κ) : ∀ l : List (Elem 𝒢 ι), prod (l.map (map f)) = (qubits f).lift (prod l)
  | [] => (Lens.lift_one _).symm
  | gate g e :: l => by
    simp only [List.map, map, prod, prod_map f l, Lens.lift_mul, QGate.on, lift_qubits_trans]
  | measure _ :: l => prod_map f l

theorem controls_map {f : κ ↪ ι} {k} : ∀ {o : Elem 𝒢 κ}, o.Controls k → (o.map f).Controls (f k)
  | gate g e, h => by
    rw [map, Controls, QGate.on, lift_qubits_trans]
    exact controls_lift h
  | measure _, _ => trivial

end Elem

/-! ## Measurements and controls -/

variable {V : Matrix (ι → Bool) (ι → Bool) ℂ} {i : ι} {b : Bool} {ψ : (ι → Bool) → ℂ}

theorem Controls.mulVec_sift (hV : Controls V i) : V *ᵥ sift (· i) b ψ = sift (· i) b (V *ᵥ ψ) := by
  funext y
  have term (x) : V y x * (if x i = b then ψ x else 0) = if y i = b then V y x * ψ x else 0 := by
    by_cases same : y i = x i
    · simp [same]
    · simp [hV y x same]
  simp only [sift, mulVec, dotProduct, term, Finset.sum_ite_irrel, Finset.sum_const_zero]

end QL.Part1

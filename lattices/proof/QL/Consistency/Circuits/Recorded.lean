/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Applied
public import QL.Quantum.Listing.Trusted.Given
import QL.Quantum.Listing.Written.Gates

/-! # A template whose measurements are carried out has the output law of the staged circuit -/

public section

namespace QL.Consistency

variable {G G' X Y : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G'] [Enc Y] {a o b : ℕ}
  {𝒰 : Common.Several a o G} {T : Common.Template G'} {which : Fin T.registerCount → ℕ} {input : X → Fin b → Bool}
  {R : X → Trial Y} {output : Y → List Bool} {out : BitVec T.qubits → Y} {x : X} {μ : PMF Y}

/-- A step changes its targets only. -/
private theorem getElem_eq_of_stepOp [Gates.Lawful G'] {s : Common.Template.Step T.qubits T.registerCount G'} {q}
    (control : q ∉ s.targets) {z y} (ne : stepOp 𝒰 which s z y ≠ 0) : z.1[q] = y.1[q] := by
  cases s with
  | gate g =>
    exact getElem_eq_of_circuitOp_ne_zero (l := [g]) (List.forall_mem_singleton.2 control)
      (by simpa [circuitOperator] using (ite_ne_right_iff.1 ne).2)
  | call => exact (ite_ne_right_iff.1 ne).1.1 q control
  | zero _ t =>
    obtain rfl := (ite_ne_right_iff.1 ne).1
    have other : t.1 ≠ q.1 := fun e => control (Fin.ext e.symm)
    split <;> simp [other.symm]
  | swap => rw [(ite_ne_right_iff.1 ne).1]

open Classical in
/-- As `sum_normSq_of_carriesOut`; the sum is over the outcomes of the measurements. -/
theorem sum_recorded_of_measures [Gates.Lawful G'] (law : (R x).HasLaw μ) (reads : ∀ s, ∀ y ∈ μ.support,
      (∀ i < (output y).length, s.getLsbD (b + i) = (output y).getD i false) → out s = y) (v : Y) {l}
    (h : T.Measures 𝒰 which input R output l) :
    μ v = .ofReal ((Common.QuantumCircuit.recorded (stepOp 𝒰 which) (·.1) l
      (Pi.single (Common.word T.qubits (.ofFn (input x)), 0) 1)).map fun p => ∑ z with out z.1 = v,
        ‖p.2 z‖ ^ 2).sum := by
  have deferred := Common.QuantumCircuit.sum_recorded (op := stepOp 𝒰 which) (bits := (·.1))
    (h.kept.imp fun control q s e e' _ _ => getElem_eq_of_stepOp (control q s e e')) 1
  simp only [Pi.one_apply, one_mul, h.steps] at deferred
  simp only [List.sum_map_finsetSum, deferred]
  exact sum_normSq_of_yields law reads v (h.steps ▸ h.runs.imp fun _ => .imp_left (·.unmeasured))

end QL.Consistency

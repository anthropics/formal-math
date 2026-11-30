/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Several
public import QLStatement.Base.Tie.Given.Inserted
import QL.Quantum.Texts.Gates.Worded

/-! # Measurements among the steps of a template: the clauses bind -/

public section

namespace QL

open Crypto Quantum Matrix Staged Common

/-- The clause for a measurement binds: the outcomes of the measurements determine the value. -/
theorem Hardware.measuring_determines {P Λ X : Type} {t : ℕ} {H : Hardware (List P) Λ} {bits : Λ → BitVec t}
    {A : X → Type} {v : ∀ x, A x → BinaryTree} {l lay lay'} (h : (H.measuring bits).measures l v lay lay') {s s' z z'}
    (hz : lay s = some z) (hz' : lay s' = some z') (same : ∀ q, .inr q ∈ l → (bits z)[q] = (bits z')[q]) :
    v s.1 s.2 = v s'.1 s'.2 := by
  obtain ⟨-, qubits, rfl, read⟩ := h
  have seen : qubits.map ((bits z)[·]) = qubits.map ((bits z')[·]) :=
    List.map_congr_left fun q hq => same q (List.mem_map_of_mem hq)
  exact BinaryTree.ReadOff.unique (way := none) (fun i _ => read s z hz i) fun i _ => seen ▸ read s' z' hz' i

/-- Nothing else is measured: each qubit that is measured holds a bit of the value, or zero. -/
theorem Hardware.measuring_only {P Λ X : Type} {t : ℕ} {H : Hardware (List P) Λ} {bits : Λ → BitVec t}
    {A : X → Type} {v : ∀ x, A x → BinaryTree} {l lay lay'} (h : (H.measuring bits).measures l v lay lay') {q}
    (measured : .inr q ∈ l) : ∃ i, ∀ s, ∀ z ∈ lay s, (bits z)[q] = (v s.1 s.2).prefixCode.getD i false := by
  obtain ⟨-, qubits, rfl, read⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (l := qubits) (by simpa using measured)
  exact ⟨i, fun s z hz => by simpa [hi] using read s z hz i⟩

namespace Common.Template

variable {G' : Type} [Gates G'] [Gates.Matrices G'] {t w r : ℕ}

/-- CONSISTENCY of `Inserted`: no step of the template is lost, and the order stays. -/
theorem Inserted.sublist {le : t ≤ w} {l : List (Step t r G')} {L} (h : Inserted le l L) :
    ((l.map (Step.wide le)).map .inl).Sublist L := by
  induction h with
  | nil => exact .slnil
  | step _ ih => exact ih.cons_cons _
  | copy _ _ _ _ _ ih => exact ih.trans (List.sublist_append_right ..)
  | read _ ih => exact ih.cons _

/-- CONSISTENCY of `Inserted`: gates that are put in lead from basis states to basis states, without a phase, and the
qubits of the template keep their contents. -/
theorem Inserted.classical {le : t ≤ w} {L : List (Step w r G' ⊕ Fin w)} (h : Inserted le [] L) (y : BitVec w) :
    ∃ z : BitVec w, (∀ i < t, z.getLsbD i = y.getLsbD i) ∧
      circuitOperator (L.filterMap fun | .inl (.gate g) => some g | _ => none) *ᵥ Pi.single y 1 = Pi.single z 1 := by
  generalize empty : ([] : List (Step t r G')) = l at h
  induction h generalizing y with
  | nil => exact ⟨y, fun _ _ => rfl, one_mulVec _⟩
  | step => cases empty
  | @copy word _ _ g cnot fresh acts _ ih =>
    obtain ⟨_, q, distinct⟩ := g
    obtain rfl := cnot
    obtain ⟨z, low, run⟩ := ih (gateMap .cnot q y) empty
    have further : t ≤ q (1 : Fin 2) := fresh _ ⟨(1 : Fin 2), rfl, rfl⟩
    refine ⟨z, fun i hi => (low i hi).trans ((getLsbD_flipIf ..).trans (ite_eq_right (hi.trans_le further).ne)), ?_⟩
    rw [List.filterMap_append, List.filterMap_map, circuitOp_append, ← mulVec_mulVec, ← run]
    refine congrArg (_ *ᵥ ·) ((congrArg (circuitOperator · *ᵥ _) (List.filterMap_some ..)).trans ?_)
    rw [acts.trans (onQubits_gateMap (g := .cnot) (by simp) distinct)]
    exact funMatrix_mulVec_single ..
  | read _ ih => exact ih y empty

end Common.Template

end QL

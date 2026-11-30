/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Measure.Born

/-! # Preparations that are applied first (P01, proof of Theorem 4.11, Step 2; proof of Proposition 32.15)

Circuits that act on fresh qubits and do not depend on outcomes may be applied first: the outcome of the algorithm is
then the outcome of one measurement on the tensor product of the prepared states. -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped Kronecker

variable {A A' X X' J : Type} {δ δ' : ℝ}

/-- Two unit vectors within `δ` of each other are prepared first; for each `a`, one unitary operation and one
measurement turn them into the distributions `law a` and `law' a`. -/
def PreparedFirst (δ : ℝ) (law law' : A → PMF X) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S) (ψ ψ' : S → ℂ),
    (nsq ψ = 1 ∧ nsq ψ' = 1 ∧ knorm (ψ - ψ') ≤ δ) ∧ ∀ a, ∃ (U : Matrix S S ℂ) (rd : S → X),
      IsUnitary U ∧ law a = (born (U *ᵥ ψ)).map rd ∧ law' a = (born (U *ᵥ ψ')).map rd

namespace PreparedFirst

variable {law law' : A → PMF X}

/-- P01 Fact A.10(c), applied once. -/
theorem tv_le (h : PreparedFirst δ law law') (a : A) : (law a).totalVariation (law' a) ≤ δ := by
  obtain ⟨S, _, _, _, ψ, ψ', ⟨unit, unit', near⟩, read⟩ := h
  obtain ⟨U, rd, hU, e, e'⟩ := read a
  rw [← knorm_mulVec_of_isometry _ hU, mulVec_sub] at near
  rw [e, e']
  exact (PMF.tv_map_le ..).trans ((tv_born_le ((nsq_mulVec_of_isometry _ hU _).trans unit)
    ((nsq_mulVec_of_isometry _ hU _).trans unit')).trans near)

/-- A unitary operation and the measurement of all qubits. -/
protected theorem born {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {ψ ψ' : S → ℂ} (unit : nsq ψ = 1)
    (unit' : nsq ψ' = 1) (near : knorm (ψ - ψ') ≤ δ) {U : A → Matrix S S ℂ} (hU : ∀ a, IsUnitary (U a)) :
    PreparedFirst δ (fun a => born (U a *ᵥ ψ)) fun a => born (U a *ᵥ ψ') :=
  ⟨S, _, _, ‹_›, ψ, ψ', ⟨unit, unit', near⟩, fun a => ⟨U a, id, hU a, (PMF.map_id _).symm, (PMF.map_id _).symm⟩⟩

/-- Nothing is prepared. -/
protected theorem pure (x : A → X) : PreparedFirst 0 (fun a => .pure (x a)) fun a => .pure (x a) :=
  ⟨Unit, _, _, inferInstance, ket (), ket (), ⟨nsq_ket _, nsq_ket _, by simp⟩,
    fun a => ⟨1, fun _ => x a, .one, (PMF.map_const ..).symm, (PMF.map_const ..).symm⟩⟩

theorem mono (h : PreparedFirst δ law law') (le : δ ≤ δ') : PreparedFirst δ' law law' :=
  have ⟨S, _, _, _, ψ, ψ', ⟨unit, unit', near⟩, read⟩ := h
  ⟨S, _, _, ‹_›, ψ, ψ', ⟨unit, unit', near.trans le⟩, read⟩

theorem map (h : PreparedFirst δ law law') (φ : A' → A) (f : A' → X → X') :
    PreparedFirst δ (fun a => (law (φ a)).map (f a)) fun a => (law' (φ a)).map (f a) :=
  have ⟨S, _, _, _, ψ, ψ', near, read⟩ := h
  ⟨S, _, _, ‹_›, ψ, ψ', near, fun a => have ⟨U, rd, hU, e, e'⟩ := read (φ a)
    ⟨U, f a ∘ rd, hU, by simp only [e, PMF.map_comp], by simp only [e', PMF.map_comp]⟩⟩

/-- The operation on the second register may depend on the outcome for the first. -/
theorem bind {next next' : A → X → PMF X'} (h : PreparedFirst δ law law')
    (h' : PreparedFirst δ' (fun p : A × X => next p.1 p.2) fun p => next' p.1 p.2) :
    PreparedFirst (δ + δ') (fun a => (law a).bind (next a)) fun a => (law' a).bind (next' a) := by
  obtain ⟨S, _, _, _, ψ, ψ', ⟨unit, unit', near⟩, read⟩ := h
  obtain ⟨T, _, _, _, φ, φ', ⟨one, one', close⟩, read'⟩ := h'
  refine ⟨S × T, inferInstance, inferInstance, inferInstance, tensorOfTwo ψ φ, tensorOfTwo ψ' φ',
    ⟨by simp [unit, one], by simp [unit', one'],
      (knorm_tensorOfTwo_sub_le unit.le one'.le).trans (add_le_add near close)⟩, fun a => ?_⟩
  obtain ⟨U, rd, hU, e, e'⟩ := read a
  choose U' rd' hU' f f' using fun x => read' (a, x)
  have both {ψ φ} (unit : nsq ψ = 1) (one : nsq φ = 1) :
      (born ((ctl (fun s => U' (rd s)) * U ⊗ₖ 1) *ᵥ tensorOfTwo ψ φ)).map (fun x => rd' (rd x.1) x.2) =
        ((born (U *ᵥ ψ)).map rd).bind fun x => (born (U' x *ᵥ φ)).map (rd' x) := by
    rw [← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, one_mulVec, ctl_mulVec_tensorOfTwo,
      born_dep ((nsq_mulVec_of_isometry _ hU _).trans unit)
      fun _ => (nsq_mulVec_of_isometry _ (hU' _) _).trans one, PMF.bind_map, PMF.map_bind]
    simp only [Function.comp_def, PMF.map_comp]
  exact ⟨_, _, (isUnitary_ctl fun _ => hU' _).mul (hU.kronecker .one), by rw [both unit one, ← e, ← funext f],
    by rw [both unit' one', ← e', ← funext f']⟩

/-- Independent executions. -/
theorem pi [Fintype J] [DecidableEq J] {law law' : A → J → PMF X}
    (h : PreparedFirst δ (fun p : A × J => law p.1 p.2) fun p => law' p.1 p.2) :
    PreparedFirst (Fintype.card J * δ) (fun a => PMF.pi (law a)) fun a => PMF.pi (law' a) := by
  obtain ⟨S, _, _, _, ψ, ψ', ⟨unit, unit', near⟩, read⟩ := h
  refine ⟨J → S, inferInstance, inferInstance, inferInstance, tensorOfFamily fun _ => ψ, tensorOfFamily fun _ => ψ',
    ⟨by simp [unit], by simp [unit'], (knorm_tensorOfFamily_sub_le (fun _ => unit.le) fun _ => unit'.le).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => near).trans_eq (nsmul_eq_mul ..))⟩, fun a => ?_⟩
  choose U rd hU e e' using fun j => read (a, j)
  have all {ψ} (unit : nsq ψ = 1) : (born (piKron U *ᵥ tensorOfFamily fun _ => ψ)).map (fun x j => rd j (x j)) =
      PMF.pi fun j => (born (U j *ᵥ ψ)).map (rd j) := by
    rw [piKron_mulVec_tensorOfFamily, born_tensorOfFamily fun j => (nsq_mulVec_of_isometry _ (hU j) _).trans unit,
      PMF.map_pi]
  exact ⟨_, _, isUnitary_piKron hU, by rw [all unit, ← funext e], by rw [all unit', ← funext e']⟩

end PreparedFirst

end QL.Ket

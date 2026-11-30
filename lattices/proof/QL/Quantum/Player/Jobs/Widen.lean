/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Gate
import QL.Quantum.Ops.Act

/-! # A job on a wider register -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix

theorem Gate.Fits.map {ι κ : Type} (f : ι → κ) {B : ℕ} {g : Gate ι} (h : g.Fits B) : (g.map f).Fits B := by
  cases g with
  | xor => simpa [Gate.map, Gate.Fits] using h
  | _ => exact h

namespace Job

variable (J : Job) {n : ℕ} (h : J.w ≤ n)

/-- The gates on the first wires of a register of `n` wires. -/
@[expose] def wide : List (Gate (Fin n)) := J.gates.map (Gate.map (Fin.castLE h))

theorem fits_wide {B : ℕ} (hJ : J.Fits B) : ∀ g ∈ J.wide h, g.WF ∧ g.Fits B :=
  List.forall_mem_map.2 fun g hg => ⟨(hJ.2.2 g hg).1.map (Fin.castLE_injective h), (hJ.2.2 g hg).2.map _⟩

theorem raw_wide : BinaryTree.list ((J.wide h).map Gate.raw) = J.raw.tl := by
  have same (γ : Gate (Fin J.w)) : (γ.map (Fin.castLE h)).raw = γ.raw := by
    cases γ <;> simp [Gate.map, Gate.raw, Function.comp_def]
  simp [wide, Function.comp_def, same, raw]

/-- The amplitudes on the register after the gates. -/
@[expose] noncomputable def amp : (Fin n → Bool) → ℂ := gatesOp (J.wide h) *ᵥ Ket.ket fun _ => false

variable (wf : ∀ g ∈ J.gates, g.WF)
include wf

/-- The other wires stay zero. -/
private theorem amp_eq : J.amp h = funMatrix (fun v => Function.extend (Fin.castLE h) v fun _ => false) *ᵥ
    (gatesOp J.gates *ᵥ Ket.ket fun _ => false) := by
  have inj : (Fin.castLE h).Injective := Fin.castLE_injective h
  have zero : (Function.extend (Fin.castLE h) (fun _ => false) fun _ => false) = fun _ => false :=
    funext fun _ => by simp [Function.extend]
  have acts : _ = _ := Circ.WF.act_on_ket wf inj (fun _ => false) fun _ => false
  rw [zero, ← (Circ.WF.on wf inj).gatesOp_mulVec, Amp.ket_eq] at acts
  refine acts.trans (funext fun z => ?_)
  simp [Amp.ket_eq, mulVec, dotProduct, funMatrix_apply, Pi.single_apply]

private theorem sum_amp_mul {M : Type} [NonUnitalNonAssocSemiring M] (ν : ℂ → M) (hν : ν 0 = 0) (φ : List Bool → M) :
    ∑ z, ν (J.amp h z) * φ ((List.ofFn z).take J.w) =
      ∑ v, ν ((gatesOp J.gates *ᵥ Ket.ket fun _ => false) v) * φ (List.ofFn v) := by
  have inj : (Fin.castLE h).Injective := Fin.castLE_injective h
  have extend_inj : Function.Injective fun v : Fin J.w → Bool => Function.extend (Fin.castLE h) v fun _ => false :=
    fun v v' e => funext fun i => by simpa [inj.extend_apply] using congrFun e (Fin.castLE h i)
  rw [amp_eq J h wf]
  refine (Fintype.sum_of_injective _ extend_inj _ _ (fun z hz => ?_) fun v => ?_).symm
  · rw [funMatrix_mulVec_of_ne fun v e => hz ⟨v, e.symm⟩, hν, zero_mul]
  · rw [funMatrix_mulVec_apply extend_inj]
    congr 2
    refine List.ext_getElem (by simp [h]) fun i hi _ => ?_
    simpa [Fin.castLE] using (inj.extend_apply v _ ⟨i, by simpa using hi⟩).symm

private theorem nsq_state : nsq (gatesOp J.gates *ᵥ Ket.ket fun _ => false) = 1 := by
  rw [nsq_mulVec_of_isometry _ (Circ.WF.isUnitary wf), Ket.nsq_ket]

open scoped ENNReal in
/-- The first bits measured have the law of the job. -/
theorem sum_amp (φ : List Bool → ℝ≥0∞) :
    ∑ z, .ofReal (‖J.amp h z‖ ^ 2) * φ ((List.ofFn z).take J.w) = ∑' l, J.law l * φ l := by
  rw [sum_amp_mul J h wf (fun c => ENNReal.ofReal (‖c‖ ^ 2)) (by simp) φ, law, PMF.tsum_map_mul, tsum_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [gatesLaw, Ket.born, dite_eq_left (nsq_state J wf)]
  simp

end Job

end QL

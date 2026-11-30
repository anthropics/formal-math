/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Fast
public import QL.Quantum.Listing.Trusted.Two
import QL.Quantum.Ops.Calls.FillPoly

/-! # Coherent calls to given circuits -/

public section

namespace QL

open Alg Common

theorem HFast.bd_cost [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) (hN : PBd Γ N) :
    PBd (Γ.query (fun _ => holeSig) fun i J => (t i).Asked holeAns J) fun p => p.2.1.cost :=
  have ⟨_, hm, cost⟩ := h.cost
  (hN.mul hm).weaken.of_le fun p => Nat.cast_le.1
    ((Alg.Asked.le_total p.2.2).trans (cost p.1))

/-- An algorithm with coherent calls to a circuit that it is given is a quantum algorithm. -/
theorem HFast.prompt [HMode] {Γ : Ctx} {N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)}
    {C : Γ.ι → QuantumCircuit} (h : HFast Γ (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) N c t)
    (hN : PBd Γ N) (hC : Poly Γ C) (wf : ∀ i, (C i).WellFormed) :
    Brisk Γ (fun _ => circAns) (fun i => (t i).subst (Hole.given (C i))) ∧
      ∀ i, ((t i).subst (Hole.given (C i))).Asks circAns fun J => Circ.WF J.gates := by
  have R i := StandsFor.hole_given (wf i)
  obtain ⟨E, hE, ev⟩ := h.events
  have feas : Feas Γ (fun _ => circAns) fun i => (t i).subst (Hole.given (C i)) := by
    have unit := hC.circuit_unit
    have mass := hC.circuit_unit_mass
    have steps := hC.cost_circuit_unit
    have hJ : Poly (Γ.query (fun _ => holeSig) fun i J => (t i).Asked holeAns J) fun p => (p.2.1 : HJob) := .var
    have expanded := ((PBd.const 2).mul (h.bd_cost hN)).of_le fun p => HJob.cost_expand_le (J := p.2.1)
    have job := (hJ.hjob_expand.hjob_fill unit.weaken steps.weaken mass.weaken).hjob_toJob
      ((((PBd.const 16).mul expanded).mul ((PBd.const 1).add steps.weaken)).of_le fun _ => HJob.cost_fill_le)
    exact h.feas.subst (.run job (.list_pad (HJob.polyU_w hJ).weaken .var (.const false)))
      (fun i J _ => (R i).sure J) fun _ _ => trivial
  have single i J : (Hole.given (C i) J).events (.on circAns) ≤ 1 :=
    (Laws.fn_le_const (S := circSig) (x := 0) fun _ _ => le_rfl).trans (by simp)
  exact ⟨feas.brisk ⟨E, hE, fun i => (events_subst_le_one (R i).sure (single i)).trans (ev i)⟩,
    fun i => (R i).asks_subst (h.wf i) fun J hJ => Job.asks_run ((HJob.WF.expand hJ).fill ((wf i).unit 0 0)).toJob⟩

theorem HFast.toBoth [mode : HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) : HFast Γ (mode := mode.both) a o N c t :=
  .mk (mode := mode.both) h.brisk (fun i J asked => (h.wf i J asked).mono HMode.le_both) h.calls h.cost

end QL

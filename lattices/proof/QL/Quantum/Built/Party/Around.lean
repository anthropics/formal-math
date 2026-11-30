/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Serves
import QL.Quantum.Uniform.Template.Flat
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Uniform.Template.Calls

/-! # One run of the given circuit as uniform templates; units for circuits with measurements -/

public section

namespace QL

variable {Q : QCtx} {n a o : Q.par.ι → ℕ}

variable [HMode] [Phase] [Among]

section
variable (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o) {x : ∀ j, Fin (a (Q.π j)) → Bool} (hx : Poly Q.all x)
include hQ ho ha hx

/-- One run of the given circuit on the input `x j`. -/
theorem HCalls.run : HCalls Q a o (fun _ => 3) (fun _ => 1) (fun _ => 1) ⊤
    fun 𝓑 j => (𝓑.socket _ (o (Q.π j))).run (x j) :=
  have fresh := QStg.blank hQ (hQ.poly ho)
  have bits := fresh.tgt
  .born ((HStg.small fresh).seq (.call hQ ha ho hx)) bits (fun _ _ => id) (fun _ _ _ _ _ => trivial) .var bits
    fun _ _ => id

/-- `HCalls.run`; afterward qubits hold the output bits. -/
theorem HCalls.runHeld : HCalls Q a o (fun _ => 3) (fun _ => 1) (fun _ => 1) ⊤
    fun 𝓑 j => ((𝓑.socket _ (o (Q.π j))).run (x j)).shown fun z => enc (List.ofFn z) :=
  have fresh := QStg.blank hQ (hQ.poly ho)
  have bits := fresh.tgt
  .read ((HStg.small fresh).seq (.answered false nofun hQ ha ho hx trivial)).settled_seq bits .var bits
    fun _ _ => id

end

omit [Among] in
theorem Caller.HasLaw.run {a o : ℕ} (β : HBox a o) (x : Fin a → Bool) :
    (((Plug.single β).socket a o).run x).HasLaw (W := β.W) β.adv (β.law x) := by
  have wf := HJob.wf_once o (.ofFn x)
  rw [List.length_ofFn] at wf
  exact HJob.map_padTo_once β x ▸ (HJob.Runs.once Plug.good_single x).hasLaw wf

/-- The unitary circuit that belongs to the circuits `R i 𝓢 x`, as a unit. -/
theorem HCalls.purified {Γ : Ctx} {a o N c r a' o' : Γ.ι → ℕ} {P}
    {R : ∀ i ⦃a o⦄ (𝓢 : Socket a o), (Fin (a' i) → Bool) → Caller 𝓢.W (r i) (Fin (o' i) → Bool)}
    (h : HCalls ((QCtx.of Γ).ext (fun i => Fin (a' i) → Bool) ⊤) a o N c r P
      fun 𝓑 p => R p.1 (𝓑.socket (a p.1) (o p.1)) p.2.1)
    (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a') (ho' : PolyU Γ o') :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (Γ.Bdd fun i m => (T i).cost ≤ (N i + 1) * m) ∧
      ∀ i, ∃ wf : (T i).WF (a i) (o i), ((T i).calls ≤ c i ∧ (T i).r = r i) ∧
        Builds (a i) (o i) (purification (R i)) (T i) ∧
        ∀ β x μ, (R i ((Plug.single β).socket (a i) (o i)) x).HasLaw (W := β.W) β.adv μ →
          (env : Among.ok β.env := by trivial) → ((T i).box wf β).law x = μ := by
  obtain ⟨w, D, hT, cost, spec⟩ := HCalls.unit (R := fun 𝓑 i => R i (𝓑.socket (a i) (o i))) h hΓ ha' ho'
  refine ⟨_, hT, cost, fun i => ?_⟩
  obtain ⟨wf, calls, runs⟩ := spec i
  exact ⟨wf, ⟨calls, rfl⟩, .purification wf runs, fun β x μ law env =>
    ((runs _ (Plug.good_single env)).hasLaw wf x).unique law⟩

end QL

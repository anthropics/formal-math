/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Texts.Calls.Relay
public import QL.Quantum.Texts.Calls.Serves

/-! # Closings: programs follow printed algorithms with coherent calls -/

public section

namespace QL

open Common Alg Machine

variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {u : ι → ℕ}
  {x : ∀ i, α i} {a o N c : ι → ℕ} {t : ∀ i, Alg holeSig (Option (γ i))}

/-- The closing in the model of the papers. -/
theorem HFast.exists_caller [HMode] [Phase] (h : HFast (told u x) a o N c t) (G' : Type := Crypto.Gate) [Gates G']
    [Gates.Matrices G'] [Enc G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Spelling.Polys G'] [Hosts G'] :
    ∃ᵈ (s : Made) (e : ℕ),
      ∀ i {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] (C : QuantumCircuit G) (hC : C.WellFormed)
      (_ : a i = C.inputQubits) (_ : o i = C.outputQubits),
        (∀ Φ, (∀ μ, Below (t i) (holeLaws (C.box hC C.blank E)) μ → Φ μ) →
        s.oalg.Coherent (u i) (x i) C (c i) (N i * (leafCount (x i) + u i + 2) ^ e) Φ G') ∧
      ∀ A, Follows C.inputQubits C.outputQubits A (t i) → s.oalg.Follows C (u i) (x i) A G' := by
  obtain ⟨s, e, H⟩ := h.exists_generates G' (E := E)
  refine ⟨s, e, fun i _ _ _ _ C hC ha ho => ⟨(H i).2 C hC ha ho, fun A follows => ?_⟩⟩
  obtain ⟨script, out, printed, shown⟩ := follows.templates G' (E := E) hC
  exact ⟨script, printed, out, fun κ input given =>
    ((H i).1 κ input given).mono fun l y _ run result => ⟨y, Behavior.to_loose (shown _ _ _ run), result⟩⟩

theorem Display.starts_jobs : jobDisplay.Starts :=
  ⟨fun _ => ⟨[], [], rfl, nofun, .inl ⟨rfl, rfl⟩⟩, fun _ => ⟨[], [], rfl, nofun, .inl ⟨rfl, rfl⟩⟩⟩

/-- The quantum program follows what the algorithm `T` follows, for some circuit in the place of the calls. -/
@[expose] def Common.PolyQuantumProgram.Obeys [HMode] [Phase] {α γ : Type} [Enc α] [Enc γ] (P : PolyQuantumProgram)
    (a o u : ℕ) (x : α) (T : Alg holeSig (Option γ)) : Prop :=
  ∀ A, QL.Follows a o A T → ∃ (𝓢 : Socket a o) (s : Script _), A 𝓢 s ∧ P.Executes s.circuit u x s.text

variable [HMode] {C : ι → QuantumCircuit}
  (h : HFast (told u x) (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) N c t)
  (hN : PBd (told u x) N) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed)
include h hN hC

/-- The jobs are run on the quantum machine. -/
theorem HFast.exists_obeying : ∃ᵈ s : MadeQ, ∀ i,
    (∀ Φ, (∀ μ, Below (t i) (holeLaws ((C i).box (wf i) (C i).blank)) μ → Φ μ) → s.qalg.Returns (u i) (x i) Φ) ∧
      s.qalg.Obeys (C i).inputQubits (C i).outputQubits (u i) (x i) (t i) := by
  obtain ⟨s, H⟩ := h.exists_given hN hC wf
  refine ⟨s, fun i => ⟨(H i).1, fun A follows => ?_⟩⟩
  obtain ⟨script, V, printed, serves⟩ := follows _ (Plug.ready_single (QuantumCircuit.plain_box (wf i)))
  obtain ⟨J, out, jobs⟩ := serves.given
  exact ⟨_, script, printed, _, _,
    (H i).2.mono fun l y run => (jobs _ Display.starts_jobs l _ run).trials_of_jobs⟩

/-- The closing on the quantum machine. -/
theorem HFast.exists_runner : ∃ᵈ s : MadeQ, ∀ i,
    (∀ Φ, (∀ μ, Below (t i) (holeLaws ((C i).box (wf i) (C i).blank)) μ → Φ μ) → s.qalg.Returns (u i) (x i) Φ) ∧
      ∀ A, Follows (C i).inputQubits (C i).outputQubits A (t i) → s.qalg.Follows (C i) (u i) (x i) A := by
  obtain ⟨_, T, fast, spec⟩ := h.exists_relay hC wf
  obtain ⟨s, H⟩ := fast.exists_obeying (C := fun _ => .empty) hN (.const _) fun _ => QuantumCircuit.wf_empty
  exact ⟨s, fun i => ⟨fun Φ hΦ => (H i).1 Φ fun μ below => hΦ μ ((spec i).1 μ below),
    fun A follows => ((H i).2 _ ((spec i).2 A follows)).elim fun _ => id⟩⟩

end QL

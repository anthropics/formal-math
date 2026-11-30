/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Party.Boxes

/-! # Programs that are given a circuit and compute the number `u` in their bounds -/

public section

namespace QL

open Common

namespace Common

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ] {g : Ticker} {u : ℕ} {x : α}

section
variable {G G' : Type} [Gates G] [Gates.Matrices G] [Gates G'] [Gates.Matrices G'] [Enc G']
  {C : QuantumCircuit G} {ε : ℝ} {A : Printed (Option β)} (finds : g.Finds u x)
include finds

omit [Gates.Matrices G'] in
theorem PolyOracleProgram.RunsTemplates.after {P : PolyOracleProgram} {L : OracleClass (Template G') fun _ => List Bool}
    {ok Q T} {Φ : PMF (Option γ) → Prop} (h : P.RunsTemplates u x L ok Q T Φ) :
    PolyOracleProgram.RunsTemplates (P.after g) u x L ok Q T Φ :=
  ⟨h.runs.after finds, h.calls.after finds h.runs.halts, h.size.after finds h.runs.halts⟩

theorem PolyOracleProgram.Follows.after {P : PolyOracleProgram} (h : P.Follows C u x A G') (halts : P.Halts u x) :
    PolyOracleProgram.Follows C u x A (P.after g) G' :=
  have ⟨s, printed, out, behaves⟩ := h
  ⟨s, printed, out, behaves.after finds halts⟩

theorem PolyOracleProgram.FollowsOver.after {P : PolyOracleProgram} (h : P.FollowsOver G' ε C u x A)
    (halts : P.Halts u x) :
    PolyOracleProgram.FollowsOver G' ε C (P.after g) u x A :=
  have ⟨s, out, N, δ, small, printed, behaves⟩ := h
  ⟨s, out, N, δ, small, printed, behaves.after finds halts⟩

omit [Gates.Matrices G'] in
theorem PolyOracleProgram.OnCopies.after {P : PolyOracleProgram} {a o w k : ℕ} {U : Density.StepList (a + o + w) G'}
    {follows : Alg (Ask (Template G') fun _ => List Bool) (Option β) → QuantumCircuit G' → Prop}
    (h : P.OnCopies k U u x follows) (halts : P.Halts u x) : PolyOracleProgram.OnCopies k U (P.after g) u x follows :=
  h.imp fun _ runs => ⟨runs.1, runs.2.after finds halts⟩

variable {P : PolyQuantumProgram} {Φ : PMF (Option β) → Prop}

theorem PolyQuantumProgram.Executes.after {S : Interface} {R : ∀ q, Trial (S.Answer q)} {t : Alg S (Option β)}
    (h : P.Executes R u x t) (halts : P.Returns u x Φ) : PolyQuantumProgram.Executes R (P.after g) u x t :=
  have ⟨m, read, behaves⟩ := h
  ⟨m, read, behaves.after finds halts⟩

theorem PolyQuantumProgram.Follows.after {C : QuantumCircuit} (h : P.Follows C u x A) (halts : P.Returns u x Φ) :
    PolyQuantumProgram.Follows (P.after g) C u x A :=
  h.imp fun _ runs => ⟨runs.1, runs.2.after finds halts⟩

theorem PolyQuantumProgram.FollowsOver.after (h : P.FollowsOver ε C u x A) (halts : P.Returns u x Φ) :
    PolyQuantumProgram.FollowsOver ε C (P.after g) u x A :=
  h.imp fun _ runs => ⟨runs.1, runs.2.after finds halts⟩

end

/-- The guest finds `u` whatever stands beside `x` in the input. -/
@[expose] def Ticker.FindsBeside (g : Ticker) (u : ℕ) (x : α) : Prop := ∀ v : BinaryTree, g.Finds u (x, v)

theorem Ticker.FindsBeside.at (h : g.FindsBeside u x) (y : β) : g.Finds u (x, y) := h (enc y)

/-- The three programs behind the guest. -/
@[expose] def QProg.after (P : QProg) (g : Ticker) : QProg :=
  ⟨⟨P.calls.alg.after g, P.calls.exponent⟩, P.given.after g, P.device.after g⟩

theorem QProg.untold_after (P : QProg) (g : Ticker) : (P.after g).Untold := ⟨rfl, rfl, rfl⟩

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {P : QProg} (finds : g.FindsBeside u x)
include finds

theorem QBox.access_after {Φ : PMF (Option γ) → Prop} : {b : QBox G} → b.access P u x Φ → b.access (P.after g) u x Φ
  | calls .., h => PolyOracleProgram.RunsTemplates.after (finds.at _) h
  | given .., h => PolyQuantumProgram.Returns.after (finds.at _) h
  | device .., h => PolyOracleProgram.Runs.after (finds.at _) h

theorem Access.Near.access_after {b : QBox G} {L : ℕ} {K : PMF γ} (h : Access.Near b.access P u x L K) :
    Access.Near b.access (P.after g) u x L K := fun Φ near => QBox.access_after finds (h Φ near)

/-- The programs halt with every circuit. -/
theorem QProg.FollowsOver.after [Density.Cnot G] {ε : ℝ} {A : Printed β} (h : P.FollowsOver G ε u x A)
    (halts : ∀ b : QBox G, b.access P u x fun _ : PMF (Option β) => True) : (P.after g).FollowsOver G ε u x A :=
  ⟨fun C wf => ⟨(h.1 C wf).1.after (finds.at _) (halts (.calls C wf C.blank.state)).runs.halts,
    (h.1 C wf).2.after (finds.at _) (halts (.given C wf))⟩,
    fun D => (h.2 D).after (finds.at _) (halts (.device D _ (Density.isState_zero D.adviceQubits))).halts⟩

end Common

namespace Common

variable {ι : Type} {u : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}

/-- One guest finds `u i` from `x i`, whatever else is given. -/
theorem exists_ticker_beside (hu : Poly (.given x) u) : ∃ᵈ g : Ticker, ∀ i, g.FindsBeside (u i) (x i) :=
  have input : Poly (.given fun p : ι × BinaryTree => (x p.1, p.2)) fun p => (x p.1, p.2) := .given
  have ⟨g, finds⟩ := exists_ticker_given (u := fun p : ι × BinaryTree => u p.1) (hu.le input.fst.le_given)
  ⟨g, fun i v => finds (i, v)⟩

/-- Three programs that are made from a text, behind the guest. -/
abbrev MadeBoxAfter : Type := Ticker × MadeBox

/-- The three programs. -/
@[expose] def MadeBoxAfter.prog (s : MadeBoxAfter) : QProg := s.2.prog.after s.1

theorem MadeBoxAfter.untold (s : MadeBoxAfter) : s.prog.Untold := QProg.untold_after ..

end Common

variable {ι : Type} {u L : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
  {x : ∀ i, α i} {A : ∀ i, Printed (γ i)} {Spec : ∀ i ⦃a o⦄, HBox a o → PMF (γ i) → Prop}
  {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G] [Density.Cnot G]
  [Density.Cnot.Poly G] {few}

/-- The closing as `exists_over`; the programs compute `u`. -/
theorem Steered.exists_over_untold (h : Steered (told u x) A Spec (fun i => L i + 1) few) (hL : PolyU (told u x) L)
    (hu : Poly (.given x) u) {Claim : ∀ i, QBox G → PMF (γ i) → Prop}
    (calls : ∀ i C wf σ K, Spec i (C.boxM wf σ) K → Claim i (.calls C wf σ) K)
    (given : ∀ i C wf K, Spec i (C.box wf C.blank) K → Claim i (.given C wf) K)
    (device : ∀ i D σ hσ (𝓜 : HMix D.input.length D.output.length) K,
      (∀ (I O : Type) [Enc I] rd, 𝓜.purify.answer (I := I) (O := O) rd = D.ask σ rd) → Spec i 𝓜.purify K →
        Claim i (.device D σ hσ) K) :
    ∃ᵈ s : MadeBoxAfter, ∀ i, s.prog.FollowsOver G (2⁻¹ ^ (L i + 1)) (u i) (x i) (A i) ∧
      ∀ b, ∃ K, Claim i b K ∧ Access.Near b.access s.prog (u i) (x i) (L i) K :=
  have ⟨g, finds⟩ := exists_ticker_beside hu
  have ⟨s, closed⟩ := h.exists_over hL calls given device
  ⟨(g, s), fun i => ⟨(closed i).1.after (finds i) fun b =>
      ((closed i).2 b).elim fun _ run => run.2 _ fun _ _ => trivial,
    fun b => ((closed i).2 b).imp fun _ run => ⟨run.1, run.2.access_after (finds i)⟩⟩⟩

end QL

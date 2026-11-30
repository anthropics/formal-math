/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Close.Access
public import QL.Quantum.Texts.Close.Copies
import QL.Quantum.Texts.Close.Gates
import QL.Quantum.Density.Read
public import QL.Quantum.Built.Party.Device
import QL.Quantum.Texts.Close.Bounds

/-! # Closings: the programs that are given a circuit follow a printed algorithm -/

public section

namespace QL

open Common Alg

/-- An algorithm with coherent calls follows `A i`; with the box `β`, its output is near a law `K` with `Spec i β K`.
The pair `few` bounds the numbers of calls and of copies of the advice; `mode` says which templates are admitted. -/
structure Steered (Γ : Ctx) {γ : Γ.ι → Type} [∀ i, Enc (γ i)] (A : ∀ i, Printed (γ i))
    (Spec : ∀ i ⦃a o⦄, HBox a o → PMF (γ i) → Prop) (L : Γ.ι → ℕ) (few : Option (ℕ × ℕ) := none)
    (mode : HMode := .plain) : Prop where
  run : ∀ {Δ : Ctx} [Δ.Metered] {φ : Δ.ι → Γ.ι} {a o : Δ.ι → ℕ}, Δ.Le Γ φ → (QCtx.of Δ).Ok → PolyU Δ a → PolyU Δ o →
    ∃ c T, PBd Δ c ∧ HFast (mode := mode) Δ a o (fun _ => 1) c T ∧
      (∀ k ∈ few, ∀ j, c j ≤ k.1 ∧ (T j).total holeAns HJob.r ≤ k.2) ∧ ∀ j,
      (letI := mode; Follows (a j) (o j) (A (φ j)) (T j)) ∧ ∀ β : HBox (a j) (o j), ∃ K ν : PMF _,
        Spec (φ j) β K ∧ ν.totalVariation K ≤ 1 / 2 ^ L (φ j) ∧ (T j).Dist (holeLaws β) ν

local_rules [le] Steered

theorem Follows.some [HMode] {a o : ℕ} {β : Type} {A : Printed β} {T} (h : Follows a o A T) :
    Follows a o (A.within fun t => t.bind fun y => .pure (some y)) (T.bind fun y => .pure (some y)) :=
  h.within fun serves => serves.bind fun _ _ => .pure _

variable {ι : Type} {u L : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  {x : ∀ i, α i} {A : ∀ i, Printed (γ i)} {Spec : ∀ i ⦃a o⦄, HBox a o → PMF (γ i) → Prop} [∀ i, Enc.Injective (γ i)]

/-! ## The closing: words stand in the place of the gates that are missing -/

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G] {few : Option (ℕ × ℕ)}
  (h : Steered (told u x) A Spec (fun i => L i + 1) few) (hL : PolyU (told u x) L)

private theorem tv_le_of_halves {β : Type} {μ ν K : PMF β} {L : ℕ} (h : μ.totalVariation ν ≤ (2⁻¹ ^ (L + 1) : NNReal))
    (h' : ν.totalVariation K ≤ 1 / 2 ^ (L + 1)) : μ.totalVariation K ≤ 1 / 2 ^ L := by
  refine (PMF.tv_triangle ..).trans ((add_le_add h h').trans_eq ?_)
  push_cast
  rw [inv_pow, ← one_div, pow_succ, ← div_div, add_halves]

private theorem total_some_le {β : Type} {T : Alg holeSig β} {k : ℕ} (h : T.total holeAns HJob.r ≤ k) :
    (T.bind fun y => .pure (some y)).total holeAns HJob.r ≤ k :=
  (total_bind_le h fun _ _ => (total_pure _).le).trans_eq (add_zero _)

include h hL

/-- The circuit is an oracle that the program calls. -/
theorem Steered.exists_calls_over : ∃ᵈ s : Made × ℕ, ∀ i (C : Common.QuantumCircuit G) (wf : C.WellFormed),
    (caller s).1.FollowsOver G (2⁻¹ ^ (L i + 1)) C (u i) (x i, unary C.inputQubits, unary C.outputQubits)
      ((A i).within fun t => t.bind fun y => .pure (some y)) ∧
    ∀ σ, (∃ K, Spec i (C.boxM wf σ) K ∧ Access.Near (circuitAccess C σ) (caller s) (u i) (x i) (L i) K) ∧ ∀ k ∈ few,
      s.1.oalg.Spends (u i) (x i, unary C.inputQubits, unary C.outputQubits) (C.specWithState σ G) Template.calls k.1 ∧
      s.1.oalg.Spends (u i) (x i, unary C.inputQubits, unary C.outputQubits) (C.specWithState σ G)
      Template.registerCount k.2 := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.plain
  obtain ⟨le, ha, ho⟩ := toldBox_le (u := u) (x := x)
  obtain ⟨c, T, hc, fast, bounds, spec⟩ := h.run le .given ha ho
  obtain ⟨_, -, events⟩ := fast.events
  obtain ⟨s, e, closed⟩ := (fast.map (f := fun _ => some) Poly.var.some).exists_callerM_over G
    (HMode.plain.gates G) .none HMode.le_over (hL.le le).un_succ
  obtain ⟨d, bound⟩ := hc.exists_le_told_pow e
  refine ⟨(s, d), fun i C wf =>
    ⟨(closed (i, C.inputQubits, C.outputQubits) C wf rfl rfl).2 _ (spec (i, C.inputQubits, C.outputQubits)).1.some,
      fun σ => ?_⟩⟩
  obtain ⟨K, ν, claim, near, law⟩ := (spec (i, C.inputQubits, C.outputQubits)).2 (C.boxM wf σ)
  obtain ⟨_, within, coherent, copies⟩ := (closed (i, C.inputQubits, C.outputQubits) C wf rfl rfl).1 σ
  obtain ⟨μ, noisy, rfl⟩ := within.of_map (events _)
  exact ⟨⟨K, claim, fun Φ hΦ => (coherent Φ (hΦ μ (tv_le_of_halves (noisy.tv_le (fast.wf _) law) near))).mono
    (fun _ plain => plain.1) (bound _).1 (bound _).2 fun _ => id⟩,
    fun k hk => ⟨(coherent ⊤ trivial).calls.mono (bounds k hk _).1, copies _ (total_some_le (bounds k hk _).2)⟩⟩

/-- The circuit is computed from the input and run on the quantum machine. -/
theorem Steered.exists_written_over {C : ι → Common.QuantumCircuit G} (hC : Poly (told u x) C)
    (wf : ∀ i, (C i).WellFormed) :
    ∃ᵈ s : MadeQ, ∀ i, s.qalg.FollowsOver (2⁻¹ ^ (L i + 1)) (C i) (u i) (x i)
        ((A i).within fun t => t.bind fun y => .pure (some y)) ∧
      ∃ K, Spec i ((C i).box (wf i) (C i).blank) K ∧
        Access.Near @PolyQuantumProgram.Returns s.qalg (u i) (x i) (L i) K := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.plain
  let Δ := (told u x).ext _ fun i D => D = C i
  have kept : Poly Δ fun j => C j.1 := Poly.var.congr fun j => j.2.2
  obtain ⟨c, T, -, fast, -, spec⟩ :=
    h.run (Δ := Δ) Ctx.Le.refl.ext (QCtx.Ok.given.extPar ..) kept.circuit_a kept.circuit_o
  obtain ⟨_, -, events⟩ := fast.events
  let known i : Δ.ι := ⟨i, C i, rfl⟩
  have whole :
      HFast Δ (fun j => (C j.1).inputQubits) (fun j => (C j.1).outputQubits) (fun _ => 1) (fun j => c (known j.1))
      fun j => (T (known j.1)).bind fun y => .pure (some y) :=
    (fast.map (f := fun _ => some) Poly.var.some).le (φ := fun j : Δ.ι => known j.1)
      (Ctx.Le.refl.ext.cut (P := fun i D => D = C i) kept fun _ => rfl)
  obtain ⟨s, closed⟩ := HFast.exists_runner_over (HMode.plain.gates G) .none (c := fun i => c (known i))
    (t := fun i => (T (known i)).bind fun y => .pure (some y)) HMode.le_over whole hL.un_succ (.const 1) hC wf
  refine ⟨s, fun i => ⟨(closed i).2 _ (spec (known i)).1.some, ?_⟩⟩
  obtain ⟨K, ν, claim, near, law⟩ := (spec (known i)).2 ((C i).box (wf i) (C i).blank)
  obtain ⟨_, within, returns⟩ := (closed i).1
  obtain ⟨μ, noisy, rfl⟩ := within.of_map (events _)
  exact ⟨K, claim, fun Φ hΦ => returns Φ (hΦ μ (tv_le_of_halves (noisy.tv_le (fast.wf _) law) near))⟩

/-- The circuit is part of the input. -/
theorem Steered.exists_given_over : ∃ᵈ s : MadeQ, ∀ i (C : Common.QuantumCircuit G) (wf : C.WellFormed),
    s.qalg.FollowsOver (2⁻¹ ^ (L i + 1)) C (u i) (x i, C) ((A i).within fun t => t.bind fun y => .pure (some y)) ∧
      ∃ K, Spec i (C.box wf C.blank) K ∧ Access.Near @PolyQuantumProgram.Returns s.qalg (u i) (x i, C) (L i) K := by
  let Δ := told (ι := ι × {C : Common.QuantumCircuit G // C.WellFormed}) (fun j => u j.1) fun j => (x j.1, j.2.1)
  have inp : Poly Δ fun j => (UnaryNumber.mk (u j.1), x j.1, j.2.1) := .given
  have le : Δ.Le (told u x) (·.1) := (inp.fst.mk inp.snd.fst).le_given
  obtain ⟨s, written⟩ := (h.le le).exists_written_over (hL.le le) inp.snd.snd fun j => j.2.2
  exact ⟨s, fun i C wf => written (i, ⟨C, wf⟩)⟩

/-- The unitary circuit `U i` is computed from the input; circuits with copies of it are run on copies of a state of
`k i` qubits. -/
theorem Steered.exists_copies_over {a o w k : ι → ℕ} {U : ∀ i, Density.StepList (a i + o i + w i) G}
    (hU : Poly (told u x) U) (ha : PolyU (told u x) a) (ho : PolyU (told u x) o) (hw : PolyU (told u x) w)
    (hk : PolyU (told u x) k) (fits : ∀ i, k i ≤ w i) : ∃ᵈ s : Made, ∀ i,
      s.oalg.FollowsOn (k i) (U i) (2⁻¹ ^ (L i + 1)) (u i) (x i)
        ((A i).within fun t => t.bind fun y => .pure (some y)) ∧
      ∀ (G₀ : Type) [Gates G₀] [Gates.Matrices G₀] [Gates.Lawful G₀] steps
        (spelt : (Common.QuantumCircuit.mk (G := G₀) (a i) (o i) (w i) steps).SpeltAs (U i)) σ (hσ : Density.IsState σ),
        (∃ K, Spec i (spelt.box hσ (fits i)) K ∧ Access.Near (oracleAccess (Density.laboratory σ G)) s.oalg (u i)
          (x i) (L i) K) ∧
          ∀ most ∈ few, s.oalg.Spends (u i) (x i) (Density.laboratory σ G).spec Density.Routine.copyCount most.2 := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.plain
  obtain ⟨c, T, -, fast, bounds, spec⟩ := h.run .refl .given ha ho
  obtain ⟨_, -, events⟩ := fast.events
  obtain ⟨s, closed⟩ := (fast.map (f := fun _ => some) Poly.var.some).exists_onCopies (HMode.plain.gates G) .none
    HMode.le_over hL.un_succ (.const 1) hU hk hw fits
  refine ⟨s, fun i => ⟨(closed i).2 _ (spec i).1.some, fun _ _ _ _ steps spelt σ hσ => ?_⟩⟩
  obtain ⟨K, ν, claim, near, law⟩ := (spec i).2 (spelt.box hσ (fits i))
  obtain ⟨_, within, runs, copies, -⟩ := (closed i).1 _ _ spelt σ hσ
  obtain ⟨μ, noisy, rfl⟩ := within.of_map (events _)
  exact ⟨⟨K, claim, fun Φ hΦ => runs Φ (hΦ μ (tv_le_of_halves (noisy.tv_le (fast.wf _) law) near))⟩,
    fun most mem => copies _ (total_some_le (bounds most mem _).2)⟩

variable [Density.Cnot G] [Density.Cnot.Poly G]

/-- The circuit is a device that is part of the input and acts on copies of a state. -/
theorem Steered.exists_device_over : ∃ᵈ s : Made, ∀ i (D : Density.Device G),
    s.oalg.FollowsOn (a := D.input.length) (o := D.output.length) D.adviceQubits D.called (2⁻¹ ^ (L i + 1)) (u i)
    (x i, D)
      ((A i).within fun t => t.bind fun y => .pure (some y)) ∧
    ∀ σ (hσ : Density.IsState (a := D.adviceQubits) σ),
      (∃ K, Spec i (D.box hσ) K ∧ Access.Near (oracleAccess (Density.laboratory σ G)) s.oalg (u i) (x i, D) (L i) K) ∧
        ∀ k ∈ few, s.oalg.Spends (u i) (x i, D) (Density.laboratory σ G).spec Density.Routine.copyCount k.2 := by
  let Δ := told (ι := ι × Density.Device G) (fun j => u j.1) fun j => (x j.1, j.2)
  have inp : Poly Δ fun j => (UnaryNumber.mk (u j.1), x j.1, j.2) := .given
  have le : Δ.Le (told u x) (·.1) := (inp.fst.mk inp.snd.fst).le_given
  obtain ⟨ha, hb, steps, ins, outs⟩ := Density.poly_device inp.snd.snd
  obtain ⟨s, copies⟩ := (h.le le).exists_copies_over (hL.le le) (Density.poly_called inp.snd.snd) ins.un_length
    outs.un_length (by poly) ha fun j => j.2.a_le_width
  exact ⟨s, fun i D => ⟨(copies (i, D)).1, (copies (i, D)).2 _ _ D.speltAs_boxed⟩⟩

/-- The closing over any set of gates that has a kit: the three programs follow `A`. -/
theorem Steered.exists_over {Claim : ∀ i, QBox G → PMF (γ i) → Prop}
    (calls : ∀ i C wf σ K, Spec i (C.boxM wf σ) K → Claim i (.calls C wf σ) K)
    (given : ∀ i C wf K, Spec i (C.box wf C.blank) K → Claim i (.given C wf) K)
    (device : ∀ i D σ hσ (𝓜 : HMix D.input.length D.output.length) K,
      (∀ (I O : Type) [Enc I] rd, 𝓜.purify.answer (I := I) (O := O) rd = D.ask σ rd) → Spec i 𝓜.purify K →
        Claim i (.device D σ hσ) K) :
    ∃ᵈ s : MadeBox, ∀ i, s.prog.FollowsOver G (2⁻¹ ^ (L i + 1)) (u i) (x i) (A i) ∧
      ∀ b, ∃ K, Claim i b K ∧ Access.Near b.access s.prog (u i) (x i) (L i) K := by
  obtain ⟨s₁, h₁⟩ := h.exists_calls_over (G := G) hL
  obtain ⟨s₂, h₂⟩ := h.exists_given_over (G := G) hL
  obtain ⟨s₃, h₃⟩ := h.exists_device_over (G := G) hL
  refine ⟨(s₁, s₂, s₃), fun i => ⟨⟨fun C wf => ⟨(h₁ i C wf).1, (h₂ i C wf).1⟩, fun D => (h₃ i D).1⟩, ?_⟩⟩
  rintro (⟨C, wf, σ⟩ | ⟨C, wf⟩ | ⟨D, σ, hσ⟩)
  · exact ((h₁ i C wf).2 σ).1.imp fun K H => ⟨calls _ _ _ _ K H.1, H.2⟩
  · exact (h₂ i C wf).2.imp fun K H => ⟨given _ _ _ K H.1, H.2⟩
  · let 𝓜 := D.boxed.mixture D.speltAs_boxed.wf (D.boxed.padded hσ D.a_le_width)
    exact ((h₃ i D).2 σ hσ).1.imp fun K H => ⟨device _ _ _ _ 𝓜 K (fun _ _ _ => D.answer_box hσ _) H.1, H.2⟩

end QL

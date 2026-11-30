/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Close.Copies
public import QL.Quantum.Expand.Routine
public import QL.Quantum.Built.Universal.Untold
public import QLStatement.Base.Tie.Given.Sent
import QL.Quantum.Closings.Passage
import QL.Quantum.Texts.Gates.Assemble

/-! # A program that is given the circuit writes each template out, in polynomial time, and has it run gate by gate -/

public section

namespace QL

open Common Density Alg Tape

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Letters G] [Letters.Fast G] {Γ : Ctx}

namespace Expand

/-! ## The routine is computed in polynomial time -/

omit [Gates G] [Gates.Matrices G] [Enc G] [Letters G] [Letters.Fast G] in
/-- The gate of the machine for a number of controls. -/
private theorem poly_flipGate {n : Γ.ι → ℕ} (hn : Poly Γ n) : Poly Γ fun i => flipGate (n i) :=
  ((hn.eq (.const 0)).ite' (.const Crypto.Gate.x) ((hn.eq (.const 1)).ite' (.const Crypto.Gate.cnot)
    (.const Crypto.Gate.ccx))).congr fun i => by rcases n i with _ | _ | _ <;> rfl

/-- NOT, CNOT and Toffoli gates on numbered qubits, as gates of `G`. -/
private theorem poly_flips {N : Γ.ι → ℕ} [∀ i, NeZero (N i)] {l : Γ.ι → Toff ℕ} (hN : Poly Γ N) (hl : Poly Γ l) :
    Poly Γ fun i => flips G (N i) (l i) := by
  let Δ := Γ.ext _ fun i g => g ∈ l i
  have gate : Poly Δ fun p => (p.2.1 : List ℕ × ℕ) := .var
  have letter : Poly Δ fun p => Letters.letter (G := G) (flipGate p.2.1.1.length) :=
    Letters.Fast.letter (poly_flipGate gate.fst.list_length)
  have qubits : Poly Δ fun p => (p.2.1.1 ++ [p.2.1.2]).map (Fin.ofNat (N p.1)) :=
    (gate.fst.list_append (gate.snd.cons .nil)).list_map (.fin_ofNat hN.weaken⁺ .var)
  have placed : Poly Δ fun p => (Letters.letter (G := G) (flipGate p.2.1.1.length)).toList.flatMap
      (Placed.on · ((p.2.1.1 ++ [p.2.1.2]).map (Fin.ofNat (N p.1)))) :=
    letter.option_toList.list_flatMap (.placed_on .var (Letters.polyU_arity .var).toPoly qubits.weaken)
  refine hl.list_flatMap ((placed.list_map (f := fun _ => Step.gate) (poly_gate .var)).congr fun p => ?_)
  rw [← show some (flipLetter G _) = _ from Option.some_get _, Option.toList_some, List.flatMap_singleton]

omit [Gates.Matrices G] [Letters G] [Letters.Fast G] in
/-- A copy of the gates or of their inverses, on qubits whose numbers `f` are computed one by one. -/
private theorem poly_copied {n N : Γ.ι → ℕ} {inv : Γ.ι → Bool} {e : ∀ i, Fin (n i) ↪ Fin (N i)}
    {C : ∀ i, List (Placed (n i) G)} {f : Γ.ι → ℕ → ℕ} (hinv : Poly Γ inv) (hC : Poly Γ C)
    (hf : Poly (Γ.all fun _ => ℕ) fun p => f p.1 p.2.1) (numbers : ∀ i q, (e i q).1 = f i q) :
    Poly Γ fun i => copied (inv i) (e i) (C i) := by
  have gates : Poly Γ fun i => (C i).map Step.gate := hC.list_map (poly_gate .var)
  refine (hinv.cond_bool (poly_inv gates).weakenSub gates.weakenSub).list_map
    (poly_along_of (f := fun p => f p.1) .var ?_ fun p => numbers p.1)
  exact hf.feed (f := fun i q => f i q) Ctx.Le.refl.ext.ext .var fun _ => trivial

section
variable {F : Γ.ι → Frame} (ha : PolyU Γ fun i => (F i).a) (ho : PolyU Γ fun i => (F i).o)
  (hw : PolyU Γ fun i => (F i).w) (hr : PolyU Γ fun i => (F i).r) (ht : PolyU Γ fun i => (F i).t)
include ha ho hw hr

/-- The wires are moved to the port, the gates are copied, and the wires are moved back. -/
private theorem poly_call {C : ∀ i, List (Placed ((F i).a + (F i).o + (F i).w) G)}
    {c : ∀ i, Bool × List (Fin (F i).t) × List (Fin (F i).t) × Fin (F i).r} (all : Poly Γ fun i => (F i).all)
    (hC : Poly Γ C) (hc : Poly Γ c) :
    Poly Γ fun i => (F i).steps (C i) (.call (c i).1 (c i).2.1 (c i).2.2.1 (c i).2.2.2) := by
  have wires : Poly Γ fun i => ((c i).2.1 ++ (c i).2.2.1).map (·.1) :=
    (hc.snd.fst.list_append hc.snd.snd.fst).list_map Poly.var.fin_val
  have plug : Poly Γ fun i => (F i).plugging (((c i).2.1 ++ (c i).2.2.1).map (·.1)) := by
    poly [Frame.plugging, swaps, Frame.wire, Frame.port]
  have register : Poly Γ fun i => (c i).2.2.2.1 := hc.snd.snd.snd.fin_val
  have copy : Poly Γ fun i => copied (c i).1 ((F i).placeAt (c i).2.2.2) (C i) :=
    poly_copied (f := fun i => (F i).place (c i).2.2.2) hc.fst hC
      (by poly [Frame.place, Frame.port, Frame.hidden]) fun _ _ => rfl
  exact ((poly_flips all plug).list_append copy).list_append (poly_flips all plug.list_reverse)

include ht in
/-- The gates for a step: a gate, a call, a test for `|0⟩` or an exchange. -/
private theorem poly_steps {C : ∀ i, List (Placed ((F i).a + (F i).o + (F i).w) G)}
    {s : ∀ i, Template.Step (F i).t (F i).r G} (hC : Poly Γ C) (hs : Poly Γ s) :
    Poly Γ fun i => (F i).steps (C i) (s i) := by
  have all : Poly Γ fun i => (F i).all := by poly [Frame.all, Frame.further]
  let gate i g := (F i).steps (C i) (.gate g)
  let call i (c : Bool × List _ × List _ × _) := (F i).steps (C i) (.call c.1 c.2.1 c.2.2.1 c.2.2.2)
  let zero i (c : _ × _) := (F i).steps (C i) (.zero c.1 c.2)
  let swap i (c : _ × _ × _) := (F i).steps (C i) (.swap c.1 c.2.1 c.2.2)
  refine (Poly.sum_elim (f := gate) (g := fun i => Sum.elim (call i) (Sum.elim (zero i) (swap i)))
    (poly_template_view hs) ?gate (.sum_elim .var ?call (.sum_elim .var ?zero ?swap))).congr
    fun i => by cases s i <;> rfl
  case gate =>
    exact poly_copied (f := fun p q => (F p.1).wire q) (.const _) (Poly.var.cons .nil)
      (by poly [Frame.wire, Frame.port]) fun _ _ => rfl
  case call =>
    exact poly_call ha.weaken⁺ ho.weaken⁺ hw.weaken⁺ hr.weaken⁺ all.weaken⁺ hC.weaken⁺ .var
  case zero =>
    exact poly_flips all.weaken⁺ (by poly [Frame.testing, links, Frame.conj, Frame.wire, Frame.port, Frame.hidden])
  case swap =>
    exact poly_flips all.weaken⁺ (by poly [Frame.swapping, swaps, Frame.wire, Frame.port, Frame.hidden])

end

omit [Letters.Fast G] in
/-- The wires of the template are measured. -/
private theorem copies_out (T : Template G) (D : Common.QuantumCircuit G) :
    (routine T D).out.map (·.1) = List.ofFn fun j : Fin T.qubits => (frame T D).wire j := List.map_ofFn

/-- The template is written out in time polynomial in its size and in that of the circuit. -/
theorem poly_routine {T : Γ.ι → Template G} {D : Γ.ι → Common.QuantumCircuit G} (hT : Poly Γ T) (hD : Poly Γ D)
    (size : PBd Γ fun i => (T i).size) : Poly Γ fun i => routine (T i) (D i) := by
  have ht := polyU_template_w hT
  have hr := polyU_template_r hT
  have ha := hD.circuit_a
  have ho := hD.circuit_o
  have hw := hD.circuit_w
  have steps : Poly Γ fun i => (routine (T i) (D i)).circuit :=
    (poly_template_steps hT size).list_flatMap (f := fun i => (frame (T i) (D i)).steps (D i).gates)
      (poly_steps ha.weaken ho.weaken hw.weaken hr.weaken ht.weaken hD.circuit_placed.weaken .var)
  have further : PolyU Γ fun i => (frame (T i) (D i)).further := by poly [Frame.further, frame]
  have out : Poly Γ fun i => List.ofFn fun j : Fin (T i).qubits => (frame (T i) (D i)).wire j :=
    .list_ofFn ht (by poly [Frame.wire, Frame.port, frame])
  exact hr.mk (further.mk (steps.mk (out.congr fun i => (copies_out (T i) (D i)).symm)))

omit [Letters.Fast G] in
/-- The oracle that runs circuits on `|0⟩` answers the routine as the oracle for templates answers the template. -/
private theorem law_routine [Gates.Lawful G] {T : Template G} {D : Common.QuantumCircuit G} (hD : D.WellFormed) :
    laboratory (.basis 0) G (routine T D) ∈ D.spec G T := by
  rw [← Common.QuantumCircuit.specWithState_blank, ← state_blank]
  exact law_routine_mem hD _ T

end Expand

/-! ## The closing -/

omit [Letters G] [Letters.Fast G] in
/-- One qubit is measured for each wire of the template. -/
theorem Common.Copies.length_out {T : Template G} {D : Common.QuantumCircuit G} {Z R} (h : Copies T D Z R) :
    R.out.length = T.qubits := by simpa using congrArg List.length h.measured

omit [Letters G] [Letters.Fast G] in
theorem Common.BitwiseOracleProgram.Sends.imp {α γ : Type} [Enc α] [Enc γ] {P : BitwiseOracleProgram} {u w : ℕ} {x : α}
    {C : Common.QuantumCircuit G} {Φ Φ' : PMF (Option γ) → Prop} (h : P.Sends u x w C Φ) (imp : ∀ μ, Φ μ → Φ' μ) :
    P.Sends u x w C Φ' :=
  BitwiseOracleProgram.Runs.imp h (fun _ => imp _) u.cast_nonneg le_rfl

/-- The closing for a program that is given the circuit `C i` and computes `u`: it writes the templates of the jobs out.
The width of the lines is not used. -/
theorem Common.exists_sender [Gates.Lawful G] [HMode] [Phase] [Spelling G] {E : HEnv} [Spelling.Sound G E]
    [Spelling.Polys G] [Hosts G] {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {u N c : ι → ℕ} {C : ι → Common.QuantumCircuit G}
    {t : ∀ i, Alg holeSig (Option (γ i))}
    (h : HFast (untoldCtx u x) (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) N c t)
    (hN : PBd (untoldCtx u x) N) (hu : Poly (untoldCtx u x) u) (hC : Poly (untoldCtx u x) C)
    (wf : ∀ i, (C i).WellFormed) :
    ∃ᵈ (s : Source × ℕ) (d : ℕ), ∀ i, 1 ≤ u i → let W := (bitSize (x i) + u i + 2) ^ d
      (∀ Φ, (∀ μ, Below (t i) (holeLaws ((C i).box (wf i) (C i).blank E)) μ → Φ μ) →
        (asker s).Sends (u i) (x i) W (C i) Φ) ∧
      (asker s).SendsWritten (x i) W (C i) (Expand.glue G) ((t i).subst (Hole.trusted · G)) := by
  let τ i := (t i).subst (Hole.trusted · G)
  obtain ⟨M, hM, asks⟩ := h.exists_templates (G := G) hN
  have fast := h.fast_sent (write := fun i => (Expand.routine · (C i)))
    (Expand.poly_routine .var hC.weaken (hM.weaken.of_le fun p => (asks _ _ _ p.2.2).2.2))
  obtain ⟨e, room⟩ := exists_wordsHold fast.feas fast.readable hM
  obtain ⟨s, carries⟩ := fast.exists_asker (polyU_words hu e) fun i => (room i).1
  refine ⟨s, e, fun i pos => ?_⟩
  have H := carries i (u i) (mod_cast pos) (by simp)
  refine ⟨fun Φ hΦ => H.runs _ _ fun μ below => hΦ _ fun f => ?_, H.executes.imp fun _ run => ?_⟩
  · have plugs := plugs_sent (τ := τ i) (write := (Expand.routine · (C i))) fun _ _ => Expand.law_routine (wf i)
    have jobs := refines_trusted (G' := G) (E := E) rfl (answers_box (wf i))
    have templates := (plugs.wp_le f).trans (jobs.wp_subst (h.wf i) f)
    exact (PMF.tsum_map_mul ..).trans_le ((below _).trans templates)
  have written : (τ i).Asks (askAns (·.qubits * 2 + 1)) (Sum.elim ⊤ fun T => Copies T (C i)
      (Expand.around (C i).inputQubits (C i).outputQubits (C i).otherQubits) (Expand.routine T (C i))) := by
    rintro (_ | T) asked
    exacts [trivial, Expand.copies_routine (wf i) (asks i _ _ asked).1]
  exact run.mono fun _ y _ run result => ⟨y, Behavior.to_loose (shown_sent (·.length_out) written run), result⟩

end QL

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Untold
public import QL.Close.Long.Quantum
public import QL.Close.Words.Long
public import QL.Quantum.Texts.Calls.Serves
import QL.Text.Alg.Records.Queries
import QL.Quantum.Listing.Read.Requests

/-! # Programs with a given circuit that are not told the number in which their time is polynomial -/

public section

namespace QL.Common

open Alg Tape Crypto

/-! ## On the quantum machine -/

/-- A host that writes a number in unary before its input, and the factor in the exponent of its time. -/
abbrev Counter : Type := (Source × Source) × ℕ

/-- The host runs `P` on the number and the input. -/
@[expose] def Counter.before (s : Counter) (P : PolyQuantumProgram) : QRunner :=
  ⟨s.1.1.onQ s.1.2.det P, s.2 * (P.timeExponent + P.widthExponent + 1)⟩

/-- The data of a host and of the quantum program that it runs. -/
abbrev MadeU : Type := Counter × MadeQ

/-- The host around the quantum program. -/
@[expose] def MadeU.runner (s : MadeU) : QRunner := s.1.before s.2.qalg

section
variable {G α γ : Type} [Gates G] [Gates.Matrices G] [Enc α] [Enc γ] {R : QRunner} {P : PolyQuantumProgram}
  {u : ℕ} {x : α}

theorem QRunner.Finds.mono {good good' : γ → Prop} {p p' : ℝ} (h : R.Finds u x good p) (imp : ∀ y, good y → good' y)
    (le : p' ≤ p) : R.Finds u x good' p' := QuantumTime.mono h le_rfl imp le

variable (γ R P u x) in
/-- Given `x`, the program `R` does what `P` does when it is given `u` in unary and `x`. -/
structure QRunner.Passes : Prop where
  finds : ∀ (good : γ → Prop) p, (P.Returns 0 (UnaryNumber.mk u, x) fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) →
    R.Finds u x good p
  behaves : P.Returns (γ := γ) 0 (UnaryNumber.mk u, x) ⊤ →
    ∀ B : Behavior (Sight .empty) (Option γ), P.Behaves 0 (UnaryNumber.mk u, x) B → R.Behaves x B

theorem QRunner.Passes.followsOver (h : R.Passes γ P u x) (halts : P.Returns (γ := γ) 0 (UnaryNumber.mk u, x) ⊤) {ε : ℝ}
    (pos : 0 ≤ ε) {C : QuantumCircuit G} {A : Printed (Option γ)}
    (follows : P.FollowsOver ε C 0 (UnaryNumber.mk u, x) A) :
    R.FollowsOver ε C u x A := by
  obtain ⟨s, ⟨𝓢, N, δ, total, rest⟩, m, read, run⟩ := follows
  have longer : bitSize x + u ≤ (bitsOf (UnaryNumber.mk u, x)).length + 0 := by
    have pair : leafCount (UnaryNumber.mk u, x) = (BinaryTree.ofUnary u ⫶ enc x).size := rfl
    have := length_bitsOf x
    have := length_bitsOf (UnaryNumber.mk u, x)
    simp only [BinaryTree.size_cons, BinaryTree.size_ofUnary] at pair
    unfold bitSize leafCount at *
    omega
  exact ⟨s, ⟨𝓢, N, δ, total.trans (by gcongr; norm_num), rest⟩, m, read, h.behaves halts _ run⟩

end

variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i}
  {u : ι → ℕ}

/-- What is told or given can be given together. -/
theorem le_told : (told (fun _ => 0) fun i => (UnaryNumber.mk (u i), x i)).Le (told u x) fun i => i :=
  (poly_told (u := fun _ => 0)).2.le_given

/-- A number that is computed from the input need not be told. -/
theorem untold_le_told (hu : Poly (untoldCtx u x) u) : (untoldCtx u x).Le (told u x) fun i => i :=
  (Poly.mk (PolyU.of_bd hu pbd_untold) poly_untold).le_given

/-- One host for all quantum programs; it computes `u` from `x`. -/
theorem exists_counter [∀ i, Enc.Injective (α i)] (hu : Poly (untoldCtx u x) u) :
    ∃ᵈ s : Counter, ∀ (P : PolyQuantumProgram) i, (s.before P).Passes (γ i) P (u i) (x i) := by
  have both : Poly (untoldCtx u x) fun i => (UnaryNumber.mk (u i), x i) := .mk (PolyU.of_bd hu pbd_untold) poly_untold
  obtain ⟨s, C, hands⟩ := Brisk.exists_qtime_then (β := γ) (f := fun i => (UnaryNumber.mk (u i), x i))
    (t := fun i => .pure (UnaryNumber.mk (u i), x i)) (.pure both) (fun _ _ => id)
      (PBd.sz.of_le fun _ => Nat.le_add_left ..)
  refine ⟨(s, C), fun P i => ⟨fun good p returns => ?_, fun halts B behaves => ?_⟩⟩
  · have short : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
    simp only [QRunner.Finds, Counter.before]
    exact (hands P i good p returns).1.mono (Nat.cast_le.2 (Nat.pow_le_pow_left (by omega) _)) (fun _ => id) le_rfl
  · obtain ⟨m, pos, run⟩ := (hands P i ⊤ 0 (halts.mono fun _ _ => PMF.pr_nonneg ..)).2 B behaves
    simp only [QRunner.Behaves, Counter.before]
    refine ⟨m, pos, run.mono fun _ o _ ⟨_, l, e, first, rest⟩ out => ⟨o, Behavior.to_loose ?_, out⟩⟩
    obtain rfl := (shown_pure.1 first).1
    exact e ▸ rest

/-! ## Coherent calls -/

section
variable {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)] {P : BitwiseOracleProgram} {u : ℝ}
  {x : α} {w : ℕ} {bd : I → ℕ} {t : Alg (Ask I O) γ}

/-- The queries of a program that executes a text are those of an execution of the text. -/
theorem BitwiseOracleProgram.Executes.asks (executes : P.Executes x w bd t) (halts : P.Halts u x w) {E : List I → Prop}
    (seen : ∀ qs y, t.Shown (.queries ⊤) qs (some y) → E (qs.filterMap Sum.getRight?).reverse) : P.Asks u x w E := by
  intro T allows 𝒪 r hr
  obtain ⟨m, run⟩ := executes
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 hr
  have within := run.mono (B' := t.Shown ((askDisplay bd _).within ⊤)) fun _ o _ run out =>
    ⟨o, Behavior.to_loose (run.mono (fun _ _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ _ _ => id), out⟩
  obtain ⟨y, qs, -, shown, -, _, queries, rfl⟩ :=
    within.seen (halts T allows) (List.mem_map_of_mem mem) fun _ _ => trivial
  exact ⟨_, queries, seen qs y shown⟩

omit [Enc γ] [Enc I] [∀ x, Enc (O x)] in
/-- The prices of the queries in an execution add up to at most their bound for the text. -/
private theorem sum_le_of_shown {p : I → ℕ} {Q : ℕ} {qs y} (run : t.Shown (.queries ⊤) qs (some y))
    (hQ : t.wp ((Laws.on ⊤).fn (Sum.elim (0 : ℕ → ENNReal) fun y => p y)) 0 0 ≤ Q) :
    ((qs.filterMap Sum.getRight?).reverse.map p).sum ≤ Q := by
  have paid := (le_self_add.trans (run.sum_le_wp (f := 0))).trans hQ
  have same : (qs.map (Sum.elim 0 fun y => (p y : ENNReal))).sum =
      (((qs.filterMap Sum.getRight?).reverse.map p).sum : ℕ) := by
    clear run paid
    induction qs with
    | nil => simp
    | cons q qs ih => cases q <;> simp [ih, add_comm, List.filterMap_cons]
  exact_mod_cast same.ge.trans paid

variable {G G' : Type} [Gates G] [Gates.Matrices G] [Gates G'] [Gates.Matrices G'] [Enc G'] {C : QuantumCircuit G}

theorem BitwiseOracleProgram.Coherent.imp {Q N} {Φ Φ' : PMF (Option γ) → Prop} (h : P.Coherent u x w C G' Q N Φ)
    (pos : 0 ≤ u) (imp : ∀ μ, Φ μ → Φ' μ) : P.Coherent u x w C G' Q N Φ' :=
  ⟨h.runs.imp (fun _ => imp _) pos le_rfl, h.asks⟩

theorem BitwiseOracleProgram.Coherent.calls_mono {Q Q' N} {Φ : PMF (Option γ) → Prop}
    (h : P.Coherent u x w C G' Q N Φ) (le : Q ≤ Q') : P.Coherent u x w C G' Q' N Φ :=
  ⟨h.runs, fun T allows 𝒪 r hr => (h.asks T allows 𝒪 r hr).imp fun _ => .imp_right fun ⟨wf, few, size⟩ =>
    ⟨wf, few.trans le, size⟩⟩

variable [HMode] [Phase] [Among] [Gates.Lawful G] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Hosts G']
  {t : Alg holeSig (Option γ)} {A : Printed (Option γ)}

omit [Enc γ] in
/-- A program that writes the jobs as templates executes a script of the algorithm that the jobs follow. -/
theorem exists_script (wf : C.WellFormed) (follows : QL.Follows C.inputQubits C.outputQubits A t) (env : Among.ok E) :
    ∃ s out, A C.socket s ∧ ∀ {W ps input P m} {spells : BitVec m → Option γ → Prop},
      QL.Executes (oracleAndCoin W) ⊤ ps input
        P ((t.subst (Hole.trusted · G')).Shown (askDisplay (fun T => T.qubits * 2 + 1) W))
        spells → QL.Executes (oracleAndCoin W) ⊤ ps input P (s.text.Shown (templateDisplay G' C s.circuit out W))
        spells :=
  have ⟨script, out, printed, shown⟩ := follows.templates G' wf env
  ⟨script, out, printed, fun run => run.mono fun _ y _ run result => ⟨y, Behavior.to_loose (shown _ _ _ run), result⟩⟩

theorem BitwiseOracleProgram.Executes.follows
    (h : P.Executes x w (fun T => T.qubits * 2 + 1) (t.subst (Hole.trusted · G')))
    (wf : C.WellFormed) (follows : QL.Follows C.inputQubits C.outputQubits A t) (env : Among.ok E) :
    P.Follows x w C G' A :=
  have ⟨script, out, printed, shown⟩ := exists_script (G' := G') wf follows env
  ⟨script, out, printed, h.imp fun _ => shown⟩

end

omit [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] in
/-- The number of words of a query is computed from the input. -/
theorem polyU_words (hu : Poly (untoldCtx u x) u) (e : ℕ) : let W i := (bitSize (x i) + u i + 2) ^ e
    PolyU (shown x fun i => u i + leafCount (x i) + W i) W := by
  intro W
  have le : (shown x fun i => u i + leafCount (x i) + W i).Le (untoldCtx u x) fun i => i :=
    .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_add_right ..)
  have input := poly_untold.le le
  have number := (PolyU.of_bd hu pbd_untold).le le
  poly [W]

/-- The closing in the model of the papers: the program is given neither the circuit nor `u`, which it computes. One
power `W` bounds the words of a query, the calls and the size (it is at least three times the cost of the jobs); there
are also at most `c` calls. -/
theorem exists_coherent [HMode] [Phase] {a o N c : ι → ℕ} {t : ∀ i, Alg holeSig (Option (γ i))}
    (h : HFast (untoldCtx u x) a o N c t) (hN : PBd (untoldCtx u x) N) (hu : Poly (untoldCtx u x) u) (G' : Type)
    [Gates G'] [Gates.Matrices G'] [Enc G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Spelling.Polys G']
    [Hosts G'] :
    ∃ᵈ (s : Source × ℕ) (d : ℕ), ∀ i, 1 ≤ u i → let W := (bitSize (x i) + u i + 2) ^ d
      (asker s).Executes (x i) W (fun T => T.qubits * 2 + 1) ((t i).subst (Hole.trusted · G')) ∧
      ∀ {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] (C : QuantumCircuit G) (hC : C.WellFormed)
      (_ : a i = C.inputQubits)
        (_ : o i = C.outputQubits) Φ, (∀ μ, Below (t i) (holeLaws (C.box hC C.blank E)) μ → Φ μ) →
          (asker s).Coherent (u i) (x i) W C G' (min (c i) W) W Φ := by
  have fast := h.fast (G' := G')
  obtain ⟨m, hm, cost⟩ := h.cost
  obtain ⟨e, room⟩ := exists_wordsHold fast.feas fast.readable (((PBd.const 3).mul hN).mul hm)
  let W i := (bitSize (x i) + u i + 2) ^ e
  obtain ⟨s, carries⟩ := fast.exists_asker (polyU_words hu e) fun i => (room i).1
  refine ⟨s, e, fun i pos => ?_⟩
  have H := carries i (u i) (mod_cast pos) (by simp)
  refine ⟨H.executes, fun C hC ha ho Φ hΦ => ⟨?_, H.executes.asks H.halts fun qs y run => ?_⟩⟩
  · have := QuantumCircuit.total_spec hC G'
    refine H.runs _ _ fun μ below => hΦ _ fun f => (PMF.tsum_map_mul ..).trans_le ((below _).trans ?_)
    exact (refines_trusted rfl (answers_box hC)).wp_subst (ha ▸ ho ▸ h.wf i) f
  · have templates : ((t i).total holeAns fun J => (J.template G').size) ≤ W i :=
      calc _ ≤ 3 * (t i).total holeAns HJob.cost := total_size_template_le (G' := G')
        _ ≤ 3 * (N i * m i : ℕ) := mul_le_mul_right (cost i) 3
        _ = (3 * N i * m i : ℕ) := by push_cast; ring
        _ ≤ W i := Nat.cast_le.2 (room i).2
    have size := sum_le_of_shown (p := Template.size) run ((spends_trusted _).trans templates)
    have wf : ((t i).subst (Hole.trusted · G')).Asks ⊤ (Sum.elim ⊤ (·.WellFormed C.inputQubits C.outputQubits)) :=
      .subst sure_trusted (fun J hJ => (ha ▸ ho ▸ h.wf i J hJ).template) fun _ hJ => .bind (.ask hJ) fun _ _ => .pure
    have calls := sum_le_of_shown (p := Template.calls) run
      ((spends_trusted _).trans (by simpa only [HJob.calls_template] using h.calls i))
    exact ⟨fun T hT => wf (.inr T) (run.asked (by simpa using hT)),
      le_min calls ((List.sum_le_sum fun T _ => P03.calls_le_size T).trans size), size⟩

end QL.Common

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Handing
public import QLStatement.Base.Tie.Guest.HandOver
import QL.Close.Format.Reading
import Crypto.Machine.Paths
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Det
import QL.Run.Long.Library.Lists.Tables
import QL.Close.Short.ToPoly

/-! # Quantum programs that are told only the length of their input

General facts on `QuantumTime`; the closing: a given program, and then a given quantum program on its value. -/

public section

namespace QL

open QL.BinaryTree Tape Crypto Common Machine

/-! ## General facts -/

section
variable {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α} {T T' p p' : ℝ} {good good' : β → Prop}

theorem QuantumTime.mono (h : QuantumTime P x T good p) (hT : T ≤ T') (hg : ∀ y, good y → good' y) (hp : p' ≤ p) :
    QuantumTime P x T' good' p' := by
  obtain ⟨m, qubits, N, hN, halts, success⟩ := h
  refine ⟨m, qubits.mono hT, N, hN.trans hT, halts, hp.trans (success.trans (outputWeight_mono fun _ => .imp ?_))⟩
  exact fun y e => ⟨hg y e.1, e.2⟩

/-- Consistency: `p` is below a probability. -/
theorem QuantumTime.le_one (h : QuantumTime P x T good p) : p ≤ 1 :=
  have ⟨_, _, _, _, _, success⟩ := h
  success.trans (outputWeight_le_one _)

variable {Q : PolyQuantumProgram} {κ : ℕ} {input : List Crypto.Word}

open Classical in
/-- The probabilities of the single outputs give those of the sets of outputs. -/
theorem HaltsOn.pr_eq_outputProb [Enc.Injective β] {ps : List ℕ} {N m : ℕ} (halts : HaltsOn P ps input N)
    {μ : PMF (Option β)} (law : ∀ y, outputWeight P ps N input (fun r : BitVec m => Says r y) = (μ (some y)).toReal) :
    μ.prob {o | ∃ y ∈ o, good y} = outputWeight P ps N input fun r : BitVec m => ∃ y, good y ∧ Says r y := by
  obtain ⟨ν, mean⟩ := exists_law_avg (P := P) (ps := ps) (input := input) (K := emptyLaw) (m := m)
    (avg_const (haltsOn_iff_ceases.1 halts) 1)
  have prob (R : BitVec m → Prop) : .ofReal (outputWeight P ps N input R) = ∑' r, ν r * if R r then 1 else 0 :=
    (emptyLaw_avg_ite R).symm.trans (mean fun r => if R r then 1 else 0)
  have outputs (y : β) : μ (some y) = ν.map Common.said (some y) := by
    rw [map_said_apply, ← prob, law, ENNReal.ofReal_toReal (μ.apply_ne_top _)]
  have total : μ.toOuterMeasure {o | ∃ y ∈ o, good y} = (ν.map Common.said).toOuterMeasure {o | ∃ y ∈ o, good y} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    cases o <;> simp [Set.indicator_apply, outputs]
  rw [← ENNReal.toReal_ofReal (outputWeight_nonneg _), prob, PMF.prob, total,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine congrArg _ (tsum_congr fun r => ?_)
  simp [Set.indicator_apply, said_eq_some, and_comm]

/-- A quantum algorithm that is told `u = 0` is told the number of words only. -/
theorem Common.PolyQuantumProgram.Returns.within [Enc.Injective β]
    (h : Q.Returns 0 x fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) (given : Gives κ input x) :
    Within Q.prog [κ] input (Q.time κ 0) (Q.time κ 0) fun pr : (BitVec (Q.width κ 0) → Prop) → ℝ =>
      p ≤ pr fun r => ∃ y, good y ∧ Says r y := by
  obtain ⟨qubits, halts, μ, success, law⟩ := h κ input given
  have start : Prog.Store.start [κ, 0] input = .start [κ] input := Prog.Store.start_append_zero [κ] input
  have same (m) : runs Q.prog [κ] (Q.time κ 0) input m =
      (runs Q.prog [κ, 0] (Q.time κ 0) input m).map fun r => { r with cost := r.cost - Prog.wt 0 } := by
    simp only [runs, Prog.run, Prog.Cfg.start, start, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨final, time⟩ := of_decide_eq_true (halts _ (List.mem_map_of_mem (by rwa [Prog.Cfg.start, start]))).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at time ⊢
    have less : Q.prog.length + (Prog.wt κ + 0) + r.2.own ≤ Q.time κ 0 := by omega
    simp only [Function.comp, final, time, less, and_self, decide_true, Prog.Outcome.mk.injEq, true_and, and_true]
    omega
  have told (R : BitVec (Q.width κ 0) → Prop) : outputWeight Q.prog [κ, 0] (Q.time κ 0) input R =
      outputWeight Q.prog [κ] (Q.time κ 0) input R := by
    simp only [outputWeight, same, Prog.haltedPayoff, List.map_map, Function.comp_def]
  have ends : HaltsOn Q.prog [κ] input (Q.time κ 0) := by
    rw [HaltsOn, same]
    exact List.forall_mem_map.2 fun r hr => (halts r hr).imp_right (Nat.sub_le ..).trans
  exact ⟨by simpa only [QubitsOn, Prog.atStart, Prog.Cfg.start, start] using qubits, _, le_rfl, ends,
    success.trans_eq ((halts.pr_eq_outputProb law).trans (told _))⟩

/-- The quantum algorithms of `PolyQuantumProgram` run in the time of `QuantumTime`. -/
theorem Common.PolyQuantumProgram.Returns.qtime [Enc.Injective β]
    (h : Q.Returns 0 x fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) (given : Gives (wordsOf x).length (wordsOf x) x) :
    QuantumTime Q.prog x (Q.time (wordsOf x).length 0) good p :=
  ⟨_, h.within given⟩

/-- What a quantum algorithm that is told `u = 0` shows, it shows when it is told the number of words only. -/
theorem Common.PolyQuantumProgram.Behaves.told {B : Behavior (Sight .empty) (Option β)} (h : Q.Behaves 0 x B)
    (given : Gives κ input x) : QL.Executes .empty ⊤ [κ] input Q.prog B (m := Q.width κ 0) (orFailure Says) := by
  have both := h κ input given
  unfold QL.Executes Occurs Prog.atStart Prog.Cfg.start at both ⊢
  rwa [← Prog.Store.start_append_zero]

private theorem Common.Bounded.width_pos {Ω : Type} (P : Bounded Ω) (κ u : ℕ) : 0 < P.width κ u := by
  unfold Bounded.width
  positivity

/-- Consistency: a quantum algorithm hands its input over to itself. -/
theorem Common.PolyQuantumProgram.handsOver_self (given : Gives (wordsOf x).length (wordsOf x) x) :
    HandsOver Q.prog x Q x β :=
  fun _ h => ⟨_, Q.width_pos _ 0, by simpa using h.told given⟩

end

/-! ## The closing -/

/-- The program of `s` runs `W` and hands its value over, and `P` is run on it. -/
@[expose] def Tape.Source.onQ (s : Tape.Source) (W : Prog Empty Empty) (P : PolyQuantumProgram) : Prog Empty Empty :=
  (s.relaying W).before P.prog

variable {ι : Type} {α β γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] [∀ i, Enc (γ i)]
  [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {f : ∀ i, γ i} {sz : ι → ℕ}

/-- Closing: one quantum program, told only the number of words of `x i`, runs the given program `W` once, shows what
`W` shows, and runs the given quantum algorithm on the value that `W` computes. -/
theorem PolyU.exists_qtime_on {L : ι → ℕ} (hL : PolyU (shown x sz) L) (hx : PBd (bare sz) fun i => leafCount (x i))
    (le : ∀ i, leafCount (f i) ≤ L i) : ∃ᵈ (s : Tape.Source) (C : ℕ),
      ∀ (W : Prog Empty Empty) (c : ℕ) (P : PolyQuantumProgram) i (good : β i → Prop) (p S : ℝ),
      DeterministicTime W (x i) ((sz i + 2) ^ c : ℕ) (space := S) (· = f i) →
      (P.Returns 0 (f i) fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) →
      QuantumTime (s.onQ W P) (x i) ((sz i + 2) ^ ((C + c) * (P.timeExponent + P.widthExponent + 1)) : ℕ) good p ∧
        ∀ B first, BehavesOn ⊤ W (x i) B → (∀ l l', B l (some (f i)) → l'.map (·.1) = l.map (·.1) → first l') →
          HandsOver (s.onQ W P) (x i) P (f i) (β i) first := by
  have input : Lng (bare sz) (fun i => [enc (x i)]) 0 (fun _ => ⊤) x := .var (.of_bd hx) .top
  have known : Poly ((bare sz).ext α fun i a => a = x i) fun p => x p.1 := Poly.var.congr fun p => p.2.2
  obtain ⟨s, C, H⟩ := Lng.exists_relaying (y := f) (n := L) (input.load (f := fun i a => (a, UnaryNumber.mk (L i))) hx
    (.small (Poly.var.mk (hL.le (.of_sz known.1 PBd.sz.weaken))))) fun i => by
      have := length_bitsOf (f i)
      have := le i
      unfold bitSize
      omega
  have words : PBd (bare sz) L := hL.bd
  obtain ⟨d, hd⟩ := (((PBd.const 128).mul words).add (.const 2)).exists_le
  refine ⟨s, d + C + 2, fun W c P i good p S computes h => ?_⟩
  obtain ⟨l, noted, passes⟩ := H W i _ ⌈S⌉₊ (computes.mono le_rfl (Nat.le_ceil S) fun _ => id)
  have given := gives_wordsOf (f i)
  have run := h.within given
  have total : P.time (wordsOf (f i)).length 0 + (0 + (sz i + 2) ^ c + 1) * (sz i + 2) ^ C ≤
      (sz i + 2) ^ ((d + C + 2 + c) * (P.timeExponent + P.widthExponent + 1)) := by
    have short : 64 * (wordsOf (f i)).length + 0 + 2 ≤ (sz i + 2) ^ d := by
      have := (length_wordsOf_le_bitSize (f i)).trans (length_bitsOf_le _)
      have := le i
      exact le_trans (by omega) (hd i)
    have power {a b : ℕ} (h : a ≤ b) : (sz i + 2) ^ a ≤ (sz i + 2) ^ b := Nat.pow_le_pow_right (by omega) h
    let e := (d + C + c) * (P.timeExponent + P.widthExponent + 1)
    have own : P.time (wordsOf (f i)).length 0 ≤ (sz i + 2) ^ e :=
      (Nat.pow_le_pow_left short _).trans ((pow_mul ..).ge.trans (power (Nat.mul_le_mul (by omega) (by omega))))
    have first : (sz i + 2) ^ c * (sz i + 2) ^ C ≤ (sz i + 2) ^ e :=
      (pow_add ..).ge.trans (power (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
    have one := Nat.mul_le_mul_right ((sz i + 2) ^ C) (Nat.one_le_pow c (sz i + 2) (by omega))
    have four := Nat.mul_le_mul_left ((sz i + 2) ^ e) (Nat.pow_le_pow_left (n := 2) (le_add_self (b := sz i)) 2)
    exact le_trans (by rw [Nat.zero_add, Nat.add_mul]; omega) (four.trans ((pow_add ..).ge.trans (power
        (by simp only [e]; nlinarith))))
  refine ⟨⟨_, (passes.within run).mono ((Nat.cast_add ..).ge.trans (Nat.cast_le.2 total))
    (Nat.cast_le.2 (le_of_add_le_left total)) fun _ => id⟩,
    fun B _ shows events _ behaves => ⟨_, P.width_pos (wordsOf (f i)).length 0, ?_⟩⟩
  obtain ⟨_, records, shown⟩ := noted B shows
  obtain ⟨-, _, -, halts, -⟩ := run
  refine (passes.executes_after (haltsOn_iff_ceases.1 halts).steps (behaves.told given)).mono
    fun _ o _ ⟨l₁, l₂, e, seen, rest⟩ out => ⟨o, Behavior.to_loose ⟨l₁, l₂, e, ?_, rest⟩, out⟩
  exact events _ _ shown (seen.trans records.symm)

/-- Closing: the text `t i` computes the value `f i` in time polynomial in `sz i`, which the program does not know. -/
theorem Brisk.exists_qtime_then {t : ∀ i, Alg noInterface (γ i)}
    (ht : Brisk (shown x sz) (fun _ => ⊤) t) (sure : ∀ i, (t i).Sure ⊤ (· = f i))
    (hx : PBd (bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source × Tape.Source) (C : ℕ), ∀ (P : PolyQuantumProgram) i (good : β i → Prop) (p : ℝ),
      (P.Returns 0 (f i) fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) →
      QuantumTime (s.1.onQ s.2.det P) (x i) ((sz i + 2) ^ (C * (P.timeExponent + P.widthExponent + 1)) : ℕ) good p ∧
        HandsOver (s.1.onQ s.2.det P) (x i) P (f i) (β i) ((t i).Shown .plain · (some (f i))) := by
  obtain ⟨w, c, run⟩ := ht.exists_dtime hx
  obtain ⟨_, hE, events⟩ := ht.events
  have value : Poly (shown x sz) f := ht.feas.poly_of_silent (fun _ => id) hE events sure
  obtain ⟨s, C, hands⟩ := value.un_leafCount.exists_qtime_on (β := β) hx fun _ => le_rfl
  exact ⟨(s, w), C + c, fun P i good p returns => (hands _ c P i good p _
    ((run i).1.mono le_rfl le_rfl (sure i)) returns).imp_right fun shows =>
      shows _ _ (run i).2 fun _ _ => Behavior.ByEvents.shown (fun q : Empty => q.elim) _ _ _⟩

end QL

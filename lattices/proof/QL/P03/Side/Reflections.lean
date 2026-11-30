/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Amplitude
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Lawful
import QL.Quantum.Stages.Count
import QL.Quantum.Expand.Routine
public import PaperDetails.Common.Gates

/-! # Paper 3, Fact A.3: what the circuit of amplitude estimation consists of; circuits for the reflections -/

public section

namespace QL.AE

open Staged Finset

variable {S W N : Type} {l : ℕ} [Zero N] (s₀ : S)

private theorem count_iter {X : Type} (V : ℕ → Staged X X) (a n : ℕ) :
    (iter (S := fun _ => X) V n).count a = ∑ k ∈ range n, (V k).count a := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, count_seq, ih, sum_range_succ]

variable (F : Staged (Ctl l × N) (Ctl l × N)) (A : Staged (S × (Fin 1 → W)) (S × (Fin 1 → W)))

/-- Each part is counted as often as it occurs. -/
theorem count_frame [Nonempty W] (R R₀ : ℕ → Staged _ _) (a : ℕ) : (frame A s₀ F R R₀).count a =
    2 * F.count a + A.count a + ∑ b ∈ range l, 2 ^ b * ((R b).count a + (R₀ b).count a + 2 * A.count a) := by
  have : Nonempty S := ⟨s₀⟩
  have : Nonempty N := ⟨0⟩
  have round b : (iteration A (R b) (R₀ b)).count a = (R b).count a + (R₀ b).count a + 2 * A.count a := by
    simp only [iteration, guided, count, count_map, count_adj, iSup_const]
    ring
  simp only [frame, count_seq (beside _), count_seq (guided fun _ => A), count_seq (iter _ _),
    count_iter, round, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [beside, guided, count, count_onFst, count_map, count_adj, iSup_const]
  ring

variable [DecidableEq S] [Enc S] [DecidableEq W] [Enc N] (zero : W) (good : S → Bool)

/-- PAPER. P03 Fact A.3, last sentence, for `T = 2^l`. The parts of the frame are given names (`0`: `𝒜`, `1`: the
reflections, `2`: `F`), and `𝒜` and `F` contain no names of their own. Then there are `2T - 1` copies of `𝒜` and `𝒜⁻¹`,
`2T - 2` reflections, and one copy each of `F` and `F⁻¹`. -/
theorem circuit_consists (hF : ∀ a, F.count a = 0) (hA : ∀ a, A.count a = 0) :
    let marked := frame (named 0 A) s₀ (named 2 F) (fun b => named 1 (aboutBad good b))
      fun b => named 1 (aboutZero s₀ zero b)
    circuit A s₀ zero good F = .born (frame A s₀ F (aboutBad good) (aboutZero s₀ zero)) (·.1.1 0) ∧
    marked.count 0 = (2 * 2 ^ l - 1 : ℕ) ∧ marked.count 1 = (2 * 2 ^ l - 2 : ℕ) ∧ marked.count 2 = 2 := by
  intro marked
  have : Nonempty W := ⟨zero⟩
  have plain b a : (aboutBad (l := l) (N := N) (W := W) good b).count a = 0 := by
    simp [aboutBad, beside, reflection, count]
  have plain₀ b a : (aboutZero (l := l) (N := N) s₀ zero b).count a = 0 := by
    simp [aboutZero, tested, beside, reflection, count]
  have rounds : ∑ b ∈ range l, (2 : ℕ∞) ^ b * 2 = (2 * 2 ^ l - 2 : ℕ) := by
    have geom : ∑ b ∈ range l, 2 ^ b * 2 = 2 * 2 ^ l - 2 := by
      rw [← sum_mul, Nat.geomSum_eq le_rfl]
      omega
    exact_mod_cast geom
  have succ : 2 * 2 ^ l - 1 = 1 + (2 * 2 ^ l - 2) := by
    have pos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    omega
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [count_frame, succ, Nat.cast_add, ← rounds]
    simp [count, hF, hA, plain, plain₀]
  · rw [count_frame, ← rounds]
    simp [count, hF, hA, plain, plain₀, one_add_one_eq_two]
  · rw [count_frame]
    simp [count, hF, hA, plain, plain₀]

/-! ## The reflections as circuits of linear size -/

section
open Crypto Matrix Quantum Expand

variable {n : ℕ}

private theorem exists_placed {L : Toff ℕ} (fits : ∀ g ∈ L, g.Fits n) :
    ∃ (C : List (Placed n)) (π : BitVec n → BitVec n), (∀ g ∈ C, g.gate ∈ [.x, .cnot, .ccx]) ∧
      C.length = L.length ∧ circuitOperator C = funMatrix π ∧ ∀ z, (π z).getLsbD = L.run z.getLsbD := by
  induction L with
  | nil => exact ⟨[], id, nofun, rfl, rfl, fun _ => rfl⟩
  | cons g L ih =>
    obtain ⟨-, inj, lt, π, op, run⟩ := (fits g (.head _)).acts
    obtain ⟨C, π', gates, length, op', run'⟩ := ih fun g hg => fits g (.tail _ hg)
    refine ⟨⟨flipGate g.1.length, fun j => ⟨g.wire j, lt j⟩, fun _ _ e => inj (congrArg Fin.val e)⟩ :: C,
      fun z => π' (π z), List.forall_mem_cons.2 ⟨flipGate_mem _, gates⟩, congrArg (· + 1) length, ?_,
      fun z => (run' _).trans (congrArg (Toff.run L) (run z))⟩
    exact (congrArg₂ (· * ·) op' op).trans (funMatrix_mul ..)

/-- A Hadamard, a NOT and a Hadamard gate on the qubit `t`. -/
private def signGates (t : Fin n) : List (Placed n) :=
  have inj : (fun _ : Fin 1 => t).Injective := fun _ _ _ => Subsingleton.elim ..
  [⟨.h, fun _ => t, inj⟩, ⟨.x, fun _ => t, inj⟩, ⟨.h, fun _ => t, inj⟩]

private theorem circuitOp_signGates (t : Fin n) :
    circuitOperator (signGates t) = diagonal fun z => bif z.getLsbD t then -1 else 1 := by
  have inj : (fun _ : Fin 1 => t).Injective := fun _ _ _ => Subsingleton.elim ..
  have half := Crypto.inv_sqrt_two_mul_self
  have sign : Crypto.Gate.h.mat * Crypto.Gate.x.mat * Crypto.Gate.h.mat =
      diagonal fun u : BitVec 1 => bif u.getLsbD 0 then -1 else 1 := by
    have bits (u : BitVec 1) : u = 0 ∨ u = 1 := by revert u; decide
    have sum (f : BitVec 1 → ℂ) : ∑ u, f u = f 0 + f 1 := by
      rw [show (univ : Finset (BitVec 1)) = {0, 1} by decide, sum_pair (by decide)]
    ext u v
    obtain rfl | rfl := bits u <;> obtain rfl | rfl := bits v <;>
      simp [mul_apply, sum, Crypto.Gate.mat, classicalU] <;> grind
  calc _ = onQubits (Crypto.Gate.h.mat * Crypto.Gate.x.mat * Crypto.Gate.h.mat) fun _ => t := by
        rw [onQubits_mul inj, onQubits_mul inj]
        exact congrArg (· * _) (congrArg (· * _) (Matrix.one_mul _))
    _ = _ := by
        rw [sign, onQubits_diagonal]
        simp [getElem_pick']

/-- A condition is computed into the qubit `t`, which passes the three gates, and is uncomputed. -/
private theorem exists_reflection {L : Toff ℕ} (fits : ∀ g ∈ L, g.Fits n) (t : Fin n) :
    ∃ C : List (Placed n), (∀ g ∈ C, g.gate ∈ [.x, .cnot, .ccx, .h]) ∧ C.length = 2 * L.length + 3 ∧
      ∀ z, circuitOperator C *ᵥ Pi.single z 1 = Pi.single z (bif L.run z.getLsbD t then -1 else 1) := by
  obtain ⟨C, π, gates, length, op, run⟩ := exists_placed fits
  obtain ⟨C', π', gates', length', op', run'⟩ :=
    exists_placed (L := L.reverse) fun g hg => fits g (List.mem_reverse.1 hg)
  have back (z) : π' (π z) = z := BitVec.eq_of_getLsbD_eq fun i _ => by
    rw [run', run, Toff.WF.run_reverse_run fun g hg => (fits g hg).1]
  have flips {g : Crypto.Gate} (h : g ∈ [.x, .cnot, .ccx]) : g ∈ [.x, .cnot, .ccx, .h] := by grind
  refine ⟨C ++ signGates t ++ C', ?_, ?_, fun z => ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨fun g hg => flips (gates g hg), by simp [signGates]⟩, fun g hg => flips (gates' g hg)⟩
  · simp [length, length', signGates]
    omega
  · rw [circuitOp_append, circuitOp_append, circuitOp_signGates, op, op', ← mulVec_mulVec, ← mulVec_mulVec,
      funMatrix_mulVec_single, diagonal_mulVec_single, funMatrix_mulVec_single, back, run, mul_one]

/-- The conjunctions of the negated qubits below `m` are computed in turn on the qubits from `m + 1` on. -/
private def conjunctions (m : ℕ) : Toff ℕ := ([], m + 1) :: links id (m + 1 + ·) (.range m)

/-- The qubit `2 m + 2` is flipped if the qubit `m` and one of the qubits below it hold one. -/
private def nonzeroTest (m : ℕ) : Toff ℕ := conjunctions m ++ [([], m + 1 + m), ([m, m + 1 + m], 2 * m + 2)]

private theorem fits_nonzeroTest (m : ℕ) : ∀ g ∈ nonzeroTest m, g.Fits (2 * m + 3) := by
  simp only [nonzeroTest, conjunctions, links, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons,
    List.mem_range]
  refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩ <;> simp [RGate.Fits, RGate.Valid] <;> omega

private theorem run_nonzeroTest {m : ℕ} {y : ℕ → Bool} (clean : ∀ i > m, y i = false) :
    (nonzeroTest m).run y (2 * m + 2) = (y m && decide (∃ i < m, y i)) := by
  have zero : (conjunctions m).run y (m + 1 + m) = decide (∀ i < m, y i = false) := by
    refine (run_links (add_right_injective _) (fun i hi j => by simp only [id]; omega) ?_ fun j pos _ => ?_).trans
      (decide_eq_decide.2 (forall₂_congr fun i hi => ?_))
    · simp [RGate.act, clean]
    · simp [RGate.act, pos.ne', clean (m + 1 + j) (by omega)]
    · simp [RGate.act, (hi.trans m.lt_succ_self).ne]
  have kept (i) (h : i = m ∨ i = 2 * m + 2) : (conjunctions m).run y i = y i := Toff.run_of_ne <| by
    simp only [conjunctions, links, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_range, id]
    refine ⟨by omega, fun j hj => ⟨by omega, by omega, by omega, nofun⟩⟩
  have control : (conjunctions m).run y m = y m := kept _ (.inl rfl)
  have target : (conjunctions m).run y (2 * m + 2) = false := (kept _ (.inr rfl)).trans (clean _ (by omega))
  rw [nonzeroTest, Toff.run_append]
  simp [RGate.act, zero, control, target, show 2 * m + 2 ≠ m + 1 + m by omega, ← decide_not]

/-- PAPER. P03 Proposition 11.4, proof. The reflections on the qubits below `m`, about `|0⟩` and about the states in
which the qubit `j` is `|0⟩`, controlled by the qubit `m`, are carried out by NOT, controlled-NOT, Toffoli and Hadamard
gates, in circuits of size linear in `m`. The qubits above `m` are the ancilla qubits; they start and end in the state
`|0⟩`. The named program does not write these circuits: on its own registers it computes the condition of a reflection
by a reversible circuit of polynomial size, which is all that its time bound uses; on the qubits of `𝒟°` the number of
its gates is linear (`Common.Glue.linear`). -/
theorem exists_reflections (m : ℕ) :
    let CarriesOut (outside : BitVec (2 * m + 3) → Bool) : Prop := ∃ C : List (Placed (2 * m + 3)),
      (∀ g ∈ C, g.gate ∈ [.x, .cnot, .ccx, .h]) ∧ C.length ≤ 6 * m + 9 ∧ ∀ z, (∀ i > m, z.getLsbD i = false) →
        circuitOperator C *ᵥ Pi.single z 1 = Pi.single z (bif z.getLsbD m && outside z then -1 else 1)
    CarriesOut (fun z => decide (∃ i < m, z.getLsbD i)) ∧ ∀ j < m, CarriesOut (·.getLsbD j) := by
  refine ⟨?_, fun j lt => ?_⟩
  · obtain ⟨C, gates, length, op⟩ := exists_reflection (fits_nonzeroTest m) (.last _)
    refine ⟨C, gates, ?_, fun z clean => (op z).trans (by rw [Fin.val_last, run_nonzeroTest clean])⟩
    simp [length, nonzeroTest, conjunctions, links]
    omega
  · have fits : ∀ g ∈ [([m, j], 2 * m + 2)], RGate.Fits (2 * m + 3) g := by
      simp [RGate.Fits, RGate.Valid]
      grind
    obtain ⟨C, gates, length, op⟩ := exists_reflection fits (.last _)
    refine ⟨C, gates, by simp [length], fun z clean => (op z).trans ?_⟩
    simp [RGate.act, -BitVec.getLsbD_eq_getElem, clean (2 * m + 2) (by omega)]

end

end QL.AE

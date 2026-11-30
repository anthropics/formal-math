/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
import CryptoConsistency.BoundedError.BQP
import QL.Close.Long.Quantum
import QL.Quantum.Texts.Close.QPT
import QL.Consistency.Around
import QL.Quantum.Built.Formats
import QL.Close.Short.ToPoly
import QL.Host.Rounds.Stretches
import QL.Quantum.Texts.Jobs.Close
import QL.Close.Short.FP
import QL.P01.Part1.Intro.Programs
public import QL.Quantum.Texts.Law

/-! # Quantum polynomial time in the statements is BQP

The library `Crypto` proves this for programs that are told the number of bits of their input, halt on every input and
answer
by one bit. The programs of the statements are told a number of words, read and write encoded objects, and need to halt
on encoded inputs only. The host of `Consistency/Around` serves both directions. -/

namespace QL

open Crypto Complexity Common Machine Tape Around
open scoped PolyBd

/-! ## One bit of the output -/

section
variable {P : Prog Empty Empty} {ps : List ℕ} {l : List Word} {T m m' j : ℕ}

/-- The law of a bit of the output does not depend on the number of bits that are read, if it is among them. -/
theorem outputProb_bit (hm : j < m) (hm' : j < m') (b : Bool) :
    outputWeight P ps T l (fun r : BitVec m => r.getLsbD j = b) =
      outputWeight P ps T l fun r : BitVec m' => r.getLsbD j = b := by
  rw [outputWeight_setWidth (le_max_left m m'), outputWeight_setWidth (le_max_right m m')]
  simp [hm, hm']

theorem outProb_ofBool (x : List Bool) (b : Bool) : Machine.outProb P T x (.ofBool b) =
    outputWeight P [x.length] T (inputWords x) fun r : BitVec 64 => r.getLsbD 0 = b := by
  rw [outputProb_bit (m' := 1) (by decide) (by decide), Machine.outProb, outputWeight]
  refine congrArg₂ _ (funext fun r => ?_) rfl
  obtain h | h := r.out.eq_zero_or_eq_one <;> cases b <;> simp [h]

end

/-! ## The notions agree -/

variable {ι : Type} {u : ι → List Bool} {L : Language Bool}

/-- The bit after the leading one is the answer. -/
theorem QuantumTime.exists_bit {P : Prog Empty Empty} {s : List Bool} {T : ℕ} {b : Bool}
    (h : QuantumTime P s T (· = b) (2 / 3)) :
    HaltsOn P [(wordsOf s).length] (wordsOf s) T ∧
      2 / 3 ≤ outputWeight P [(wordsOf s).length] T (wordsOf s) fun y : Word => y.getLsbD 1 = b := by
  obtain ⟨m, -, N, hN, halts, success⟩ := h
  have bit (r : BitVec m) : (∃ y, y = b ∧ Says r y) → 1 < m ∧ r.getLsbD 1 = b := by
    rintro ⟨b, rfl, spelt⟩
    have two : [true, b] <+: bitList r := .trans (by cases b <;> decide) spelt
    exact ⟨two.length_le.trans_eq List.length_ofFn, ((two.getElem Nat.one_lt_two).trans (List.getElem_ofFn _)).symm⟩
  have wide : 1 < m := by
    by_contra narrow
    exact absurd (success.trans (outputWeight_le_zero_iff.2 fun r _ _ spelt =>
      narrow (bit r.out spelt).1)) (by norm_num)
  refine ⟨halts.mono (mod_cast hN), ?_⟩
  rw [halts.outputWeight_eq (mod_cast hN), outputProb_bit (by decide) wide]
  exact success.trans (outputWeight_mono fun r spelt => (bit r spelt).2)

open Classical in
theorem mem_of_qtime {P : Prog Empty Empty} {c : ℕ}
    (h : ∀ s, QuantumTime P s ((bitSize s + 2) ^ c : ℕ) (· = decide (s ∈ L)) (2 / 3)) : L ∈ TM2.BQP := by
  let s (i : ℕ × List Word) := (inputBits (room i.1) i.2).take i.1
  have len i : (s i).length ≤ i.1 := List.length_take_le ..
  have bits i : bitSize (s i) ≤ 4 * i.1 + 2 := (bitSize_bits_le _).trans (by have := len i; omega)
  have string : Poly (atHost Prod.fst Prod.snd) s := atHost_take
  obtain ⟨H, t, ht, run⟩ := exists_around string.wordsOf.list_length string.bitsOf
    (fun i => (length_wordsOf_le_bitSize _).trans ((bits i).trans (by unfold room; omega)))
    (fun i => (bits i).trans (by unfold room; omega)) P 1 1 0
  obtain ⟨d, hd⟩ : ∃ d, ∀ n, t n + (4 * n + 4) ^ c ≤ poly d n := PolyBd.le_poly (by poly_bd)
  have guest i := ((h (s i)).mono (T' := ((4 * i.1 + 4) ^ c : ℕ))
    (Nat.cast_le.2 (Nat.pow_le_pow_left (by have := bits i; omega) c)) (fun _ => id) le_rfl).exists_bit
  replace run i := run i [i.1] _ _ (.single le_rfl) rfl (inputWords_bitsOf _ ▸ (guest i).1) (hd _)
  refine TM2.mem_BQP_iff.2 ⟨H, d, fun n => Prog.within_iff.2 fun l _ => ?_, fun x => ?_⟩
  · simpa [weight_empty] using QL.haltsOn_iff.1 (run (n, l)).1
  have answer (b : Bool) : (bif b then 1 else 0 : Word).getLsbD 0 = b := by cases b <;> rfl
  have guest := guest (x.length, inputWords x)
  rw [verdictBit_eq, outProb_ofBool, (run (x.length, inputWords x)).2, inputWords_bitsOf]
  simp only [s, take_inputBits_inputWords, answer] at guest ⊢
  exact guest.2

open Classical in
theorem qalg_of_mem (h : L ∈ TM2.BQP) : ∃ (K : List Bool → PMF Bool) (P : PolyQuantumProgram),
    ∀ s, P.Returns 0 s (· = (K s).map some) ∧ 2 / 3 ≤ (K s).prob {decide (s ∈ L)} := by
  obtain ⟨G, c, within, good⟩ := TM2.mem_BQP_iff.1 h
  let ι := {i : List Bool × ℕ × List Word // Gives i.2.1 i.2.2 i.1}
  have len (i : ι) : i.1.1.length ≤ 64 * i.1.2.1 :=
    ((length_lt_leafCount _).le.trans i.2.begins.size_le).trans (by omega)
  have string : Poly (atHost (fun i : ι => i.1.2.1) fun i => i.1.2.2) fun i => i.1.1 :=
    atHost_bits.of_prefix fun i => i.2.begins.mono (by unfold room; omega)
  obtain ⟨H, t, ht, run⟩ := exists_around string.list_length string (fun i => (len i).trans (by unfold room; omega))
    (fun i => (len i).trans (by unfold room; omega)) G 0 3 1
  obtain ⟨d, hd⟩ : ∃ d, ∀ κ, t κ + poly c (64 * κ) ≤ poly d κ := PolyBd.le_poly (by poly_bd)
  have halts s : HaltsOn G [s.length] (inputWords s) (poly c s.length) := QL.haltsOn_iff.2 (by
    simpa [weight_empty] using Prog.within_iff.1 (within _) _ trivial)
  choose ν law using fun s => (halts s).exists_law 64
  have answer (b y : Bool) : Says (bif b then 3 else 1 : Word) y ↔ b = y := by
    cases b <;> cases y <;> unfold Says <;> decide
  refine ⟨fun s => (ν s).map (·.getLsbD 0), ⟨H, 0, d + 1⟩, fun s => ⟨fun κ input given => ?_, ?_⟩⟩
  case refine_2 =>
    exact ((good s).trans_eq (verdictBit_eq s ▸ outProb_ofBool s _)).trans_eq
      ((law s _).symm.trans ((ν s).pr_map (·.getLsbD 0) {decide (s ∈ L)}).symm)
  have time : t κ + poly c s.length ≤ (64 * κ + 0 + 2) ^ (d + 1) :=
    calc _ ≤ t κ + poly c (64 * κ) := by grw [poly_mono c (len ⟨(s, κ, input), given⟩)]
      _ ≤ poly d (64 * κ) := (hd κ).trans (poly_mono d (by omega))
      _ ≤ _ := poly_le_pow ..
  obtain ⟨ends, same⟩ := run ⟨(s, κ, input), given⟩ [κ, 0] _ _ ⟨by simp, by simp⟩ rfl (halts s) time
  refine ⟨ends.qubitsOn, ends, _, rfl, fun y => (same _).trans ?_⟩
  refine (congrArg _ (funext fun r => propext (answer _ y))).trans ((law s _).symm.trans ?_)
  rw [← PMF.real, ← PMF.pr_singleton, PMF.pr_map, PMF.pr_map]
  simp only [Set.preimage, Set.mem_singleton_iff, Option.some.injEq, Set.mem_ofPred_eq]
  rfl

variable {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}

/-- The circuits for the string `u i`, which is computed from `x i`, are written and run. -/
theorem returns_of_qpt {K : List Bool → PMF Bool} {b : ι → Bool} (sampled : Cryptography.QPT (fun s => s) K)
    (string : Poly (.given x) u) (success : ∀ i, 2 / 3 ≤ (K (u i)).prob {b i}) :
    ∃ P : PolyQuantumProgram, ∀ i, P.Returns 0 (x i) fun μ => 2 / 3 ≤ μ.prob {o | ∃ y ∈ o, y = b i} := by
  have input : Poly (.given fun i => (UnaryNumber.mk 0, x i)) x :=
    Poly.snd (.given (x := fun i => (UnaryNumber.mk 0, x i)))
  obtain ⟨P, h⟩ := returns_iff_qpt.2 (sampled.qker.le .given (Poly.le_given (φ := u) (string.le input.le_given))).qpt
  refine ⟨P, fun i => (h i).mono fun _ law => ?_⟩
  rw [law, PMF.pr_map]
  simpa [Set.preimage] using success i

open Classical in
/-- For a language `L` of strings of bits these say the same: `L` is in BQP (uniform families of circuits that a Turing
machine writes); membership is answered correctly with probability `2/3` in the format `QPT`; in the format
`PolyQuantumProgram`; in the format `QuantumTime` with a polynomial bound. All strings are inputs: the class of the
library has no promise. -/
public theorem bqp_tfae (L : Language Bool) : List.TFAE [L ∈ TM2.BQP,
    ∃ K : List Bool → PMF Bool, Cryptography.QPT (fun s => s) K ∧ ∀ s, 2 / 3 ≤ (K s).prob {decide (s ∈ L)},
    ∃ P : PolyQuantumProgram, ∀ s, P.Returns 0 s fun μ => 2 / 3 ≤ μ.prob {o | ∃ y ∈ o, y = decide (s ∈ L)},
    ∃ P c, ∀ s, QuantumTime P s ((bitSize s + 2) ^ c : ℕ) (· = decide (s ∈ L)) (2 / 3)] := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨K, P, h⟩ := qalg_of_mem h
    have sampled := (returns_iff_qpt.1 ⟨P, fun s => (h s).1⟩).qker
    exact ⟨K, (sampled.le .given (Poly.le_given (.mk (.const _) .given))).qpt, fun s => (h s).2⟩
  tfae_have 2 → 3 := fun ⟨_, sampled, success⟩ => returns_of_qpt sampled Poly.given success
  tfae_have 3 → 4 := fun ⟨P, h⟩ => ⟨P.prog, 7 * P.timeExponent, fun s =>
    ((h s).qtime (gives_wordsOf s)).mono (Nat.cast_le.2 (PolyQuantumProgram.time_le_pow P s)) (fun _ => id) le_rfl⟩
  tfae_have 4 → 1 := fun ⟨_, _, h⟩ => mem_of_qtime h
  tfae_finish

open Classical in
/-- A language of strings of bits is in BQP (uniform families of circuits that a Turing machine writes) iff membership
is answered correctly with probability `2/3` in the format `QPT`. -/
public theorem mem_bqp_iff_qpt {L : Language Bool} : L ∈ TM2.BQP ↔
    ∃ K : List Bool → PMF Bool, Cryptography.QPT (fun s => s) K ∧ ∀ s, 2 / 3 ≤ (K s).prob {decide (s ∈ L)} :=
  (bqp_tfae L).out 1 2

open Classical in
/-- The same in the format `QuantumTime` with a polynomial bound. -/
public theorem mem_bqp_iff_qtime {L : Language Bool} : L ∈ TM2.BQP ↔
    ∃ P c, ∀ s, QuantumTime P s ((bitSize s + 2) ^ c : ℕ) (· = decide (s ∈ L)) (2 / 3) :=
  (bqp_tfae L).out 1 4

open Classical in
/-- The same for a property `q` of written objects `x i`, if there is no promise: every string `s` is read in polynomial
time as an object `x (read s)`, and reading the string of `x i` does not change the answer. -/
public theorem returns_iff_bqp {q : ι → Prop} (read : List Bool → ι) (fast : FP (fun s => s) fun s => x (read s))
    (same : ∀ i, q (read (bitsOf (x i))) ↔ q i) :
    (∃ P : PolyQuantumProgram, ∀ i, P.Returns 0 (x i) fun μ => 2 / 3 ≤ μ.prob {o | ∃ y ∈ o, y = decide (q i)}) ↔
      ∃ L ∈ TM2.BQP, ∀ i, bitsOf (x i) ∈ L ↔ q i := by
  refine ⟨fun ⟨P, h⟩ => ⟨{s | q (read s)}, ((bqp_tfae _).out 4 1).1 ?_, same⟩, fun ⟨L, mem, agrees⟩ => ?_⟩
  · have size : PBd (bare bitSize) fun s : List Bool => leafCount s := PBd.sz.of_le leafCount_le_length_bitsOf
    have string : Poly (shown (fun s : List Bool => s) bitSize) fun s => s := ⟨.inp, size⟩
    obtain ⟨s, C, run⟩ := Brisk.exists_qtime_then (β := fun _ => Bool) (.pure (fast.poly.le string.le_given).enc)
      (fun _ _ => id) size
    exact ⟨_, _, fun w => (run P w _ _ (h (read w))).1⟩
  · obtain ⟨K, sampled, success⟩ := ((bqp_tfae L).out 1 2).1 mem
    exact returns_of_qpt sampled Poly.given.bitsOf fun i => by simpa only [agrees] using success (bitsOf (x i))

/-- Consistency: every string is read as a tree, so the theorem applies to all properties of trees. -/
public theorem exists_read_tree :
    ∃ read : List Bool → BinaryTree, FP (fun s => s) read ∧ ∀ t : BinaryTree, read (bitsOf t) = t :=
  ⟨BinaryTree.parse, Poly.given.val_parse.fp, BinaryTree.parse_prefixCode⟩

end QL

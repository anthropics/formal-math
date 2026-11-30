/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Guest
public import QL.Quantum.Long.Device.Slots
public import QL.Host.Device.Idle
import QL.Comb.List.Blocks
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
import QL.Host.Device.Input
import QL.Host.Device.Plain
import QL.Num.Logs.Basic

/-! # Programs that compute their level from the input

A short first run of a tree program writes numbers in binary; the level is made from them in time linear in it. Before
it there may be another short run, whose result stays behind the input, so that both later runs read it. -/

public section

namespace QL.Long

open Crypto Crypto.Lang QL.BinaryTree Machine Crypto.Asm Asm.Code Crypto.Comp ITree Par
open Prog (Store awt)

/-! ## Numbers in binary -/

/-- The `n` lowest binary digits of sixteen numbers, the lowest first. -/
@[expose] def header (n : ℕ) (xs : List ℕ) : List Bool :=
  (List.range n).flatMap fun i => (List.range 16).map (xs.getD · 0 |>.testBit i)

private theorem getD_header {n : ℕ} {xs : List ℕ} (fit : ∀ x ∈ xs, x < 2 ^ n) (g : ℕ) :
    (header n xs).getD g false = (xs.getD (g % 16) 0).testBit (g / 16) := by
  have place : g % 16 < 16 := Nat.mod_lt _ (by decide)
  conv_lhs => rw [header, List.getD_eq_getElem?_getD, ← Nat.div_add_mod' g 16,
    List.getElem?_flatMap_of_forall (by simp) place]
  rcases lt_or_ge (g / 16) n with inside | outside
  · simp [inside, place]
  · have small : xs.getD (g % 16) 0 < 2 ^ n := List.getD_of_forall (p := (· < 2 ^ n)) fit n.two_pow_pos _
    rw [List.getElem?_eq_none (by simpa),
      Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right two_pos outside))]
    rfl

/-- Told `ps`, the expression evaluates to `k`, with parts at most `k + x`; the input has at most `k` words. -/
structure Spans (lv : Par) (x : ℕ) (ps : List ℕ) (input : List Word) (k : ℕ) : Prop where
  four : ps.length ≤ 4
  eval : lv.eval (Par.params ps) = k
  below : lv.Below (Par.params ps) (k + x)
  len : input.length ≤ k
  small : ∀ p ∈ ps, p ≤ k + x

theorem Spans.informed {lv x ps input k} (h : Spans lv x ps input k) : Informed ps (k + x) := ⟨h.four, h.small⟩

/-- At the level `k` the code `c` writes the numbers `xs`, with `n` digits each, in the rounds that `a` grants. -/
structure Announces (c : BinaryTree) (a : ℕ × ℕ) (k : ℕ) (input : List Word) (n : ℕ) (xs : List ℕ) : Prop where
  run : Eval c (start k input) (BinaryTree.bits (header n xs)) (roundsAt a k)
  digits : n ≤ roundsAt a k
  fit : ∀ y ∈ xs, y < 2 ^ n

/-! ## The text -/

/-- A short run: its level, its code and the exponents of its rounds. -/
structure Front : Type where
  level : Par
  first : BinaryTree
  a : ℕ × ℕ

/-- The first run, the code of the main run, and the run that precedes them, if any. -/
structure Source : Type extends Front where
  code : BinaryTree
  front : Option Front

namespace Front

variable (s : Front)

/-- The power of two `2 ^ j` in the level of the run. -/
@[expose] def pow : Par :=
  (lit 2).pow (((((lit 2).pow (num s.a.1)).mul ((s.level.add (lit 2)).pow (num (s.a.2 + 1)))).add
    (num (3 * textSize s.first + 5))).log2.add (lit 1))

/-- The number of rounds of the run. -/
@[expose] def rounds : Par := s.pow.add s.level

/-- The level of the run, the lengths of its input and its result, their sum. -/
@[expose] def frame : List Par := [((num 6).mul s.pow).add s.rounds, s.level, s.rounds, s.level.add s.rounds]

/-- The run, whose result is written behind the input, and then `rest`. -/
@[expose] def before (rest : Asm.Code (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  (codes s.frame 5).lift ;; callGuest (idleDevice.program s.first).prog (.lit 0) 6 7 5 ;; rest

theorem avoids_before {rest q names} (h : rest.Avoids q names) : (s.before rest).Avoids q names :=
  have plain : idleDevice.Plain := by unfold Device.Plain; kernel_rfl
  ⟨avoids_lift.2 (avoids_codes ..),
    ⟨fun _ => ⟨rfl, Classical.assemble (avoids_of_hostFree (plain.program _))⟩, nofun, nofun⟩, h⟩

/-- The size of the text. -/
@[expose] def size : ℕ := textSize s.first + s.level.size + s.a.1 + s.a.2 + 1

end Front

/-- The first `k` words of the input, and `y` in `R` words. -/
@[expose] def behind (k R : ℕ) (input : List Word) (y : BinaryTree) : List Word :=
  (List.range k).map (input.getD · 0) ++ List.ofFn (outWords R y)

/-- The run `front`, if there is one, turns the memory `input` into `work`, of `k` words. -/
@[expose] def Handed (front : Option Front) (x : ℕ) (ps : List ℕ) (input work : List Word) (k : ℕ) : Prop :=
  match front with
  | none => work = input
  | some f => ∃ k₀ y, Spans f.level x ps input k₀ ∧ Eval f.first (start k₀ input) y (roundsAt f.a k₀) ∧
      k = k₀ + f.rounds.eval (params ps) ∧ work = behind k₀ (f.rounds.eval (params ps)) input y

namespace Source

variable (s : Source)

/-- The short runs; the numbers that the first run writes go to the registers from 10 on. -/
@[expose] def numbers : Asm.Code (Adjoin Empty) Empty :=
  s.front.elim (s.before Slots.horner.lift) (·.before (s.before Slots.horner.lift))

theorem handsNone_numbers : s.numbers.HandsNone := by
  have read : (s.before Slots.horner.lift).HandsNone := s.avoids_before (by simp)
  unfold numbers
  cases s.front
  exacts [read, Front.avoids_before _ read]

/-- The level goes to the register of the parameter. -/
@[expose] def tell : Asm.Code Empty Empty := Slots.lev 26 10 ;; atom (.acopy 1 (.reg 26))

/-- The first run, the level, the main run, which is that of `hosted s.code`. -/
@[expose] def body : Asm.Code (Adjoin Empty) Empty := s.numbers ;; tell.lift ;; (noting.program (hosted s.code)).code

/-- The program with the calls of the recorder. -/
@[expose] def marked : Prog (Adjoin Empty) Empty := s.body.assemble

instance {o} : Withheld o s.marked :=
  .assemble ⟨s.handsNone_numbers.mono id le_top, by simp, (Program.avoids_code _).mono nofun le_top⟩

/-- The program of the trusted machine. -/
@[expose] def prog : Prog Empty Empty := silence s.marked

/-- The size of the texts. -/
@[expose] def size : ℕ := s.front.elim 0 Front.size + textSize (hosted s.code) + s.toFront.size

/-- The number in which the first run at the level `k` is polynomial; what is told has parts up to `k + x`. -/
@[expose] def unit (x k : ℕ) : ℕ := s.size * (x + roundsAt s.a k * (k + 2))

private theorem le_unit' (x k : ℕ) :
    s.size ≤ s.unit x k ∧ k + x + 2 ≤ s.unit x k ∧ roundsAt s.a k * (k + 2) ≤ s.unit x k := by
  have rounds : 0 < roundsAt s.a k := by unfold roundsAt; positivity
  have size : 0 < s.size := Nat.succ_pos _
  unfold unit
  refine ⟨?_, ?_, (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ size)⟩ <;>
    nlinarith [Nat.mul_le_mul size (le_refl x), Nat.mul_le_mul size rounds, Nat.zero_le k]

theorem le_unit (x k : ℕ) : s.size ≤ s.unit x k ∧ k + x + 2 ≤ s.unit x k ∧ roundsAt s.a k ≤ s.unit x k :=
  (s.le_unit' x k).imp_right (.imp_right (Nat.le_mul_of_pos_right _ k.succ.succ_pos).trans)

end Source

/-! ## The short runs -/

private theorem memOf_behind {k R : ℕ} {input : List Word} (len : input.length ≤ k) (y : BinaryTree) :
    writeAt (Prog.memOf input) k (List.ofFn (outWords R y)) = Prog.memOf (behind k R input y) := by
  funext v
  simp only [writeAt, Prog.memOf, behind, List.getD_eq_getElem?_getD]
  grind

namespace Front

variable (s : Front)

private theorem size_frame : (s.frame.map Par.size).sum ≤ 220 * s.size := by
  have digits (x : ℕ) : x.size ≤ x := Nat.size_le.2 x.lt_two_pow_self
  have numerals : s.a.1.size ≤ s.a.1 ∧ (s.a.2 + 1).size ≤ s.a.2 + 1 ∧
      (3 * textSize s.first + 5).size ≤ 3 * textSize s.first + 5 := ⟨digits _, digits _, digits _⟩
  have wide : s.rounds.size = _ := size_wide (3 * textSize s.first + 5) s.a.1 s.a.2 s.level
  have parts : s.rounds.size = s.pow.size + s.level.size + 1 := rfl
  simp only [frame, List.map, List.sum_cons, List.sum_nil, Par.size, size_num, show Nat.size 6 = 3 from rfl, size] at *
  omega

private theorem overhead_before (rest) :
    (s.before rest).overhead ≤ 220 * s.size * 100 + (idleDevice.program s.first).prog.length + 1000 +
      rest.overhead := by
  have call : (callClosed .nil ⟨.reg 6, .reg 7, .lit 0, .reg 5⟩ (.lit 0) :
      Asm.Code (Adjoin Empty) Empty).overhead ≤ 10 := of_decide_eq_true (by kernel_rfl)
  have guest := (overhead_seq_le _ rest).trans (Nat.add_le_add_right
    ((overhead_host (idleDevice.program s.first).prog).trans_le (Nat.add_le_add_right call _)) _)
  have frame : (s.frame.map Par.size).sum ≤ 220 * s.size := s.size_frame
  refine (overhead_seq_le ..).trans ((Nat.add_le_add (overhead_codes ..) guest).trans ?_)
  omega

private theorem packed_first (j k : ℕ) : packed (j + 2) (j + 1) j k = 6 * 2 ^ j + (2 ^ j + k) := by
  simp only [packed, pow_succ]
  omega

private theorem time_first (c : BinaryTree) {j k : ℕ} (hk : k < 2 ^ j) :
    (idleDevice.program c).time (6 * 2 ^ j + (2 ^ j + k)) 1 ≤ 2 ^ 300 * (16 * (textSize c * (2 ^ j) ^ 21)) := by
  have time := time_le idleDevice c (a := j + 2) (L := k) ⟨hk, j.lt_succ_self, (j + 1).lt_succ_self⟩
  rw [packed_first] at time
  logs [j + 3 ≤ 4 * 2 ^ j]

private theorem runs_first {c y : BinaryTree} {j k : ℕ} {input : List Word} (hk : k < 2 ^ j)
    (hc : 3 * textSize c + 5 ≤ 2 ^ j) (h : Eval c (start k input) y (2 ^ j + k)) :
    (idleDevice.program c).prog.Runs noOracle 0 0
      (.start [6 * 2 ^ j + (2 ^ j + k)] ((List.range k).map (input.getD · 0))) (.done ())
      fun _ D κ => D.words (2 ^ j + k) = outWords (2 ^ j + k) y ∧
        κ.steps ≤ (idleDevice.program c).time (6 * 2 ^ j + (2 ^ j + k)) 1 := by
  have packs : Packs (j + 2) (j + 1) j k := ⟨hk, j.lt_succ_self, (j + 1).lt_succ_self⟩
  obtain ⟨-, -, rounds, words⟩ := packs.eval
  have run := (runs_program idleDevice c (packed (j + 2) (j + 1) j k) ((List.range k).map (input.getD · 0))).2
  have pad (v) (hv : v < k) : Prog.memOf ((List.range k).map (input.getD · 0)) v = input.getD v 0 := by
    simp [Prog.memOf, hv]
  rw [Device.den_of_steps (l := input) (by omega) (words.symm ▸ pad) (by rw [rounds, words]; exact h nil)] at run
  rw [← packed_first, ← rounds]
  refine (run.rel (S := fun a _ => a = outWords _ y) (.done rfl)).mono ?_
  rintro _ D κ ⟨_, rfl, result, steps⟩
  exact ⟨result.symm, steps⟩

/-- The power of two exceeds the rounds and the length of the text, and is not much larger. -/
theorem exists_pow {ρ : Fin 4 → ℕ} {k : ℕ} (hk : s.level.eval ρ = k) :
    ∃ j, s.pow.eval ρ = 2 ^ j ∧ roundsAt s.a k * (k + 2) + (3 * textSize s.first + 5) < 2 ^ j ∧
      2 ^ j ≤ 2 * (roundsAt s.a k * (k + 2) + (3 * textSize s.first + 5)) := by
  generalize hY : roundsAt s.a k * (k + 2) = Y
  have log_le : 2 ^ (Y + (3 * textSize s.first + 5)).log2 ≤ _ := Nat.log2_self_le (by omega)
  refine ⟨(Y + (3 * textSize s.first + 5)).log2 + 1, ?_, Nat.lt_log2_self, by rw [pow_succ]; omega⟩
  simp [pow, Par.eval, hk, ← hY, roundsAt, pow_succ, mul_assoc]

private theorem values_frame {ρ : Fin 4 → ℕ} {k X P : ℕ} (hk : s.level.eval ρ = k) (hX : s.level.Below ρ X)
    (hP : s.pow.eval ρ = P) :
    Values ρ (X + 7 * P + 2 * k + 6) s.frame [6 * P + (P + k), k, P + k, k + (P + k)] := by
  have hR : s.rounds.eval ρ = P + k := congrArg₂ (· + ·) hP hk
  have rounds : s.rounds.Below ρ (X + 7 * P + 2 * k + 6) :=
    Par.Below.wide (hX.mono (by omega)) (hR.le.trans (by omega))
  obtain ⟨pow, level, -⟩ := id rounds
  have sixfold : ((num 6).mul s.pow).Below ρ (X + 7 * P + 2 * k + 6) :=
    ⟨below_num (by omega) (by omega), pow, by simp [hP]; omega⟩
  refine .cons ⟨?_, sixfold, rounds, ?_⟩ (.cons ⟨hk, level⟩ (.cons ⟨hR, rounds⟩ (.cons ⟨?_, level, rounds, ?_⟩ .nil)))
  all_goals simp [Par.eval, hP, hR, hk] <;> omega

variable {s} {input : List Word} {k x : ℕ}

/-- The run works at the level `k` on the first `k` words and leaves its result `y` behind them; `U` bounds the text
and the rounds. -/
private theorem runs_before {y : BinaryTree} {U R : ℕ} {C : Store} {ρ : Fin 4 → ℕ} {rest p} {Q : Store → ℕ → Prop}
    (eval : s.level.eval ρ = k) (below : s.level.Below ρ (k + x))
    (run : Eval s.first (start k input) y (roundsAt s.a k)) (pars : ∀ i : Fin 4, C.aregs (i + 1) = ρ i)
    (words : ∀ v < k, C.mem v = input.getD v 0) (size_le : s.size ≤ U) (level_le : k + x + 2 ≤ U)
    (work_le : roundsAt s.a k * (k + 2) ≤ U) (hR : s.rounds.eval ρ = R)
    (next : ∀ D m, (∀ i : Fin 4, D.aregs (i + 1) = ρ i) → D.aregs 6 = k → D.aregs 8 = k + R →
      D.mem = writeAt C.mem k (List.ofFn (outWords R y)) → roundsAt s.a k ≤ R ∧ k + R + 1 ≤ 40 * U →
      (s.before rest).overhead + m ≤ 2 ^ 448 * U ^ 22 + rest.overhead →
      rest.Runs Θ₁ p ⊤ 0 D (.done ()) fun _ E n => Q E (m + n)) :
    (s.before rest).Runs Θ₁ p ⊤ 0 C (.done ()) fun _ => Q := by
  obtain ⟨j, hP, pow_gt, pow_le⟩ := s.exists_pow eval
  replace pow_le : 2 ^ j ≤ 18 * U := by unfold size at size_le; omega
  obtain rfl : 2 ^ j + k = R := (congrArg₂ (· + ·) hP eval).symm.trans hR
  have rounds_le : roundsAt s.a k ≤ roundsAt s.a k * (k + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have level_lt : k < 2 ^ j := by nlinarith [show 0 < roundsAt s.a k by unfold roundsAt; positivity]
  have guest := runs_first level_lt (by omega) (run.mono (by omega))
  have text : (idleDevice.program s.first).prog.length ≤
      (idleDevice.program s.first).time (6 * 2 ^ j + (2 ^ j + k)) 1 :=
    (runs_program idleDevice _ _ []).1
  have time := time_first s.first level_lt
  obtain ⟨D, n₀, setup, regs, setup_le⟩ := reaches_codes le_rfl pars (s.values_frame eval below hP)
  generalize 2 ^ j = P, (idleDevice.program s.first).time _ 1 = N at *
  have mem : D.mem = C.mem := funext fun v => setup.agree.mem v id
  have given : readWords D.mem 0 k = (List.range k).map (input.getD · 0) :=
    List.map_congr_left fun v hv => by rw [mem, Nat.zero_add, words v (List.mem_range.1 hv)]
  have call := runs_call (C := D) (T := k + (P + k)) (b := .lit 0) (v := 0) (ℓ := k) (n := P + k)
    (lv := 6 * P + (P + k)) (N := N) (p := p) rfl (regs 1 (by simp)) (regs 2 (by simp)) (regs 0 (by simp))
    (R := fun _ G => G.words (P + k) = outWords (P + k) y) (given ▸ guest) (by omega)
  refine .seq_pure (setup.runs le_top (.seq_done (call.mono ?_)))
  rintro _ _ m₀ ⟨⟨G, out, rfl⟩, call_le⟩
  have written : (D.write (0 + k) (readWords G.mem (G.aregs 0) (P + k))).mem =
      writeAt C.mem k (List.ofFn (outWords (P + k) y)) := by
    rw [← out, ← mem, Nat.zero_add, Store.ofFn_words]
  have frame_le : n₀ ≤ 220 * U * (40 * (200 * U) ^ 3) :=
    setup_le.trans (Nat.mul_le_mul (s.size_frame.trans (by omega))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have text_le : (s.before rest).overhead ≤ 22000 * U + N + 1000 + rest.overhead :=
    (s.overhead_before rest).trans (by omega)
  have guest_le : N ≤ 2 ^ 300 * (16 * (U * (18 * U) ^ 21)) := time.trans (by gcongr; unfold size at size_le; omega)
  have address : awt (k + (P + k)) ≤ k + (P + k) := Prog.awt_le_self _
  have total : n₀ + 3 * N + 40000 * U ≤ 2 ^ 448 * U ^ 22 := by
    have pos : 0 < U := by omega
    clear * - frame_le guest_le pos
    logs
  refine (next (D.write ..) (n₀ + m₀) (fun i => (setup.agree.aregs _ (by simp)).trans (pars i)) (regs 1 (by simp))
    (regs 3 (by simp)) written (by omega) ?_).mono fun _ _ n => (congrArg (Q _) (Nat.add_assoc n₀ m₀ n)).mp
  generalize 2 ^ 448 * U ^ 22 = V at *
  omega

/-- The result of the run puts the bits of the numbers into the memory. -/
private theorem bits_written {n k R : ℕ} {xs : List ℕ} {μ : ℕ → Word} (fit : ∀ x ∈ xs, x < 2 ^ n) (i) (hi : i < R)
    (p) (hp : p < 64) : (writeAt μ k (List.ofFn (outWords R (BinaryTree.bits (header n xs)))) (k + i)).getLsbD p =
      (xs.getD (p % 16) 0).testBit (4 * i + p / 16) := by
  have word : writeAt μ k (List.ofFn (outWords R (BinaryTree.bits (header n xs)))) (k + i) =
      outWords R (BinaryTree.bits (header n xs)) ⟨i, hi⟩ := by
    simp [writeAt, hi]
  rw [word, show p % 16 = (64 * i + p) % 16 by omega, show 4 * i + p / 16 = (64 * i + p) / 16 by omega,
    ← getD_header fit]
  simp only [outWords, outBits, getLsbD_wordsOfBits, hp, decide_true, Bool.true_and, BitVec.getLsbD_ofFnLE,
    show 64 * i + p < 64 * R by omega, dite_true, unbits_bits]

/-- The numbers that the run writes are at most `T`; they go to registers, and their words are cleared. -/
theorem runs_read {T U n : ℕ} {xs : List ℕ} {ρ : Fin 4 → ℕ} {p} {C : Store} (eval : s.level.eval ρ = k)
    (below : s.level.Below ρ (k + x)) (first : Announces s.first s.a k input n xs) (hT : ∀ y ∈ xs, y ≤ T)
    (pars : ∀ i : Fin 4, C.aregs (i + 1) = ρ i) (words : ∀ v < k, C.mem v = input.getD v 0) (size_le : s.size ≤ U)
    (level_le : k + x + 2 ≤ U) (work_le : roundsAt s.a k * (k + 2) ≤ U) :
    (s.before Slots.horner.lift).Runs Θ₁ p ⊤ 0 C (.done ()) fun _ D m =>
      ((∀ f < 16, D.aregs (10 + f) = xs.getD f 0) ∧ (∀ i : Fin 4, D.aregs (i + 1) = ρ i) ∧
        ∀ v, D.mem v = if k ≤ v ∧ v < k + s.rounds.eval ρ then 0 else C.mem v) ∧
      (s.before Slots.horner.lift).overhead + m ≤ 2 ^ 449 * U ^ 22 + 2 ^ 20 * (U * (1 + awt T) + T) := by
  refine runs_before eval below first.run pars words size_le level_le work_le rfl ?_
  generalize s.rounds.eval _ = R at *
  intro D m held base stop written ⟨digits, room⟩ first_le
  have small : ∀ y ∈ xs, y ≤ T ∧ y < 2 ^ (4 * R) := fun y hy =>
    ⟨hT y hy, (first.fit y hy).trans_le (Nat.pow_le_pow_right two_pos (by have := first.digits; omega))⟩
  obtain ⟨E, m₁, read, numbers, cleared, read_le⟩ := Slots.reaches_horner (T := T) (x := (xs.getD · 0)) (k := k)
    (C := D) (Z := U)
    (fun f _ => List.getD_of_forall (p := fun y => y ≤ T ∧ y < 2 ^ (4 * R)) small ⟨T.zero_le, by positivity⟩ f)
    base stop room (written ▸ bits_written first.fit)
  refine read.runs le_top ⟨⟨numbers, fun i => (read.agree.aregs _ (by simp)).trans (held i), fun v => ?_⟩, ?_⟩
  · rw [cleared, written]
    split
    · rfl
    · exact writeAt_outside _ _ _ (by simp; omega)
  have text : (Slots.horner.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 14000 := of_decide_eq_true (by kernel_rfl)
  have total : 2 ^ 448 * U ^ 22 + 14016 ≤ 2 ^ 449 * U ^ 22 := by
    have : 0 < U ^ 22 := Nat.pow_pos (by omega)
    omega
  generalize (Slots.horner.lift : Asm.Code (Adjoin Empty) Empty).overhead = last at *
  omega

end Front

namespace Source

variable {s : Source} {ps : List ℕ} {input work : List Word} {k x n : ℕ}

/-- The first run works at the level `k`; the numbers that it writes are at most `T`. -/
private theorem runs_read {T : ℕ} {xs : List ℕ} (told : Spans s.level x ps work k)
    (first : Announces s.first s.a k work n xs) (hT : ∀ y ∈ xs, y ≤ T) {p} {C : Store}
    (pars : ∀ i : Fin 4, C.aregs (i + 1) = params ps i) (mem : C.mem = Prog.memOf work) :
    (s.before Slots.horner.lift).Runs Θ₁ p ⊤ 0 C (.done ()) fun _ D m =>
      ((∀ f < 16, D.aregs (10 + f) = xs.getD f 0) ∧ D.mem = Prog.memOf work) ∧
      (s.before Slots.horner.lift).overhead + m ≤
        2 ^ 449 * s.unit x k ^ 22 + 2 ^ 20 * (s.unit x k ^ 2 * ((T + 1) * (1 + awt T))) := by
  obtain ⟨size_le, level_le, work_le⟩ := s.le_unit' x k
  refine (Front.runs_read told.eval told.below first hT pars (fun _ _ => mem ▸ rfl)
    ((Nat.le_add_left ..).trans size_le) level_le work_le).mono ?_
  refine fun _ D m ⟨⟨numbers, _, cleared⟩, steps⟩ => ⟨⟨numbers, funext fun v => (cleared v).trans ?_⟩,
    steps.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
  · rw [mem]
    split
    · exact (List.getD_eq_default _ _ (by have := told.len; omega)).symm
    · rfl
  · have square : s.unit x k ≤ s.unit x k ^ 2 ∧ 1 ≤ s.unit x k ^ 2 :=
      ⟨Nat.le_self_pow two_ne_zero _, Nat.one_le_pow _ _ (by omega)⟩
    generalize s.unit x k ^ 2 = V, s.unit x k = U at *
    nlinarith [Nat.mul_le_mul_right (1 + awt T) square.1, Nat.mul_le_mul_right T square.2,
      Nat.zero_le (V * T * awt T)]

/-- The same after the run that hands on `work`. -/
theorem runs_numbers {T : ℕ} {xs : List ℕ} (told : Spans s.level x ps work k)
    (handed : Handed s.front x ps input work k) (first : Announces s.first s.a k work n xs) (hT : ∀ y ∈ xs, y ≤ T) {p} :
    s.numbers.Runs Θ₁ p ⊤ 0 (.start ps input) (.done ()) fun _ D m =>
      ((∀ f < 16, D.aregs (10 + f) = xs.getD f 0) ∧ D.mem = Prog.memOf work) ∧
      s.numbers.overhead + m ≤ 2 ^ 450 * s.unit x k ^ 22 + 2 ^ 20 * (s.unit x k ^ 2 * ((T + 1) * (1 + awt T))) := by
  obtain ⟨size_le, level_le, -⟩ := s.le_unit x k
  unfold numbers
  unfold size at size_le
  generalize s.front = front at *
  obtain _ | f := front
  · obtain rfl : work = input := handed
    exact (runs_read told first hT (aregs_start ps work) rfl).mono fun _ _ _ h => ⟨h.1, h.2.trans (by gcongr; omega)⟩
  obtain ⟨k₀, y, told₀, run, level, rfl⟩ := handed
  obtain ⟨j, hP, pow_gt, -⟩ := f.exists_pow told₀.eval
  have rounds : f.rounds.eval (params ps) = 2 ^ j + k₀ := congrArg₂ (· + ·) hP told₀.eval
  refine Front.runs_before (U := s.unit x k) told₀.eval told₀.below run (aregs_start ps input) (fun _ _ => rfl)
    ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans size_le)) (by omega) (by omega) rfl ?_
  intro D m pars _ _ written _ front_le
  refine (runs_read told first hT pars (written.trans (memOf_behind told₀.len y))).mono
    fun _ _ _ ⟨result, first_le⟩ => ⟨result, ?_⟩
  rw [Option.elim_some]
  omega

/-! ## The main run -/

/-- The factor that the first run contributes to the time. -/
@[expose] def firstCost (s : Source) (x k : ℕ) : ℕ := 2 ^ 500 * s.unit x k ^ 22

/-- After the first run the level is made from the numbers, and the main run starts. -/
private theorem runs_main {D : Store} {a b j L Λ : ℕ} (hΛ : packed a b j L = Λ)
    (regs : ∀ f < 16, D.aregs (10 + f) = [a, b, j, L].getD f 0) :
    (tell.lift ;; (noting.program (hosted s.code)).code).Runs Θ₁ (recording .empty).prices ⊤ 0 D
      (heard (hosted s.code) Λ D.mem) fun x E m => x = E.words (mid.eval Λ) ∧
        (tell.lift ;; (noting.program (hosted s.code)).code).overhead + m ≤
          1000 * ((Λ + 1) * (1 + awt Λ)) + 6000 + (noting.program (hosted s.code)).time Λ 1 := by
  obtain ⟨E, m, level, value, level_le⟩ := Slots.reaches_lev (C := D) (d := 26) (r := 10) (by decide) (by decide)
    (regs 0 (by decide)) (regs 1 (by decide)) (regs 2 (by decide)) (regs 3 (by decide)) hΛ.le
  replace value : E.aregs 26 = Λ := value.trans hΛ
  have told : Exec ⊤ tell D _ _ := (level.enlarge le_top).seq (.atom (u := .acopy 1 (.reg 26)) trivial)
  have mem : ((Atom.acopy 1 (.reg 26)).act E).mem = D.mem := funext fun v => level.agree.mem v id
  have main := runs_code noting (hosted s.code) (Λ := Λ) (D := (Atom.acopy 1 (.reg 26)).act E) (by simp [value])
  rw [mem] at main
  refine .seq_pure (told.runs le_top (main.mono fun _ _ _ ⟨result, steps⟩ => ⟨result, ?_⟩))
  have text : (tell.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 999 :=
    of_decide_eq_true (by kernel_rfl)
  have text_le := (overhead_seq_le _ (noting.program (hosted s.code)).code).trans (Nat.add_le_add_right text _)
  have copy_le : awt Λ ≤ (Λ + 1) * (1 + awt Λ) := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ Λ.succ_pos)
  simp only [Atom.steps, Operand.eval_reg, value, mul_assoc 121] at *
  omega

variable (s) in
/-- The run of the code at the level `Λ`. -/
noncomputable abbrev made (input : List Word) (Λ : ℕ) : Comp Θ₁ (Fin (mid.eval Λ) → Word) :=
  heard (hosted s.code) Λ (Prog.memOf input)

theorem makes {a b j L N q : ℕ} (told : Spans s.level x ps work k) (handed : Handed s.front x ps input work k)
    (first : Announces s.first s.a k work n [a, b, j, L]) (packs : Packs a b j L)
    (hN : (s.firstCost x k + 2 ^ 300 * s.size * 2 ^ (19 * j)) * (2 ^ a * (a + 1)) ≤ N)
    (hq : 2 ^ 78 * ((2 ^ j) ^ 6 * 2 ^ b) ≤ q) :
    Makes (ar := recording .empty) s.marked ps input N q (s.made work (packed a b j L)) := by
  have small : ∀ x ∈ [a, b, j, L], x ≤ packed a b j L := by
    have exponents : a < 2 ^ a ∧ b < 2 ^ b ∧ j < 2 ^ j := ⟨a.lt_two_pow_self, b.lt_two_pow_self, j.lt_two_pow_self⟩
    simp [packed]
    omega
  have digits : awt (packed a b j L) ≤ a := Prog.awt_le_of_lt (packs.packed_lt.trans_le (by logs [wordBits]))
  have linear : (packed a b j L + 1) * (1 + awt (packed a b j L)) ≤ 2 * 2 ^ a * (a + 1) :=
    Nat.mul_le_mul packs.packed_lt (by omega)
  have main : (noting.program (hosted s.code)).time (packed a b j L) 1 ≤ 2 ^ 300 * s.size * 2 ^ (19 * j) * _ :=
    (time_le noting _ packs).trans (by gcongr; unfold size; omega)
  have level := (s.le_unit x k).2.1
  have run : s.body.Runs Θ₁ (recording .empty).prices ⊤ 0 (.start ps input) (s.made work (packed a b j L))
      fun x E m => x = E.words (mid.eval (packed a b j L)) ∧ s.body.overhead + m + (ps.map Prog.wt).sum ≤ N := by
    refine .seq_pure ((runs_numbers told handed first small).mono fun _ D m ⟨⟨regs, mem⟩, first_le⟩ => ?_)
    rw [made, ← mem]
    refine (runs_main rfl regs).mono fun _ _ m' ⟨result, main_le⟩ => ⟨result, ?_⟩
    have text : s.body.overhead ≤ _ := overhead_seq_le ..
    have words := told.informed.words_le
    rw [add_mul, firstCost] at hN
    generalize (packed a b j L + 1) * _ = F, s.unit x k = U at *
    have rest : 2 ^ 450 * U ^ 22 + 2 ^ 20 * (U ^ 2 * F) + 1000 * F + 6000 + 4 * U ≤
        2 ^ 500 * U ^ 22 * (2 ^ a * (a + 1)) := by logs [0 < U]
    omega
  exact .of_code told.four
    (Nat.zero_add q ▸ Device.qubitsWithin_den (D := noting) ((Device.ancillas_handler packs).trans hq) _ :) run

end Source

/-! ## Programs that make the main run -/

variable {P : Prog (Adjoin Empty) Empty} {c : BinaryTree} {ps : List ℕ} {input work : List Word} {a b j L N q E O : ℕ}
  {t : Alg runSig (List Bool)}
  (h : Makes (ar := recording .empty) P ps input N q (heard (hosted c) (packed a b j L) (Prog.memOf work)))
  (packs : Packs a b j L) (code : 3 * textSize (hosted c) + 5 ≤ 2 ^ j)
  (follows : Follows runLaws.ans c work L E (2 ^ j) t)
  (fits : t.Asks runLaws.ans (Stream.Fits (2 ^ j) (2 ^ a) (2 ^ b))) (hO : O ≤ 2 ^ j + L)
include h packs code follows fits hO

theorem carries_of_makes : Carries (silence P) ps input O E N q t :=
  have ⟨_, _, rounds, _⟩ := packs.eval
  follows.carries Stream.raw_injective (fun _ _ => id) fits (by omega) (by omega)
    (h.silence.plays (obeys_program _ packs code (μ := Prog.memOf work) (l := work) fun _ _ => rfl))

theorem enacts_of_makes [Withheld none P] {levels : Set ℕ} (level : packed a b j L ∈ levels := by trivial) :
    Enacts P ps input O E N q t levels := by
  obtain ⟨-, -, rounds, words⟩ := packs.eval
  obtain ⟨K, sim, enough⟩ := follows
  refine ⟨h.toKeeps, fun B hB m hm T hT => h.traced (by omega) ?_ hT, .of_spares (N := N) fun T hT p l path => ?_⟩
  swap
  · have made : (heard (hosted c) (packed a b j L) (Prog.memOf work)).Path p (l.1.words _) :=
      h.output T hT ▸ path_map.2 ⟨l, path, rfl⟩
    exact spares_den (l := work) (by omega) (fun _ _ => rfl) p _ made
  refine (hB.traced packs code (fun _ _ => rfl) sim enough fits level).mono ?_
  rintro l _ ⟨o, run, rfl, whole⟩
  refine ⟨o, run, ?_, whole⟩
  cases o
  exacts [by simp, (bitsOfWords_outWords (by omega) _).trans (enc_bits _ ▸ outBits_enc ..)]

end QL.Long

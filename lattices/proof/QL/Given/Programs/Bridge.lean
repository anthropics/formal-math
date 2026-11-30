/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.Close.Long.Quantum
public import QL.Close.Short.ToPoly
public import QL.Run.Party.Eff.Laws
import Crypto.Machine.Space
import QL.Host.Rounds.Stretches
import Crypto.Machine.Footprint

/-! # From the formats of the end theorems to `DeterministicTime` and `QuantumTime`

The statements of `PaperDefs` give a program the words of its input and bound its time by a function of the input. The
same program, or a program in front of it, does so if it keeps to one of the other formats. -/

public section

namespace QL.Common

open Crypto Common

variable {α β : Type} [Enc α] [Enc β] {x : α} {good : β → Prop}

/-! ## Lengths -/

theorem bits_pow_le (x : α) (u c : ℕ) : (64 * (wordsOf x).length + u + 2) ^ c ≤ (bitSize x + u + 2) ^ (7 * c) := by
  have words := length_wordsOf_le_bitSize x
  have constant : 2 ^ 6 ≤ (bitSize x + u + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right (bitSize x + u + 2) constant).trans' (by omega)) _

/-- The time of a program that is told `u` is polynomial in `u` and the length of the string. -/
theorem time_le {Ω : Type} (P : Bounded Ω) (x : α) (u : ℕ) :
    P.time (wordsOf x).length u ≤ (bitSize x + u + 2) ^ (7 * P.timeExponent) := bits_pow_le x u P.timeExponent

/-! ## Deterministic programs -/

section
variable {P : Prog Empty Empty} {told : List ℕ} {N c : ℕ} {y : β}

/-- A program that halts in time and prints `y`; the memory is at most the time. -/
theorem dtime_of_prints (halts : HaltsOn P told (wordsOf x) N) (prints : Prints P told (wordsOf x) N y) :
    TimeWithOracles .empty P x N (· = y) told := by
  have within : ∀ O : Oracle .empty, ∀ r ∈ runsWith P told N (wordsOf x) O N, r.halted ∧ r.cost ≤ N ∧ r.space ≤ N := by
    refine (Tape.forall_runsWith_iff (Φ := fun _ k s => k ≤ N ∧ s ≤ N)).2
      ((haltsOn_iff.1 halts).of_path fun es l path => ?_)
    have time := (haltsOn_iff.1 halts).path path
    have space := (Prog.space_le_of_path_tree path).trans (Nat.add_le_add_right (Prog.fp_start ..) _)
    rw [Tape.weight_empty]
    omega
  refine ⟨prints.1, N, fun O r run => ?_⟩
  obtain ⟨halted, time, space⟩ := within O r run
  obtain rfl : O = nofun := funext nofun
  obtain ⟨_, only, -⟩ := runsWith_classical prints.1 told N (wordsOf x) (ar := .empty) nofun N
  obtain rfl := List.mem_singleton.1 (only ▸ run)
  have result : P.result .empty nofun told (wordsOf x) N N = r.out :=
    congrArg (fun l : List (RunOutcome .empty N) => (l.head?.map Prog.Outcome.out).getD 0) only
  exact ⟨halted, mod_cast time, mod_cast space, y, rfl, result ▸ prints.2⟩

theorem haltsOn_of_uses (h : P.Uses .empty told { time := N }) (input : List Word) : HaltsOn P told input N :=
  fun r run => (h.halts nofun nofun input r run).imp_right And.left

theorem dtime_of_maps (time : PolyTime P c) (maps : Maps P c x y) :
    DeterministicTime P x ((bitSize x + 2) ^ (7 * c) : ℕ) (· = y) :=
  have le := Nat.cast_le.2 ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) c).trans (bits_pow_le x 0 c))
  (dtime_of_prints (haltsOn_of_uses (time.uses (length_wordsOf_pos x)) _) (maps _ _ (gives_wordsOf x))).mono le le
    fun _ => id

theorem dtime_of_fpBy {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {f : ∀ i, β i}
    (h : FPBy P c x f) (i : ι) :
    DeterministicTime P (x i) ((bitSize (x i) + 2) ^ (7 * c) : ℕ) (· = f i) :=
  dtime_of_maps h.1 (h.2 i)

end

/-! ## Quantum programs -/

/-- After the first step, the states and the steps do not show whether `u` was told. -/
private theorem exec_untold {P : PolyQuantumProgram} (h : P.Untold) (κ u n : ℕ) (input : List Word) (O : Oracle .empty)
    (R : QOracle .empty) :
    (Prog.exec .empty O R (n + 1) (P.prog.atStart [κ] input)).map (fun r => (r.1, r.2.own)) =
      (Prog.exec .empty O R (n + 1) (P.prog.atStart [κ, u] input)).map fun r => (r.1, r.2.own) := by
  have start : P.prog.atStart (ar := .empty) [κ] input = P.prog.atStart [κ, 0] input := by
    rw [Prog.atStart, Prog.Cfg.start, ← Prog.Store.start_append_zero]
    rfl
  have step : Prog.step .empty O R (P.prog.atStart [κ, 0] input) = Prog.step .empty O R (P.prog.atStart [κ, u] input) :=
    (Subsingleton.elim _ R) ▸ h.step_start .empty O κ 0 u input
  rw [start]
  simp only [Prog.exec, List.map_flatMap, List.map_map, step]
  rfl

/-- A quantum program that does not read `u` need not be told it. -/
theorem within_of_untold [Enc.Injective β] {Q : PolyQuantumProgram} {u κ : ℕ} {p : ℝ} {input : List Word}
    (untold : Q.Untold) (h : Q.Returns u x fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) (given : Gives κ input x) :
    Within Q.prog [κ] input (Q.time κ u) (Q.time κ u) fun pr : (BitVec (Q.width κ u) → Prop) → ℝ =>
      p ≤ pr fun r => ∃ y, good y ∧ Says r y := by
  classical
  obtain ⟨-, halts, μ, success, law⟩ := h κ input given
  replace success := success.trans_eq (halts.pr_eq_outputProb law)
  obtain ⟨n, time⟩ : ∃ n, Q.time κ u = n + 1 := Nat.exists_eq_succ_of_ne_zero (by unfold Bounded.time; positivity)
  replace halts : HaltsOn Q.prog [κ, u] input (n + 1) := time ▸ halts
  rw [time] at success ⊢
  have states := exec_untold untold κ u n input nofun nofun
  have timely : ∀ r ∈ (Prog.exec .empty nofun nofun (n + 1) (Q.prog.atStart [κ, u] input)).map fun r => (r.1, r.2.own),
      r.1.Final ∧ Q.prog.length + (Prog.wt κ + (Prog.wt u + 0)) + r.2 ≤ n + 1 :=
    List.forall_mem_map.2 fun r run => of_decide_eq_true (halts _ (List.mem_map_of_mem run)).1
  have early : ∀ r ∈ (Prog.exec .empty nofun nofun (n + 1) (Q.prog.atStart [κ] input)).map fun r => (r.1, r.2.own),
      r.1.Final ∧ Q.prog.length + (Prog.wt κ + 0) + r.2 ≤ n + 1 :=
    fun r run => (timely r (states ▸ run)).imp_right fun _ => by omega
  have ends : HaltsOn Q.prog [κ] input (n + 1) := List.forall_mem_map.2 fun r run =>
    have ⟨final, short⟩ := early _ (List.mem_map_of_mem run)
    ⟨decide_eq_true ⟨final, short⟩, short⟩
  have value (ps) (R : BitVec (Q.width κ u) → Prop) (halts : HaltsOn Q.prog ps input (n + 1)) :
      outputWeight Q.prog ps (n + 1) input R =
        (((Prog.exec .empty nofun nofun (n + 1) (Q.prog.atStart ps input)).map fun r => (r.1, r.2.own)).map fun r =>
          r.1.bank.qs.trace.re * if R (readBits r.1.C.mem (r.1.C.aregs 0) _) then 1 else 0).sum := by
    simp only [outputWeight, runs, Prog.run, Prog.haltedPayoff, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r run => ?_)
    have halted := (halts _ (List.mem_map_of_mem run)).1
    simp only [Function.comp] at halted ⊢
    simp only [halted, ite_true]
  exact ⟨ends.qubitsOn, _, le_rfl, ends, success.trans_eq (by rw [value _ _ ends, value _ _ halts, states])⟩

theorem qtime_of_untold [Enc.Injective β] {Q : PolyQuantumProgram} {u : ℕ} {p : ℝ} (untold : Q.Untold)
    (h : Q.Returns u x fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) :
    QuantumTime Q.prog x ((bitSize x + u + 2) ^ (7 * Q.timeExponent) : ℕ) good p :=
  QuantumTime.mono ⟨_, within_of_untold untold h (gives_wordsOf x)⟩ (Nat.cast_le.2 (time_le Q x u)) (fun _ => id) le_rfl

end QL.Common

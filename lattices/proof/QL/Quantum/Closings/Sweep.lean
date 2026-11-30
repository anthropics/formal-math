/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Closings.Linear
public import QL.Quantum.Play.Sweep
import QL.Close.Long.Quantum
import QL.Close.Short.ToPoly
import QL.Close.Short.Quasi
import QL.Machine.Recorded.TraceSide
import QL.Quantum.Long.Closings.Closing
import QL.Num.Logs.Basic

/-! # Rounds `j = 0, 1, 2, …` on the quantum machine, the round `j` in time `2 ^ j` times the size of the given circuit

The host writes `u = j + 1` behind the input; then the level is computed, and the circuits are written out and played.
The program that asks for them finds `j` in its input. -/

namespace QL.Expand

open Crypto Common Machine Play

variable {G : Type} [Gates G]

/-! ## The round knows its number -/

/-- The first run finds the number behind the input. -/
theorem top_count {ι : Type} {l rest : ι → List Word} {j k : ι → ℕ} (le : ∀ i, (l i).length + j i + 1 ≤ k i)
    (hL : PolyU (top k fun i => notched (l i) (j i) ++ rest i) fun i => (l i).length + j i + 1) :
    PolyU (top k fun i => notched (l i) (j i) ++ rest i) j := polyU_notched hL top_bits fun i => by
  obtain ⟨d, more⟩ := Nat.exists_eq_add_of_le (le i)
  have len : (notched (l i) (j i)).length = (l i).length + j i + 1 := by simp [Nat.add_assoc]
  rw [more, inputBits_append len, ← len, inputBits_length]
  exact List.prefix_append ..

/-- A steady program is steady if its host puts `j` into its input. -/
theorem Steady.paired [Gates.Matrices G] [Enc G] [Letters G] {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram}
    {ξ : α} {V : Common.QuantumCircuit G} {j N Q c : ℕ} {μ : PMF (Option γ)} {g : Ticker}
    (h : Steady P 0 (ξ, unary j) V N Q c μ) (pairs : g.Pairs ξ) : Steady (P.paired g) (j + 1) ξ V N Q c μ :=
  ⟨h.halts.paired pairs, fun _ _ given K => (h.halts.prob_paired pairs given K fun _ y =>
      QueriesIn (∀ S ∈ ·, Small V N S) y.base.log).trans (h.small _ _ (given.paired j) K),
    h.few.imp fun _ few => ⟨few.1.paired h.halts pairs, few.2⟩,
    fun ν ε hε near => (h.near ν ε hε near).paired h.halts pairs⟩

/-- An input in words, a circuit, and the number of the round. -/
structure Round {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (ξ : ∀ i, α i) (G : Type) [Gates G] : Type
    extends Case ξ G where
  u : ℕ

namespace Round

variable {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} (c x : ℕ) (r : Round ξ G)

theorem gives_unary :
    Gives (r.κ + r.u) (toWords (word (64 * (r.κ + r.u)) (bitsOf (unary r.u)))) (unary r.u) := by
  have words := r.given.begins.pos
  have bits := (length_bitsOf_le (unary r.u)).trans_eq (congrArg _ (leafCount_unary _))
  refine ⟨by rw [length_toWords, words_eq]; omega, ?_⟩
  rw [wordsNum_toWords]
  exact prefix_bitList_word (by omega)

/-- The numbers of the round `u` are those of an input of `κ + u` words that spells `u`. -/
abbrev case : Case unary G := ⟨r.u, r.κ + r.u, _, r.V, r.gives_unary⟩

/-- The numbers that the first run writes. -/
abbrev sizes (e : ℕ) : List ℕ :=
  let ω₀ := sizeWords r.V.size + x; let gap := r.case.gap (2 ^ ·) c x; let t := nextPow2 (r.V.size + 1) * (5 + x)
  [r.case.level (2 ^ ·) c, ω₀, gap, r.κ + r.u + 1 + t * ω₀, r.κ + r.u + 1 + 0 + t * (ω₀ + gap),
    (r.κ + r.u + 2) ^ e, 0] ++ []

/-- The first run computes the level and the sizes. -/
theorem exists_announces [Enc G] (e : ℕ) : ∃ᵈ (first : BinaryTree) (a : ℕ × ℕ), ∀ r : Round ξ G, ∃ n,
    Long.Announces first a (join (r.κ + r.u + 1) r.j)
      (notched r.input r.u ++ listing (5 + x) (sizeWords r.V.size + x) r.V.lines) n (r.sizes c x e) := by
  let k (r : Round ξ G) := join (r.κ + r.u + 1) r.j
  let words (r : Round ξ G) := notched r.input r.u ++ listing (5 + x) (sizeWords r.V.size + x) r.V.lines
  obtain ⟨hk, hj⟩ := un_of_join (top_level : PolyU (top k words) _)
  have hu : PolyU (top k words) (·.u) := top_count
    (fun r => r.given.1 ▸ (Nat.le_add_right ..).trans (le_add_right (Nat.le_self_pow two_ne_zero _)))
    (hk.congr fun r => by simp only [r.given.1])
  have hκ : PolyU (top k words) (·.κ) :=
    ((hk.un_sub (.const (UnaryNumber.mk 1))).un_sub hu).congr fun r => congrArg UnaryNumber.mk (Nat.add_sub_cancel ..)
  have power : Poly (top k words) fun r => nextPow2 (r.V.size + 1) := (Poly.const 2).nat_pow (hj.un_add (.const _))
  have narrow : Poly (top k words) fun r => sizeWords r.V.size :=
    (((hj.un_add (.const _)).un_div (.const 64)).un_add (.const _)).toPoly
  have hn : PolyU (top k words) fun r => r.case.n (2 ^ ·) c := .un_clog (.const 4) (by poly [Case.size])
  have hg : PolyU (top k words) fun r => r.case.g := .un_clog (.const 4) (by poly)
  obtain ⟨first, a, h⟩ := Long.exists_announces (k := k) (input := words) (xs := (·.sizes c x e))
    (by poly [sizes, Case.gap, Case.level, Case.ω, listingLevel, numberWords])
  exact ⟨first, a, fun r => ⟨_, h r⟩⟩

end Round

public theorem sum_le {c : ℕ → ℕ} {J N X : ℕ} (each : ∀ j ≤ J, 48 * c j ≤ 2 ^ j * X) (last : 2 ^ J ≤ 2 * N) :
    12 * ∑ j ∈ Finset.range (J + 1), c j ≤ N * X := by
  have total : 48 * ∑ j ∈ Finset.range (J + 1), c j ≤ (∑ j ∈ Finset.range (J + 1), 2 ^ j) * X := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => each j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
  have powers : ∑ j ∈ Finset.range (J + 1), 2 ^ j ≤ 4 * N := by
    rw [Nat.geomSum_eq le_rfl]
    omega
  have := total.trans (Nat.mul_le_mul_right X powers)
  rw [Nat.mul_assoc] at this
  omega

/-! ## The program -/

/-- The program of the quantum machine that makes the rounds, with the data of `machine`. -/
@[expose] public def sweeper (x : ℕ) (w : BinaryTree × ℕ × ℕ) (P : PolyOracleProgram) (s : Linear) :
    PolyQuantumProgram :=
  ⟨silence (s.1.sweeping P.widthExponent (player P.widthExponent x s.2.1 (writer x w P).prog)), 2 * P.widthExponent,
    s.2.2⟩

variable [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G]

section
variable {β : Type} [Enc β] {x κ : ℕ} {P : PolyOracleProgram} {input l : List Word} {V : Common.QuantumCircuit G}
  {Q c Λ N q : ℕ → ℕ} {ε : ℕ → ℝ} {μ : ℕ → PMF (Option β)} {H : Prog Empty Empty} {R : Prog (Adjoin Empty) Empty}
  {ps : List ℕ} {laid : ℕ → List Word}
  (played : ∀ j, AppliedBy P κ (j + 1) input V (Q j) (ε j) (μ j) H [Λ j] (laid j) (N j) (q j))
include played

theorem halts_of_played (j : ℕ) : HaltsOn H [Λ j] (laid j) (N j) :=
  have ⟨_, _, le, halts, _⟩ := (played j).1
  halts.mono (Nat.cast_le.1 le)

/-- If the guest returns good outputs only, or nothing, then so does the round. -/
theorem one_le_of_played {good : β → Prop} {j : ℕ} {B} (run : Executes (oracleAndCoin (P.width κ (j + 1))) ⊤ [κ, j + 1]
      input P.prog B (m := P.width κ (j + 1)) (orFailure (Says (β := β))))
    (isGood : ∀ l y, B l (some (some y)) → good y) :
    1 ≤ (outputWeight H [Λ j] (N j) (laid j) fun r : BitVec (P.width κ (j + 1)) => ∃ y, good y ∧ Says r y) +
      outputWeight H [Λ j] (N j) (laid j) (· = (0 : BitVec (P.width κ (j + 1)))) := by
  let E (r : BitVec (P.width κ (j + 1))) := (∃ y, good y ∧ Says r y) ∨ r = 0
  have never : outputWeight H [Λ j] (N j) (laid j) (¬E ·) ≤ 0 := outputWeight_le_zero_iff.2 fun r hr occurs => by
    obtain ⟨δ, -, W, carried⟩ := (played j).2
    obtain ⟨_, _ | y, ⟨_, _, -, -, -, -, shown⟩, spelt, -⟩ := (carried _ run).side (O := nofun)
      ((runsWith_empty _).symm ▸ hr) occurs fun _ _ => trivial
    exacts [not_not.2 (.inr spelt), not_not.2 (.inl ⟨y, isGood _ y shown, spelt⟩)]
  have total := (one_le_outputWeight_add (fun O r hr => halts_of_played played j r (runsWith_empty O ▸ hr)) E).trans_eq
    (congrArg (_ + ·) (by convert (emptyLaw_avg_ite (¬E ·)).trans (ENNReal.ofReal_eq_zero.2 never)))
  rwa [add_zero, ENNReal.one_le_ofReal, outputWeight_or fun _ ⟨_, _, spelt⟩ => spelt.ne_zero] at total

/-- The outputs of a round have the law `μ j` up to `ε j`. -/
theorem abs_sub_le_of_played [Enc.Injective β] (good : β → Prop) (j : ℕ) :
    |(μ j).prob {o | ∃ y ∈ o, good y} - outputWeight H [Λ j] (N j) (laid j)
      fun r : BitVec (P.width κ (j + 1)) => ∃ y, good y ∧ Says r y| ≤ ε j := by
  obtain ⟨-, T, le, early, μ', near, law⟩ := (played j).1
  rw [early.outputWeight_eq (Nat.cast_le.1 le), ← early.pr_eq_outputProb law, abs_sub_le_iff]
  have close := (μ j).pr_le_add_tv μ' {o | ∃ y ∈ o, good y}
  have close' := μ'.pr_le_add_tv (μ j) {o | ∃ y ∈ o, good y}
  rw [PMF.tv_comm] at close
  constructor <;> linarith

/-- A round returns nothing with the probability that `μ j` has no output, up to `ε j`. -/
theorem le_zero_of_played [Enc.Injective β] {j : ℕ} {B} (run : Executes (oracleAndCoin (P.width κ (j + 1))) ⊤
      [κ, j + 1] input P.prog B (m := P.width κ (j + 1)) (orFailure (Says (β := β)))) :
    (μ j).prob {none} - ε j ≤ outputWeight H [Λ j] (N j) (laid j) (· = (0 : BitVec (P.width κ (j + 1)))) := by
  have total := one_le_of_played played (good := fun _ => True) run fun _ _ _ => trivial
  have some := (neg_le_abs _).trans (abs_sub_le_of_played played (fun _ => True) j)
  have none : (μ j).prob {none} = 1 - (μ j).prob {o | ∃ y ∈ o, True} := by
    rw [← PMF.pr_compl]
    congr
    ext (_ | _) <;> simp
  linarith

variable (sweeps : Sweeps (recording .empty) R ps l c fun j =>
  ((louder H).output Long.Θ₁ [Λ j] 0 (N j) (laid j) (P.width κ (j + 1))).map resultOf)
include sweeps

/-- The clause of `PolyQuantumProgram.AppliesInTurn` on one input. -/
theorem inTurn_of_played [Withheld none R] {ε' : ℕ → ℝ} (le : ∀ j, ε j ≤ ε' j) : ∃ δ : ℕ → ℝ, 0 ≤ δ ∧
    ∃ W : ∀ j, WordTable G (δ j), ∀ B : ∀ j, Behavior (Sight (oracleAndCoin (P.width κ (j + 1)))) (Option β),
      (∀ j, Executes _ ⊤ [κ, j + 1] input P.prog (B j) (m := P.width κ (j + 1)) (orFailure Says)) → ∀ w,
      Executes .empty ⊤ ps l (silence R) (.inTurn fun j =>
        ((W j).carrying (glue G) V (Q j) (ε' j) (B j)).framed) (m := w)
        fun r y => bitSize y < w → Says r y := by
  choose δ nonneg W carried using fun j => (played j).2
  refine ⟨δ, nonneg, W, fun B run => executes_of_sweeps sweeps (fun j => (carried j _ (run j)).mono ?_)
    fun _ _ _ _ same ⟨l₀, parts, each, events, rest⟩ => ⟨l₀, parts, each, same ▸ events, rest⟩⟩
  exact fun _ o _ ⟨l₀, parts, each, events, errors, rest⟩ out =>
    ⟨o, Behavior.to_loose ⟨l₀, parts, each, events, errors.trans (le j), rest⟩, out⟩

/-- The clause of `PolyQuantumProgram.FindsIn` on one input. -/
theorem finds_of_played [Enc.Injective β] {good : β → Prop} {p : ℝ} {J u T : ℕ} (later : J ≤ u)
    (sure : ∀ j < J, ∃ B, Executes (oracleAndCoin (P.width κ (j + 1))) ⊤ [κ, j + 1] input P.prog B
      (m := P.width κ (j + 1)) (orFailure (Says (β := β))) ∧ ∀ l y, B l (some (some y)) → good y)
    (likely : p + ε J ≤ (μ J).prob {o | ∃ y ∈ o, good y}) (time : 12 * ∑ j ∈ Finset.range (J + 1), c j ≤ T) :
    p ≤ outputWeight (silence R) ps T l fun r : BitVec (64 * (κ + u + 2) ^ (2 * P.widthExponent)) =>
      ∃ y, good y ∧ Says r y := by
  have last := (le_abs_self _).trans (abs_sub_le_of_played played good J)
  have one : max 0 p ≤ 1 := max_le zero_le_one (le_trans (by linarith) (outputWeight_le_one _))
  refine (le_max_right 0 p).trans ((ite_eq_left J.zero_le).ge.trans (le_outputProb_of_rounds sweeps
    (s := fun j => if j ≤ J then max 0 p else 0) (halts_of_played played) (fun j => by positivity)
    (fun j => by split <;> simp [one]) (fun j hj => ?_) (by simp)
    (fun j hj => Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul ..).symm)) time))
  obtain early | rfl := hj.lt_or_eq
  · obtain ⟨B, run, isGood⟩ := sure j early
    rw [ite_eq_left hj, ite_eq_left (Nat.succ_le_of_lt early)]
    refine (le_mul_of_one_le_left (le_max_left ..) (one_le_of_played played run isGood)).trans ?_
    rw [add_mul]
    exact add_le_add_left (mul_le_of_le_one_right (outputWeight_nonneg _) one) _
  · rw [ite_eq_left hj, ite_eq_right j.not_succ_le_self, mul_zero, add_zero]
    exact max_le (outputWeight_nonneg _) (by linarith)

/-- Let `s j` be at most the probability that one of the rounds `j, …, J` with the laws `μ` has an output and that the
first output is good. Then the program has returned a good output with probability `s 0`, up to the errors, when the
time for these rounds is over. -/
public theorem le_outputProb_of_played [Enc.Injective β] {good : β → Prop} {s E : ℕ → ℝ} {J T : ℕ}
    (ends : ∀ j, ∃ B, Executes (oracleAndCoin (P.width κ (j + 1))) ⊤ [κ, j + 1] input P.prog B
      (m := P.width κ (j + 1)) (orFailure (Says (β := β)))) (unit : ∀ j, 0 ≤ s j ∧ s j ≤ 1)
    (round : ∀ j ≤ J, s j ≤ (μ j).prob {o | ∃ y ∈ o, good y} + (μ j).prob {none} * s (j + 1)) (last : s (J + 1) ≤ 0)
    (errors : ∀ j, 0 ≤ E j ∧ 2 * ε j + E (j + 1) ≤ E j) (time : 12 * ∑ j ∈ Finset.range (J + 1), c j ≤ T) :
    s 0 - E 0 ≤ outputWeight (silence R) ps T l fun r : BitVec (P.width κ (J + 1)) => ∃ y, good y ∧ Says r y := by
  refine (le_max_right 0 _).trans (le_outputProb_of_rounds sweeps (s := fun j => max 0 (s j - E j))
    (halts_of_played played) (fun _ => le_max_left ..)
    (fun j => max_le zero_le_one (by linarith [(unit j).2, (errors j).1])) (fun j hj => ?_)
    (max_le le_rfl (by linarith [(errors (J + 1)).1]))
    (fun j hj => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) time)
  obtain ⟨B, run⟩ := ends j
  have found := (le_abs_self _).trans (abs_sub_le_of_played played good j)
  have small : 0 ≤ ε j := (abs_nonneg _).trans (abs_sub_le_of_played played good j)
  let z := outputWeight H [Λ j] (N j) (laid j) (· = (0 : BitVec (P.width κ (j + 1))))
  have next : (μ j).prob {.none} * s (j + 1) - ε j - E (j + 1) ≤ z * max 0 (s (j + 1) - E (j + 1)) :=
    calc _ ≤ ((μ j).prob {.none} - ε j) * s (j + 1) - z * E (j + 1) := by
          linarith [mul_le_of_le_one_right small (unit (j + 1)).2,
            mul_le_of_le_one_left (errors (j + 1)).1 (outputWeight_le_one _ : z ≤ 1)]
      _ ≤ z * (s (j + 1) - E (j + 1)) := by
          linarith [mul_le_mul_of_nonneg_right (le_zero_of_played played run) (unit (j + 1)).1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (outputWeight_nonneg _)
  exact max_le (add_nonneg (outputWeight_nonneg _) (mul_nonneg (outputWeight_nonneg _) (le_max_left ..)))
    (by linarith [round j hj, (errors j).2])

/-- For every `n`, let `s j ≥ 0` be at least the probability that one of the rounds `j, …, n - 1` with the laws `μ` has
an output, and let `s 0 ≤ p`. Then at no time has the program halted with a probability above `p`, up to the errors. -/
public theorem outputWeight_le_of_played [Enc.Injective β] {p : ℝ} {E : ℕ → ℝ}
    (ends : ∀ j, ∃ B, Executes (oracleAndCoin (P.width κ (j + 1))) ⊤ [κ, j + 1] input P.prog B
      (m := P.width κ (j + 1)) (orFailure (Says (β := β))))
    (rounds : ∀ n, ∃ s : ℕ → ℝ, s 0 ≤ p ∧ (∀ j, 0 ≤ s j) ∧ ∀ j < n, 1 - (μ j).prob {none} * (1 - s (j + 1)) ≤ s j)
    (errors : ∀ j, 0 ≤ E j ∧ ε j + E (j + 1) ≤ E j) {M : ℕ} (T : ℕ) (good : BitVec M → Prop) :
    outputWeight (silence R) ps T l good ≤ p + E 0 := by
  refine outputWeight_le_of_rounds sweeps (halts_of_played played) (fun n => ?_) T good
  obtain ⟨s, first, pos, round⟩ := rounds n
  refine ⟨fun j => min 1 (s j + E j), (min_le_right ..).trans (by linarith),
    fun j => ⟨le_min zero_le_one (add_nonneg (pos j) (errors j).1), min_le_left ..⟩, fun j hj => ?_⟩
  obtain ⟨B, run⟩ := ends j
  have small : 0 ≤ ε j := (abs_nonneg _).trans (abs_sub_le_of_played played ⊤ j)
  have rest : 0 ≤ 1 - min 1 (s (j + 1) + E (j + 1)) := sub_nonneg.2 (min_le_left ..)
  have next : 0 ≤ min 1 (s (j + 1) + E (j + 1)) := le_min zero_le_one (add_nonneg (pos _) (errors _).1)
  refine le_min (sub_le_self _ (mul_nonneg (outputWeight_nonneg _) rest)) ?_
  linarith [mul_le_mul_of_nonneg_right (le_zero_of_played played run) rest, mul_nonneg small next,
    mul_le_mul_of_nonneg_left (min_le_right 1 (s (j + 1) + E (j + 1))) ((μ j).pr_nonneg {none}),
    mul_le_of_le_one_left (errors (j + 1)).1 ((μ j).pr_le_one {none}), round j hj, (errors j).2]

end

attribute [local irreducible] player writer in
/-- The rounds for a guest whose templates in the round `j` have size `2 ^ j` times a polynomial whatever the oracle
answers: each round plays the circuits, the round `j` in time `2 ^ j |V|` times a polynomial. -/
public theorem exists_turning [Enc.Injective G] [Gates.Equipped G] {x : ℕ} (narrow : Narrow G x)
    (P : PolyOracleProgram) {g : Ticker} {w} (ample : Ample x G P.widthExponent (P.paired g).timeExponent w) {ι : Type}
    {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {ξ : ∀ i, α i} (pairs : ∀ i, g.Pairs (ξ i)) (c : ℕ) :
    ∃ᵈ s : Linear, let H := player P.widthExponent x s.2.1 (writer x w (P.paired g)).prog
      ∀ i (V : Common.QuantumCircuit G) (Q : ℕ → ℕ) (μ : ℕ → PMF (Option (γ i))), V.WellFormed →
      (∀ j, Steady P 0 (ξ i, unary j) V (2 ^ j * (bitSize (ξ i) + j + 2) ^ c) ((bitSize (ξ i) + j + 2) ^ c) (Q j)
        (μ j)) → ∀ κ input, Gives κ input (ξ i) → ∃ (Λ N q time : ℕ → ℕ) (laid : ℕ → List Word),
      (∀ j, AppliedBy (P.paired g) κ (j + 1) input V (Q j) (2⁻¹ ^ (bitSize (ξ i) + j + 7)) (μ j) H [Λ j] (laid j)
        (N j) (q j)) ∧
      Turning (s.1.girth P.widthExponent) (s.1.guest H) κ V.size
        (κ + (V.size + 1) * ((5 + x) * ((V.size + 1).log2 + (x + 1))))
        (input ++ listing (5 + x) (sizeWords V.size + x) V.lines) time (fun j =>
          ((louder H).output Long.Θ₁ [Λ j] 0 (N j) (laid j) ((P.paired g).width κ (j + 1))).map resultOf) ∧
      ∀ u, ∀ j ≤ u, 48 * time j ≤ 2 ^ j * ((V.size + 1) * (64 * κ + (u + (V.size + 1).log2) + 2) ^ s.2.2) := by
  obtain ⟨t, C, C₁, tabulates⟩ := exists_tabulates (G := G)
  obtain ⟨first, a, announces⟩ := Round.exists_announces (G := G) (ξ := ξ) c x P.widthExponent
  let C' := C₁ + (textSize (t ⫶ t ⫶ .nil)).size
  let F : Herald := ⟨5 + x, x, first, a⟩
  obtain ⟨d, bound⟩ := Case.exists_bounds (G := G) (ξ := unary) (2 ^ ·) c x
    ((Poly.const 2).nat_pow (.of_unary .given)) (fun _ => Nat.one_le_two_pow) F P.widthExponent w.2.2 C (C' + 16)
    (textBound P.widthExponent x t C C')
  refine ⟨(F, (t, C, C'), 7 * d), fun i V Q μ hV steady κ input given => ?_⟩
  let z (j : ℕ) := (⟨⟨i, κ, input, V, given⟩, j + 1⟩ : Round ξ G).case
  choose Y final bounds using bound
  let P' : PolyOracleProgram := P.paired g
  let H := player P.widthExponent x (t, C, C') (writer x w P').prog
  have played j : AppliedBy P' κ (j + 1) input V (Q j) (2⁻¹ ^ (bitSize (ξ i) + j + 7)) (μ j) H
      [(z j).level (2 ^ ·) c]
      (notched input (j + 1) ++ listing (5 + x) (sizeWords V.size + x + (z j).gap (2 ^ ·) c x) V.lines)
      (2 ^ (j + 1) * (V.size + 1) * Y (z j)) ((V.size + 1) * Y (z j)) := by
    have bits : bitSize (ξ i) + j ≤ 64 * (κ + (j + 1)) := by
      have : bitSize (ξ i) ≤ 64 * κ := given.2.length_le.trans_eq List.length_ofFn
      omega
    exact Case.appliedBy_player (P := P') narrow ample (z := z j) hV Nat.one_le_two_pow tabulates le_rfl
      (bounds _) rfl given bits (((steady j).paired (pairs i)).mono (Nat.mul_le_mul
        (Nat.pow_le_pow_right two_pos j.le_succ) (Nat.pow_le_pow_left (Nat.add_le_add_right bits 2) c)))
  have listed := (z 0).listed x narrow
  choose n announced using fun j => announces ⟨⟨i, κ, input, V, given⟩, j + 1⟩
  refine ⟨_, _, _, _, _, played, Herald.turning_guest (F := F) (e := P.widthExponent) (s := V.size)
    (gap := fun j => (z j).gap (2 ^ ·) c x) (Λ := fun j => (z j).level (2 ^ ·) c) (Y := fun j => Y (z j))
    (Z := fun j => 2 ^ (j + 1) * (V.size + 1)) (A := H) given.1 listed.1 listed.2.1 listed.2.2.1 listed.2.2.2 announced
    (fun j => have h := bounds (z j); ⟨h.later, h.small.2.2, ((z j).add_gap ..).trans_le h.small.2.1⟩)
    (fun j => have h := bounds (z j); ⟨Nat.le_mul_of_pos_left _ (j + 1).two_pow_pos, h.digits, h.level⟩)
    (halts_of_played played), fun u j hj => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 64 * κ + (u + (V.size + 1).log2) + 2 := ⟨_, rfl⟩
  have base : 64 * (κ + (j + 1)) + (V.size + 1).log2 + 2 ≤ y ^ 7 :=
    calc _ ≤ 2 ^ 6 * y := by omega
      _ ≤ y ^ 6 * y := by gcongr; have := given.begins.pos; omega
  have round : 96 * (2 ^ 470 * Y (z j) ^ 23) ≤ y ^ (7 * d) :=
    calc _ ≤ 2 ^ 480 * Y (z j) ^ 23 := by logs
      _ ≤ (y ^ 7) ^ d := (final _).trans (Nat.pow_le_pow_left base d)
      _ = _ := (pow_mul ..).symm
  calc _ = 2 ^ j * ((V.size + 1) * (96 * (2 ^ 470 * Y (z j) ^ 23))) := by
        generalize 2 ^ 470 * Y (z j) ^ 23 = time
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (round.trans_eq (congrArg (· ^ (7 * d)) hy)))

attribute [local irreducible] player writer in
/-- The closing for rounds, for a guest whose templates in the round `j` have size `2 ^ j` times a polynomial whatever
the oracle answers. The rounds up to `J` take time `2 ^ J |V|` times a polynomial. -/
public theorem exists_sweeps [Enc.Injective G] [Gates.Equipped G] {x : ℕ} (narrow : Narrow G x)
    (P : PolyOracleProgram) {g : Ticker} {w} (ample : Ample x G P.widthExponent (P.paired g).timeExponent w) {ι : Type}
    {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {ξ : ∀ i, α i}
    (pairs : ∀ i, g.Pairs (ξ i)) (c : ℕ) :
    ∃ᵈ s : Linear, ∃ Z, ∀ i (V : Common.QuantumCircuit G) (Q : ℕ → ℕ) (μ : ℕ → PMF (Option (γ i))), V.WellFormed →
      (∀ j, Steady P 0 (ξ i, unary j) V (2 ^ j * (bitSize (ξ i) + j + 2) ^ c) ((bitSize (ξ i) + j + 2) ^ c) (Q j)
        (μ j)) →
      (sweeper x w (P.paired g) s).AppliesInTurn (γ i) x Z P (ξ i) V Q (fun j => 2⁻¹ ^ (bitSize (ξ i) + j)) ∧
      ∀ (good : γ i → Prop) (p : ℝ) J N u, 2 ^ J ≤ 2 * N → J ≤ u →
        (∀ j < J, ∃ B, P.Behaves 0 (ξ i, unary j) (fun _ => ⊤) B ∧ ∀ W l y, B W l (some (some y)) → good y) →
        p + 2⁻¹ ^ (bitSize (ξ i) + J + 7) ≤ (μ J).prob {o | ∃ y ∈ o, good y} →
        (sweeper x w (P.paired g) s).FindsIn x (ξ i) V N u good p := by
  obtain ⟨s, turns⟩ := exists_turning (γ := γ) narrow P ample pairs c
  refine ⟨s, glue G, fun i V Q μ hV steady =>
    ⟨fun κ input given => ?_, fun good p J N u last later sure likely κ input given => ?_⟩⟩ <;>
    obtain ⟨Λ, N, q, time, laid, played, turning, late⟩ := turns i V Q μ hV steady κ input given
  · obtain ⟨δ, nonneg, W, carried⟩ := inTurn_of_played played turning.sweeps fun _ => half_pow_le le_self_add
    exact ⟨δ, nonneg, W, fun B run => carried B fun j => (steady j).halts.executes_paired (pairs i) given (run j)⟩
  · exact finds_of_played played turning.sweeps later (fun j hj => (sure j hj).elim fun B ⟨run, isGood⟩ =>
      ⟨_, run.paired (steady j).halts (pairs i) κ input given, isGood _⟩) likely
      (sum_le (fun j hj => late u j (hj.trans later)) last)

end QL.Expand

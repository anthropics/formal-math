/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Turing
public import QLStatement.Base.Machine.Guest.Plugged
public import QLStatement.Base.Tie.Guest.Called
public import QLStatement.Cited.Text.Lattice.ALNS20
public import PaperDefs.Common.Programs
public import QLStatement.Base.Tasks.Hermite
public import QLStatement.Base.Routines.Repeating
public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Text.Queries
public import QLStatement.Cited.Text.Lattice.LM09
public import Mathlib.Data.List.SplitLengths
import QL.Consistency.Turing.Oracle
import QL.P04.End.Main
import QL.P04.End.Moduli
import QL.P04.End.Maps
import QL.P04.Intro
import QL.P04.Coarse.Coarse
import QL.Algo.Lattice.Data.Gauss
import QL.Gauss.Subgauss.Discrete
import QL.Algo.Draw.Gaussian.Cont
import QL.Data.Index.Chunks
import QL.Algo.Problems.NonAdaptive
import QL.Cited.Mic08.Exact
import QL.Run.Memory.Stored.Basic
import QL.Run.Texts.Course
import QL.Cited.ALNS20.Algorithm
import QL.LinAlg.Euclid.Norm
import QL.Analysis.Growth.Tactic
import QL.Analysis.Growth.Asymp
import QL.Algo.Lattice.Basis.Solve
import QL.Given.Programs.Stopped
import QL.Cited.LM09.Gap
import QL.P02.PairsTrial.Sivp
import QL.Close.Short.FP
import QL.Close.Short.ToPoly

/-! # The statements of paper 4 on probabilistic oracle Turing machines -/

namespace QL

open Common Real
open Euclid (successiveMinimum dual flatness minNormalizedDet)

namespace P04.End

/-- The lengths of the input and of a query and the time `T` of the program, for the exponent `C`, are polynomial in
`s = u + |input| + 2`: the lengths are at most `s^(3j + 10)`, and so `T ≤ s^((3j + 11) C) + 1`. -/
private theorem time_le {x : Numbers} {y : RatMatrix x.n x.n × ℚ} {u : ℝ} {j C : ℕ} (small : x.Small u j) :
    (bitSize (x.data, y) + x.words + ⌈u ^ C * (bitSize (x.data, y) + x.words + 2) ^ C⌉₊ + 2 : ℝ) ≤
      (u + bitSize (x.data, y) + 2) ^ ((3 * j + 11) * (C + 1)) := by
  have two := small.two
  have query := small.length_le y
  have length : (0 : ℝ) ≤ bitSize (x.data, y) := by positivity
  have words : (0 : ℝ) ≤ x.words := by positivity
  generalize (x.words : ℝ) = w, (bitSize (x.data, y) : ℝ) = l at *
  obtain ⟨s, hs⟩ : ∃ s, s = u + l + 2 := ⟨_, rfl⟩
  have s_pos : 0 < s := by linarith
  have lengths : l + w + 2 ≤ s ^ (3 * j + 10) :=
    calc _ ≤ _ := query
      _ ≤ s ^ (3 * j + 7) * s ^ 3 := by gcongr <;> linarith
      _ = _ := (pow_add ..).symm
  have steps : u ^ C * (l + w + 2) ^ C ≤ s ^ ((3 * j + 11) * C) :=
    calc _ ≤ s ^ C * (s ^ (3 * j + 10)) ^ C := by gcongr; linarith
      _ = _ := by rw [← mul_pow, ← pow_succ', ← pow_mul]
  have rounded := (Nat.ceil_lt_add_one (a := u ^ C * (l + w + 2) ^ C) (by positivity)).le
  have up {a : ℕ} (le : a ≤ (3 * j + 11) * C + (3 * j + 10)) : s ^ a ≤ s ^ ((3 * j + 11) * C + (3 * j + 10)) :=
    pow_le_pow_right₀ (by linarith) le
  calc _ ≤ s ^ (3 * j + 10) + s ^ ((3 * j + 11) * C) + s ^ 0 := by linarith [pow_zero s]
    _ ≤ 3 * s ^ ((3 * j + 11) * C + (3 * j + 10)) := by
        linarith [up le_add_self, up le_self_add, up (Nat.zero_le _)]
    _ ≤ s * s ^ ((3 * j + 11) * C + (3 * j + 10)) := by gcongr; linarith
    _ = _ := by rw [← pow_succ', ← hs, mul_add_one, add_assoc]

/-- What a program does with a test is done by an oracle machine, in every time `(u + |input| + 2)^c` with `c ≥ e`. -/
private theorem exists_turingTests (P : BitwiseOracleProgram) (j : ℕ) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (e : ℕ), ∀ c ≥ e, ∀ (x : Numbers) (u : ℝ),
      x.Small u j → ∀ y : RatMatrix x.n x.n × ℚ,
        (P.Halts u (x.data, y) x.words → ∀ τ : ℕ, (u + bitSize (x.data, y) + 2) ^ c ≤ τ →
          ¬(M.party τ (bitsOf (x.data, y))).CanReturn (fun _ (a : List Bool) => a.length ≤ OracleTuring.testBits)
            none) ∧
        ∀ (𝒪 : x.Test) (Φ : PMF (Option Bool) → Prop),
          P.Runs u (x.data, y) x.words 𝒪.spec Φ → M.Tests c u (x.data, y) 𝒪 Φ := by
  have input := Poly.given (x := fun i : Σ x : Numbers, RatMatrix x.n x.n × ℚ => (i.1.data, i.2))
  obtain ⟨k, Q, finite, M, d, runs⟩ := P.exists_turing (Numbers.poly_words input.fst).fp
  refine ⟨k, Q, finite, M, (3 * j + 11) * (P.timeExponent + 1) * d, fun c large x u small y => ?_⟩
  have wide : 3 ≤ 64 * x.words := le_mul_of_le_of_one_le (by decide) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have base : 1 ≤ u + bitSize (x.data, y) + 2 := by linarith [small.two, (bitSize (x.data, y)).cast_nonneg (α := ℝ)]
  have runs (τ : ℕ) (late : (u + bitSize (x.data, y) + 2) ^ c ≤ τ) := runs ⟨x, y⟩ u _ (Nat.le_ceil _) τ <| by
    refine Nat.cast_le (α := ℝ).1 (le_trans ?_ ((pow_le_pow_right₀ base large).trans late))
    rw [pow_mul]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (time_le small) d
  exact ⟨fun halts τ late out => (runs τ late).1 halts (out.mono fun _ _ short => short.trans wide),
    fun 𝒪 Φ does τ late => ((runs τ late).2 _ _ does).narrow wide⟩

/-- What a program decides is decided by an oracle machine. -/
private theorem exists_turingDecides (P : BitwiseOracleProgram) (j : ℕ) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (e : ℕ), ∀ c ≥ e, ∀ {x : Numbers} {u yes no r₁ r₂},
      x.Small u j → x.Decides P u yes no r₁ r₂ → x.TuringDecides M u c yes no r₁ r₂ :=
  have ⟨k, Q, finite, M, e, tests⟩ := exists_turingTests P j
  ⟨k, Q, finite, M, e, fun c large x u _ _ _ _ small decides 𝒪 B d basis pos =>
    (tests c large x u small (B, d)).2 𝒪 _ (decides 𝒪 B d basis pos)⟩

/-- PAPER. P04 Proposition A.1, on probabilistic oracle Turing machines: the assertions of Theorems 6.3 and 7.15, in
time polynomial in `m_*`, `1/ε` and the length of the input. Nothing is assumed. -/
public theorem implementation_turing :
    (∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ), ∀ (x : Numbers) (h : x.Basic) (lg : ℕ),
      (x.par h lg).Fine → (x.par h lg).LargeRank → x.TuringDecides M ((x.par h lg).ms + 2 ^ lg) c
        (fun L d => minNormalizedDet L ≤ d) (fun L d => (x.par h lg).γ * d < minNormalizedDet L) 0.9 0.9) ∧
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ), ∀ (x : Numbers) (h : x.Basic) (lg : ℕ),
      (x.par h lg).Coarse → (x.par h lg).LargeRank → x.TuringDecides M ((x.par h lg).ms + 2 ^ lg) c
        (fun L d => successiveMinimum L 1 ≤ d) (fun L d => (x.par h lg).γ * d < minNormalizedDet L) 0.9 0.8 := by
  obtain ⟨s, fine⟩ := implements_fine
  obtain ⟨s', coarse, -⟩ := implements_coarse
  obtain ⟨_, _, finite, M, c, first⟩ := exists_turingDecides (asker s) 1
  obtain ⟨_, _, finite', M', c', second⟩ := exists_turingDecides (asker s') 1
  exact ⟨⟨_, _, finite, M, c, fun x h lg kind rank =>
      first c le_rfl (Numbers.small_implementation (kind.ok h.modulus rank)) (fine x h lg kind rank).1⟩,
    _, _, finite', M', c', fun x h lg kind rank =>
      second c' le_rfl (Numbers.small_implementation (kind.ok h.modulus rank)) (coarse x h lg kind rank).1⟩

/-- PAPER. P04 Theorem 1.2, on probabilistic oracle Turing machines (Section 1.4), within `(n (ln n)^k + |input| + 2)^C`
steps; with `sharp`, Remark 1.5. Nothing is assumed. -/
public theorem main_turing (c : ℝ) (sharp : Bool) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (C : ℕ), ∀ x : Numbers, x.Basic → x.Bounded c →
      x.TuringDecides M (x.n * log x.n ^ x.k) C (fun L d => successiveMinimum L 1 ≤ d)
        (fun L d => C * √x.n * x.factor (lnLead sharp x.n + √(x.k * log (log x.n))) * d < successiveMinimum L 1)
        (2 / 3) (2 / 3) := by
  obtain ⟨s, C, main⟩ := thm_main ⌈c⌉₊ sharp
  obtain ⟨_, _, finite, M, e, decides⟩ := exists_turingDecides (asker s) (⌈c⌉₊ + 1)
  refine ⟨_, _, finite, M, max e C, fun x h bounded => ?_⟩
  have small := bounded.small_main h (Nat.le_ceil c)
  exact decides _ (le_max_left ..) small ((main c (Nat.le_ceil c) x h bounded).1.mono h
    (Numbers.one_le_add h _ sharp) (zero_le_two.trans small.two) (mod_cast le_max_right ..))

/-- PAPER. P04 Theorem 1.3, on probabilistic oracle Turing machines (Section 1.4), within `(n^k + |input| + 2)^C` steps;
with `sharp`, Remark 1.5. Nothing is assumed. -/
public theorem easy_turing (c : ℝ) (sharp : Bool) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (C : ℕ), ∀ x : Numbers, x.Basic → x.Bounded c →
      x.TuringDecides M (x.n ^ x.k) C (fun L d => minNormalizedDet L ≤ d)
        (fun L d => C * x.factor (lnLead sharp x.n + √(x.k * log x.n)) * d < minNormalizedDet L) (2 / 3) (2 / 3) := by
  obtain ⟨s, C, easy⟩ := thm_easy ⌈c⌉₊ sharp
  obtain ⟨_, _, finite, M, e, decides⟩ := exists_turingDecides (asker s) (⌈c⌉₊ + 1)
  exact ⟨_, _, finite, M, max e C, fun x h bounded =>
    decides _ (le_max_left ..) (bounded.small_easy h (Nat.le_ceil c)) ((easy c (Nat.le_ceil c) x h bounded).1.mono h
      (Numbers.one_le_add h _ sharp) (by positivity) (mod_cast le_max_right ..))⟩

/-- PAPER. P04 Remark 7.16, on probabilistic oracle Turing machines, within `(e^λ + |input| + 2)^C` steps: for Theorem
1.2 and for Theorem 1.3. Nothing is assumed. -/
public theorem general_turing :
    (∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (C : ℕ), ∀ x : Numbers, x.Basic →
      x.TuringDecides M (exp x.lamCoarse) C (fun L d => successiveMinimum L 1 ≤ d)
        (fun L d => C * √x.n * x.factor (log x.n + √x.lamCoarse) * d < successiveMinimum L 1) (2 / 3) (2 / 3)) ∧
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (C : ℕ), ∀ x : Numbers, x.Basic →
      x.TuringDecides M (exp x.lamFine) C (fun L d => minNormalizedDet L ≤ d)
        (fun L d => C * x.factor (log x.n + √x.lamFine) * d < minNormalizedDet L) (2 / 3) (2 / 3) := by
  obtain ⟨s, C, main⟩ := general_main
  obtain ⟨s', C', easy⟩ := general_easy
  obtain ⟨_, _, finite, M, e, first⟩ := exists_turingDecides (asker s) 1
  obtain ⟨_, _, finite', M', e', second⟩ := exists_turingDecides (asker s') 1
  exact ⟨⟨_, _, finite, M, max e C, fun x h => first _ (le_max_left ..) (Numbers.small_general h).2
      ((main x h).1.mono h (Numbers.one_le_add h _) (exp_pos _).le (mod_cast le_max_right ..))⟩,
    _, _, finite', M', max e' C', fun x h => second _ (le_max_left ..) (Numbers.small_general h).1
      ((easy x h).1.mono h (Numbers.one_le_add h _) (exp_pos _).le (mod_cast le_max_right ..))⟩

/-- PAPER. P04 Corollary 8.4, on probabilistic oracle Turing machines: Theorem 1.3 holds for the number `C`, and the
second machine decides the problem within the same time `(n^k + |input| + 2)^C`. Nothing is assumed. -/
public theorem spp_turing (c : ℝ) : ∃ C : ℕ,
    (∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q), ∀ x : Numbers, x.Basic → x.Bounded c →
      x.TuringDecides M (x.n ^ x.k) C (fun L d => minNormalizedDet L ≤ d)
        (fun L d => C * x.factor (log x.n + √(x.k * log x.n)) * d < minNormalizedDet L) (2 / 3) (2 / 3)) ∧
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q), ∀ x : Numbers, x.Basic → x.Bounded c →
      x.TuringDecidesEta M C (C * x.factor (log x.n + √(x.k * log x.n))) := by
  obtain ⟨s, s', C₀, both⟩ := cor_spp ⌈c⌉₊
  obtain ⟨easy, spp⟩ := both c (Nat.le_ceil c)
  obtain ⟨_, _, finite, M, e, decides⟩ := exists_turingDecides (asker s) (⌈c⌉₊ + 1)
  obtain ⟨_, _, finite', M', e', tests⟩ := exists_turingTests (asker s') (⌈c⌉₊ + 1)
  obtain ⟨C, first, second, factor⟩ : ∃ C, e ≤ C ∧ e' ≤ C ∧ C₀ ≤ C := ⟨e + e' + C₀, by omega⟩
  refine ⟨C, ⟨_, _, finite, M, fun x h bounded => decides C first (bounded.small_easy h (Nat.le_ceil c))
      ((easy x h bounded).1.mono h (Numbers.one_le_add h _) (by positivity) (mod_cast factor))⟩,
    _, _, finite', M', fun x h bounded => ?_⟩
  have tests := tests C second x _ (bounded.small_easy h (Nat.le_ceil c))
  exact ⟨fun B s basis pos => (tests (B, s)).1 ((spp x h bounded).1 B s basis pos).1, fun ε pos le 𝒪 good y inst =>
    (tests y).2 𝒪 _ (spp.decides (mod_cast factor) x h bounded ε pos le 𝒪 good y inst)⟩

/-- PAPER. P04 Lemma A.5, on probabilistic Turing machines. The input is `t`, the list `R` and the number `n` of entries
that are put out. The machine asks no oracle. Nothing is assumed. -/
public theorem maps_turing : ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ),
    ∀ (t n : ℕ) (R : RProg), 1 ≤ t → R.Above 1 → n ≤ leafCount R → ∀ τ : ℕ,
      (t + bitSize (t, R, n) + 2 : ℝ) ^ c ≤ τ →
        ∃ W, M.Asks (I := Empty) (O := fun _ => Unit) τ (bitsOf (t, R, n)) W nofun (· = []) ∧
      M.Runs (I := Empty) (O := fun _ => Unit) τ (bitsOf (t, R, n)) W nofun
        fun μ : PMF (Option (RAns (R, n))) =>
          ∃ ν, realSpec (R, n) = {ν} ∧ ν none = 0 ∧ ∀ B, |μ.prob B - ν.prob B| ≤ 1 / 2 ^ t := by
  obtain ⟨s, maps⟩ := lem_maps
  obtain ⟨k, Q, finite, M, c, simulates⟩ :=
    s.oalg.exists_turing_untold (Poly.given (x := id (α := ℕ × RProg × ℕ))).fst.fp
  refine ⟨k, Q, finite, M, c, fun t n R pos wide fits τ late => ?_⟩
  obtain ⟨runs, asks⟩ := simulates (t, R, n) _ _ _ _ (maps.2 t n R pos wide fits).1 τ late
  exact ⟨_, fun K obeys z hz => (asks K obeys z hz).imp fun l => .imp_right fun _ => by cases l with
    | nil => rfl
    | cons q => exact q.elim, runs⟩

/-- PAPER. P04 Corollary 8.3, on probabilistic oracle Turing machines. Nothing is assumed. -/
public theorem moduli_turing {c : ℝ} (c' : ℝ) {c₀ : ℕ} (hc : 0 < c) (h₀ : 1 ≤ c₀) :
    ∃ (C : ℝ) (n₀ : ℕ), TuringModuli c c' c₀ n₀ fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ) := by
  refine ⟨Moduli.const ⌈c⌉₊ ⌈c'⌉₊ c₀, Moduli.start ⌈c⌉₊ ⌈c'⌉₊ c₀, fun q m _ b ⟨U, s, computed⟩ => ?_⟩
  obtain ⟨P, halts, solves⟩ := cor_moduli _ _ c₀ h₀ (a' := c') hc rfl rfl computed
  obtain ⟨k, Q, finite, M, e, tests⟩ :=
    P.oalg.exists_tests (u := fun _ => 0) (x := fun i : Σ n, RatMatrix n n × ℚ => i.2) (Poly.const 0).fp
  refine ⟨k, Q, finite, M, e, fun n y basis pos τ late => (tests ⟨n, y⟩).2.2 (halts n y basis pos) τ ?_,
    fun n large admissible 𝒪 advantage y basis pos => ?_⟩
  · exact_mod_cast (zero_add (bitSize y)).symm ▸ late
  simpa using (tests ⟨n, y⟩).1 𝒪 _ ((solves n large admissible).2 𝒪 advantage y basis pos)

open Filter in
/-- PAPER. P04 Section 1.1, the statement on polynomial moduli after Corollary 1.4: the reduction is carried out by a
probabilistic polynomial-time oracle Turing machine. Nothing is assumed. -/
public theorem polynomialModuli_turing {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : ∃ c₀ : ℕ,
    (fun n => (dim c₀ n : ℝ)) =Θ[atTop] (fun n : ℕ => n ^ 2 * (log n / log (log n))) ∧
      ∀ c' : ℝ, ∃ n₀, TuringModuli c c' c₀ n₀ fun n => n * log n ^ (3 / 2 + δ) := by
  obtain ⟨c₀, large⟩ := exists_nat_gt ((1 + c) / δ)
  have pos : (0 : ℝ) < c₀ := (div_pos (by linarith) hδ).trans large
  refine ⟨c₀, dim_isTheta (mod_cast pos), fun c' => ?_⟩
  obtain ⟨C, n₀, moduli⟩ := moduli_turing c' hc (Nat.cast_pos.1 pos)
  obtain ⟨n₁, le⟩ := eventually_atTop.1 (moduli_factor_le C hc hδ large)
  refine ⟨max n₀ n₁, fun q m _ b computed => ?_⟩
  obtain ⟨k, Q, finite, M, e, halts, solves⟩ := moduli q m b computed
  refine ⟨k, Q, finite, M, e, halts, fun n hn admissible 𝒪 advantage y basis pos τ late => ?_⟩
  exact (solves n (le_of_max_le_left hn) admissible 𝒪 advantage y basis pos τ late).imp
    fun _ => (·.mono (le n (le_of_max_le_right hn)) pos)

end P04.End

end QL

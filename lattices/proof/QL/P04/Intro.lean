/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Side.Claims
public import QL.Close.Words.Long
import QL.P04.End.Regev
import QL.Algo.Lattice.Basis.Solve
import QL.Analysis.Negligible.Basic

/-! # Paper 4: the statements of the abstract and of Section 1.1 in their asymptotic form -/

public section

namespace QL.P04

open End Common Real Filter Asymptotics
open Euclid (successiveMinimum)

variable {c₀ : ℕ}

/-- PAPER. P04, after Corollary 1.4: `k = Θ(log n / log log n)`. Nothing is assumed. -/
theorem growing_isTheta (h₀ : 1 ≤ c₀) : (fun n => (growing c₀ n : ℝ)) =Θ[atTop] fun n : ℕ => log n / log (log n) := by
  have hc : (1 : ℝ) ≤ c₀ := mod_cast h₀
  have between : ∀ᶠ n : ℕ in atTop, ‖(growing c₀ n : ℝ)‖ ≤ c₀ * ‖log n / log (log n)‖ ∧
      ‖log n / log (log n)‖ ≤ 6 * ‖(growing c₀ n : ℝ)‖ := by
    filter_upwards [show ∀ᶠ n : ℕ in atTop, 1 < log n by asymp, eventually_ge_atTop 27] with n log_gt hn
    have ratio : 0 ≤ log n / log (log n) := div_nonneg (log_natCast_nonneg n) (log_pos log_gt).le
    rw [norm_eq_abs, norm_eq_abs, Nat.abs_cast, abs_of_nonneg ratio]
    exact ⟨(growing_mem h₀ hn).2, by nlinarith [(growing_mem h₀ hn).1]⟩
  exact ⟨.of_bound c₀ (between.mono fun _ => And.left), .of_bound 6 (between.mono fun _ => And.right)⟩

/-- PAPER. P04, after Corollary 8.3: `n' = Θ(n² log n / log log n)`. Nothing is assumed. -/
theorem dim_isTheta (h₀ : 1 ≤ c₀) : (fun n => (dim c₀ n : ℝ)) =Θ[atTop] fun n : ℕ => n ^ 2 * (log n / log (log n)) := by
  asymp [dim, growing_isTheta h₀]

/-- PAPER. P04: Theorem 1.3 implies Theorem 1.2 for bounded `k`, with the time `n^k ≤ (n (ln n)^k)^(k₀)`. Nothing is
assumed. -/
theorem decidesMin_of_bounded [Draw.Reals] [HasApp (2 * π)] {P : BitwiseOracleProgram} {c C : ℝ} (H : ThmEasy P c C)
    (hC : 0 ≤ C) {k₀ : ℕ} (x : Numbers) (h : x.Basic) (hc : x.Bounded c) (hk : x.k ≤ k₀) :
    x.DecidesMin P ((x.n * log x.n ^ x.k) ^ k₀) (4 * k₀ ^ 2 * C) (log x.n + √(x.k * log (log x.n))) := by
  intro 𝒪 B d hB hd
  have three := h.n
  have level_pos := h.k
  have log_ge : 1 ≤ log x.n := one_le_log (by num)
  have time : (x.n : ℝ) ^ x.k ≤ (x.n * log x.n ^ x.k) ^ k₀ := by logs
  have lead : log x.n + √(x.k * log x.n) ≤ 2 * k₀ * (log x.n + √(x.k * log (log x.n))) :=
    (add_sqrt_le three level_pos le_rfl).trans (by gcongr; num)
  have factor := Numbers.factor_le_of_le h (by num) (by positivity) (by positivity) lead
  refine (decidesMin_of_easy H x h hc 𝒪 B d hB hd).imp
    (fun _ p => ⟨p.1, fun far => p.2 (lt_of_le_of_lt ?_ far)⟩) (by positivity) time
  grw [factor]
  exact le_of_eq (by ring)

/-! ## The approximation factors up to logarithms; one number for the factor and the time -/

namespace End

/-- One number for the approximation factor, where `C` serves, and for the time of `P`. -/
@[expose] def oneNumber (P : BitwiseOracleProgram) (C j : ℕ) : ℕ := max C (j * P.timeExponent)

variable {x : Numbers} {P : BitwiseOracleProgram} {c C C' : ℝ} {C₀ j : ℕ}

private theorem le_oneNumber : (C₀ : ℝ) ≤ oneNumber P C₀ j ∧ (j * P.timeExponent : ℝ) ≤ oneNumber P C₀ j :=
  ⟨mod_cast le_max_left .., mod_cast le_max_right ..⟩

private theorem Numbers.Decides.imp {u r₁ r₂ : ℝ} {yes no no'} (H : x.Decides P u yes no r₁ r₂) (hu : 0 ≤ u)
    (far : ∀ L (d : ℝ), 0 < d → no' L d → no L d) : x.Decides P u yes no' r₁ r₂ := fun 𝒪 B d hB hd =>
  (H 𝒪 B d hB hd).imp (fun _ => .imp_right fun rejects h => rejects (far _ _ (mod_cast hd) h)) hu le_rfl

/-- `T₀ ≤ 2 √k ln n` in both theorems, and `k^(1/(2k)) ≤ 2`. -/
private theorem Numbers.factor_le_tilde (h : x.Basic) {y : ℝ} (hy : y ≤ log x.n) :
    x.factor (log x.n + √(x.k * y)) ≤ 8 * log x.n ^ 2 * (x.k * √x.n * x.α ^ (-1 / x.k : ℝ)) := by
  have log_ge : 1 ≤ log x.n := one_le_log (mod_cast h.n)
  have root : 1 ≤ √x.k := by logs
  have lead : log x.n + √(x.k * y) ≤ √x.k * (2 * log x.n) := by
    grw [hy, sqrt_mul (by positivity), sqrt_le_self_iff.2 (.inr log_ge)]
    nlinarith
  have power : ((log x.n + √(x.k * y)) / x.α) ^ (1 / x.k : ℝ) ≤ 2 * (2 * log x.n) * x.α ^ (-1 / x.k : ℝ) := by
    logs [√x.k ≤ 2 ^ (x.k : ℝ)]
  logs [Numbers.factor]

private theorem Numbers.DecidesMin.tilde {u y : ℝ} (H : x.DecidesMin P u C (log x.n + √(x.k * y))) (h : x.Basic)
    (hy : y ≤ log x.n) (hC : 0 ≤ C) (hu : 0 ≤ u) : x.Decides P u (fun L d => successiveMinimum L 1 ≤ d)
      (fun L d => 8 * C * log x.n ^ 2 * (x.k * x.n * x.α ^ (-1 / x.k : ℝ)) * d < successiveMinimum L 1) (2 / 3)
      (2 / 3) := by
  refine H.imp hu fun L d hd far => lt_of_le_of_lt ?_ far
  grw [factor_le_tilde h hy]
  exact le_of_eq (by
    linear_combination 8 * C * log x.n ^ 2 * x.k * x.α ^ (-1 / x.k : ℝ) * d * mul_self_sqrt x.n.cast_nonneg)

/-- `u ≥ 2`, and the dimensions `m` and `kn` of a query are at most `u^j`. -/
structure Numbers.Small (x : Numbers) (u : ℝ) (j : ℕ) : Prop where
  two : 2 ≤ u
  samples : x.m ≤ u ^ j
  dimension : x.k * x.n ≤ u ^ j

/-- The lengths of the input and of a query together are at most `u^(3j + 7) (|input| + 2)³`, as the modulus is a part
of the input. -/
theorem Numbers.Small.length_le {u : ℝ} (h : x.Small u j) (y : RatMatrix x.n x.n × ℚ) :
    (bitSize (x.data, y) + x.words + 2 : ℝ) ≤ u ^ (3 * j + 7) * (bitSize (x.data, y) + 2) ^ 3 := by
  obtain ⟨two, samples, dimension⟩ := h
  set l : ℝ := bitSize (x.data, y) + 2 with hl
  have modulus : (x.q.size : ℝ) + 2 ≤ l := by
    have inside : leafCount x.q ≤ leafCount (x.data, y) := by
      change leafCount x.q ≤ leafCount x.n + (leafCount x.q + leafCount (x.k, x.m, x.p, x.a)) + leafCount y
      omega
    rw [hl]
    exact_mod_cast Nat.add_le_add_right
      ((size_lt_leafCount x.q).le.trans (inside.trans (leafCount_le_length_bitsOf _))) 2
  have query : (x.m + x.k * x.n + x.q.size + 2 : ℝ) ≤ u ^ (j + 2) * l :=
    calc (x.m + x.k * x.n + x.q.size + 2 : ℝ) ≤ 4 * u ^ j * l := by
          nlinarith [one_le_pow₀ (n := j) (one_le_two.trans two)]
      _ ≤ _ := by logs
  calc (bitSize (x.data, y) + x.words + 2 : ℝ) = l + (x.m + x.k * x.n + x.q.size + 2) ^ 3 := by
        rw [hl, Numbers.words]
        push_cast
        ring
    _ ≤ _ := by logs [2 ≤ l]

private theorem rank_le_main (x : Numbers) (h : x.Basic) : x.n ≤ x.n * log x.n ^ x.k :=
  le_mul_of_one_le_right x.n.cast_nonneg (one_le_pow₀ (one_le_log (mod_cast h.n)))

private theorem rank_le_easy (x : Numbers) (h : x.Basic) : (x.n : ℝ) ≤ x.n ^ x.k :=
  le_self_pow₀ (mod_cast h.one_le_n) (Nat.ne_of_gt h.k)

private theorem Numbers.Bounded.small {u : ℝ} (bounded : x.Bounded c) (h : x.Basic) (hc : c ≤ j) (rank : x.n ≤ u) :
    x.Small u (j + 1) := by
  obtain ⟨level, samples, -⟩ := bounded.mono h hc
  constructor <;> logs [h.n]

/-- Theorem 1.2: `m, k ≤ n^c`. -/
theorem Numbers.Bounded.small_main (bounded : x.Bounded c) (h : x.Basic) (hc : c ≤ j) :
    x.Small (x.n * log x.n ^ x.k) (j + 1) := bounded.small h hc (rank_le_main x h)

/-- Theorem 1.3 and Corollary 8.4. -/
theorem Numbers.Bounded.small_easy (bounded : x.Bounded c) (h : x.Basic) (hc : c ≤ j) :
    x.Small (x.n ^ x.k) (j + 1) := bounded.small h hc (rank_le_easy x h)

/-- Remark 7.16: `kn, m ≤ e^λ`. -/
theorem Numbers.small_general (h : x.Basic) : x.Small (exp x.lamFine) 1 ∧ x.Small (exp x.lamCoarse) 1 := by
  have small {lam : ℝ} (le : log (x.k * x.n) + log x.m ≤ lam) : x.Small (exp lam) 1 := by
    constructor <;> logs [h.n]
  exact (log_le_lam h).imp small small

/-- Proposition A.1: `m ≤ m_*` and `kn ≤ M ≤ 1/ε`. -/
theorem Numbers.small_implementation {h : x.Basic} {lg : ℕ} (ok : (x.par h lg).Ok) :
    x.Small ((x.par h lg).ms + 2 ^ lg) 1 := by
  have samples : x.m ≤ (x.par h lg).ms := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) Par.rs_pos)
  have dimension : 2 ^ 31 * (x.n * x.k) ≤ 2 ^ lg := (Par.nk_le_M (P := x.par h lg)).trans ok.M_le
  have three : 3 * 1 ≤ x.n * x.k := Nat.mul_le_mul h.n h.k
  refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> nlinarith

/-- The time `u^C (|input| + |query| + 2)^C` of the format is at most `u^(C') (|input| + 2)^(C')`. -/
private theorem timeAtMost_of_small {K : Numbers → Prop} {u : Numbers → ℝ} (hC : (3 * j + 8) * P.timeExponent ≤ C)
    (small : ∀ x : Numbers, x.Basic → K x → x.Small (u x) j) : TimeAtMost P C K u := by
  intro x h hK y T hT
  have two := (small x h hK).two
  have lengths := (small x h hK).length_le y
  set l : ℝ := bitSize (x.data, y) + 2
  calc u x ^ P.timeExponent * (bitSize (x.data, y) + x.words + 2) ^ P.timeExponent ≤
      u x ^ P.timeExponent * (u x ^ (3 * j + 7) * l ^ 3) ^ P.timeExponent := by
        gcongr
    _ ≤ u x ^ C * l ^ C := by logs [2 ≤ l]
    _ ≤ T := hT

private theorem timeAtMost_bounded {u : Numbers → ℝ} (hC : (3 * j + 11 : ℕ) * P.timeExponent ≤ C)
    (small : ∀ x : Numbers, x.Basic → x.Bounded c → x.Small (u x) (j + 1)) : TimeAtMost P C (·.Bounded c) u :=
  timeAtMost_of_small (le_of_eq_of_le (by push_cast; ring) hC) small

private theorem timeAtMost_general {u : Numbers → ℝ} (small : ∀ x : Numbers, x.Basic → x.Small (u x) 1) :
    TimeAtMost P (oneNumber P C₀ 11) ⊤ u :=
  timeAtMost_of_small (j := 1) (le_of_eq_of_le (by norm_num) le_oneNumber.2) fun x h _ => small x h

/-- Proposition A.1: the time is polynomial in `m_*`, `1/ε` and the length of the input. -/
theorem timeAtMost_of_ok (P : BitwiseOracleProgram) {h : x.Basic} {lg : ℕ} (ok : (x.par h lg).Ok) :
    TimeAtMost P (11 * P.timeExponent) (· = x) fun _ => (x.par h lg).ms + 2 ^ lg := by
  refine timeAtMost_of_small (j := 1) (by norm_num) ?_
  rintro x - rfl
  exact Numbers.small_implementation ok

/-- The same for a program with its exponent, written so that named data are compared without being evaluated. -/
theorem timeAtMost_implementation (s : Tape.Source × ℕ) {h : x.Basic} {lg : ℕ} (ok : (x.par h lg).Ok) :
    TimeAtMost (asker s) (11 * s.2) (· = x) fun _ => (x.par h lg).ms + 2 ^ lg := timeAtMost_of_ok (asker s) ok

private theorem Numbers.factor_nonneg (h : x.Basic) {T : ℝ} (hT : 1 ≤ T) : 0 ≤ x.factor T :=
  zero_le_one.trans (one_le_factor h hT)

/-- A larger factor asks for less. -/
theorem Numbers.DecidesMin.mono {u T : ℝ} (H : x.DecidesMin P u C T) (h : x.Basic) (hT : 1 ≤ T) (hu : 0 ≤ u)
    (le : C ≤ C') : x.DecidesMin P u C' T :=
  H.imp hu fun _ _ _ far => lt_of_le_of_lt (by gcongr) far

@[inherit_doc Numbers.DecidesMin.mono]
theorem Numbers.DecidesDet.mono {u T : ℝ} (H : x.DecidesDet P u C T) (h : x.Basic) (hT : 1 ≤ T) (hu : 0 ≤ u)
    (le : C ≤ C') : x.DecidesDet P u C' T :=
  H.imp hu fun _ _ _ far => lt_of_le_of_lt (by gcongr) far

@[inherit_doc Numbers.DecidesMin.mono]
private theorem Numbers.ByCoarse.mono {h : x.Basic} {u T : ℝ} {b} (H : x.ByCoarse h P u C T b) (hT : 1 ≤ T)
    (le : C ≤ C') : x.ByCoarse h P u C' T b :=
  fun lg kind rank => (H lg kind rank).imp_left (·.trans (by gcongr))

@[inherit_doc Numbers.DecidesMin.mono]
private theorem Numbers.ByFine.mono {h : x.Basic} {u T : ℝ} {b} (H : x.ByFine h P u C T b) (hT : 1 ≤ T)
    (le : C ≤ C') : x.ByFine h P u C' T b :=
  fun lg kind rank => (H lg kind rank).imp_left (·.trans (by gcongr))

variable [Draw.Reals] {b : Bool}

/-- One number for the factor and the time of Theorem 1.2, as printed (Theorem 1.2). -/
theorem ThmMain.oneNumber [HasApp (2 * π)] (H : ThmMain P c C₀ b) (hc : c ≤ j) :
    ThmMain P c (oneNumber P C₀ (3 * j + 11)) b ∧
      TimeAtMost P (oneNumber P C₀ (3 * j + 11)) (·.Bounded c) fun x => x.n * log x.n ^ x.k :=
  ⟨fun x h bounded => (H x h bounded).imp
    (·.mono h (Numbers.one_le_add h _ b) (x.n.cast_nonneg.trans (rank_le_main x h)) le_oneNumber.1)
    (.imp_right (·.mono (Numbers.one_le_add h _ b) le_oneNumber.1)),
    timeAtMost_bounded le_oneNumber.2 fun _ h bounded => bounded.small_main h hc⟩

private theorem ThmEasy.mono (H : ThmEasy P c C b) (le : C ≤ C') : ThmEasy P c C' b := fun x h bounded =>
  (H x h bounded).imp (·.mono h (Numbers.one_le_add h _ b) (by positivity) le)
    (.imp_right (·.mono (Numbers.one_le_add h _ b) le))

/-- One number for the factor and the time of Theorem 1.3, as printed (Theorem 1.3). -/
theorem ThmEasy.oneNumber (H : ThmEasy P c C₀ b) (hc : c ≤ j) :
    ThmEasy P c (oneNumber P C₀ (3 * j + 11)) b ∧
      TimeAtMost P (oneNumber P C₀ (3 * j + 11)) (·.Bounded c) fun x => x.n ^ x.k :=
  ⟨H.mono le_oneNumber.1, timeAtMost_bounded le_oneNumber.2 fun _ h bounded => bounded.small_easy h hc⟩

/-- One number for the factor and the time of Remark 7.16, for Theorem 1.2. -/
theorem GeneralMain.oneNumber [HasApp (2 * π)] (H : GeneralMain P C₀) :
    GeneralMain P (oneNumber P C₀ 11) ∧ TimeAtMost P (oneNumber P C₀ 11) ⊤ fun x => exp x.lamCoarse :=
  ⟨fun x h => (H x h).imp (·.mono h (Numbers.one_le_add h _) (exp_pos _).le le_oneNumber.1)
    (.imp_right (·.mono (Numbers.one_le_add h _) le_oneNumber.1)),
    timeAtMost_general fun _ h => (Numbers.small_general h).2⟩

/-- One number for the factor and the time of Remark 7.16, for Theorem 1.3. -/
theorem GeneralEasy.oneNumber (H : GeneralEasy P C₀) :
    GeneralEasy P (oneNumber P C₀ 11) ∧ TimeAtMost P (oneNumber P C₀ 11) ⊤ fun x => exp x.lamFine :=
  ⟨fun x h => (H x h).imp (·.mono h (Numbers.one_le_add h _) (exp_pos _).le le_oneNumber.1)
    (.imp_right (·.mono (Numbers.one_le_add h _) le_oneNumber.1)),
    timeAtMost_general fun _ h => (Numbers.small_general h).1⟩

/-- The program of Corollary 8.4 decides the problem for every larger number `C'`. -/
theorem CorSpp.decides (H : CorSpp P c C) (le : C ≤ C') (x : Numbers) (h : x.Basic) (bounded : x.Bounded c) :
    x.DecidesEta P (C' * x.factor (log x.n + √(x.k * log x.n))) := by
  refine fun ε hε hε' 𝒪 good y hy => ?_
  have := Numbers.factor_nonneg h (Numbers.one_le_add h (x.k * log x.n))
  have wider := sub_GapSPP (n := x.n) (ε := ε) (show 2 * (C * x.factor (log x.n + √(x.k * log x.n))) *
    (10 * (log x.n + 2) + √(log (1 / ε))) ≤ 2 * (C' * _) * _ by gcongr)
  exact ((H x h bounded).2 ε hε hε' 𝒪 good y (wider y hy).1).imp (fun μ wins => wins.trans (wider.wins_le hy μ))
    (by positivity) le_rfl

/-- One number for Theorem 1.3 (the program `P`) and Corollary 8.4 (the program `P'`). -/
theorem CorSpp.oneNumber {P' : BitwiseOracleProgram} (H' : CorSpp P' c C₀) (H : ThmEasy P c C₀) (hc : c ≤ j) :
    let C := oneNumber P' (oneNumber P C₀ (3 * j + 11)) (3 * j + 11)
    (ThmEasy P c C ∧ TimeAtMost P C (·.Bounded c) fun x => x.n ^ x.k) ∧
      (∀ x : Numbers, x.Basic → x.Bounded c → x.DecidesEta P' (C * x.factor (log x.n + √(x.k * log x.n)))) ∧
      TimeAtMost P' C (·.Bounded c) fun x => x.n ^ x.k :=
  ⟨⟨H.mono (le_oneNumber.1.trans le_oneNumber.1),
    timeAtMost_bounded (le_oneNumber.2.trans le_oneNumber.1) fun _ h bounded => bounded.small_easy h hc⟩,
    H'.decides (le_oneNumber.1.trans le_oneNumber.1),
    timeAtMost_bounded le_oneNumber.2 fun _ h bounded => bounded.small_easy h hc⟩

variable [HasApp (2 * π)]

/-- The abstract, for the second reduction: the factor of Theorem 1.2 is `k n α^(-1/k) (log n)^O(1)`. -/
theorem ThmMain.tilde (H : ThmMain P c C) (hC : 0 ≤ C) : TildeMin P (fun x => x.n * log x.n ^ x.k) c (8 * C) :=
  fun x h hc => (H x h hc).1.tilde h (log_le_self (log_natCast_nonneg _)) hC (x.n.cast_nonneg.trans (rank_le_main x h))

/-- The abstract, for the first reduction: the same factor for GapSVP, and `k √n α^(-1/k) (log n)^O(1)` for `nd_min`. -/
theorem ThmEasy.tilde (H : ThmEasy P c C) (hC : 0 ≤ C) :
    TildeMin P (fun x => x.n ^ x.k) c (8 * C) ∧ TildeDet P c (8 * C) := by
  refine ⟨fun x h hc => (decidesMin_of_easy H x h hc).tilde h le_rfl hC (by positivity), fun x h hc =>
    Numbers.Decides.imp (H x h hc).1 (by positivity) fun L d hd far => lt_of_le_of_lt ?_ far⟩
  rw [lnLead, Bool.cond_false]
  grw [Numbers.factor_le_tilde h le_rfl]
  exact le_of_eq (by ring)

end End

/-- A larger power of `log n` absorbs the constant. -/
private theorem factor_le (C : ℝ) {a b : ℝ} (h : a < b) : ∀ᶠ n : ℕ in atTop, C * n * log n ^ a ≤ n * log n ^ b := by
  asymp

private theorem solves_mono {P : PolyOracleProgram} {n : ℕ} {γ γ' : ℝ} (le : γ ≤ γ')
    (h : SolvesAlone P n γ) : SolvesAlone P n γ' := fun x hB hd =>
  PolyOracleProgram.Runs.imp (h x hB hd) fun _ => (·.mono le hd)

/-- The abstract: Corollary 1.4 (a) gives security unless GapSVP is easy within `n^(1 + 1/k + o(1))`. Of the named
program: `fixedSolver_little`. -/
theorem secure_little {T F n₀ k} {c C : ℝ} (H : CorEncFixed T F n₀ k c C) : ∃ (n₁ : ℕ) (ε : ℕ → ℝ),
    Tendsto ε atTop (nhds 0) ∧ Secure T F n₁ (fun _ => k) c fun n => n ^ (1 + 1 / k + ε n) := by
  let extra (n : ℕ) := max C 1 * log n ^ (1 + 2 / k : ℝ)
  have pos (n : ℕ) (hn : 2 ≤ n) : 0 < log n := log_pos (by num)
  refine ⟨max n₀ 2, fun n => log (extra n) / log n, ?_, fun A V t r hA => (H A V t r hA).imp_right
    fun large n hn => (large n (le_of_max_le_left hn)).imp_right fun solves adv => solves_mono ?_ (solves adv)⟩
  · have limit {D : ℝ} (pos : 0 < D) (a b : ℝ) :
        Tendsto (fun n : ℕ => log (D * n ^ a * log n ^ b) / log n) atTop (nhds a) := by asymp
    simpa only [rpow_zero, mul_one] using limit (D := max C 1) (by positivity) 0 (1 + 2 / k)
  · have two := le_of_max_le_right hn
    have := pos n two
    have power : (n : ℝ) ^ (log (extra n) / log n) = extra n := rpow_logb (by num) (by num) (by positivity)
    beta_reduce
    rw [rpow_add (y := 1 + 1 / k) (by num), power, mul_left_comm, mul_assoc]
    gcongr
    exact le_max_left ..

/-- The abstract: Corollary 1.4 (b) gives security unless GapSVP is easy within `n (log n)^(3/2 + δ)`, for
`k = growing c₀ n` with `c₀ > 1/δ`. Of the named program: `growingSolver_delta`. -/
theorem secure_delta {T F n₀} {c C δ : ℝ} (H : CorEncGrowing T F n₀ c₀ c C) (hδ : 0 < δ) (h : 1 / δ < c₀) :
    ∃ n₁, Secure T F n₁ (growing c₀) c fun n => n * log n ^ (3 / 2 + δ) := by
  have pos : (0 : ℝ) < c₀ := (one_div_pos.2 hδ).trans h
  obtain ⟨n₁, le⟩ := eventually_atTop.1 (factor_le C (add_lt_add_right ((one_div_lt hδ pos).1 h) (3 / 2)))
  exact ⟨max n₀ n₁, fun A V t r hA => (H A V t r hA).imp_right fun large n hn =>
    (large n (le_of_max_le_left hn)).imp_right fun solves adv =>
      solves_mono (le n (le_of_max_le_right hn)) (solves adv)⟩

/-- The abstract: security unless GapSVP is solved in infinitely many ranks; an advantage that is not negligible is at
least `n^(-c)` for some `c` and infinitely many `n`. Of the named programs:
`fixedSolver_unless`, `growingSolver_unless`. -/
theorem secureUnless {F k G} (H : ∀ c : ℕ, ∃ T, ∃ γ ∈ G, ∃ n₁, Secure T (F c) n₁ k c γ) : SecureUnless F k G := by
  refine fun A V t r hA => or_iff_not_imp_left.2 fun broken => ?_
  obtain ⟨c, often⟩ := not_forall.1 (mt Cryptography.negligible_iff_eventually.2 broken)
  obtain ⟨T, γ, mem, n₁, secure⟩ := H c
  obtain ⟨halts, solves⟩ := secure A V t r hA
  refine ⟨c, γ, mem, halts, ((not_eventually.1 often).and_eventually (eventually_ge_atTop n₁)).mono ?_⟩
  refine fun n ⟨large, hn⟩ => (solves n hn).2 ?_
  rw [rpow_neg n.cast_nonneg, rpow_natCast, ← one_div]
  exact (not_le.1 large).le.trans_eq (abs_of_nonneg (abs_nonneg _))

variable {n₀ : ℕ} {c c' C δ : ℝ}

/-- The factor of Corollary 8.3 for `c₀ > (1 + c)/δ`. -/
theorem moduli_factor_le (C : ℝ) (hc : 0 < c) (hδ : 0 < δ) (h : (1 + c) / δ < c₀) :
    ∀ᶠ n : ℕ in atTop, C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ) ≤ n * log n ^ (3 / 2 + δ) :=
  have pos : (0 : ℝ) < c₀ := (div_pos (by linarith) hδ).trans h
  factor_le C (add_lt_add_right ((div_lt_iff₀ pos).2 ((div_lt_iff₀' hδ).1 h)) (3 / 2))

variable [Draw.Reals] [HasApp (2 * π)]

/-- The statement on polynomial moduli in the abstract and in Section 1.1, for the dimension `dim c₀ n` with
`c₀ > (1 + c)/δ` (the text after Corollary 8.3), of the oracle machine. Of the named program: `moduliProgram_delta`. -/
theorem moduliBox_delta {F} (H : CorModuli F c c' c₀ n₀ C) (hc : 0 < c) (hδ : 0 < δ) (h : (1 + c) / δ < c₀) :
    ∃ n₁, ModuliBox F c c' c₀ n₁ fun n => n * log n ^ (3 / 2 + δ) := by
  obtain ⟨n₁, le⟩ := eventually_atTop.1 (moduli_factor_le C hc hδ h)
  refine ⟨max n₀ n₁, fun q m _ b U s hU => (H q m b U s hU).imp_right fun large n hn adm =>
    (large n (le_of_max_le_left hn) adm).imp_right fun solves 𝒪 adv y hB hd => ?_⟩
  exact (solves 𝒪 adv y hB hd).imp fun _ => (·.mono (le n (le_of_max_le_right hn)) hd)

end QL.P04

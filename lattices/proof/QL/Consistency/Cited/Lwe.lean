/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Side.Through
public import QL.Quantum.Built.Tables
public import QL.Algo.Draw.Laws
public import QL.Data.Real.Closure
public import QL.Lattice.Euclid.Integer.Columns
public import QL.Algo.Problems.NonAdaptive
public import QL.Lattice.Ideal.Gauss
public import QL.Algo.Field.Given.Place
public import QL.Algo.Field.Order.Idems
public import QL.NumberField.Ideal.Iso
public import QL.Prob.Test.Accept
public import QL.Prob.Tail.Trials
public import QL.Algo.Field.Center.Basic
public import QL.Quantum.Built.Party.Boxes
public import QLStatement.P02.EndsThree
public import QLStatement.Cited.Lemmas.MP12
public import QLStatement.Base.Machine.Guest.Plugged
public import QLStatement.Base.Routines.MV13.Voronoi
public import QLStatement.Cited.Text.Lattice.ALNS20
public import PaperDefs.Common.Programs
import QL.Cited.Reg09.Quantum.Closed
import QL.Cited.Reg09.Quoted
import QL.Cited.MP12.SearchEnd
import QL.Consistency.Cited.Uniform
import Mathlib.NumberTheory.Bertrand
import QL.Gauss.Continuous.Coord
import QL.Cited.Reg09.Classical.Conv
import QL.Num.Logs.Basic
import QL.NumberField.Cyclo.Field
import QL.Prob.Test.Planted
import QL.Analysis.Growth.Tactic
import QL.Analysis.Growth.Asymp
import QL.P02.PartOne.End
import QL.Prob.Measure.Bounded
import QL.Prob.Uniform.Residues
public import QL.Consistency.Cited.Distinguisher
public import QL.Prob.Test.Solvers

/-! # The hypotheses of the end statements on LWE and SIS can hold, in the range where the bounds say something -/

public section

namespace QL

open Common Real
open Euclid (successiveMinimum)

private theorem pow_le_two_pow_of_le {x b c k : ℕ} (hx : x ≤ 2 ^ b) (h : b * c ≤ k) : x ^ c ≤ 2 ^ k :=
  (Nat.pow_le_pow_left hx c).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos h))

namespace Reg09

/-- A circuit that never errs, as in `SamplesFromDecoder`, exists. -/
theorem exists_decoder (G : Type) [Gates G] [Gates.Matrices G] [Gates.Tabular G] {n : ℕ} (x : Query n Unit) {d : ℝ}
    (h : HasIndependentColumns x.B) (hd : d < successiveMinimum (latticeOf (dualB x.B)) 1 / 2) :
      ∃ C : Common.QuantumCircuit G, C.WellFormed ∧ ∀ t c, gap (dualB x.B) (x.target t) c ≤ d →
        (C.solver : RandomFunction _ fun _ => Coef n) (x.target t) = .pure (some c) := by
  obtain ⟨f, closest⟩ := exists_closest (isBasis_dualB h) hd
  obtain ⟨a, fit⟩ := Finite.exists_le fun t => (bitsOf (x.target t)).length
  obtain ⟨C, wf, -, law⟩ := QuantumCircuit.exists_orc_upTo G a fun y => some (f y)
  exact ⟨C, wf, fun t c near => closest _ c near ▸ law _ (fit t)⟩

/-- An oracle for `DGS`, as in `IndependentFromSamples`, exists. -/
theorem exists_samples {n : ℕ} {B : RatMatrix n n} (h : HasIndependentColumns B) :
    ∃ 𝒪 : RandomFunction ℚ fun _ => RatVector n, ∀ w : ℚ, 0 < √w → NearGaussian B 0 √w 0 (𝒪 w) :=
  ⟨fun w => (gauss B √w).map fun a => some (point B a), fun _ hw => nearGauss_of_tv h hw (PMF.tv_self _).le⟩

/-- The search for the secret as a circuit. -/
theorem exists_solver (G : Type) [Gates G] [Gates.Matrices G] [Gates.Tabular G] {n m q p b : ℕ} [NeZero q]
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (hp : 10 ≤ p) (hq : q ≤ 2 ^ b) (hm : 20000 * (b * n + 2) ≤ m) :
    ∃ C : Common.QuantumCircuit G, C.WellFormed ∧
      ∀ s, 2 / 3 ≤ ((lweTorusAt m q p α s).bind (C.solver : Solver n m q p)).prob {o | o = some s} :=
  have ⟨C, wf, law⟩ := QuantumCircuit.exists_orc G (search (n := n) (m := m) (q := q) (p := p))
  ⟨C, wf, law ▸ le_pr_search h0 h1 hp hq hm⟩

/-- A set that tells narrow LWE samples from uniform ones. -/
private theorem exists_far {n : ℕ} (hn : 12 ≤ n) :
    ∃ A, 1 / 2 ≤ (lweTorus n (2 * n) (2 ^ (2 * n)) (2 * n) (n / 4 ^ n : ℚ)).prob A - (uniformLaw _).prob A := by
  obtain ⟨𝒲, distinguishes⟩ := Consistency.Lwe.exists_distinguisher hn
  rw [Consistency.Lwe.LwePar.Distinguishes, Rat.cast_pow, sqrt_sq (by positivity)] at distinguishes
  exact ⟨_, (distinguishes.trans (𝒲.abs_adv_le_tv ..)).trans_eq (PMF.tv_eq_pr_sub ..)⟩

/-- `Setting` holds for some circuit, in the ranges of the statements on `SIVP` and `GapSVP`; the circuit is a solver as
Theorem C of paper 2 asks for it too. -/
theorem exists_setting_circuit :
    ∃ (n m q p : ℕ) (_ : NeZero q) (a : ℚ) (C : Common.QuantumCircuit GateSet.machine.Gate),
    C.WellFormed ∧ Setting (n := n) (m := m) (q := q) (p := p) a a C.solver ∧
      (∃ k κ, k ≤ 20000 * κ ∧ Large n m k κ 28 ∧ Large n m k κ 64 ∧ ∃ ε > 0, givpErr n (distance n m k κ ε) ≤ 1 / 3) ∧
      let I : P02.End.Lwe := ⟨true, n, m, q, p, a, 2 / 3⟩
      I.Numbers n ∧ I.Solves C.solver := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4096 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 20000 * (8 * n + 2) := ⟨_, rfl⟩
  have large {c} (hc : c ≤ 64) : Large n m (20000 * (2 * n)) (2 * n) c :=
    large_double (pow_le_two_pow_of_le (b := 30) (by omega) (by omega))
  obtain ⟨C, wf, finds⟩ := exists_solver GateSet.machine.Gate (q := 2 ^ 8) (p := 10) (α := (3 / 4 : ℚ)) (by num)
    (by num) le_rfl le_rfl hm.ge
  have root : √n = 64 := by rw [hn, sqrt_eq_iff_mul_self_eq] <;> norm_num
  have setting : Setting ((3 / 4 : ℚ) : ℝ) (3 / 4) (C.solver : Solver n m (2 ^ 8) 10) :=
    { n_pos := by omega, α_pos := by norm_num, lt := by norm_num, le := le_rfl, le_one := by norm_num
      large := by rw [root]; norm_num
      finds s := by simpa using finds s }
  refine ⟨n, m, _, 10, inferInstance, _, C, wf, setting,
    ⟨_, _, le_rfl, large (by omega), large le_rfl, _, by positivity, failure_le (large (by omega))⟩,
    ⟨by omega, le_rfl, by change 1 ≤ m; omega, by norm_num, by norm_num, by norm_num, setting.large.le⟩,
    PMF.le_pr_bind_of_forall fun s _ => ?_⟩
  rw [PMF.pr_map]
  exact le_trans (by norm_num) (finds s)

end Reg09

/-- `Setting` holds for some circuit, in the ranges of the statements on `SIVP` and `GapSVP`; the circuit is a
distinguisher as Theorem C of paper 2 asks for it too. -/
theorem PRS17.exists_setting_circuit : ∃ (n m q p κ : ℕ) (_ : NeZero q) (a : ℚ)
    (C : Common.QuantumCircuit GateSet.machine.Gate), C.WellFormed ∧
    PRS17.Setting (n := n) (m := m) (q := q) (p := p) κ a a C.decider ∧ κ ^ 184 ≤ 2 ^ n ∧
      κ ^ 186 / √2 ^ n ≤ 1 / 3 ∧
      let I : P02.End.Lwe := ⟨false, n, m, q, p, a, 1 / 2⟩
      I.Numbers n ∧ I.Distinguishes C.decider := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 ^ 14 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * (k + 2) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 200 * n ^ 3 := ⟨_, rfl⟩
  have four_le : (4 : ℝ) ≤ n := mod_cast (by omega : 4 ≤ n)
  have n_pos : 0 < n := by omega
  obtain ⟨two_le, κ_le⟩ : 2 ≤ κ ∧ κ ≤ 2 ^ 53 := by simp [hκ, hn, hk]
  obtain ⟨A, far⟩ := Reg09.exists_far (n := n) (by omega)
  obtain ⟨C, wf, law⟩ := QuantumCircuit.exists_test GateSet.machine.Gate fun x => decide (x ∈ A)
  have setting : Setting κ ((n / 4 ^ n : ℚ) : ℝ) (n / 4 ^ n) (C.decider : Test n (2 * n) (2 ^ (2 * n)) (2 * n)) :=
    { rank := by omega, samples := by omega, α_pos := by positivity, le := le_rfl
      conf := hκ ▸ le_of_eq (by ring)
      lt := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast n.lt_pow_self (by norm_num)
      large :=
        calc 2 * √n ≤ √n * √n := by gcongr; exact le_sqrt_of_sq_le (by linarith)
          _ = _ := by norm_num [pow_mul]
      adv := by
        rw [div_self (by positivity), sub_self, mul_zero, add_zero, law, RandomFunction.adv_decide_mem]
        exact le_trans (by gcongr; num) (far.trans (le_abs_self _)) }
  refine ⟨n, _, _, _, κ, inferInstance, _, C, wf, setting, pow_le_two_pow_of_le κ_le (by omega), ?_,
    ⟨by omega, le_rfl, setting.samples, Nat.one_lt_two_pow (by omega), ⟨by positivity, setting.lt⟩, by norm_num,
      setting.large⟩, ?_⟩
  · calc (κ : ℝ) ^ 186 / √2 ^ n = κ ^ 186 / 2 ^ (k + 2) := by rw [hn, pow_mul, sq_sqrt zero_le_two]
      _ ≤ 2 ^ k / 2 ^ (k + 2) := by gcongr; exact_mod_cast pow_le_two_pow_of_le κ_le (by omega)
      _ = 1 / 4 := by field
      _ ≤ 1 / 3 := by norm_num
  · rw [P02.End.Lwe.Distinguishes, law, RandomFunction.adv_decide_mem]
    exact le_trans (by norm_num) (far.trans (le_abs_self _))

private theorem P02.End.throughNumbers {C n q : ℕ} (hn : 2 ≤ n) (prime : q.Prime)
    (lt_q : (2 ^ 20 * (C + 1) * n ^ 3 : ℝ) < q) (q_small : (2 * q : ℝ) ≤ 2 ^ n) :
    ThroughNumbers C n (20000 * n ^ 2) q ((1 / (4096 * n)) ^ 2) := by
  have rate : ((1 / (4096 * n) : ℚ) : ℝ) = 1 / (4096 * n) := by simp
  refine ⟨hn, prime, by logs, by positivity, ?_, ?_⟩ <;> rw [Rat.cast_pow, sqrt_sq (by positivity), rate] <;> logs

private theorem le_successProb {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q) :
    (10 ^ 11 * n ^ 2 * q ^ 12 : ℝ)⁻¹ ≤ MM11.successProb (20000 * n ^ 2) q (1 / 2) := by
  logs [MM11.successProb, 32 * 10 ^ 5 * (20000 * n ^ 2 + 1) ≤ 10 ^ 11 * n ^ 2]

private theorem eventually_room (D : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ q ≤ 2 * (2 ^ 20 * D * n ^ 3),
    D * (10 ^ 11 * n ^ 2 * q ^ 12 : ℝ) ^ 3 ≤ 2 ^ n := by asymp

/-- In every large rank the hypotheses of `ThroughSis` hold for some solver and for some distinguisher of
either kind. -/
theorem P02.End.eventually_through {G : Type} [Gates G] [Gates.Matrices G] [Enc G] (ι : Gates.Inclusion Crypto.Gate G)
    (C : ℕ) : ∀ᶠ n in Filter.atTop, ∃ (m q : ℕ) (_ : NeZero q) (α2 : ℚ),
    ThroughNumbers C n m q α2 ∧
    (∃ (p : ℕ) (V : Common.QuantumCircuit G), V.WellFormed ∧
      1 / 2 ≤ (V.solver : RandomFunction _ fun _ => Fin n → ZMod q).finds (uniformLaw _)
      (lweTorusAt m q p √α2) ∧ (C : ℝ) ≤ (1 / 2) ^ 3 * 2 ^ n) ∧
    ∀ coded : Bool, ∃ V : Common.QuantumCircuit G, V.WellFormed ∧
      1 / 2 ≤ |RandomFunction.signedAdvantage (bif coded then V.solver else V.decider)
      (lweRounded n m q √α2) (uniformLaw _)| ∧ (C : ℝ) ≤ (MM11.successProb m q (1 / 2) : ℝ) ^ 3 * 2 ^ n := by
  filter_upwards [eventually_room (C + 1), Filter.eventually_ge_atTop 2] with n large hn
  obtain ⟨q, prime, lt_q, q_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 20 * (C + 1) * n ^ 3) (by positivity)
  have : NeZero q := ⟨prime.ne_zero⟩
  have := ι.tabular
  replace lt_q : (2 ^ 20 * (C + 1) * n ^ 3 : ℝ) < q := mod_cast lt_q
  have room : (C + 1) * (10 ^ 11 * n ^ 2 * q ^ 12 : ℝ) ^ 3 ≤ 2 ^ n := mod_cast large q q_le
  have q_small : (2 * q : ℝ) ≤ 2 ^ n := by logs
  have rate : ((1 / (4096 * n) : ℚ) : ℝ) = 1 / (4096 * n) := by simp
  have numbers := throughNumbers hn prime lt_q q_small
  refine ⟨_, q, ‹_›, _, numbers, ?_, fun coded => ?_⟩ <;> rw [Rat.cast_pow, sqrt_sq (by positivity), rate]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hn)
    have digits : q ≤ 2 ^ b := by logs
    obtain ⟨V, wf, finds⟩ := Reg09.exists_solver G (n := n) (m := 20000 * n ^ 2) (p := 10) (α := 1 / (4096 * n))
      (by positivity) (by num) le_rfl digits (Nat.mul_le_mul_left _ (by nlinarith))
    refine ⟨10, V, wf, PMF.le_pr_bind_of_forall fun s _ => ?_, ?_⟩
    · rw [PMF.pr_map]
      exact le_trans (by norm_num) (finds s)
    · logs
  · have q_large : (8 : ℝ) ≤ q := by logs
    have many : 4 * q ^ n ≤ 2 ^ (20000 * n ^ 2) := by logs
    have small : 100 * (1 / (4096 * n) : ℝ) ^ 2 * log (8 * (20000 * n ^ 2 : ℕ)) ≤ 1 := by logs
    obtain ⟨f, adv⟩ := exists_test_lweRounded (mod_cast (by linarith : (8 : ℝ) ≤ q)) many (by positivity) small
    obtain ⟨V, wf, law⟩ : ∃ V : Common.QuantumCircuit G, V.WellFormed ∧
        (bif coded then V.solver else V.decider : RandomFunction _ fun _ => Bool) = fun x =>
          .pure (some (f x)) := by
      cases coded
      exacts [QuantumCircuit.exists_test G f, QuantumCircuit.exists_orc G f]
    refine ⟨V, wf, law ▸ adv.trans (le_abs_self _), ?_⟩
    logs [le_successProb hn prime.pos]

end QL

/-! ## [MP12], in all large ranks -/

namespace QL

open Common Real Filter
open Euclid (successiveMinimum)

namespace MP12

/-- The hypotheses of `SearchToDecision` hold for `q = 4^n`, `α = 1/q`, `α' = n/q`, `m = 2 n` and a test with advantage
`1/2`, in the range where the probability of failure is small. -/
theorem eventually_exists_setting :
    ∀ᶠ n : ℕ in atTop, ∃ (m e p P N κ : ℕ) (γ : ℚ) (α ω : ℝ) (𝒪 : RandomFunction _ fun _ => Bool),
    0 < γ ∧ e ≤ p ∧ p ≤ P ∧ Setting α √(α ^ 2 + γ) ω m e N ∧
      (e + 1) / N ≤ |𝒪.signedAdvantage (lweTorus n m (2 ^ e) p √(α ^ 2 + γ)) (uniformLaw _)| ∧
      failure γ ω n m e P N κ + 1 / 2 ^ κ ≤ 1 / 3 := by
  classical
  let γ (n : ℕ) : ℚ := (n ^ 2 - 1) / (4 ^ n) ^ 2
  have wide {n : ℕ} (hn : 2 ≤ n) : (1 / 4 ^ n : ℝ) ^ 2 ≤ γ n := by
    have two_le : (2 : ℝ) ≤ n := mod_cast hn
    simp only [γ, div_pow]
    push_cast
    gcongr
    nlinarith
  obtain ⟨rare, tail⟩ := overwhelming (γ ·) (√·) id (2 * ·) (2 * ·) (3 * ·) (4 * · + 2) (by negl [id]) (by negl)
    (by negl) (by negl) (by asymp) ((eventually_ge_atTop 2).mono fun n hn =>
      calc (2 : ℝ) ^ n = 2 ^ (3 * n) * (1 / 4 ^ n) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; field
        _ ≤ _ := by gcongr; exact le_sqrt_of_sq_le (wide hn))
  filter_upwards [eventually_ge_atTop 12, tail,
    (rare.add .inv_two_pow).eventually_lt_const (show 0 < 1 / 3 by norm_num)] with n hn tail rare
  have one_le : (1 : ℝ) ≤ n := mod_cast one_le_two.trans (by omega : 2 ≤ n)
  obtain ⟨A, far⟩ := Reg09.exists_far (n := n) (by omega)
  have raised : √((1 / 4 ^ n) ^ 2 + γ n) = (n / 4 ^ n : ℚ) := by
    rw [sqrt_eq_iff_mul_self_eq (by linarith [wide (n := n) (by omega), sq_nonneg (1 / 4 ^ n : ℝ)]) (by positivity)]
    simp only [γ]
    push_cast
    field
  refine ⟨2 * n, 2 * n, 2 * n, 3 * n, 4 * n + 2, n, γ n, 1 / 4 ^ n, √n, fun x => .pure (some (decide (x ∈ A))),
    Rat.cast_pos.1 (lt_of_lt_of_le (by positivity) (wide (by omega))), le_rfl, by omega, ?_, ?_,
    (le_abs_self _).trans rare.le⟩ <;> rw [raised]
  · refine ⟨by omega, by positivity, one_le_sqrt.2 one_le, tail, ?_, le_of_eq ?_⟩ <;> push_cast
    · rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      gcongr
      exact sqrt_le_self_iff.2 (.inr one_le)
    · rw [sq_sqrt n.cast_nonneg, one_div_mul_eq_div]
  · rw [RandomFunction.adv_decide_mem]
    refine le_trans (le_of_eq ?_) (far.trans (le_abs_self _))
    push_cast
    field

end MP12

end QL

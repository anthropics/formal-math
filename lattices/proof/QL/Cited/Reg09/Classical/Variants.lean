/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Basic
public import QL.Run.Party.Eff.Adversary
public import QL.Text.Alg.Compare.Loops
import QL.Algo.Lattice.LweDigits
public import QL.Prob.Measure.DensityMod
import QL.Prob.Test.Planted
import QL.Prob.Tail.Trials

/-! # Reg09, Section 4: the tools for variants of the LWE problem

The number `n^c₁` of Lemma 4.1 is called `N₁`, and `κ` stands for the additional factor `n` in the number of
repetitions; the amplification of that lemma is run in `MP12/Search`. Lemma 4.3 is in `Quoted`. -/

public section

namespace QL.Reg09

open Common Cryptography Process Real MeasureTheory

variable {n m q P N₁ κ : ℕ} {S : Interface} {β : Type} {δ : ℝ}

/-! ## Average case to worst case -/

/-- With the oracle `K` and samples from `A s`, `t` outputs `s` except with probability `δ`. -/
@[expose] def Finds {V : Type} (A : Secret n q → PMF V) (δ : ℝ)
    (t : Process (S ⊞ functionInterface Unit V) (Secret n q)) (K : ∀ y, PMF (S.Answer y)) : Prop :=
  ∀ s, (t.call (both (S' := functionInterface Unit V) K fun _ => A s)).prob {s}ᶜ ≤ δ

/-- The probability of failure in Lemma 4.1. -/
@[expose] noncomputable def worstErr (N₁ κ : ℕ) : ℝ := (4 * N₁ * κ + 1) * exp (-κ)

/-- A trial that accepts with probability about `1 / N₁` is repeated. -/
theorem le_acc_repeat {t : Process S Bool} {K : ∀ y, PMF (S.Answer y)} (h₁ : 0 < N₁)
    (h : 1 / N₁ - 4 * exp (-κ) ≤ acceptProbability (t.call K)) :
    1 - worstErr N₁ κ ≤ acceptProbability ((iter (fun _ b => if b then ret true else t) false (N₁ * κ)).call K) := by
  have failure := pow_le_exp_add (p := 1 - acceptProbability (t.call K)) (a := 1 / N₁) (b := 4 * exp (-κ))
    ⟨sub_nonneg.2 (acc_le_one _), sub_le_self 1 (acc_nonneg _)⟩ (by linarith) (by positivity) (N₁ * κ)
  rw [show ((N₁ * κ : ℕ) : ℝ) * (1 / N₁) = κ by push_cast; field_simp] at failure
  rw [acc_iter_accept, worstErr]
  push_cast at failure
  linarith

/-- A trial that rarely accepts is repeated. -/
theorem acc_repeat_le {t : Process S Bool} {K : ∀ y, PMF (S.Answer y)}
    (h : acceptProbability (t.call K) ≤ 4 * exp (-κ)) :
    acceptProbability ((iter (fun _ b => if b then ret true else t) false (N₁ * κ)).call K) ≤ worstErr N₁ κ := by
  have bernoulli := one_add_mul_le_pow (a := -acceptProbability (t.call K)) (by linarith [acc_le_one (t.call K)])
    (N₁ * κ)
  rw [acc_iter_accept, worstErr, sub_eq_add_neg 1 (acceptProbability _)]
  calc 1 - (1 + -acceptProbability (t.call K)) ^ (N₁ * κ) ≤ (N₁ * κ : ℕ) * acceptProbability (t.call K) := by linarith
    _ ≤ (N₁ * κ : ℕ) * (4 * exp (-κ)) := by gcongr
    _ ≤ (4 * N₁ * κ + 1) * exp (-κ) := by
        push_cast
        linarith [exp_pos (-κ : ℝ)]

/-! ## Samples that are given at the start -/

variable [NeZero q]

/-- A procedure that asks for samples is given them at the start. -/
@[expose] def given {M : ℕ} (t : Process (S ⊞ sampleSig n q P) (Secret n q)) (x : Samples (ZMod q) (ZMod (2 ^ P)) M n) :
    Process S (Option (Secret n q)) := (t.feed fun _ => rows x).bind fun s => ret (some s)

/-- `M` samples suffice if the procedure asks for at most `M`. -/
theorem Finds.le_pr_given {α : ℝ} {t : Process (S ⊞ sampleSig n q P) (Secret n q)} {K M} (h : Finds (sample P α) δ t K)
    (hM : t.Costs onRight M) (s) : 1 - δ ≤ ((lweTorusAt M q P α s).bind fun x => (given t x).call K).prob {some s} := by
  have samples : (lweTorusAt M q P α s).map rows = (sample P α s).samples M := PMF.map_comp ..
  have finds := h s
  rw [← call_feed hM, PMF.pi_unique, ← samples, PMF.pr_compl, PMF.bind_map, PMF.bind_map] at finds
  simp only [given, call_bind, call_ret, ← PMF.bind_bind]
  refine le_trans ?_ (PMF.pr_map ..).ge
  rw [show (some ⁻¹' {some s}) = {s} by ext; simp]
  exact sub_le_comm.1 finds

end QL.Reg09

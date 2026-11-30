/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Num.AKS.Check
public import QL.Run.Texts.Draw
public import QL.Prob.Sampling.Reject

/-! # Random primes: a random number of an interval is tested -/

public section

namespace QL.AKS

open Alg Finset

variable {S : Interface} {L : Laws S} {ans : AllowedAnswers S} {line : List ℕ} {draw : Alg S ℕ} {μ : PMF ℕ} {n lo : ℕ}

/-- The test makes no call, always ends, and answers whether `n` is prime. -/
private theorem always_text : Always (text n : Alg S Bool) (decide n.Prime) :=
  ((meets_text (ans := ⊤)).imp fun _ right => Bool.eq_iff_iff.2 (right.trans decide_eq_true_iff.symm)).always

theorem out_primeTry {q} (h : (primeTry line draw lo).Out ans (some q)) :
    q.Prime ∧ ∃ w, draw.Out ans w ∧ q = lo + w := by
  obtain ⟨w, drawn, _, test, kept⟩ := h
  obtain ⟨prime, rfl⟩ : (lo + w).Prime ∧ lo + w = q := by
    simpa [always_text.sure ans _ test] using (out_step.1 kept).symm
  exact ⟨prime, w, drawn, rfl⟩

theorem dist_primeTry (h : draw.Dist L μ) :
    (primeTry line draw lo).Dist L (μ.map fun w => if (lo + w).Prime then some (lo + w) else none) :=
  h.bind fun w _ => always_text.dist_bind (by simpa using .step _)

theorem prob_primeTry (h : draw.Dist L μ) {r : ℝ} (hr : r ≤ μ.prob {w | (lo + w).Prime}) :
    (primeTry line draw lo).prob L (· = none) ≤ .ofReal (1 - r) := by
  rw [(dist_primeTry h).prob, PMF.pr_map]
  exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by simp [← PMF.pr_compl, Set.compl_def, Set.preimage])
    (sub_le_sub_left hr 1))

/-- A uniform integer of `[lo, lo + n) ⊇ (x, y]` is one of the primes of `(x, y]` with their share of the interval. -/
theorem card_div_le_pr_prime {x y : ℕ} (hn : 1 ≤ n) (hx : lo ≤ x + 1) (hy : y < lo + n) :
    (#{p ∈ Ioc x y | p.Prime} : ℝ) / n ≤ (uniformBelow n).prob {w | (lo + w).Prime} := by
  rw [pr_uniformBelow hn]
  gcongr (?_ : ℕ) / _
  refine card_le_card_of_injOn (· - lo) (fun a ha => ?_) fun a ha b hb e => ?_ <;>
    simp only [coe_filter, mem_Ioc, mem_range, Set.mem_ofPred_eq] at *
  · exact ⟨by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact ha.2⟩
  · omega

@[poly] theorem feas_primeTry {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {draw : ∀ i, Alg (S i) ℕ} {lo : Γ.ι → ℕ} (h : Feas Γ ans draw)
    (hlo : Poly Γ lo) :
    Feas Γ ans fun i => primeTry line (draw i) (lo i) := by poly [primeTry]

end QL.AKS

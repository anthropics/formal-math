/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic
import QL.Prob.Distance.Rules

/-! # Oracles whose laws are near each other -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α : Type}

/-- Every law of `L` is within `ε q` of a law of `L'`, on the queries that are made. -/
@[expose] def NearLaws (t : Alg S α) (L L' : Laws S) (ε : S.Query → ℝ) : Prop :=
  ∀ q, t.Asked L.ans q → ∀ μ ∈ L q, ∃ ν ∈ L' q, μ.totalVariation ν ≤ ε q

variable {L L' : Laws S} {t : Alg S α} {P : α → Prop} {p : S.Query → ℝ≥0∞} {ε : S.Query → ℝ}

theorem NearLaws.wp_le (h : t.NearLaws L L' ε) {g : α → ℝ≥0∞} (hg : g ≤ 1) :
    t.wp (L.fn 0) 0 g ≤ t.wp (L'.fn 0) 0 g + t.wp (L.fn fun q => .ofReal (ε q)) 0 0 := by
  refine (wp_le_map₂ (ans := L.ans) (φ := fun x y => min x 1 + y) (g' := 0) (L'.good_top 0) (L.good_top _)
    (fun le le' => add_le_add (min_le_min_right 1 le) le') (by simp) (fun _ _ _ _ => id) (fun q o f g g' e => ?_)
    fun a _ => (le_min le_rfl (hg a)).trans le_self_add).trans (add_le_add_left (min_le_left ..) _)
  refine (Laws.fn_le fun μ hμ => ?_).trans_eq (zero_add _)
  obtain ⟨ν, hν, le⟩ := h q o μ hμ
  have near : ∑' a, ν a * min (g a) 1 ≤ min (L'.fn 0 q g) 1 := le_min
    ((PMF.tsum_mul_mono fun _ _ => min_le_left ..).trans (le_add_self.trans (Laws.le_fn hν)))
    (PMF.tsum_mul_le fun _ _ => min_le_right ..)
  refine le_trans ?_ (add_le_add near (Laws.le_fn hμ))
  calc ∑' a, μ a * f a ≤ ∑' a, μ a * (min (g a) 1 + g' a) := PMF.tsum_mul_mono fun a c => e a ⟨μ, hμ, c⟩
    _ ≤ _ := by
      simp only [mul_add, ENNReal.tsum_add, ← add_assoc]
      grw [PMF.tsum_mul_le_add_tv μ ν fun _ => min_le_right .., le]

/-- The probabilities differ by at most the expected sum of the distances. -/
theorem NearLaws.prob_le (h : t.NearLaws L L' ε) :
    t.prob L P ≤ t.prob L' P + t.wp (L.fn fun q => .ofReal (ε q)) 0 0 := h.wp_le fun _ => by split <;> simp

/-- At most `Q` calls of price `p q`, with distances at most `p q · e`. -/
theorem NearLaws.prob_le_mul {e : ℝ} {Q : ℝ≥0∞} (h : t.NearLaws L L' ε) (hε : ∀ q, .ofReal (ε q) ≤ p q * .ofReal e)
    (hQ : t.wp (L.fn p) 0 0 ≤ Q) : t.prob L P ≤ t.prob L' P + Q * .ofReal e := by
  refine h.prob_le.trans (add_le_add_right ?_ _)
  grw [wp_price_le_mul zero_le fun q _ => (hε q).trans_eq (mul_comm ..), hQ, mul_comm]

theorem NearLaws.tv_le {μ ν : PMF α} {x : ℝ} (h : t.NearLaws L L' ε) (hμ : t.Dist L μ) (hν : t.Dist L' ν) (hx : 0 ≤ x)
    (hQ : t.wp (L.fn fun q => .ofReal (ε q)) 0 0 ≤ .ofReal x) : μ.totalVariation ν ≤ x := by
  refine PMF.tv_le_of_pr _ _ fun A => ?_
  have := (h.prob_le (P := (· ∈ A))).trans (add_le_add_right hQ _)
  rwa [hμ.prob, hν.prob, ← ENNReal.ofReal_add (PMF.pr_nonneg ..) hx,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (PMF.pr_nonneg ..) hx)] at this

end QL.Alg

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Attempts
public import QL.Prob.Sampling.Reject
import QL.Text.Alg.Law.Logged

/-! # Rejection sampling for texts: attempts without a bound on their number; approximate choices -/

public section

open scoped ENNReal

namespace QL.Alg.Law

variable {S : Interface} {L : Laws S} {α : Type} {t : Alg S (Option α)} {ν : PMF α} {a N : ℝ} {T τ : ℝ≥0∞}
  {p : S.Query → ℝ≥0∞} (h : t.Dist L (thinned ν a))
include h

theorem prob_none (ha : a ∈ Set.Icc 0 1) : t.prob L (· = none) = .ofReal (1 - a) := by
  rw [h.prob, ← real_thinned_none (ν := ν) ha, ← PMF.pr_singleton]
  rfl

/-- The output of a loop that is not stopped has the distribution of a round conditioned on an output. -/
theorem retry_thinned (ha : a ∈ Set.Ioc 0 1) : (Alg.retry t).Dist L ν := by
  intro f
  have one : ENNReal.ofReal (1 - a) + .ofReal a = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 ha.2) ha.1.le, sub_add_cancel, ENNReal.ofReal_one]
  have step (X) : t.wp (L.fn 0) 0 (fun o => o.elim X f) = .ofReal (1 - a) * X + .ofReal a * ∑' y, ν y * f y := by
    rw [h, tsum_thinned ⟨ha.1.le, ha.2⟩]; rfl
  refine (wp_retry_le (by rw [zero_add, step, ← add_mul, one, one_mul])).antisymm ?_
  have fix : (Alg.retry t).wp (L.fn 0) 0 f =
      .ofReal (1 - a) * (Alg.retry t).wp (L.fn 0) 0 f + .ofReal a * ∑' y, ν y * f y := by
    rw [← step]
    refine (wp_loop_eq (L.good 0) _ f ()).trans ((zero_add _).trans ((wp_bind ..).trans (congrArg _ (funext ?_))))
    rintro (_ | _) <;> rfl
  generalize (Alg.retry t).wp (L.fn 0) 0 f = X at fix
  rcases eq_or_ne X ⊤ with rfl | finite
  · exact le_top
  have cancel : .ofReal (1 - a) * X + .ofReal a * X = .ofReal (1 - a) * X + .ofReal a * ∑' y, ν y * f y := by
    rw [← add_mul, one, one_mul]; exact fix
  rw [ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite),
    ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 ha.1).ne' ENNReal.ofReal_ne_top] at cancel
  exact cancel.ge

/-- The expected number of rounds is at most `N ≥ 1/a`. -/
theorem wp_retry_le (ha : a ∈ Set.Icc 0 1) (hN : 1 ≤ a * N) (hT : t.wp (L.fn p) τ 0 ≤ T) :
    (Alg.retry t).wp (L.fn p) τ 0 ≤ .ofReal N * (τ + T) := by
  refine (wp_retry_le_of_prob (y := 0) hT (h.prob_none ha).le ?_ fun _ _ => le_rfl).trans_eq (add_zero _)
  calc _ ≤ .ofReal (a * N) * (τ + T) + .ofReal (1 - a) * (.ofReal N * (τ + T)) := by
        gcongr
        exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hN)
    _ = _ := by
        rw [ENNReal.ofReal_mul ha.1, mul_assoc, ← add_mul, ← ENNReal.ofReal_add ha.1 (sub_nonneg.2 ha.2),
          add_sub_cancel, ENNReal.ofReal_one, one_mul]

end QL.Alg.Law

namespace QL.Draw

variable {α : Type} {κ κ' : PMF α} {e e' : ℝ}

/-- Rejection sampling with approximate choices, by P02 Fact A.1 (c), as in the proof of P02 Lemma A.2. -/
theorem tv_firstOf_attempt {acc acc' : α → PMF Bool} (h : κ.totalVariation κ' ≤ e)
    (h' : ∀ y, (acc y).totalVariation (acc' y) ≤ e') (r : ℕ) (d : α) :
    (PMF.firstOf (attempt κ acc) r d).totalVariation (PMF.firstOf (attempt κ' acc') r d) ≤ r * (e + e') := by
  let S : Interface := ⟨Option α, fun | none => α | some _ => Bool⟩
  let O (κ : PMF α) (acc : α → PMF Bool) : ∀ q, PMF (S.Answer q) := fun | none => κ | some y => acc y
  let t : Alg S (Option α) := (Alg.ask (S := S) none).bind fun y : α => (Alg.ask (S := S) (some y)).bind fun b : Bool =>
    .pure (if b then some y else none)
  have D κ acc : ((Alg.tries r t).bind fun o => .pure (o.getD d)).Dist (.one (O κ acc))
      ((attempt κ acc).firstOf r d) :=
    have a₁ : Alg.Dist (α := α) (.one (O κ acc)) (.ask (S := S) none) κ := .ask (S := S) (q := none) rfl
    have a₂ y : Alg.Dist (α := Bool) (.one (O κ acc)) (.ask (S := S) (some y)) (acc y) :=
      .ask (S := S) (q := some y) rfl
    ((a₁.bind fun y _ => (a₂ y).map _).tries r).map _
  have e0 := (PMF.tv_nonneg ..).trans h
  have e1 := (PMF.tv_nonneg ..).trans (h' d)
  refine (D κ acc).tv_le_of_coupling (D κ' acc') (by positivity) ((Alg.wp_tries (T := .ofReal e + .ofReal e')
    (Alg.wp_bind_le (Laws.good ..) ((Alg.wp_ask_le ..).trans (ENNReal.ofReal_le_ofReal h)) fun y _ =>
      (Alg.wp_ask_le (S := S) (.one (O κ acc)) _ 0 (some y)).trans (ENNReal.ofReal_le_ofReal (h' y)))).trans_eq ?_)
  rw [add_zero, add_zero, ENNReal.ofReal_mul r.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_add e0 e1]

end QL.Draw

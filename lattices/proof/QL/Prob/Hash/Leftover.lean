/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Rules
import Mathlib.Algebra.Order.Chebyshev
import QL.Prob.Laws.Given

/-! # The leftover hash lemma (Dodis, Ostrovsky, Reyzin, Smith 2008) -/

public section

namespace PMF

variable {α X Y : Type*}

/-- The family `H x`, for a uniform `x`, is universal. -/
@[expose] def Universal [Fintype X] [Nonempty X] [Fintype Y] (H : X → α → Y) : Prop :=
  ∀ a a', a ≠ a' → (uniformOfFintype X).prob {x | H x a = H x a'} ≤ 1 / Fintype.card Y

/-- The distance from the uniform law and the collision probability (Cauchy-Schwarz). -/
theorem tv_uniform_sq_le [Fintype Y] [Nonempty Y] (q : PMF Y) :
    q.totalVariation (uniformOfFintype Y) ^ 2 ≤ 1 / 4 * (Fintype.card Y * q.expectation q.real + -1) := by
  have cauchy_schwarz :=
    sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y => |q.real y - (Fintype.card Y : ℝ)⁻¹|)
  simp only [sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at cauchy_schwarz
  simp only [totalVariation, expectation, tsum_fintype, real_uniform, mul_pow, ← sq]
  refine (mul_le_mul_of_nonneg_left cauchy_schwarz (by positivity)).trans_eq ?_
  field

/-- For a universal family `H` and a source all of whose weights are at most `p`, two independent copies of `(x, H x a)`
coincide with probability at most `1 + ε` times the inverse of the number of values, `ε = p |Y|`. -/
theorem ex_real_pair_le {X Y α : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {H : X → α → Y}
    (hH : ∀ a a', a ≠ a' → (uniformOfFintype X).prob {x | H x a = H x a'} ≤ 1 / Fintype.card Y) (ν : PMF α) {p : ℝ}
    (hp : ∀ a, ν.real a ≤ p) : let μ := (uniformOfFintype X).bind fun x => (ν.map (H x)).map (x, ·)
    μ.expectation μ.real ≤ (1 + p * Fintype.card Y) / Fintype.card (X × Y) := by
  intro μ
  have hμ : μ = (uniformOfFintype X).bind fun x => (ν.map (H x)).map (x, ·) := rfl
  have hashes_collide :
      ((uniformOfFintype X).expectation fun x => (ν.map (H x)).expectation (ν.map (H x)).real) ≤
        1 / Fintype.card Y + p := by
    simp only [ex_map_eq]
    rw [Bdd.ex_comm]
    refine ex_le fun a _ => ?_
    calc _ = ν.expectation fun a' => (uniformOfFintype X).prob {x | H x a' = H x a} := by
          classical
          simp only [real_map, ← ex_boole]
          exact Bdd.ex_comm
      _ ≤ 1 / Fintype.card Y + ν.prob {a} := ex_le_add_pr (fun _ => pr_le_one ..) (by positivity) fun a' _ => hH a' a
      _ ≤ _ := by simpa using hp a
  have pairs_collide : μ.expectation μ.real =
      (Fintype.card X : ℝ)⁻¹ * (uniformOfFintype X).expectation fun x =>
        (ν.map (H x)).expectation (ν.map (H x)).real := by
    conv_lhs => enter [1]; rw [hμ]
    rw [HasEx.ex_bind, ← ex_const_mul]
    refine ex_congr fun x _ => ?_
    rw [ex_map_eq, ← ex_const_mul]
    exact ex_congr fun y _ => by rw [hμ, real_bind_map_prod, real_uniform]
  calc _ ≤ (Fintype.card X : ℝ)⁻¹ * (1 / Fintype.card Y + p) := by rw [pairs_collide]; gcongr
    _ = _ := by rw [Fintype.card_prod, Nat.cast_mul]; field

/-- The leftover hash lemma [DORS08, Lemma 2.1] for a source all of whose weights are at most `p`. -/
theorem ex_tv_hash_le [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {H : X → α → Y} (hH : Universal H) (ν : PMF α)
    {p : ℝ} (hp : ∀ a, ν.real a ≤ p) :
    ((uniformOfFintype X).expectation fun x => (ν.map (H x)).totalVariation (uniformOfFintype Y)) ≤
      1 / 2 * √(p * Fintype.card Y) := by
  rw [← tv_bind_prod, ← uniform_prod,
    show (1 / 2 : ℝ) = √(1 / 4) by rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,
    ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ((tv_uniform_sq_le _).trans ?_)
  linarith [(le_div_iff₀' (by positivity)).1 (ex_real_pair_le hH ν hp)]

end PMF

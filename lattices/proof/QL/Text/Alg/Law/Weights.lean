/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.Basic
public import QL.Text.Alg.Law.Lawful
public import QL.Num.Series.Extended

/-! # Stateless oracles: the value is a sum with weights, and a law if the algorithm halts -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α : Type} {L : Laws S} {t : Alg S α} {O : ∀ q, PMF (S.Answer q)}

/-- With stateless oracles, `wp` is an integral. -/
theorem exists_weights (t : Alg S α) :
    ∃ ν : α → ℝ≥0∞, ∀ f, t.wp ((Laws.one O).fn 0) 0 f = ∑' a, ν a * f a := by
  induction t with
  | pure a => exact ⟨_, Law.pure a⟩
  | note => exact ⟨_, Law.note⟩
  | ask q => exact ⟨_, Law.ask rfl⟩
  | bind t k ih ih' =>
    obtain ⟨ν, h⟩ := ih
    choose κ hκ using ih'
    refine ⟨fun y => ∑' a, ν a * κ a y, fun f => ?_⟩
    simp only [wp_bind, h, hκ, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
    exact ENNReal.tsum_comm
  | @loop σ α b s ih =>
    classical
    choose κ hκ using ih
    let I (g : α → ℝ≥0∞) (n : ℕ) : σ → ℝ≥0∞ := (fun X s => ∑' y, κ s y * Sum.elim X g y)^[n] 0
    have succ g n s : I g (n + 1) s = ∑' y, κ s y * Sum.elim (I g n) g y := by
      simp only [I, Function.iterate_succ_apply']
    have mono g : Monotone (I g) := monotone_nat_of_le_succ fun n => by
      induction n with
      | zero => exact fun _ => zero_le
      | succ n ih =>
        intro s
        rw [succ, succ]
        exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (by cases y; exacts [ih _, le_rfl]) _
    have sup g s : (Alg.loop b s).wp ((Laws.one O).fn 0) 0 g = ⨆ n, I g n s := by
      refine (wp_loop_le (fun s => ⨆ n, I g n s) (fun s => ?_) s).antisymm (iSup_le fun n => ?_)
      · have swap : ∑' y, κ s y * ⨆ n, Sum.elim (I g n) g y = ⨆ n, ∑' y, κ s y * Sum.elim (I g n) g y :=
          ENNReal.tsum_iSup_mul (fun _ _ le y => by cases y; exacts [mono g le _, le_rfl]) (κ s)
        have limit : Sum.elim (fun s => ⨆ n, I g n s) g = fun y => ⨆ n, Sum.elim (I g n) g y := by
          funext y
          cases y <;> simp
        rw [zero_add, hκ, limit, swap]
        exact iSup_le fun n => le_iSup_of_le (n + 1) (succ ..).ge
      · induction n generalizing s with
        | zero => exact zero_le
        | succ n ih =>
          rw [succ, wp_loop_eq (Laws.good _ 0), zero_add, hκ]
          exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (by cases y; exacts [ih _, le_rfl]) _
    have lin f n s : I f n s = ∑' a, f a * I (Pi.single a 1) n s := by
      induction n generalizing s with
      | zero => simp [I]
      | succ n ih =>
        simp only [succ, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => ?_
        simp only [mul_left_comm (f _), ENNReal.tsum_mul_left]
        cases y with
        | inl s' => exact congrArg _ (ih s')
        | inr a => exact congrArg _ (by rw [tsum_eq_single a fun b hb => by simp [hb.symm]]; simp)
    refine ⟨fun a => ⨆ n, I (Pi.single a 1) n s, fun f => ?_⟩
    simp only [sup, lin f, mul_comm _ (f _)]
    exact (ENNReal.tsum_iSup_mul (g := fun n a => I (Pi.single a 1) n s) (fun _ _ le a => mono _ le s) f).symm

/-- If the expected number of rounds is finite, no mass is lost. -/
theorem one_le_of_halts {p} {m : ℝ≥0∞} (ne : ∀ q, t.Asked L.ans q → (L q).Nonempty) (fin : t.wp (L.fn p) 1 0 ≠ ⊤)
    (h : ∀ c, t.wp (L.fn 0) 0 (fun _ => c) ≤ m * c) : 1 ≤ m := by
  refine not_lt.1 fun lt => ?_
  have bound (c : ℝ≥0∞) : c ≤ t.wp (L.fn p) 1 0 + m * c :=
    (le_wp_of_out one_ne_zero ne fun _ _ => le_rfl).trans (wp_le_cost_add.trans (add_le_add_right (h c) _))
  lift t.wp (L.fn p) 1 0 to NNReal using fin with T
  lift m to NNReal using lt.ne_top
  rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one] at lt
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (c : ℝ) * (1 - m) = T + 1 :=
    ⟨⟨(T + 1) / (1 - m), div_nonneg (by positivity) (by linarith)⟩, div_mul_cancel₀ _ (by linarith)⟩
  have real : (c : ℝ) ≤ T + m * c := by exact_mod_cast bound c
  linarith

/-- An algorithm that ends with probability one has a distribution. -/
theorem Ends.lawful (h : Ends ((Laws.one O).fn 0) t) : Lawful (.one O) t := by
  obtain ⟨ν, hν⟩ := exists_weights (O := O) t
  have mass : t.wp ((Laws.one O).fn 0) 0 (fun _ => 1) = ∑' a, ν a := by simp [hν]
  exact ⟨⟨ν, ENNReal.summable.hasSum_iff.2 (mass ▸ (wp_le_const fun _ _ => le_rfl).antisymm h)⟩, hν⟩

/-- So has an algorithm whose expected number of rounds is finite. -/
theorem exists_dist (h : t.wp ((Laws.one O).fn 0) 1 0 ≠ ⊤) : ∃ μ, t.Dist (.one O) μ :=
  Ends.lawful (one_le_of_halts (L := .one O) (fun q _ => ⟨O q, rfl⟩) h fun c => by
    simpa [mul_comm] using (upper_laws _).wp_mul (t := t) c fun _ => 1)

end QL.Alg

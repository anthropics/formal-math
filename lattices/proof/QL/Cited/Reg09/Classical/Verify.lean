/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Basic
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Prob.Tail.Hoeffding
import QL.Lattice.Lwe.Cosine
import QL.Text.Party.Laws
import QL.Num.Field.Grid
import QL.Num.Logs.Basic
import QL.Prob.Measure.Mixture

/-! # Reg09, Lemmas 3.6 and 3.7: verifying solutions; an unknown smaller noise rate -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real MeasureTheory ProbabilityTheory

variable {n m q p P κ k : ℕ}

/-- `cos (2 π y)`, within `2^-10`. -/
@[expose] noncomputable def cosine [Cosines] (s' : Secret n q) (x : Sample n q P) : ℚ := cosTurn (remainder s' x) 10

/-- The test `z > 0.02` of `verifyText`. -/
@[expose] noncomputable def passes [Cosines] (s' : Secret n q) (l : List (Sample n q P)) : Bool :=
  1 / 50 < (l.map (cosine s')).sum / l.length

private theorem party_verifyText [Cosines] (s' : Secret n q) :
    (verifyText (P := P) k s').party = (times k (query ())).bind fun l => ret (passes s' l) := by
  simp only [verifyText, bind_eq, party_bind, party_times, party_step, ret_bind, List.map_map, List.length_map]
  rfl

private theorem cosine_mem [Cosines] (s' : Secret n q) (x : Sample n q P) : |(cosine s' x : ℝ)| ≤ 21 / 20 := by
  refine (abs_sub_abs_le_abs_sub ..).trans (cosTurn_spec _ 10) |> sub_le_iff_le_add.1 |>.trans ?_
  exact (add_le_add_right (abs_cos_le_one _) _).trans (by norm_num)

theorem sample_eq [NeZero q] (P : ℕ) (α : ℝ) (s : Secret n q) :
    sample P α s = (uniformLaw (Fin n → ZMod q)).bind fun a =>
    (floorLaw (2 ^ P * α) (2 ^ P * ((a ⬝ᵥ s).val / q))).map fun b : ℤ => (a, (b : ZMod (2 ^ P))) :=
  congrArg _ (funext fun _ => PMF.map_comp ..)

/-- The expectation `z̃`, up to the errors of truncation and approximation. -/
private theorem abs_ex_cosine_sub_le [NeZero q] [Cosines] (α : ℝ) (hP : 10 ≤ P) (s s' : Secret n q) :
    |((sample P α s).expectation fun x => cosine s' x) - if s = s' then exp (-π * α ^ 2) else 0| ≤ 3 / 400 := by
  have exact : (if s = s' then exp (-π * α ^ 2) else 0) = ∫ y, cosAt 1 s' y ∂torusSample α s := by
    split_ifs with same
    · simp [same, integral_cosAt_torusSample]
    · exact (integral_cosAt_of_ne same _).symm
  have digits : (torusSample α s).map (Prod.map id (trunc P)) = (sample P α s).toMeasure := by
    simpa [trunc, sample_eq] using torusSample_map_cell s (2 ^ P) 0 α
  have truncation : 2 * π * (1 : ℕ) / 2 ^ P ≤ 2 * 3.15 * (1 : ℕ) / 2 ^ 10 := by logs
  have near (y : Pair n q) : ‖cosine s' (Prod.map id (trunc P) y) - cosAt 1 s' y‖ ≤ 3 / 400 := by
    have approximation := cosTurn_spec (remainder s' (Prod.map id (trunc P) y)) 10
    have cut := (abs_cos_trunc_sub_le 1 s' y).trans truncation
    simp only [remainder, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at approximation
    rw [Nat.cast_one, mul_one] at cut
    exact (abs_sub_le ..).trans ((add_le_add approximation cut).trans (by norm_num))
  rw [exact, ← PMF.integral_comp_eq_ex (by fun_prop) digits, ← integral_sub]
  · simpa using norm_integral_le_of_norm_le_const (μ := torusSample α s) (.of_forall near)
  · exact .of_bound (Measurable.of_discrete.comp (by fun_prop)).aestronglyMeasurable _
      (.of_forall fun _ => cosine_mem ..)
  · exact .of_mem_Icc _ _ (measurable_cosAt ..).aemeasurable (.of_forall (cosAt_mem 1 s'))

/-- `exp(-π α²) ≥ 0.04` -/
private theorem le_exp {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : 1 / 25 ≤ exp (-π * α ^ 2) := by interval

/-- Reg09 Lemma 3.6, for given samples. -/
theorem pr_passes_ne [NeZero q] [Cosines] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hP : 10 ≤ P) (s s' : Secret n q) :
    ((sample P α s).samples k).prob {l | passes s' l ≠ decide (s = s')} ≤ exp (-k / 20000) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using PMF.pr_le_one ..
  have mem (x : Sample n q P) : (cosine s' x : ℝ) ∈ Set.Icc (-(21 / 20)) (21 / 20) := abs_le.1 (cosine_mem s' x)
  have hoeffding : exp (-2 * (1 / 80) ^ 2 * k / ((21 / 20 : ℝ) - -(21 / 20)) ^ 2) ≤ exp (-k / 20000) := by logs
  have iff {l} (hl : l ∈ ((sample P α s).samples k).support) :
      passes s' l ↔ k * (1 / 50) < (l.map fun x => (cosine s' x : ℝ)).sum := by
    rw [passes, decide_eq_true_eq, PMF.length_of_mem_support_samples hl, lt_div_iff₀' (by positivity),
      ← Rat.cast_lt (K := ℝ)]
    push_cast
    rw [List.map_map]
    rfl
  have mean := abs_le.1 (abs_ex_cosine_sub_le α hP s s')
  split_ifs at mean with e
  · have above : (1 / 50 + 1 / 80 : ℝ) ≤ (sample P α s).expectation fun x => cosine s' x := by linarith [le_exp h0 h1]
    refine (PMF.pr_le_of_support fun l hl wrong => ?_).trans
      ((PMF.pr_samples_sum_le _ k mem above (by norm_num)).trans hoeffding)
    simpa using (iff hl).not.1 (by simpa [e] using wrong)
  · have below : ((sample P α s).expectation fun x => cosine s' x) ≤ (1 / 50 - 1 / 80 : ℝ) := by linarith
    refine (PMF.pr_le_of_support fun l hl wrong => ?_).trans
      ((PMF.pr_samples_le_sum _ k mem below (by norm_num)).trans hoeffding)
    simpa using ((iff hl).1 (by simpa [e] using wrong)).le

/-- The same for the rows of `lweTorusAt`. -/
theorem pr_passes_rows_ne [NeZero q] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hP : 10 ≤ P) (s s' : Secret n q) :
    (lweTorusAt k q P α s).prob {z | passes s' (rows z) ≠ decide (s = s')} ≤ exp (-k / 20000) := by
  have samples := pr_passes_ne (k := k) h0 h1 hP s s'
  rw [PMF.samples, PMF.pr_map] at samples
  rwa [lweTorusAt, PMF.pr_map]

/-- Reg09 Lemma 3.6 -/
theorem verify_spec [NeZero q] [Cosines] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hP : 10 ≤ P) (s s' : Secret n q) :
    ((verifyText k s').party.call fun _ => sample P α s).prob {b | b ≠ decide (s = s')} ≤ exp (-k / 20000) := by
  rw [show (verifyText k s').party.call _ = ((sample P α s).samples k).map (passes s') by
    rw [party_verifyText, call_bind, call_times, call_query]; rfl, PMF.pr_map]
  exact pr_passes_ne h0 h1 hP s s'

private theorem party_checkedText (line) (l : List (Sample n q p)) : (checkedText (m := m) (P := P) line k l).party =
    (query (S := lweSig n m q p ⊞ sampleSig n q P) (.inl (pack m l))).bind fun
      | none => ret none
      | some s' => ((verifyText k s').party.subst fun u => query (S := lweSig n m q p ⊞ sampleSig n q P) (.inr u)).bind
          fun b => ret (if b then some s' else none) := by
  simp only [checkedText, bind_eq, party_bind, party_put]
  refine congrArg _ (funext ?_)
  rintro (_ | s)
  · rfl
  · simp only [party_bind, party_answered, party_step]
    rfl

private theorem party_anyRateText (α : ℚ) : (anyRateText (n := n) (m := m) (q := q) (p := p) (P := P) k κ α).party =
    iter (fun t o => match o with
      | some s => ret (some s)
      | none => (attemptText k ((t / κ : ℕ) * α ^ 2 / grid m)).party) none (rateCalls m κ) := by
  rw [anyRateText, party_iter]
  refine congrArg (iter · _ _) (funext₂ ?_)
  rintro t (_ | s) <;> rfl

/-- The number of samples in Lemma 3.7. -/
@[expose] def rateSamples (m k κ : ℕ) : ℕ := rateCalls m κ * (m + k)

/-- The probability of failure in Lemma 3.7. -/
@[expose] noncomputable def rateErr (m k κ : ℕ) : ℝ := rateCalls m κ * exp (-k / 20000) + 1 / 2 ^ κ

theorem checked_costs (line) (l : List (Sample n q p)) :
    (checkedText (m := m) (P := P) line k l).party.Costs onRight k := by
  simp only [party_checkedText, party_verifyText]
  refine (Costs.bind (m := 0) (n := k * 1) (.query le_rfl) fun o _ => ?_).mono (fun _ => le_rfl) (by simp)
  rcases o with _ | s'
  · trivial
  · exact .bind (n := 0) (costs_subst (p := fun _ => 1) (.bind (n := 0) (.times (.query le_rfl) _) fun _ _ => .ret)
      fun _ => .query le_rfl) fun _ _ => .ret

theorem anyRate_samples (α : ℚ) :
    (anyRateText (n := n) (m := m) (q := q) (p := p) (P := P) k κ α).party.Costs onRight (rateSamples m k κ) := by
  rw [party_anyRateText]
  refine costs_iter ?_
  rintro t - (_ | s)
  · simp only [attemptText, bind_eq, party_bind, party_times]
    exact (((Costs.bind (m := 1) (n := 0) (.query le_rfl) fun _ _ => .lift).times m).bind fun l _ =>
      checked_costs _ l).mono (fun _ => le_rfl) (by simp)
  · trivial

/-- The noise is added on the fine grid. -/
private theorem addNoise_eq (h : p ≤ P) (γ : ℚ) (a : Secret n q) (z : ℤ) : addNoise p γ (a, (z : ZMod (2 ^ P))) =
    ((floorLaw (2 ^ P * √γ) 0).map (z + ·)).map fun y => (a, ((y / (2 ^ (P - p) : ℕ) : ℤ) : ZMod (2 ^ p))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [addNoise, ← floorLaw_map_ediv (N := 2 ^ d) (by positivity), Nat.add_sub_cancel_left,
    show ((2 ^ d : ℕ) : ℝ) * (((z : ZMod (2 ^ (p + d))).val * 2 ^ p / 2 ^ (p + d) : ℚ) : ℝ) =
      0 + (z % (2 ^ (p + d) : ℕ) : ℤ) by
      rw [← ZMod.val_intCast]; push_cast; field_simp; ring,
    floorLaw_add_int, show ((2 ^ d : ℕ) : ℝ) * (2 ^ p * √γ) = 2 ^ (p + d) * √γ by push_cast; ring]
  simp only [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  simp only [Function.comp]
  rw [Int.emod_def, show y + (z - (2 ^ (p + d) : ℕ) * (z / (2 ^ (p + d) : ℕ))) =
    z + y + (2 ^ d : ℕ) * -((2 ^ p : ℕ) * (z / (2 ^ (p + d) : ℕ))) by push_cast; ring,
      Int.add_mul_ediv_left _ _ (by positivity)]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, neg_zero,
    add_zero]

/-- Samples with the noise `γ` added have essentially the distribution `A_(s,Ψ_√(β²+γ))`. -/
theorem tv_addNoise_le [NeZero q] (h : p ≤ P) {γ : ℚ} (hγ : 0 < γ) (β : ℝ) (s : Secret n q) :
    ((sample P β s).bind (addNoise p γ)).totalVariation (sample p √(β ^ 2 + γ) s) ≤ 1 / (2 ^ P * √γ) := by
  rw [sample_eq, sample_eq, PMF.bind_bind]
  refine PMF.tv_bind_le_of_forall fun a _ => ?_
  have e : (2 : ℝ) ^ P = (2 ^ (P - p) : ℕ) * 2 ^ p := by push_cast; rw [← pow_add, Nat.sub_add_cancel h]
  have := tv_floorLaw_add_le (t := 2 ^ P * √γ) (by positivity) (2 ^ P * β) (2 ^ P * ((a ⬝ᵥ s).val / q)) 0
  rw [add_zero, mul_pow, mul_pow, ← mul_add, sq_sqrt (by positivity), sqrt_mul (by positivity),
    sqrt_sq (by positivity)] at this
  rw [← floorLaw_map_ediv (N := 2 ^ (P - p)) (by positivity) (2 ^ p * _), ← mul_assoc, ← mul_assoc, ← e, PMF.map_comp,
    PMF.bind_map]
  simp only [Function.comp_def, addNoise_eq h]
  rw [← PMF.map_bind]
  exact (PMF.tv_map_le ..).trans this

section
variable [NeZero q] {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF (Option (Secret n q))} {β : ℝ} {s : Secret n q}

/-- A candidate is checked. -/
private noncomputable def check (k : ℕ) (μ : PMF (Sample n q P)) : Option (Secret n q) → PMF (Option (Secret n q))
  | none => .pure none
  | some s' => ((verifyText k s').party.call fun _ => μ).map fun b => if b then some s' else none

omit [NeZero q] in
private theorem call_checked (μ : PMF (Sample n q P)) (line l) :
    (checkedText line k l).party.call (both (S := lweSig n m q p) (S' := sampleSig n q P) W fun _ => μ) =
      (W (pack m l)).bind (check k μ) := by
  simp only [party_checkedText, call_bind, call_query]
  refine congrArg _ (funext ?_)
  rintro (_ | s')
  · rfl
  · simp only [call_bind, call_subst]
    exact congrArg (fun K => (call K _).bind _) (funext fun _ => call_query ..)

variable (h0 : 0 ≤ β) (h1 : β ≤ 1) (hP : 10 ≤ P) (ν : PMF (List (Sample n q p))) {line : List ℕ}
include h0 h1 hP

/-- A wrong answer is rarely kept, whatever the law `ν` of the samples that `W` is given. -/
theorem pr_checked_wrong : (ν.bind fun l => (checkedText line k l).party.call
    (both (S := lweSig n m q p) (S' := sampleSig n q P) W fun _ => sample P β s)).prob {none, some s}ᶜ ≤
      exp (-k / 20000) := by
  simp only [call_checked]
  refine PMF.pr_bind_le_of_forall fun _ _ => PMF.pr_bind_le_of_forall ?_
  rintro (_ | s') -
  · simpa [check, PMF.pr_pure] using (exp_pos _).le
  · exact (PMF.pr_map ..).trans_le ((PMF.pr_mono _ (by rintro (_ | _) <;> simp [eq_comm])).trans
      (verify_spec h0 h1 hP s s'))

/-- The right answer is dropped with small probability. -/
theorem pr_checked_none : (ν.bind fun l => (checkedText line k l).party.call
    (both (S := lweSig n m q p) (S' := sampleSig n q P) W fun _ => sample P β s)).prob {none} ≤
      1 - ((ν.map (pack m)).bind W).prob {some s} + exp (-k / 20000) := by
  simp only [call_checked]
  rw [← PMF.bind_bind, PMF.bind_map]
  refine PMF.pr_bind_le_add (PMF.pr_compl _ {some s}).le (by positivity) fun o _ right => ?_
  obtain rfl : o = some s := not_not.1 right
  exact (PMF.pr_map ..).trans_le ((PMF.pr_mono _ (by rintro (_ | _) <;> simp)).trans (verify_spec h0 h1 hP s s))

omit h0 h1 hP

/-- The digits are finer than the added noise. -/
private theorem le_two_pow_mul_sqrt {α : ℚ} (h0 : 0 < α) (hP : digits m p α ≤ P) {γ : ℝ} (hγ : α / (m + 12) ≤ √γ) :
    1024 * (m + 12) ≤ 2 ^ P * √γ := by
  have num_pos : (1 : ℝ) ≤ α.den * α := by
    rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num]
    exact_mod_cast Rat.num_pos.2 h0
  have grid_le : (1024 * (m + 12) ^ 2 * α.den : ℝ) ≤ 2 ^ P := by
    have : 2 * (m + 12).size + α.den.size + 10 ≤ P := le_trans (by simp [digits, add_assoc]) hP
    logs
  calc (1024 * (m + 12) : ℝ) ≤ 1024 * (m + 12) * (α.den * α) := le_mul_of_one_le_right (by positivity) num_pos
    _ = 1024 * (m + 12) ^ 2 * α.den * (α / (m + 12)) := by field_simp
    _ ≤ 2 ^ P * √γ := by gcongr

/-- For a suitable `γ ∈ Z`, the solver finds the secret. -/
private theorem exists_noise {α : ℚ} (h0 : 0 < α) (hP : digits m p α ≤ P) (hW : Solves (m := m) (p := p) α W)
    (hβ : 0 < β) (le : β ≤ α) : ∃ j ≤ grid m, 9 / 16 ≤
      (((((sample P β s).bind (addNoise p ((j : ℕ) * α ^ 2 / grid m))).samples m).map (pack m)).bind W).prob
        {some s} := by
  have hα : (0 : ℝ) < α := mod_cast h0
  have hG : (grid m : ℝ) = (m + 12) ^ 2 := by simp [grid]
  have hG0 : (0 : ℝ) < grid m := by rw [hG]; positivity
  have step : (grid m : ℝ) * (α ^ 2 / grid m) = α ^ 2 := by field_simp
  have step_pos : (0 : ℝ) < α ^ 2 / grid m := by positivity
  obtain ⟨j, -, below, above⟩ := exists_mul_le_lt (y := α ^ 2 - β ^ 2) (N := grid m) step_pos
    (sub_nonneg.2 (by gcongr)) (by linarith [pow_pos hβ 2])
  refine ⟨j + 1, Nat.cast_lt.1 (lt_of_mul_lt_mul_right (by linarith [pow_pos hβ 2]) step_pos.le), ?_⟩
  rw [← mul_div_assoc] at above below
  set γ : ℚ := (j + 1 : ℕ) * α ^ 2 / grid m
  have hγ : (γ : ℝ) = (j + 1) * α ^ 2 / grid m := by simp [γ]
  have rate_ge : α ≤ √(β ^ 2 + γ) := le_sqrt_of_sq_le (by linarith)
  have rate_near : √(β ^ 2 + γ) / α - 1 ≤ 1 / grid m := by
    rw [sub_le_iff_le_add, div_le_iff₀ hα, sqrt_le_left (by positivity), hγ, add_mul, add_div]
    have square : (0 : ℝ) ≤ (1 / grid m) ^ 2 * α ^ 2 := by positivity
    have linear : (0 : ℝ) ≤ 1 / grid m * α ^ 2 := by positivity
    linear_combination below + linear + square
  have twice : √(β ^ 2 + γ) ≤ 2 * α := by
    have : (1 : ℝ) / grid m ≤ 1 := by rw [div_le_one hG0, hG]; nlinarith [m.cast_nonneg (α := ℝ)]
    rw [← div_le_iff₀ hα]
    linarith
  have fine : 1024 * (m + 12) ≤ 2 ^ P * √γ := le_two_pow_mul_sqrt h0 hP (le_sqrt_of_sq_le (by
    rw [hγ, div_pow, hG]; gcongr; nlinarith [sq_nonneg (α : ℝ), j.cast_nonneg (α := ℝ)]))
  have one : ((sample P β s).bind (addNoise p γ)).totalVariation (sample p α s) ≤
      1 / (1024 * (m + 12)) + 9 / 2 * (1 / grid m) :=
    (PMF.tv_triangle ..).trans (add_le_add ((tv_addNoise_le (le_trans (by unfold digits; omega) hP) (by
      rw [← Rat.cast_pos (K := ℝ), hγ]; positivity) β s).trans (by gcongr))
      ((PMF.tv_comm ..).trans_le ((tv_sample_le hα rate_ge twice s).trans (by gcongr))))
  have small : (m : ℝ) * (1 / (1024 * (m + 12)) + 9 / 2 * (1 / grid m)) ≤ 5 / 48 := by
    rw [hG]
    field_simp
    nlinarith [sq_nonneg ((m : ℝ) - 12), m.cast_nonneg (α := ℝ)]
  have all := (PMF.tv_bind_left _ _ W).trans
    ((PMF.tv_map_le _ _ (pack m)).trans ((PMF.tv_samples_le one m).trans small))
  rw [pack_samples] at all
  linarith [hW s, (abs_le.1 ((PMF.abs_pr_sub_le_tv _ _ {some s}).trans all)).1]

end

theorem le_rateCalls (hκ : 0 < κ) : 144 ≤ rateCalls m κ :=
  (Nat.pow_le_pow_left (Nat.le_add_left 12 m) 2).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hκ))

/-- Reg09 Lemma 3.7 -/
theorem anyRate_spec [NeZero q] {α : ℚ} (h0 : 0 < α) (h1 : α ≤ 1) (hP : digits m p α ≤ P) {W}
    (hW : Solves (m := m) (p := p) α W) {β : ℝ} (hβ : 0 < β) (le : β ≤ α) (s : Secret n q) :
    ((anyRateText k κ α).party.call (both (S := lweSig n m q p) (S' := sampleSig n q P) W fun _ => sample P β s)).prob
      {some s}ᶜ ≤ rateErr m k κ := by
  rcases lt_or_ge (1 / 16) (exp (-k / 20000)) with hk | hk
  · refine (PMF.pr_le_one ..).trans ?_
    obtain rfl | hκ := κ.eq_zero_or_pos
    · simp [rateErr, rateCalls]
    exact le_add_of_le_of_nonneg (by logs [le_rateCalls (m := m) hκ]) (by positivity)
  have hβ1 : β ≤ 1 := le.trans (mod_cast h1)
  have h10 : 10 ≤ P := le_trans (by unfold digits; omega) hP
  obtain ⟨j, hj, good⟩ := exists_noise (s := s) h0 hP hW hβ le
  refine (PMF.pr_mono _ (B := {none, some s}ᶜ ∪ {none}) (by rintro (_ | _) <;> simp)).trans
    ((PMF.pr_union_le ..).trans ?_)
  rw [rateErr, party_anyRateText, rateCalls]
  refine add_le_add (pr_iter_le_of_attempts ?_ (by simp) (fun t => ?_) _)
    (pr_iter_none_le (t₀ := j * κ) ?_ (fun i hi => ?_) ?_)
  · intros; rfl
  · simpa [attemptText] using pr_checked_wrong hβ.le hβ1 h10 _
  · intros; rfl
  · rw [← show (j * κ + i) / κ = j from Nat.div_eq_of_lt_le (by omega) (by rw [add_one_mul]; omega)] at good
    simp only [attemptText, bind_eq, party_bind, party_times, party_put, party_sample, call_bind, call_times,
      call_query, call_lift]
    exact (pr_checked_none hβ.le hβ1 h10 _).trans ((add_le_add (sub_le_sub_left good 1) hk).trans (by norm_num))
  · exact (add_one_mul j κ).ge.trans (by gcongr)

end QL.Reg09

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.MP12Search
public import QL.Cited.Reg09.Classical.Variants
import QL.Cited.Reg09.Eff.LWE
import QL.Text.Party.Laws
import QL.Prob.Tail.Fractions
import QL.Run.Party.Texts.Lines
import QL.Crypto.Lwe.Gadget
import QL.Prob.Test.Planted
import QL.Gauss.Int.Floor
import QL.Lattice.Lwe.Basic
public import QL.Crypto.Lwe.Norm

/-! # MP12, Theorem 3.1: from decision to search for the modulus `q = 2^e`

The errors, in units of `2^(-p)`, have the law `χ`. The distribution `A^j` of the proof is `row (level χ (e - j))`. -/

public section

namespace QL.MP12

open Common Cryptography Process Reg09 Matrix Real
open PRS17 (distSig)

variable {n m q p P e N κ M a : ℕ} {S : Interface} {t t' : Text S Bool} {K : ∀ y, PMF (S.Answer y)}

/-! ## Measuring the behavior of the oracle -/

/-- By the Chernoff bound, the estimate is within `1/(8 N)`, except with small probability. -/
private theorem pr_measure_far (hN : 0 < N) : ((measure N κ t).party.call K).prob
    {x | ¬|x - acceptProbability (t.party.call K)| < 1 / (8 * N)} ≤ 2 * exp (-κ) := by
  have exponent : -2 * (1 / (8 * N : ℝ)) ^ 2 * (32 * N ^ 2 * κ : ℕ) = -κ := by
    push_cast
    field
  have far := (t.party.call K).pr_samples_fraction_far (t := 1 / (8 * N)) (32 * N ^ 2 * κ) (by positivity)
  simp only [measure, party_bind, party_step, Process.estimate, party_times, call_bind, call_times, call_ret,
    party_ret, PMF.bind_bind, PMF.pure_bind]
  rw [exponent] at far
  refine (PMF.pr_map ..).trans_le (le_trans (PMF.pr_mono _ fun l wrong => ?_) far)
  simpa [acceptProbability] using wrong

section
variable {x y : ℚ} {u v : ℝ} (hx : |x - u| < 1 / (8 * N)) (hy : |y - v| < 1 / (8 * N))
include hx hy

/-- Estimates of numbers that differ by `1/N` are apart. -/
private theorem apart_of_far (far : 1 / N ≤ |u - v|) : apart N x y := by
  have triangle : |u - v| ≤ |x - u| + |(x : ℝ) - y| + |y - v| :=
    calc |u - v| ≤ |u - x| + |x - v| := abs_sub_le ..
      _ ≤ |x - u| + (|(x : ℝ) - y| + |y - v|) := add_le_add (abs_sub_comm ..).le (abs_sub_le ..)
      _ = _ := (add_assoc ..).symm
  have margin : (1 / (2 * N) : ℝ) < |(x : ℝ) - y| := by
    linarith [show (1 / N : ℝ) = 8 * (1 / (8 * N)) by ring, show (1 / (2 * N) : ℝ) = 4 * (1 / (8 * N)) by ring,
      abs_nonneg (x - u)]
  rw [apart, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  push_cast
  exact margin

/-- If the estimates are apart, the numbers differ by more than `1/(4 N)`. -/
private theorem far_of_apart (h : apart N x y) : 1 / (4 * N) < |u - v| := by
  have triangle : |(x : ℝ) - y| ≤ |x - u| + |u - v| + |y - v| :=
    calc |(x : ℝ) - y| ≤ |x - u| + |u - y| := abs_sub_le ..
      _ ≤ |x - u| + (|u - v| + |y - v|) := by grw [abs_sub_le u v, abs_sub_comm v]
      _ = _ := (add_assoc ..).symm
  rw [apart, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)] at h
  push_cast at h
  linarith [show (1 / (4 * N) : ℝ) = 2 * (1 / (8 * N)) by ring, show (1 / (2 * N) : ℝ) = 4 * (1 / (8 * N)) by ring]

end

/-- The behavior of `t` and of `t'` is compared. -/
private abbrev compared (N κ : ℕ) (t t' : Text S Bool) : Process S Bool :=
  (measure N κ t).party.bind fun x => (measure N κ t').party.bind fun y => ret (apart N x y)

private theorem pr_compared_le (hN : 0 < N) {b : Bool}
    (h : ∀ x y : ℚ, |x - acceptProbability (t.party.call K)| < 1 / (8 * N) →
      |y - acceptProbability (t'.party.call K)| < 1 / (8 * N) → apart N x y ≠ b) :
    ((compared N κ t t').call K).prob {b} ≤ 4 * exp (-κ) := by
  rw [call_bind, show 4 * exp (-κ) = 2 * exp (-κ) + 2 * exp (-κ) by ring]
  refine PMF.pr_bind_le_add (pr_measure_far hN) (by positivity) fun x _ hx => ?_
  simp only [call_bind, call_ret]
  exact (PMF.pr_map ..).trans_le ((PMF.pr_mono _ fun y verdict hy => h x y (not_not.1 hx) hy verdict).trans
    (pr_measure_far hN))

private theorem costs_measure {price : S.Query → ℕ} {c : ℕ} (h : t.party.Costs price c) :
    (measure N κ t).party.Costs price (32 * N ^ 2 * κ * c) := by
  have runs := (h.times (32 * N ^ 2 * κ)).bind (n := 0) fun l _ => .ret (a := (l.count true / (32 * N ^ 2 * κ) : ℚ))
  simpa [measure, Process.estimate] using runs

/-! ## The hybrid distributions -/

section
variable [NeZero q] [dvd : Fact (q ∣ 2 ^ p)] {χ : PMF (ZMod (2 ^ p))} {c d : ZMod q}

omit [NeZero q] in
private theorem frac_natCast (k : ℕ) : frac p (k : ZMod q) = (k * (2 ^ p / q) : ℕ) := by
  rw [frac, ZMod.val_natCast, ← Nat.mul_mod_mul_right, Nat.mul_div_cancel' dvd.out, ZMod.natCast_mod]

private theorem frac_add (x y : ZMod q) : frac p (x + y) = frac p x + frac p y := by
  conv_lhs => rw [← x.natCast_zmod_val, ← y.natCast_zmod_val, ← Nat.cast_add, frac_natCast, add_mul, Nat.cast_add]
  rfl

omit dvd in
private theorem spread_add (y x : ZMod (2 ^ p)) : spread c (y + x) = (spread c x).map (y + ·) := by
  simp only [spread, PMF.map_comp, Function.comp_def, add_assoc]

/-- A sample with the secret `s` and an error of law `χ`. -/
@[expose] noncomputable def row (χ : PMF (ZMod (2 ^ p))) (s : Secret n q) : PMF (Sample n q p) :=
  (uniformLaw (Secret n q)).bind fun a => χ.map fun y => (a, frac p (a ⬝ᵥ s) + y)

variable (q) in
/-- The errors with a uniform multiple of `2^a/q`. -/
@[expose] noncomputable def level (χ : PMF (ZMod (2 ^ p))) (a : ℕ) : PMF (ZMod (2 ^ p)) :=
  χ.bind (spread (2 ^ a : ZMod q))

theorem sample_eq_row (α : ℝ) (s : Secret n q) :
    Reg09.sample p α s = row ((floorLaw (2 ^ p * α) 0).map (↑)) s := by
  rw [sample_eq, row]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  have center : (2 ^ p * ((a ⬝ᵥ s).val / q) : ℝ) = 0 + (((a ⬝ᵥ s).val * (2 ^ p / q) : ℕ) : ℤ) := by
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_div_charZero dvd.out]
    push_cast
    ring
  rw [center, floorLaw_add_int, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => by
    simp only [Function.comp_apply, frac, Int.cast_add, Int.cast_natCast, add_comm])

private theorem map_shift (s t : Secret n q) : (row χ s).map (shift t) = row χ (s + t) := by
  simp only [row, shift, PMF.map_bind, PMF.map_comp, Function.comp_def, dotProduct_add, frac_add, add_right_comm]

omit dvd in
private theorem bind_blur (s : Secret n q) : (row χ s).bind (blur c) = row (χ.bind (spread c)) s := by
  simp only [row, blur, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, spread_add, PMF.map_comp]

omit dvd in
private theorem spread_comm (x : ZMod (2 ^ p)) : (spread c x).bind (spread d) = (spread d x).bind (spread c) := by
  simp only [spread, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  simp only [add_right_comm]

private theorem spread_add_mul (x : ZMod (2 ^ p)) (k : ZMod q) : spread c (x + frac p (k * c)) = spread c x := by
  conv_rhs => rw [spread, ← PMF.map_add_left_uniform k, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun _ => by simp only [Function.comp, add_mul, frac_add, add_assoc])

private theorem spread_of_dvd (h : c ∣ d) (x : ZMod (2 ^ p)) : (spread d x).bind (spread c) = spread c x := by
  obtain ⟨k, rfl⟩ := h
  have absorb (r : ZMod q) : spread c (x + frac p (r * (c * k))) = spread c x := by
    rw [mul_comm c, ← mul_assoc, spread_add_mul]
  simp only [spread.eq_1 (c * k), PMF.bind_map, Function.comp_def, absorb, PMF.bind_const]

omit dvd in
private theorem spread_unit {u : ZMod q} (hu : IsUnit u) : spread (p := p) (c * u) = spread c := funext fun x => by
  conv_rhs => rw [spread, ← PMF.map_uniform_equiv hu.unit.mulRight, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun _ => by simp [mul_assoc, mul_comm c])

private theorem level_spread_of_dvd (h : 2 ^ a ∣ d) : (level q χ a).bind (spread d) = level q χ a := by
  simp only [level, PMF.bind_bind, spread_comm (d := d), spread_of_dvd h]

private theorem level_succ_spread : (level q χ (a + 1)).bind (spread (2 ^ a : ZMod q)) = level q χ a := by
  simp only [level, PMF.bind_bind, spread_of_dvd (pow_dvd_pow (2 : ZMod q) a.le_succ)]

omit dvd in
private theorem uniformLaw_bind_spread : (uniformLaw (ZMod (2 ^ p))).bind (spread c) = uniformLaw _ := by
  simp only [funext (spread.eq_1 c), ← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  exact (congrArg _ (funext fun r => PMF.map_add_right_uniform _)).trans (PMF.bind_const ..)

private theorem tv_level_le :
    (level q χ a).totalVariation (uniformLaw _) ≤ (level q χ (a + 1)).totalVariation (uniformLaw _) := by
  conv_lhs => rw [← level_succ_spread, ← uniformLaw_bind_spread (c := (2 ^ a : ZMod q))]
  exact PMF.tv_bind_left ..

/-- Errors that are close to uniform modulo `2^a/q` become close to uniform at the level `a`. -/
theorem tv_level_le_mod {B : ℕ} [NeZero B] (hB : B = 2 ^ a * (2 ^ p / q)) (h : B ∣ 2 ^ p) (ψ : PMF ℤ) :
    (level q (ψ.map ((↑) : ℤ → ZMod (2 ^ p))) a).totalVariation (uniformLaw _) ≤
      (ψ.map ((↑) : ℤ → ZMod B)).totalVariation (uniformLaw _) := by
  have residue (x : ZMod (2 ^ p)) :
      spread (2 ^ a : ZMod q) x = spread (2 ^ a : ZMod q) ((ZMod.castHom h (ZMod B) x).val : ZMod (2 ^ p)) := by
    have split : x = ((x.val % B : ℕ) : ZMod (2 ^ p)) + frac p ((x.val / B : ℕ) * 2 ^ a : ZMod q) := by
      rw [show ((x.val / B : ℕ) * 2 ^ a : ZMod q) = (x.val / B * 2 ^ a : ℕ) by simp, frac_natCast, mul_assoc, ← hB,
        ← Nat.cast_add, Nat.mod_add_div', x.natCast_zmod_val]
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    exact (congrArg _ split).trans (spread_add_mul ..)
  have through (μ : PMF (ZMod (2 ^ p))) : μ.bind (spread (2 ^ a : ZMod q)) =
      (μ.map (ZMod.castHom h (ZMod B))).bind fun w => spread (2 ^ a : ZMod q) (w.val : ZMod (2 ^ p)) := by
    rw [PMF.bind_map]
    exact congrArg _ (funext residue)
  have uniform : (uniformLaw (ZMod (2 ^ p))).map (ZMod.castHom h (ZMod B)) = uniformLaw _ :=
    PMF.map_uniform_of_surjective (ZMod.castHom h (ZMod B)).toAddMonoidHom (ZMod.castHom_surjective h)
  conv_lhs => rw [level, ← uniformLaw_bind_spread (c := (2 ^ a : ZMod q)), through, through, uniform, PMF.map_comp]
  refine (PMF.tv_bind_left ..).trans_eq ?_
  simp only [Function.comp_def, map_intCast]

/-- The transformation (3.1) adds a uniform multiple of `c (s_i - v)/q` to the error, after the shift by `v`. -/
private theorem bind_twist (i : Fin n) (v : ZMod q) (s : Secret n q) :
    (row χ s).bind (twist i c v) = row (χ.bind (spread (c * (s i - v)))) (s - Pi.single i v) := by
  let s' := s - Pi.single i v
  have swap : (row χ s).bind (twist i c v) = (uniformLaw (ZMod q)).bind fun r =>
      ((row χ s).map (shift (-Pi.single i v))).map fun x => (x.1 - Pi.single i (r * c), x.2) := by
    simp only [PMF.map_comp]
    exact PMF.bind_comm ..
  have moved (r : ZMod q) : ((row χ s').map fun x => (x.1 - Pi.single i (r * c), x.2)) =
      (uniformLaw (Secret n q)).bind fun a =>
        χ.map fun y => (a, frac p (a ⬝ᵥ s') + (y + frac p (r * (c * (s i - v))))) := by
    conv_lhs => rw [row, ← PMF.map_add_right_uniform (Pi.single i (r * c))]
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun y => Prod.ext (by simp) ?_))
    have entry : s' i = s i - v := by simp [s']
    simp only [add_dotProduct, single_dotProduct, entry, frac_add, mul_assoc, add_assoc, add_comm y]
  rw [swap, map_shift, ← sub_eq_add_neg]
  simp only [s'] at moved
  simp only [moved]
  same_draws [row, spread]

/-! ## A level at which the oracle has an advantage -/

variable {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool}

variable (n m q) in
/-- `m` samples for a random secret. -/
@[expose] noncomputable def random (χ : PMF (ZMod (2 ^ p))) : PMF (Samples (ZMod q) (ZMod (2 ^ p)) m n) :=
  (uniformLaw (Secret n q)).bind fun s => ((row χ s).samples m).map (pack m)

variable (χ W) in
/-- The advantage between the levels `a + 1` and `a`, for a random secret. -/
@[expose] noncomputable def gap (a : ℕ) : ℝ :=
  testAdvantage W (random n m q (level q χ (a + 1))) (random n m q (level q χ a))

/-- The oracle `K`, and samples with the errors `χ` and the secret `s`. -/
noncomputable abbrev sampling (K : ∀ y, PMF (S.Answer y)) (χ : PMF (ZMod (2 ^ p))) (s : Secret n q) :=
  both (S' := sampleSig n q p) K fun _ => row χ s

private theorem call_shifted (s v : Secret n q) : (shifted v).party.call (sampling (S := distSig n m q p) W χ s) =
    (((row χ (s + v)).samples m).map (pack m)).bind W := by
  simp only [shifted, bind_eq, party_bind, party_times, party_put, party_step, ret_bind, call_bind, call_times,
    call_query, ← map_shift, PMF.bind_map]
  rw [← PMF.map_samples, PMF.bind_map]
  exact congrArg _ (funext fun _ => call_query ..)

private theorem call_onLevel (s : Secret n q) : (onLevel a).party.call (sampling (S := distSig n m q p) W χ s) =
    (random n m q (level q χ a)).bind W := by
  simp only [onLevel, party_bind, party_sample, call_bind, call_lift, party_transformed, call_through, bind_blur,
    call_shifted]
  conv_rhs => rw [random, PMF.bind_bind, ← PMF.map_add_left_uniform s, PMF.bind_map]
  rfl

private theorem findLevel_spec (hN : 0 < N) (h : ∃ a < e, 1 / N ≤ gap χ W a) (s : Secret n q) :
    ((findLevel e N κ).party.call (sampling (S := distSig n m q p) W χ s)).prob
      {a | ¬(a < e ∧ 1 / (4 * N) < gap χ W a)} ≤ (e + 1 : ℕ) * (2 * exp (-κ)) := by
  let behavior (a : ℕ) : ℝ := acceptProbability ((random n m q (level q χ a)).bind W)
  have measured := pr_mapM_le (K := sampling (S := distSig n m q p) W χ s) (l := List.range (e + 1))
    (f := fun a => (measure N κ (onLevel a)).party) (P := fun a (x : ℚ) => |x - behavior a| < 1 / (8 * N))
    fun a _ => by
      simpa only [call_onLevel (W := W) (χ := χ) s] using
        pr_measure_far (κ := κ) (t := onLevel a) (K := sampling (S := distSig n m q p) W χ s) hN
  rw [List.length_range] at measured
  simp only [findLevel, bind_eq, party_bind, party_mapM, party_step, call_bind]
  refine (PMF.pr_map ..).trans_le (le_trans (PMF.pr_mono _ ?_) measured)
  refine fun x bad all => bad ?_
  have length : x.length = e + 1 := by simpa using all.length_eq.symm
  have near (j) (hj : j ≤ e) : |x.getD j 0 - behavior j| < 1 / (8 * N) := by
    have inside : j < x.length := by omega
    simpa [inside] using (List.forall₂_iff_get.1 all).2 j (by simpa using Nat.lt_succ_of_le hj) inside
  obtain ⟨a, lt, far⟩ := h
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.1 <|
    (List.find?_isSome (p := fun a => apart N (x.getD (a + 1) 0) (x.getD a 0))).2
    ⟨a, List.mem_reverse.2 (List.mem_range.2 lt), apart_of_far (near _ lt) (near _ lt.le) far⟩
  have below : b < e := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some found))
  have verdict := List.find?_some found
  beta_reduce
  rw [found]
  exact ⟨below, far_of_apart (near _ below) (near _ below.le) verdict⟩

omit dvd in
/-- Samples with nearly uniform errors are nearly uniform. -/
private theorem tv_random_le :
    (random n m q χ).totalVariation (uniformLaw _) ≤ m * χ.totalVariation (uniformLaw _) := by
  have uniform (s : Secret n q) : ((row (uniformLaw (ZMod (2 ^ p))) s).samples m).map (pack m) = uniformLaw _ := by
    have one : row (uniformLaw (ZMod (2 ^ p))) s = uniformLaw _ := by
      rw [row, PMF.uniform_prod]
      refine congrArg _ (funext fun a => ?_)
      conv_rhs => rw [← PMF.map_add_left_uniform (frac p (a ⬝ᵥ s)), PMF.map_comp]
      rfl
    rw [samples_map_pack, one, uniformLaw_eq_map_ofRows]
    rfl
  rw [← PMF.bind_const (uniformLaw (Secret n q)) (uniformLaw _)]
  refine PMF.tv_bind_le_of_forall fun s _ => ?_
  rw [← uniform s]
  exact (PMF.tv_map_le ..).trans (PMF.tv_samples_le (PMF.tv_bind_le_of_forall fun a _ => PMF.tv_map_le ..) m)

/-- A level with an advantage has errors that are not close to uniform. -/
private theorem gap_le : gap χ W a ≤ 2 * (m * (level q χ (a + 1)).totalVariation (uniformLaw _)) :=
  calc gap χ W a ≤ (random n m q (level q χ (a + 1))).totalVariation (random n m q (level q χ a)) := adv_le_tv ..
    _ ≤ m * (level q χ (a + 1)).totalVariation (uniformLaw _) + m * (level q χ a).totalVariation (uniformLaw _) :=
        (PMF.tv_triangle ..).trans (add_le_add tv_random_le ((PMF.tv_comm ..).trans_le tv_random_le))
    _ ≤ m * (level q χ (a + 1)).totalVariation (uniformLaw _) +
      m * (level q χ (a + 1)).totalVariation (uniformLaw _) := by
      gcongr
      exact tv_level_le
    _ = _ := by ring

/-! ## Worst case, as in Reg09, Lemma 4.1 -/

omit dvd in
private theorem party_trial :
    (trial (n := n) (m := m) (q := q) (p := p) a N κ).party = (lift (uniformLaw _)).bind fun t =>
    compared N κ ((shifted t).transformed [2012, 3, 1, 6] (blur (2 ^ a))) (shifted t) := by
  simp only [trial, bind_eq, party_bind, party_sample, party_step]

omit dvd in
private theorem party_test : (test (n := n) (m := m) (q := q) (p := p) a N κ).party =
    iter (fun _ b => if b then ret true else (trial a N κ).party) false (N * κ) := by
  simp only [test, party_iter, apply_ite party, party_ret]

private theorem test_accepts (hN : 0 < N) (h : 2 / N ≤ gap χ W a) (s : Secret n q) :
    1 - worstErr N κ ≤
      acceptProbability ((test a N κ).party.call (sampling (S := distSig n m q p) W (level q χ (a + 1)) s)) := by
  let advAt (s : Secret n q) :=
    testAdvantage W (((row (level q χ (a + 1)) s).samples m).map (pack m))
      (((row (level q χ a) s).samples m).map (pack m))
  have many : 1 / N ≤ (uniformLaw (Secret n q)).prob {s | 1 / N ≤ advAt s} :=
    calc (1 / N : ℝ) = 2 / N - 1 / N := by ring
      _ ≤ (uniformLaw (Secret n q)).expectation advAt - 1 / N := by gcongr; exact h.trans (adv_bind_le_ex ..)
      _ ≤ _ := PMF.ex_sub_le_pr _ (fun _ => abs_adv_le_one ..) (by positivity)
  rw [party_test]
  refine le_acc_repeat hN ?_
  rw [party_trial, call_bind, call_lift]
  refine le_trans ?_ (PMF.le_pr_bind (S := (s + ·) ⁻¹' {s | 1 / N ≤ advAt s}) _ _ (by positivity) fun t ht =>
    sub_le_comm.1 ((PMF.pr_compl _ {true}).symm.trans_le
      (Bool.compl_singleton true ▸ pr_compared_le hN fun x y hx hy => ?_)))
  · rw [← PMF.pr_map, PMF.map_add_left_uniform]
    gcongr
  · simp only [party_transformed, call_through, bind_blur, level_succ_spread, call_shifted] at hx hy
    simpa using apart_of_far hx hy (by rwa [abs_sub_comm])

private theorem test_rejects (hN : 0 < N) (s : Secret n q) :
    acceptProbability ((test a N κ).party.call (sampling (S := distSig n m q p) W (level q χ a) s)) ≤ worstErr N κ := by
  rw [party_test]
  refine acc_repeat_le ?_
  rw [party_trial, call_bind, call_lift]
  refine PMF.pr_bind_le_of_forall fun t _ => pr_compared_le hN fun x y hx hy verdict => ?_
  simp only [party_transformed, call_through, bind_blur, level_spread_of_dvd dvd_rfl] at hx
  have same := far_of_apart hx hy verdict
  rw [sub_self, abs_zero] at same
  exact same.not_ge (by positivity)

end

/-! ## The numbers of samples -/

section
variable [NeZero q]

omit [NeZero q] in
private theorem costs_shifted (v : Secret n q) : (shifted (m := m) (p := p) v).party.Costs onRight m := by
  have once : (query (S := distSig n m q p ⊞ sampleSig n q p) (.inr ())).Costs onRight 1 := .query le_rfl
  simp only [shifted, bind_eq, party_bind, party_times, party_put, party_step, ret_bind]
  refine Costs.mono ((once.times m).bind (n := 0) fun _ _ => ?_) (fun _ => le_rfl) (by simp)
  exact .query le_rfl

private theorem party_nextBit (t : Text (S ⊞ sampleSig n q p) Bool) (i : Fin n) (k : ℕ) (v : ZMod q) :
    (nextBit t a i k v).party = ((List.range 2).mapM fun d : ℕ =>
      t.party.through (twist i (2 ^ (a - k)) (v + d * 2 ^ k))).bind fun l => ret (v + l.idxOf true * 2 ^ k) := by
  simp only [nextBit, bind_eq, party_bind, party_mapM, party_transformed, party_step]

private theorem costs_low (h : a ≤ e) : (low (n := n) (m := m) (q := q) (p := p) a N κ).party.Costs onRight
    (n * ((e + 1) * (2 * (N * κ * (64 * N ^ 2 * κ * m))))) := by
  have once : (trial (n := n) (m := m) (q := q) (p := p) a N κ).party.Costs onRight (64 * N ^ 2 * κ * m) := by
    rw [party_trial]
    exact fun v _ => Costs.mono ((costs_measure (by simpa using (costs_shifted v).through_right _)).bind fun _ _ =>
      (costs_measure (costs_shifted v)).bind (n := 0) fun _ _ => .ret) (fun _ => le_rfl) (le_of_eq (by ring))
  have tested : (test (n := n) (m := m) (q := q) (p := p) a N κ).party.Costs onRight
      (N * κ * (64 * N ^ 2 * κ * m)) := by
    rw [party_test]
    exact costs_iter fun _ _ b => by cases b; exacts [once, .ret]
  have bits (i : Fin n) : (iter (nextBit (test (m := m) (q := q) (p := p) a N κ) a i) 0 (a + 1)).party.Costs onRight
      ((e + 1) * (2 * (N * κ * (64 * N ^ 2 * κ * m)))) := by
    simp only [party_iter, party_nextBit]
    exact (costs_iter fun _ _ _ => (costs_mapM fun _ _ => tested.through_right _).bind (n := 0) fun _ _ => .ret).mono
      (fun _ => le_rfl) (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))
  rw [low, party_transformed]
  refine Costs.through_right ?_ _
  simpa using (costs_mapM (l := List.finRange n) fun i _ => bits i).bind (n := 0) fun _ _ => .ret

theorem le_of_out_findLevel
    {ans} (h : (findLevel (n := n) (m := m) (q := q) (p := p) e N κ).CanReturn (AllowedAnswers.add ans ⊤) a) :
    a ≤ e := by
  obtain ⟨l, -, last⟩ := out_bind.1 h
  obtain rfl := out_step.1 last
  cases found : List.find? _ (List.range e).reverse
  · exact e.zero_le
  · exact (List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some found))).le

theorem le_of_out_residue {ans line f r}
    (h : ((residue (n := n) (m := m) (q := q) (p := p) e N κ).transformed (V' := Sample n q P) line f).CanReturn
      (AllowedAnswers.add ans ⊤) r) : r.1 ≤ e := by
  have inside {S S' : Interface} {β : Type} {u : Process S β} {g ans b} (h : (u.subst (S' := S') g).CanReturn ans b) :
      u.CanReturn ⊤ b := by
    induction u <;> simp only [subst, out_bind, CanReturn, Pi.top_apply, Prop.top_eq_true] at * <;> grind
  rw [← out_party, party_transformed, through] at h
  obtain ⟨a, found, rest⟩ := out_bind.1 (out_party.1 (inside h))
  obtain ⟨v, -, rfl⟩ := out_bind.1 rest
  exact le_of_out_findLevel found

private theorem costs_residue :
    (residue (n := n) (m := m) (q := q) (p := p) e N κ).party.Costs onRight (lowSamples n m e N κ) := by
  have level (a : ℕ) : (onLevel (n := n) (m := m) (q := q) (p := p) a).party.Costs onRight m :=
    fun v _ => by simpa using (costs_shifted v).through_right _
  have found : (findLevel (n := n) (m := m) (q := q) (p := p) e N κ).party.Costs onRight
      ((e + 1) * (32 * N ^ 2 * κ * m)) := by
    simpa [findLevel] using (costs_mapM (l := List.range (e + 1)) fun a _ =>
      costs_measure (N := N) (κ := κ) (level a)).bind (n := 0) fun _ _ => .ret
  simp only [residue, party_bind, party_ret]
  exact found.bind fun a out => (costs_low (le_of_out_findLevel (out_party.1 out))).bind (n := 0) fun _ _ => .ret

omit [NeZero q] in
private theorem party_rest (v : Secret n q) : (rest (S := S) (P := P) M a v).party =
    (times M (query (S := S ⊞ sampleSig n q P) (.inr ()))).bind fun l =>
      let x := pack M (l.map (shift (-v)))
      ret (v + solveMod x.1 fun j => nearestMultiple q a (x.2 j)) := by
  simp only [rest, bind_eq, party_bind, party_times, party_put, party_step, ret_bind]

theorem costs_search {γ : ℚ} :
    (search (n := n) (m := m) (q := q) (p := p) (P := P) γ e N κ).party.Costs onRight (solverSamples n m e N κ) := by
  have once : (query (S := distSig n m q p ⊞ sampleSig n q P) (.inr ())).Costs onRight 1 := .query le_rfl
  rw [search, party_bind, party_transformed]
  exact (costs_residue.through_right _).bind fun r _ => by
    simpa [party_rest] using (once.times (n + κ)).bind (n := 0) fun _ _ => .ret

end

/-! ## The secret modulo `2^(a + 1)` -/

section
variable [Fact (2 ^ e ∣ 2 ^ p)] {χ : PMF (ZMod (2 ^ p))} {δ : ℝ}

omit [Fact (2 ^ e ∣ 2 ^ p)] in
private theorem even_or_unit (u : ZMod (2 ^ e)) : 2 ∣ u ∨ IsUnit u ∧ 2 ∣ u - 1 := by
  rw [← u.natCast_zmod_val]
  obtain ⟨k, h | h⟩ := u.val.even_or_odd' <;> rw [h]
  · exact .inl ⟨k, by simp⟩
  · exact .inr ⟨(ZMod.isUnit_iff_coprime ..).2 (.pow_right _ (by simp)), k, by simp⟩

section
variable {t : Text (S ⊞ sampleSig n (2 ^ e) p) Bool} {k : ℕ} {i : Fin n} {s : Secret n (2 ^ e)}
  (accepts : ∀ s : Secret n (2 ^ e), 1 - δ ≤ acceptProbability (t.party.call (sampling K (level (2 ^ e) χ (a + 1)) s)))
  (rejects : ∀ s : Secret n (2 ^ e), acceptProbability (t.party.call (sampling K (level (2 ^ e) χ a) s)) ≤ δ)

/-- After the shift by `w`, `s_i - w = 2^k u`, a uniform multiple of `2^a u/q` joins the errors. -/
private theorem call_twist {w u : ZMod (2 ^ e)} (hk : k ≤ a) (hu : s i - w = 2 ^ k * u) :
    (t.party.through (twist i (2 ^ (a - k)) w)).call (sampling K (level (2 ^ e) χ (a + 1)) s) =
      t.party.call (sampling K ((level (2 ^ e) χ (a + 1)).bind (spread (2 ^ a * u))) (s - Pi.single i w)) := by
  simp only [call_through, bind_twist, hu, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

include accepts in
/-- If the digit is `0`, the samples stay at the level `a + 1`. -/
private theorem pr_twist_even {w u : ZMod (2 ^ e)} (hk : k ≤ a) (hu : s i - w = 2 ^ k * u) (even : 2 ∣ u) :
    ((t.party.through (twist i (2 ^ (a - k)) w)).call (sampling K (level (2 ^ e) χ (a + 1)) s)).prob
      {b | ¬b = true} ≤ δ := by
  rw [call_twist hk hu, level_spread_of_dvd (pow_succ (2 : ZMod (2 ^ e)) a ▸ mul_dvd_mul_left _ even)]
  exact (PMF.pr_compl _ {true}).trans_le (sub_le_comm.1 (accepts _))

include rejects in
/-- Otherwise they come to the level `a`. -/
private theorem pr_twist_unit {w u : ZMod (2 ^ e)} (hk : k ≤ a) (hu : s i - w = 2 ^ k * u) (unit : IsUnit u) :
    ((t.party.through (twist i (2 ^ (a - k)) w)).call (sampling K (level (2 ^ e) χ (a + 1)) s)).prob
      {b | ¬b = false} ≤ δ := by
  rw [call_twist hk hu, spread_unit unit, level_succ_spread]
  exact (PMF.pr_mono _ (B := {true}) fun b => by simp).trans (rejects _)

include accepts rejects

private theorem nextBit_spec (hk : k ≤ a) {v} (hv : 2 ^ k ∣ s i - v) :
    ((nextBit t a i k v).party.call (sampling K (level (2 ^ e) χ (a + 1)) s)).prob {v | ¬2 ^ (k + 1) ∣ s i - v} ≤
      2 * δ := by
  have nonneg : 0 ≤ δ := (acc_nonneg _).trans (rejects s)
  obtain ⟨u, hu⟩ := hv
  have shifted (d : ℕ) : s i - (v + d * 2 ^ k) = 2 ^ k * (u - d) := by rw [← sub_sub, hu]; ring
  have digit {R : ℕ → Bool → Prop} {d : ℕ} (found : ∀ b b', R 0 b → R 1 b' → [b, b'].idxOf true = d)
      (right : 2 ∣ u - d) (each : ∀ d ∈ List.range 2, ((t.party.through (twist i (2 ^ (a - k)) (v + d * 2 ^ k))).call
        (sampling K (level (2 ^ e) χ (a + 1)) s)).prob {b | ¬R d b} ≤ δ) :
      ((nextBit t a i k v).party.call (sampling K (level (2 ^ e) χ (a + 1)) s)).prob {v | ¬2 ^ (k + 1) ∣ s i - v} ≤
        2 * δ := by
    have both := pr_mapM_le each
    rw [List.length_range, Nat.cast_ofNat] at both
    simp only [party_nextBit, call_bind, call_ret, call_mapM] at both ⊢
    refine (PMF.pr_map ..).trans_le (le_trans (PMF.pr_mono _ ?_) both)
    refine fun l wrong good => wrong ?_
    obtain _ | ⟨first, _ | ⟨second, ⟨⟩⟩⟩ : [0, 1].Forall₂ R l := good
    beta_reduce
    rw [found _ _ first second, shifted, pow_succ]
    exact mul_dvd_mul_left _ right
  obtain even | ⟨unit, odd⟩ := even_or_unit u
  · refine digit (R := fun d b => d = 0 → b = true) (d := 0) (by simp) (by simpa) ?_
    simpa [List.range_succ, nonneg] using pr_twist_even accepts hk hu even
  · refine digit (R := fun d b => b = decide (d = 1)) (d := 1) (by simp) (by simpa) ?_
    simpa [List.range_succ] using
      And.intro (pr_twist_unit rejects hk hu unit) (pr_twist_even accepts hk (shifted 1) (by simpa))

private theorem bits_spec {j : ℕ} (hj : j ≤ a + 1) :
    ((iter (nextBit t a i) 0 j).party.call (sampling K (level (2 ^ e) χ (a + 1)) s)).prob {v | ¬2 ^ j ∣ s i - v} ≤
      j * (2 * δ) := by
  have nonneg : 0 ≤ δ := (acc_nonneg _).trans (rejects s)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iter, party_bind, call_bind, Nat.cast_succ, add_one_mul]
    exact PMF.pr_bind_le_add (ih (by omega)) (by positivity) fun v _ hv =>
      nextBit_spec accepts rejects (by omega) (not_not.1 hv)

end

variable {W : Samples (ZMod (2 ^ e)) (ZMod (2 ^ p)) m n → PMF Bool}

private theorem low_spec (hN : 0 < N) (lt : a < e) (h : 2 / N ≤ gap χ W a) (s : Secret n (2 ^ e)) :
    ((low a N κ).party.call (sampling (S := distSig n m (2 ^ e) p) W χ s)).prob {v | ¬∀ i, 2 ^ (a + 1) ∣ s i - v i} ≤
      n * (e * (2 * worstErr N κ)) := by
  have bits := pr_mapM_le (l := List.finRange n) (P := fun i v => 2 ^ (a + 1) ∣ s i - v) fun i _ =>
    (bits_spec (i := i) (s := s) (test_accepts (κ := κ) hN h) (test_rejects hN) le_rfl).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 lt) (by unfold worstErr; positivity))
  rw [List.length_finRange] at bits
  simp only [low, party_transformed, party_bind, party_mapM, party_step, call_through, bind_blur, call_bind]
  refine (PMF.pr_map ..).trans_le (le_trans (PMF.pr_mono _ ?_) bits)
  refine fun l bad all => bad fun i => ?_
  have length : l.length = n := by simpa using all.length_eq.symm
  have inside : i.1 < l.length := i.2.trans_eq length.symm
  simpa [inside] using (List.forall₂_iff_get.1 all).2 i (by simp) inside

omit [Fact (2 ^ e ∣ 2 ^ p)] in
/-- The hybrid argument: `A^0` has the errors `χ`, and `A^e` is close to uniform. -/
private theorem exists_gap (h : (e + 1) / N ≤ testAdvantage W (random n m (2 ^ e) χ) (uniformLaw _))
    (smooth : m * (level (2 ^ e) χ 0).totalVariation (uniformLaw _) < 1 / N) : ∃ a < e, 1 / N ≤ gap χ W a := by
  have top : level (2 ^ e) χ e = χ := by
    have plain : spread (p := p) (0 : ZMod (2 ^ e)) = PMF.pure := funext fun x => by
      simp only [spread, mul_zero, frac, ZMod.val_zero, zero_mul, Nat.cast_zero, add_zero]
      exact PMF.map_const ..
    rw [level, show (2 ^ e : ZMod (2 ^ e)) = 0 from mod_cast ZMod.natCast_self (2 ^ e), plain, PMF.bind_pure]
  by_contra! small
  refine h.not_gt ?_
  calc testAdvantage W (random n m (2 ^ e) χ) (uniformLaw _)
      ≤ testAdvantage W (random n m _ (level (2 ^ e) χ 0)) (random n m _ (level (2 ^ e) χ e)) +
          testAdvantage W (random n m _ (level (2 ^ e) χ 0)) (uniformLaw _) := by
        rw [top, adv_comm W (random n m _ (level (2 ^ e) χ 0))]
        exact adv_triangle ..
    _ ≤ e * (1 / N) + m * (level (2 ^ e) χ 0).totalVariation (uniformLaw _) :=
        add_le_add (adv_hybrid_le W (H := fun j => random n m _ (level (2 ^ e) χ j)) fun a ha =>
          (adv_comm ..).trans_le (small a ha).le) ((adv_le_tv ..).trans tv_random_le)
    _ < e * (1 / N) + 1 / N := by gcongr
    _ = (e + 1) / N := by ring

/-- The probability that the level or the residue is wrong. -/
@[expose] noncomputable def residueErr (n e N κ : ℕ) : ℝ :=
  (e + 1 : ℕ) * (2 * exp (-κ)) + n * (e * (2 * worstErr (8 * N) κ))

/-- The secret modulo `2^(a + 1)`, for a level `a + 1` whose errors are not close to uniform. -/
private theorem residue_spec (hN : 0 < N) (h : ∃ a < e, 1 / N ≤ gap χ W a) (s : Secret n (2 ^ e)) :
    ((residue e N κ).party.call (sampling (S := distSig n m (2 ^ e) p) W χ s)).prob {r | ¬(r.1 < e ∧
      1 / (8 * N) < m * (level (2 ^ e) χ (r.1 + 1)).totalVariation (uniformLaw _) ∧ ∀ i, 2 ^ (r.1 + 1) ∣ s i - r.2 i)} ≤
      residueErr n e N κ := by
  have pos : (0 : ℝ) < N := mod_cast hN
  simp only [residue, party_bind, party_ret, call_bind, call_ret]
  refine PMF.pr_bind_le_add (findLevel_spec hN h s) (by unfold worstErr; positivity) fun a _ good => ?_
  obtain ⟨lt, large⟩ := not_not.1 good
  have enough : 2 / (8 * N : ℕ) ≤ gap χ W a := le_trans (by push_cast; field_simp; norm_num) large.le
  have far : 1 / (8 * N) < m * (level (2 ^ e) χ (a + 1)).totalVariation (uniformLaw _) := by
    linarith [gap_le (χ := χ) (W := W) (a := a), show (1 / (4 * N) : ℝ) = 2 * (1 / (8 * N)) by ring]
  refine (PMF.pr_map ..).trans_le (le_trans (PMF.pr_mono _ ?_) (low_spec (by omega) lt enough s))
  exact fun v wrong right => wrong ⟨lt, far, right⟩

end

/-! ## Rounding and Gaussian elimination -/

/-- An error of less than half the distance of the multiples of `2^(a+1)/q` is removed. -/
private theorem nearestMultiple_add {u : ZMod (2 ^ e)} {z : ℤ} (h : a < e) (hP : e ≤ P) (hu : 2 ^ (a + 1) ∣ u)
    (hz : -2 ^ (P + a) ≤ z * 2 ^ e ∧ z * 2 ^ e < 2 ^ (P + a)) :
    nearestMultiple (2 ^ e) a (frac P u + (z : ZMod (2 ^ P))) = u := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨c, rfl⟩ : ∃ c, e = c + (a + 1) := Nat.exists_eq_add_of_le' h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hP
  have : Fact (2 ^ (c + (a + 1)) ∣ 2 ^ (d + (c + (a + 1)))) := ⟨pow_dvd_pow 2 hP⟩
  set b := frac (d + (c + (a + 1))) (2 ^ (a + 1) * k) + (z : ZMod _) with hb
  have lifted : ((2 ^ (a + 1) * k.val * 2 ^ d + z : ℤ) : ZMod (2 ^ (d + (c + (a + 1))))) = (b.val : ℤ) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hb, show 2 ^ (a + 1) * k = (2 ^ (a + 1) * k.val : ℕ) by simp,
      frac_natCast, Nat.pow_div hP two_pos, Nat.add_sub_cancel]
    push_cast
    rfl
  obtain ⟨w, wrap⟩ := ((ZMod.intCast_eq_intCast_iff ..).1 lifted).dvd
  have scaled : (b.val * 2 ^ (c + (a + 1)) : ℤ) =
      (k.val + 2 ^ c * w) * 2 ^ (d + (c + (a + 1)) + a + 1) + z * 2 ^ (c + (a + 1)) := by
    rw [sub_eq_iff_eq_add.1 wrap]
    push_cast
    ring
  have quotient : ((b.val * 2 ^ (c + (a + 1)) + 2 ^ (d + (c + (a + 1)) + a)) / 2 ^ (d + (c + (a + 1)) + a + 1) : ℤ) =
      k.val + 2 ^ c * w := by
    rw [Int.ediv_eq_iff_of_pos (by positivity), scaled]
    constructor <;> linarith [hz.1, hz.2, pow_succ (2 : ℤ) (d + (c + (a + 1)) + a)]
  rw [nearestMultiple, ← Int.cast_natCast]
  push_cast [quotient]
  rw [mul_add, ← mul_assoc, ← pow_add, add_comm (a + 1),
    show (2 ^ (c + (a + 1)) : ZMod (2 ^ (c + (a + 1)))) = 0 from mod_cast ZMod.natCast_self _]
  simp

/-- If the kernel modulo two is trivial, so is the kernel modulo `2^e`. -/
private theorem eq_zero_of_mod_two {A : Matrix (Fin M) (Fin n) (ZMod (2 ^ e))}
    (trivial : ∀ v : Fin n → ZMod 2, A.map ZMod.cast *ᵥ v = 0 → v = 0) {x : Secret n (2 ^ e)} (hx : A *ᵥ x = 0) :
    x = 0 := by
  have divides {z : ℤ} : (z : ZMod (2 ^ e)) = 0 ↔ 2 ^ e ∣ z := mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd z _
  have lifted := Lwe.two_pow_dvd_of_mulVec (A := A.map ZMod.cast) (x := fun j => (x j).cast)
    (fun v hv => trivial v (by simpa [Lwe.matrixMod, Matrix.map_map, Function.comp_def] using hv)) e
    fun i => divides.1 (by simpa [mulVec, dotProduct] using congrFun hx i)
  exact funext fun j => by simpa using divides.2 (lifted j)

/-- A random matrix with many rows has no kernel. -/
private theorem pr_kernel_le (he : e ≠ 0) :
    (uniformLaw (Matrix (Fin M) (Fin n) (ZMod (2 ^ e)))).prob {A | ∃ x ≠ 0, A *ᵥ x = 0} ≤ 2 ^ n / 2 ^ M := by
  have union := pr_exists_mulVec_le (κ := Fin n) (0 : Fin M → ZMod 2)
  rw [← uniformLaw_map_cast (dvd_pow_self 2 he), PMF.pr_map] at union
  refine (PMF.pr_mono _ ?_).trans (union.trans_eq (by simp))
  intro A ⟨x, ne, kernel⟩
  exact by_contra fun trivial => ne (eq_zero_of_mod_two (fun v hv => by_contra fun h => trivial ⟨v, h, hv⟩) kernel)

private theorem rest_spec {ψ : PMF ℤ} (h : a < e) (hP : e ≤ P) {s v : Secret n (2 ^ e)}
    (hv : ∀ i, 2 ^ (a + 1) ∣ s i - v i) (K) :
    ((rest M a v).party.call (sampling (S := S) K (ψ.map (Int.cast : ℤ → ZMod (2 ^ P))) s)).prob {s}ᶜ ≤
      2 ^ n / 2 ^ M + M * ψ.prob {z | ¬(-2 ^ (P + a) ≤ z * 2 ^ e ∧ z * 2 ^ e < 2 ^ (P + a))} := by
  have : Fact (2 ^ e ∣ 2 ^ P) := ⟨pow_dvd_pow 2 hP⟩
  have law : (rest M a v).party.call (sampling (S := S) K (ψ.map (Int.cast : ℤ → ZMod (2 ^ P))) s) =
      (uniformLaw (Matrix (Fin M) (Fin n) (ZMod (2 ^ e)))).bind fun A => (iid ψ M).map fun z =>
        v + solveMod A fun j => nearestMultiple (2 ^ e) a (frac P ((A *ᵥ (s - v)) j) + (z j : ZMod (2 ^ P))) := by
    have shifted :
        ((row (ψ.map (Int.cast : ℤ → ZMod (2 ^ P))) s).samples M).map (fun l => pack M (l.map (shift (-v)))) =
        ((row (ψ.map Int.cast) (s - v)).samples M).map (pack M) := by
      rw [sub_eq_add_neg, ← map_shift, ← PMF.map_samples, PMF.map_comp]
      rfl
    have solved := congrArg (PMF.map fun x => v + solveMod x.1 fun j => nearestMultiple _ a (x.2 j)) shifted
    simp only [party_rest, call_bind, call_times, call_query, call_ret]
    rw [PMF.map_comp, samples_map_pack] at solved
    refine solved.trans ?_
    same_draws [row, iid, PMF.pi_bind, ← PMF.map_pi, uniformLaw_rows (ι := Fin M)]
  rw [law]
  refine PMF.pr_bind_le_add (pr_kernel_le (by omega)) (mul_nonneg M.cast_nonneg (PMF.pr_nonneg ..))
    fun A _ injective => ?_
  rw [iid, PMF.pr_map]
  refine (PMF.pr_mono _ fun z wrong => ?_).trans
    ((PMF.pr_pi_exists_le_card_mul (A := fun _ => {z | ¬(-2 ^ (P + a) ≤ z * 2 ^ e ∧ z * 2 ^ e < 2 ^ (P + a))})
      fun _ => le_rfl).trans_eq (by rw [Fintype.card_fin]))
  by_contra small
  have exact (j : Fin M) :
      nearestMultiple (2 ^ e) a (frac P ((A *ᵥ (s - v)) j) + (z j : ZMod (2 ^ P))) = (A *ᵥ (s - v)) j :=
    nearestMultiple_add h hP
      (Finset.dvd_sum (s := .univ) (f := fun i => A j i * (s - v) i) fun i _ => (hv i).mul_left _)
      (not_not.1 fun big => small ⟨j, big⟩)
  have solved : A *ᵥ solveMod A (A *ᵥ (s - v)) = A *ᵥ (s - v) := mulVec_solveMod ⟨s - v, rfl⟩
  refine wrong (eq_sub_iff_add_eq'.1 ?_)
  simp only [exact]
  exact by_contra fun ne => injective ⟨_, sub_ne_zero.2 ne, by rw [mulVec_sub, solved, sub_self]⟩

/-- MP12 Theorem 3.1 for `q = 2^e`: errors `ψ` in the samples, `χ` after the noise is added. -/
theorem search_spec [Fact (2 ^ e ∣ 2 ^ p)] {χ : PMF (ZMod (2 ^ p))} {ψ : PMF ℤ} {γ : ℚ} {ε τ : ℝ}
    {W : Samples (ZMod (2 ^ e)) (ZMod (2 ^ p)) m n → PMF Bool} (hN : 0 < N) (hP : e ≤ P) (hτ : 0 ≤ τ)
    (advantage : (e + 1) / N ≤ testAdvantage W (random n m (2 ^ e) χ) (uniformLaw _))
    (raised : ∀ s : Secret n (2 ^ e),
      ((row (ψ.map (Int.cast : ℤ → ZMod (2 ^ P))) s).bind (addNoise p γ)).totalVariation (row χ s) ≤ ε)
    (smooth : m * (level (2 ^ e) χ 0).totalVariation (uniformLaw _) < 1 / N)
    (short : ∀ a < e, 1 / (8 * N) < m * (level (2 ^ e) χ (a + 1)).totalVariation (uniformLaw _) →
      ψ.prob {z | ¬(-2 ^ (P + a) ≤ z * 2 ^ e ∧ z * 2 ^ e < 2 ^ (P + a))} ≤ τ) :
    Reg09.Finds (S := distSig n m (2 ^ e) p) (row (ψ.map (Int.cast : ℤ → ZMod (2 ^ P))))
      (residueErr n e N κ + lowSamples n m e N κ * ε + (1 / 2 ^ κ + (n + κ : ℕ) * τ)) (search γ e N κ).party W := by
  intro s
  have found := residue_spec (κ := κ) hN (exists_gap advantage smooth) s
  have noisy := (tv_call_both_le (costs_residue (e := e) (N := N) (κ := κ)) W _ (row χ s)).trans
    (mul_le_mul_of_nonneg_left (raised s) (Nat.cast_nonneg _))
  have rank : (2 : ℝ) ^ n / 2 ^ (n + κ) = 1 / 2 ^ κ := by rw [pow_add]; field
  rw [search, party_bind, party_transformed, call_bind, call_through]
  refine PMF.pr_bind_le_add ((PMF.pr_le_add_tv _ _ _).trans (add_le_add found noisy)) (by positivity)
    fun r _ good => ?_
  obtain ⟨lt, far, residue⟩ := not_not.1 good
  refine (rest_spec (S := distSig n m (2 ^ e) p) lt hP residue W).trans ?_
  rw [rank]
  gcongr
  exact short _ lt far

end QL.MP12

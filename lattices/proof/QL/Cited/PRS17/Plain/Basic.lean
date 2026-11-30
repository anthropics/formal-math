/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Center.Basic
public import QLStatement.Cited.Text.LWE.PRS17
public import QL.Cited.LM09.Main
public import QL.Cited.LM09.Poly
public import QL.Cited.Reg09.Classical.Decode
public import QL.Cited.Reg09.Classical.Routines
import QL.Algo.Problems.Unrolled
import QL.Run.Party.Texts.Lines
public import QLStatement.Base.Lattice.LWE
import QL.Algo.Lattice.LweDigits
import QL.Prob.Test.Planted
import QL.Algo.Lattice.Basis.Lists
import QL.Text.Party.Laws
import QL.Cited.Reg09.Classical.Conv
import QL.Algo.Field.Center.Rate
import QL.Gauss.Int.Mass
public import QL.Num.Special.Numbers

/-! # Peikert, Regev, Stephens-Davidowitz, Pseudorandomness of Ring-LWE for any ring and modulus [PRS17], Section 5:
from samples and a distinguisher to bounded distance decoding (Lemmas 5.3, 5.4) -/

public section

namespace QL.PRS17

open Common hiding query
open Cryptography Process Matrix Real Reg09 OHCP
open Euclid

variable {n m q p κ : ℕ} {B : RatMatrix n n} {r r' d ε : ℝ}

/-- The advantage of `W` for `LWE_(q,α)` is at least `1/κ`. -/
@[expose] def Distinguishes [NeZero q] (κ : ℕ) (α : ℝ) (W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool) : Prop :=
  1 / κ ≤ testAdvantage W (lweTorus n m q p α) (uniformLaw _)

/-- The algorithm of Lemma 5.3, as a party. -/
noncomputable abbrev toLWE (m q p : ℕ) [NeZero q] (B : RatMatrix n n) (w : ℚ) (x : RatVector n) :
    Process (gaussSig n) (Samples (ZMod q) (ZMod (2 ^ p)) m n) := (toLWEText m q p B (dualB B) w x).party

private theorem toLWE_eq [NeZero q] (w : ℚ) (x : RatVector n) :
    toLWE m q p B w x = (lift (uniformLaw (Secret n q))).bind fun u =>
    (times m ((query ()).bind fun a => lift (toSample B q p w (x + point (dualB B) fun i => (u i).val) a))).bind
      fun l => ret (pack m l) := by
  simp only [toLWE, toLWEText, bind_eq, party_bind, party_times, party_sample, party_step, ret_bind]
  rfl

theorem toLWE_calls [NeZero q] (w : ℚ) (x : RatVector n) : (toLWE m q p B w x).Calls m := by
  rw [toLWE_eq]
  have h (u : Secret n q) :=
    Costs.times (p := fun _ => 1) ((Costs.query (S := gaussSig n) (q := ()) le_rfl).bind fun a _ =>
    Costs.lift (n := 0) (μ := toSample B q p w (x + point (dualB B) fun i => (u i).val) a)) m
  exact ((Costs.lift (n := 0)).bind fun u _ => (h u).bind (n := 0) fun _ _ => Costs.ret).mono (fun _ => le_rfl)
    (by simp)

private theorem gap_add (D : RatMatrix n n) (x : RatVector n) (c u : Coef n) :
    gap D (x + point D u) (c + u) = gap D x c := by
  simp only [gap, point]
  congr 1
  ext i
  simp [toSpace, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- PRS17 Lemma 5.3, with samples of any width `r' ≥ r`, as in its application. -/
theorem toLWE_spec [NeZero q] (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ r) (h0 : 0 < r) (le : r ≤ r') {w : ℚ} (hd : 0 < d)
    (hw : w = (r * d / q) ^ 2) {x : RatVector n} {c : Coef n} (hx : gap (dualB B) x c ≤ d) :
    ((toLWE m q p B w x).call fun _ => Reg09.gauss B r').totalVariation
      (lweTorus n m q p √((r' * gap (dualB B) x c / q) ^ 2 + (r * d / q) ^ 2)) ≤ m * (4 * ε) := by
  have hw0 : 0 < w := by rw [← Rat.cast_pos (K := ℝ), hw]; positivity
  have hg : 0 ≤ gap (dualB B) x c := norm_nonneg _
  simp only [toLWE_eq, call_bind, call_lift, call_times, call_query (S := gaussSig n), call_ret,
    lweTorus]
  conv => enter [1, 2]; rw [← PMF.map_add_left_uniform (fun i => (c i : ZMod q)), PMF.bind_map]
  refine PMF.tv_bind_le_of_forall fun u _ => ?_
  have one_sample := tv_toSample_le_of_eta_le (P := p) h hε hε' h0 hr le hw0
    (x := x + point (dualB B) fun i => (u i).val) (c := c + fun i => ((u i).val : ℤ)) (by rw [gap_add, hw]; gcongr)
  rw [gap_add, hw] at one_sample
  rw [Function.comp, ← pack_samples]
  refine (PMF.tv_map_le ..).trans (PMF.tv_samples_le (one_sample.trans_eq' ?_) m)
  congr 2
  ext i
  simp

/-! ## The idealized oracle -/

section
variable [NeZero q] {α β g ϱ t t' : ℝ} {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool}

/-- PRS17 Lemma 2.1 and the union bound over the samples. -/
theorem tv_lweTorus_le (hα : 0 < α) (le : α ≤ β) :
    (lweTorus n m q p α).totalVariation (lweTorus n m q p β) ≤ m * (β / α - 1) :=
  PMF.tv_bind_le_of_forall fun _ _ => tv_lweTorusAt_le _ hα le

/-- PRS17 Lemma 2.6, for `ℤ`: `β ≥ η_ε(ℤ)` for `ε = exp (-β²)`. -/
private theorem smooth_int (hβ : 1 ≤ β) : intMass β⁻¹ 0 - 1 ≤ exp (-β ^ 2) := by
  have one_le : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  calc _ ≤ 2.001 * exp (-π * β ^ 2) := intMass_inv_le hβ
    _ ≤ exp (2 * β ^ 2) * exp (-π * β ^ 2) := by gcongr; linarith [add_one_le_exp (2 * β ^ 2)]
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith [pi_gt_three]

open MeasureTheory in
/-- By Lemmas 2.5, 2.6 and the union bound, samples with wide errors are close to uniform. -/
private theorem tv_lweTorus_uniformLaw_le (hβ : 1 ≤ β) :
    (lweTorus n m q p β).totalVariation (uniformLaw _) ≤ m * (exp (-β ^ 2) / 2) := by
  rw [← PMF.bind_const (uniformLaw (Fin n → ZMod q)) (uniformLaw _)]
  refine PMF.tv_bind_le_of_forall fun s _ => ?_
  rw [← PMF.tv_toMeasure, ← pi_torusSample_map_truncAll, ← pi_unifPair_map_truncAll]
  refine (Measure.tv_map_le _ _ (by fun_prop)).trans ((Measure.tv_pi_le ..).trans ?_)
  have one_sample := (tv_noisySample_unifPair_le s _).trans (tv_torusNoise_le (one_pos.trans_le hβ) (smooth_int hβ))
  simpa using mul_le_mul_of_nonneg_left one_sample m.cast_nonneg

/-- Item 2: `A_(0,t)` is within `2 m exp(-exp(t - n))` of the uniform law (`m` is the printed `ℓ`). -/
private theorem tv_rate_uniformLaw_le {x : ℝ} (lower : exp (-n / 2) ≤ g * x) (late : n / 2 ≤ t) :
    (lweTorus n m q p (rate g d (exp t * x))).totalVariation (uniformLaw _) ≤ 2 * m * exp (-exp (t - n)) := by
  have n_nonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have rate_ge : exp (t - n / 2) ≤ rate g d (exp t * x) :=
    calc _ = exp t * exp (-n / 2) := by rw [← exp_add, neg_div, sub_eq_add_neg]
      _ ≤ exp t * (g * x) := by gcongr
      _ ≤ _ := (mul_left_comm ..).trans_le (le_rate ..)
  have wide : 1 ≤ rate g d (exp t * x) := (one_le_exp (by linarith)).trans rate_ge
  have square : exp (t - n) ≤ rate g d (exp t * x) ^ 2 :=
    ((exp_le_exp.2 (by linarith)).trans rate_ge).trans (le_self_pow₀ wide two_ne_zero)
  calc _ ≤ m * (exp (-rate g d (exp t * x) ^ 2) / 2) := tv_lweTorus_uniformLaw_le wide
    _ ≤ m * (exp (-exp (t - n)) / 2) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg m.cast_nonneg (exp_pos (-exp (t - n))).le]

/-- Item 3: for `t ≤ t'`, `A_(0,t)` and `A_(0,t')` are within `10 m (exp (t' - t) - 1)`. -/
private theorem tv_rate_le (hg : 0 < g) (le : t ≤ t') :
    (lweTorus n m q p (rate g d (exp t))).totalVariation (lweTorus n m q p (rate g d (exp t'))) ≤
      10 * m * (exp (t' - t) - 1) :=
  calc _ ≤ m * (rate g d (exp t') / rate g d (exp t) - 1) := tv_lweTorus_le (rate_exp_pos hg) (rate_exp_mono hg le)
    _ ≤ m * (exp (t' - t) - 1) := by grw [rate_exp_div_le hg le]
    _ ≤ _ := by
      gcongr
      exacts [sub_nonneg.2 (one_le_exp (sub_nonneg.2 le)), by linarith [m.cast_nonneg (α := ℝ)]]

/-- The idealized oracle of Lemma 5.4 is a valid instance with Items 1 to 3 of Proposition 4.4. -/
private theorem hidden (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    (hW : 1 / κ ≤ acceptProbability ((lweTorus n m q p α).bind W) - acceptProbability ((uniformLaw _).bind W))
    (hg : 0 < g) (hα : α = √2 * (g * d)) (h1 : α ≤ 1) (hϱ : ϱ ≤ d) {c : EuclideanSpace ℝ (Fin n)} (upper : ‖c‖ ≤ ϱ)
    (lower : exp (-n / 2) ≤ g * ‖c‖) :
    Hidden κ ϱ (fun y => (lweTorus n m q p (rate g d (exp (y.2 * OHCP.Delta n κ) * ‖toSpace y.1 - c‖))).bind W)
    c
      (fun t => acceptProbability ((lweTorus n m q p (rate g d (exp t))).bind W))
      (acceptProbability ((uniformLaw _).bind W)) (log (d / ‖c‖)) := by
  have n_ge : (1 : ℝ) ≤ n := mod_cast hn
  have m_ge : (1 : ℝ) ≤ m := mod_cast hm
  have κ_ge : 100 * (n : ℝ) ^ 2 * m ≤ κ := mod_cast hκ
  have n_le : 100 * (n : ℝ) ≤ κ := mod_cast le_trans (by nlinarith [Nat.mul_le_mul hn hm]) hκ
  have m_le : 100 * (m : ℝ) ≤ κ := by nlinarith [one_le_pow₀ (n := 2) n_ge]
  refine hidden_of_rate (p := fun β => acceptProbability ((lweTorus n m q p β).bind W)) (L := 2 * m) (L' := 10 * m)
    (fun _ => PMF.pr_mem_Icc ..) (PMF.pr_mem_Icc ..) (mod_cast (by linarith : (2 : ℝ) ≤ κ)) hg hα.symm h1 hW hϱ upper
    (lower.trans' (exp_le_exp.2 (by linarith))) (by linarith) (fun t late => ?_) ⟨by positivity, by linarith⟩
    (fun _ _ le => (adv_le_tv ..).trans (tv_rate_le hg le)) fun _ _ _ => rfl
  replace late : 50 * n ≤ t := by nlinarith [log_two_gt_d9]
  have le_exp : t ≤ exp (t - n) :=
    calc t ≤ (t / 2 + 1) * (t / 2 - n + 1) := by nlinarith
      _ ≤ exp (t / 2) * exp (t / 2 - n) := by gcongr; exacts [by linarith, add_one_le_exp _, add_one_le_exp _]
      _ = _ := by rw [← exp_add]; ring_nf
  calc _ ≤ 2 * m * exp (-exp (t - n)) := (adv_le_tv ..).trans (tv_rate_uniformLaw_le lower (by linarith))
    _ ≤ _ := by gcongr

end

/-! ## Distances -/

/-- `d' = (1 - 1/(2 n)) d` -/
private theorem sqrt_radiusSq (hn : 1 ≤ n) {α : ℚ} (h0 : 0 ≤ α) (w : ℚ) :
    √(radiusSq n q α w) = (1 - 1 / (2 * n)) * (α * q / (√2 * √w)) := by
  have inv_le : 1 / (2 * n : ℝ) ≤ 1 := by num
  simp only [radiusSq]
  push_cast
  rw [sqrt_mul (by positivity), sqrt_sq (by linarith), sqrt_div (by positivity), sqrt_sq (by positivity),
    sqrt_mul zero_le_two]

/-- `(1 + 1/κ) d' ≤ d` -/
private theorem mul_sqrt_radiusSq_le (hn : 1 ≤ n) (hκ : 2 * n ≤ κ) {α : ℚ} (h0 : 0 ≤ α) (w : ℚ) :
    (1 + 1 / κ) * √(radiusSq n q α w) ≤ α * q / (√2 * √w) := by
  have inv_le : 1 / (κ : ℝ) ≤ 1 / (2 * n) := by gcongr; exact_mod_cast hκ
  have inv_nonneg : 0 ≤ 1 / (κ : ℝ) := by positivity
  rw [sqrt_radiusSq hn h0, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by nlinarith)

private theorem gap_sub (D : RatMatrix n n) (x z : RatVector n) (c : Coef n) :
    gap D (x - z) c = ‖toSpace z - (toSpace x - toSpace (point D c))‖ := by
  rw [gap, map_sub toSpace, ← norm_neg]
  congr 1
  abel

/-- Within `exp(-κ) d ≤ 2^(-n) λ₁` of a lattice point, Babai's algorithm finds this point. -/
private theorem nearest_eq_of_near {D : RatMatrix n n} (h : HasIndependentColumns D) (hn : 1 ≤ n) (hκ : n ≤ κ)
    (d_pos : 0 < d) (hd : d < successiveMinimum (latticeOf D) 1 / 2) {y : RatVector n} {c : Coef n}
    (near : gap D y c ≤ exp (-κ) * d) :
    nearest D y = c := by
  have pow_le : 2 ^ n ≤ exp κ :=
    calc _ ≤ exp 1 ^ n := by gcongr; linarith [add_one_le_exp 1]
      _ ≤ _ := by rw [← exp_nat_mul, mul_one]; gcongr
  have short : gap D y c ≤ d / 2 ^ n := near.trans (by rw [exp_neg, ← div_eq_inv_mul]; gcongr)
  have factor : √2 ^ (n + 1) ≤ 2 ^ n :=
    calc _ ≤ √2 ^ (2 * n) := pow_le_pow_right₀ (one_le_sqrt.2 one_le_two) (by omega)
      _ = _ := by rw [pow_mul, sq_sqrt zero_le_two]
  refine nearest_eq h ?_
  calc _ ≤ 2 ^ n * (d / 2 ^ n) := by gcongr; exact norm_nonneg _
    _ = d := by field
    _ < _ := by linarith

private theorem cast_normSq (D : RatMatrix n n) (x : RatVector n) (c : Coef n) :
    (P02.normSq (x - point D c) : ℝ) = gap D x c ^ 2 := by
  rw [← P02.norm_vecR_sq, gap, ← map_sub toSpace]

/-- A lattice point within `λ₁/2` is the only closest one. -/
private theorem normSq_lt {D : RatMatrix n n} (h : HasIndependentColumns D) {x : RatVector n} {c c' : Coef n}
    (lt : gap D x c < successiveMinimum (latticeOf D) 1 / 2) (ne : c' ≠ c) :
    P02.normSq (x - point D c) < P02.normSq (x - point D c') := by
  rw [← Rat.cast_lt (K := ℝ), cast_normSq, cast_normSq]
  refine pow_lt_pow_left₀ (lt_of_not_ge fun le => ne ?_) (norm_nonneg _) two_ne_zero
  have same := eq_of_norm_sub_add_lt (t := toSpace x) (point_mem D c') (point_mem D c) (by
    rw [norm_sub_rev, norm_sub_rev (toSpace (point D c))]; unfold gap at *; linarith)
  exact point_injective h (toSpace_injective same)

private theorem le_exp_neg_pi (hε : ε ≤ 1 / 24) : ε ≤ exp (-π) :=
  hε.trans (by rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) exp_pi_bounds.2.le)

/-- PRS17 Claim 2.7, for `ε ≤ 1/24 < exp(-π)`. -/
theorem one_div_lam_le_eta (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 24) :
    1 / successiveMinimum (latticeOf (dualB B)) 1 ≤ smoothingParameter ε (latticeOf B) :=
  (le_eta_of_le_exp h hn hε (le_exp_neg_pi hε')).1

/-- The second bound of [Reg09, Claim 2.13], for `ε ≤ 1/24`. -/
theorem lam_div_le_eta (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 24) :
    successiveMinimum (latticeOf B) n / n ≤ smoothingParameter ε (latticeOf B) :=
  (le_eta_of_le_exp h hn hε (le_exp_neg_pi hε')).2

/-! ## The decoder -/

/-- The distributions `D_(L,r_i)`. -/
@[expose] noncomputable def wide (κ : ℕ) (B : RatMatrix n n) (r : ℝ) (i : Fin (imax n κ + 1)) : PMF (Coef n) :=
  Reg09.gauss B (exp ((i : ℕ) * OHCP.Delta n κ) * r)

variable [NeZero q]

/-- The oracle `𝒪`, as a party. -/
noncomputable abbrev oracle (m q p κ : ℕ) [NeZero q] (α : ℚ) (B : RatMatrix n n) (x : RatVector n)
    (y : RatVector n × ℕ) :
    Process (bddSig n m q p κ) Bool := (oracleText m q p κ α B (dualB B) x y).party

private theorem oracle_eq (α : ℚ) (x : RatVector n) (y : RatVector n × ℕ) : oracle m q p κ α B x y =
    ((toLWE m q p B (α ^ 2 / 2) (x - y.1)).subst fun _ => query (S := bddSig n m q p κ) (.inr (Fin.ofNat _ y.2))).bind
      fun A => query (S := bddSig n m q p κ) (.inl A) := by
  simp only [oracle, oracleText, bind_eq, party_bind, party_answered]
  rfl

/-- The approximation `z` to the center is found, and Babai's algorithm is run on `x - z`. -/
@[expose] noncomputable def search (m q p κ : ℕ) [NeZero q] (α : ℚ) (B : RatMatrix n n) (w : ℚ) (x : RatVector n) :
    Process (bddSig n m q p κ) (Coef n) :=
  ((find n κ (radiusSq n q α w)).subst (oracle m q p κ α B x)).bind fun z => ret (nearest (dualB B) (x - z))

omit [NeZero q] in
/-- Babai's algorithm on a prepared lattice returns `nearest` (Lemma 2.12: `Reg09.nearest_eq`). -/
theorem meets_babaiOn (D : RatMatrix n n) (y : RatVector n) :
    Alg.Meets ⊤ ⊤ (babaiOn D (LM09.frameOf D) y) 0 (n + 1) (· = nearest D y) :=
  LM09.meets_planeOn.bind (c' := 0) (e' := 0) fun _ near => .step (near ▸ rfl)

/-- The decoder for the distance `d'`, as a party. -/
noncomputable abbrev bddNear (m q p κ : ℕ) [NeZero q] (α : ℚ) (B : RatMatrix n n) (w : ℚ) (x : RatVector n) :
    Process (bddSig n m q p κ) (Coef n) :=
  (bddNearText m q p κ α B (dualB B) (LM09.frameOf (dualB B)) (radiusSq n q α w) x).party

private theorem bddNear_eq (α w : ℚ) (x : RatVector n) : bddNear m q p κ α B w x =
    if P02.normSq (x - point (dualB B) (nearest (dualB B) x)) ≤ radiusSq n q α w then ret (nearest (dualB B) x)
    else search m q p κ α B w x := by
  simp only [bddNear, bddNearText, bind_eq, party_bind, party_step, ret_bind, party_ite, party_answered,
    (meets_babaiOn _ _).party_unfold, decide_eq_true_eq]
  rfl

private theorem party_bddText (h : HasIndependentColumns B) (α w : ℚ) (x : RatVector n) :
    (bddText m q p κ α B w x).party =
    (((LM09.roundsOn (dualB B) (LM09.frameOf (dualB B)) 2 x).unfold ⊤).party.subst fun y =>
      (bddNear m q p κ α B w y).bind fun c => ret (some (point (dualB B) c))).bind fun v =>
        ret (latCoef (dualB B) (v.getD 0)) := by
  simp only [bddText, bind_eq, party_bind, party_step, ret_bind, party_answered,
    (LM09.meets_prepare (isBasis_dualB h)).party_unfold]

/-- The probability of failure in Lemma 5.4. -/
@[expose] noncomputable def bddErr (n m κ : ℕ) (ε : ℝ) : ℝ := exp (-κ) + calls n κ * (m * (4 * ε))

/-- PRS17 Lemma 5.4, the number of samples. -/
theorem bdd_samples (h : HasIndependentColumns B) (α w : ℚ) (x : RatVector n) :
    (bddText m q p κ α B w x).party.Costs onRight (LM09.shiftCount n n ^ 2 * (calls n κ * m)) := by
  rw [party_bddText h]
  have per_call (x y) : (oracle m q p κ α B x y).Costs onRight (m * 1 + 0) := by
    rw [oracle_eq]
    exact .bind (calls_subst (toLWE_calls _ _) fun _ => .query le_rfl) fun _ _ => .query le_rfl
  refine .bind (n := 0) (calls_subst (calls_party LM09.unfolds_roundsOn LM09.queries_roundsOn) fun y =>
    .bind (n := 0) ?_ fun _ _ => .ret) fun _ _ => .ret
  rw [bddNear_eq]
  split
  · exact .ret
  exact .bind (n := 0) (calls_subst find_calls fun _ => (per_call _ _).mono (fun _ => le_rfl) (mul_one m).le)
    fun _ _ => .ret

/-- The search has the same law for the distinguisher whose answers are negated. -/
private theorem call_search_not (α w : ℚ) (x : RatVector n) (W) (μ) :
    (search m q p κ α B w x).call (both (S := distSig n m q p) (S' := wideSig n κ) (fun A => (W A).map not) μ) =
      (search m q p κ α B w x).call (both (S := distSig n m q p) (S' := wideSig n κ) W μ) := by
  have negated (y) : (oracle m q p κ α B x y).call
      (both (S := distSig n m q p) (S' := wideSig n κ) (fun A => (W A).map not) μ) =
        ((oracle m q p κ α B x y).call (both (S := distSig n m q p) (S' := wideSig n κ) W μ)).map not := by
    same_draws [oracle_eq, call_bind, call_subst, call_query (S := bddSig n m q p κ)]
  simp only [search, call_bind, call_subst, negated, call_find_not, call_ret]

/-- By Lemma 5.3, the law of `A_(z,t)` depends nearly only on `exp(t) ‖z - x‖` if `‖z - x‖ ≤ d`. -/
private theorem tv_oracle_le {α w : ℚ} (h0 : 0 < α) (W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool)
    (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ √w)
    (hw : 0 < √w) {x z c} {i : ℕ} (hi : i ≤ imax n κ) (near : gap (dualB B) (x - z) c ≤ α * q / (√2 * √w)) :
    ((oracle m q p κ α B x (z, i)).call
      (both (S := distSig n m q p) (S' := wideSig n κ) W (wide κ B √w))).totalVariation
      ((lweTorus n m q p (rate (√w / q) (α * q / (√2 * √w))
        (exp (i * OHCP.Delta n κ) * gap (dualB B) (x - z) c))).bind W) ≤ m * (4 * ε) := by
  have samples := toLWE_spec (m := m) (p := p) (r' := exp (i * OHCP.Delta n κ) * √w) (w := α ^ 2 / 2) h hε hε' hr hw
    (le_mul_of_one_le_left hw.le (one_le_exp_mul_Delta ..)) (by positivity) (by push_cast; field_simp; simp) near
  simp only [oracle_eq, call_bind, call_subst, call_query (S := bddSig n m q p κ)]
  refine (PMF.tv_bind_left ..).trans (samples.trans_eq' ?_)
  congr 2
  · simp [both, wide, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]
  · rw [rate]
    congr 2 <;> ring

private theorem search_spec {α w : ℚ} (h0 : 0 < α) (h1 : α < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool}
    (hW : 1 / κ ≤ acceptProbability ((lweTorus n m q p α).bind W) - acceptProbability ((uniformLaw _).bind W))
    (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ √w)
    (hw : 0 < √w) (hd : α * q / (√2 * √w) < successiveMinimum (latticeOf (dualB B)) 1 / 2)
    {x c} (upper : gap (dualB B) x c ≤ √(radiusSq n q α w)) (lower : exp (-n / 2) ≤ √w / q * gap (dualB B) x c) :
    ((search m q p κ α B w x).call (both (S := distSig n m q p) (S' := wideSig n κ) W (wide κ B √w))).prob {c}ᶜ ≤
      bddErr n m κ ε := by
  have n_le : 100 * n ≤ κ := le_trans (by nlinarith [Nat.mul_le_mul hn hm]) hκ
  have confident : 20 * log (n + 1) ≤ κ := by
    linarith [log_le_sub_one_of_pos (x := n + 1) (by positivity), show 100 * (n : ℝ) ≤ κ from mod_cast n_le]
  have range := mul_sqrt_radiusSq_le (q := q) hn (by omega : 2 * n ≤ κ) h0.le w
  have radius_le : √(radiusSq n q α w) ≤ α * q / (√2 * √w) :=
    (le_mul_of_one_le_left (sqrt_nonneg _) (by simp)).trans range
  have radius_pos : 0 < radiusSq n q α w := by
    have far : 0 < gap (dualB B) x c := (mul_pos_iff_of_pos_left (by positivity)).1 ((exp_pos _).trans_le lower)
    exact_mod_cast sqrt_pos.1 (far.trans_le upper)
  have valid := hidden (g := √w / q) (d := α * q / (√2 * √w)) hn hm hκ hW (by positivity) (by field_simp)
    (mod_cast h1.le) radius_le (c := toSpace x - toSpace (point (dualB B) c)) upper lower
  have found := find_of_near (η := m * (4 * ε)) confident hn radius_pos (by positivity) valid
    (O := fun y => (oracle m q p κ α B x y).call (both (S := distSig n m q p) (S' := wideSig n κ) W (wide κ B √w)))
    fun z i hi _ near => by
      simpa only [gap_sub] using tv_oracle_le h0 W h hε hε' hr hw hi ((gap_sub _ x z c).trans_le (near.trans range))
  simp only [search, call_bind, call_subst]
  refine (PMF.pr_map _ _ _).trans_le ((PMF.pr_mono _ fun z wrong => ?_).trans found)
  refine lt_of_not_ge (α := ℝ) fun near => wrong ?_
  exact nearest_eq_of_near (κ := κ) (isBasis_dualB h) hn (by omega) (by positivity) hd
    ((gap_sub ..).trans_le (near.trans (by gcongr)))

section
variable {α w : ℚ} (h0 : 0 < α) (h1 : α < 1) (hn : 1 ≤ n) (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 24)
  (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ √w)
include hn h hε hε' hr

omit [NeZero q] in
private theorem le_mul_lam : √2 * q ≤ √w * successiveMinimum (latticeOf (dualB B)) 1 := by
  rw [← div_le_iff₀ ((isBasis_dualB h).lam_pos le_rfl hn), div_eq_mul_one_div]
  exact le_trans (by gcongr; exact one_div_lam_le_eta h hn hε hε') hr

private theorem width_pos : 0 < √w :=
  pos_of_mul_pos_left ((le_mul_lam hn h hε hε' hr).trans_lt' (by positivity)) (lam_nonneg ..)

/-- Babai misses only `‖x‖ ≥ 2^(-(n+1)/2) λ₁(L*)`; the cases are split at this bound. -/
private theorem exp_le_of_far {t : ℝ} (far : successiveMinimum (latticeOf (dualB B)) 1 ≤ √2 ^ (n + 1) * t) :
    exp (-n / 2) ≤ √w / q * t := by
  have t_nonneg : 0 ≤ t := nonneg_of_mul_nonneg_right ((lam_nonneg ..).trans far) (by positivity)
  have pow_le : √2 ^ n ≤ exp (n / 2) := by
    rw [div_eq_mul_inv, exp_nat_mul]
    gcongr
    exact (sqrt_le_left (exp_pos _).le).2 (by rw [← exp_nat_mul]; norm_num; linarith [add_one_le_exp 1])
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), div_mul_eq_mul_div, div_mul_eq_mul_div,
    one_le_div (by positivity)]
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.2 two_pos)
  calc √2 * q ≤ √w * successiveMinimum (latticeOf (dualB B)) 1 := le_mul_lam hn h hε hε' hr
    _ ≤ √w * (√2 ^ (n + 1) * t) := by gcongr
    _ = √2 * (√w * t * √2 ^ n) := by ring
    _ ≤ _ := by gcongr

include h0 h1 in
/-- `d < λ₁(L*)/2`, by Claim 2.7. -/
theorem radius_lt_half : α * q / (√2 * √w) < successiveMinimum (latticeOf (dualB B)) 1 / 2 := by
  have first := one_div_lam_le_eta h hn hε hε'
  have eta_pos := (one_div_pos.2 ((isBasis_dualB h).lam_pos le_rfl hn)).trans_le first
  exact Reg09.radius_lt h hn first (mod_cast h0) ((mul_lt_of_lt_one_left (by positivity) (mod_cast h1)).trans_le hr)

end

variable {α w : ℚ} {W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF Bool}

/-- Lemma 5.4 for `d' = (1 - 1/(2 n)) d`; for a negative advantage, negate the distinguisher. -/
private theorem bddNear_spec (h0 : 0 < α) (h1 : α < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 24)
    (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ √w) (hW : Distinguishes (m := m) (p := p) κ α W) :
    Decodes (dualB B) ((1 - 1 / (2 * n)) * (α * q / (√2 * √w))) (bddErr n m κ ε) fun x =>
      (bddNear m q p κ α B w x).call (both (S := distSig n m q p) (S' := wideSig n κ) W (wide κ B √w)) := by
  intro x c hx
  have hD := isBasis_dualB h
  have hw := width_pos hn h hε hε' hr
  have hd := radius_lt_half h0 h1 hn h hε hε' hr
  have below : (1 - 1 / (2 * n)) * (α * q / (√2 * √w)) < successiveMinimum (latticeOf (dualB B)) 1 / 2 :=
    (mul_le_of_le_one_left (by positivity) (by simp)).trans_lt hd
  rw [← sqrt_radiusSq hn h0.le] at hx below
  have test (c) : P02.normSq (x - point (dualB B) c) ≤ radiusSq n q α w ↔ gap (dualB B) x c ≤ √(radiusSq n q α w) := by
    rw [← Rat.cast_le (K := ℝ), cast_normSq]
    exact (le_sqrt (norm_nonneg _) (by have := sqrt_pos.1 hw; unfold radiusSq; push_cast; positivity)).symm
  simp only [bddNear_eq, test]
  split_ifs with found
  · have same : nearest (dualB B) x = c := by_contra fun ne =>
      (normSq_lt hD (hx.trans_lt below) ne).asymm (normSq_lt hD (found.trans_lt below) (Ne.symm ne))
    simp only [call_ret, same, PMF.pr_pure, Set.mem_compl_singleton_iff, ne_eq, not_true, ite_false, bddErr]
    positivity
  have far : successiveMinimum (latticeOf (dualB B)) 1 ≤ √2 ^ (n + 1) * gap (dualB B) x c :=
    not_lt.1 fun near => found (nearest_eq hD near ▸ hx)
  have lower := exp_le_of_far hn h hε hε' hr far
  rcases le_abs.1 hW with positive | negative
  · exact search_spec h0 h1 hn hm hκ positive h hε (by linarith) hr hw hd hx lower
  rw [← call_search_not]
  refine search_spec h0 h1 hn hm hκ ?_ h hε (by linarith) hr hw hd hx lower
  simp only [← PMF.map_bind, acc_not]
  linarith

omit [NeZero q] in
/-- [LM09] Corollary 2 in Lemma 5.4: for `d < λ₁/2`, two rounds gain the factor `1 - 1/(2 n)`. -/
private theorem decodes_rounds {D : RatMatrix n n} {δ : ℝ} {C : RatVector n → PMF (Coef n)}
    (h : HasIndependentColumns D) (hn : 1 ≤ n) (hd : d < successiveMinimum (latticeOf D) 1 / 2)
    (hC : Decodes D ((1 - 1 / (2 * n)) * d) δ C) :
    Decodes D d δ fun x =>
      (((LM09.roundsOn D (LM09.frameOf D) 2 x).unfold ⊤).party.call fun y => (C y).map fun c => some (point D c)).map
        fun v => latCoef D (v.getD 0) := fun x c le => by
  have gap_eq (y c) : gap D y c = ‖toSpace (point D c) - toSpace y‖ := norm_sub_rev ..
  have one_le : (1 : ℝ) ≤ n := mod_cast hn
  have factor : 0 ≤ 1 - 1 / (2 * n : ℝ) := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  have hδ : 0 ≤ δ := (PMF.pr_nonneg ..).trans (hC (point D c) c
    (by simpa [gap] using mul_nonneg factor ((norm_nonneg _).trans le)))
  have call y (near : (LM09.decodeOn D (√(1 - 1 / (2 * n)) ^ 2 * d)).IsInstance y) :
      ((C y).map fun c => some (point D c)).prob {o | ¬∃ v ∈ o, (CVP n 1).IsSolution (D, y) v} ≤ δ := by
    obtain ⟨v, hv, closest⟩ := exists_closest_pt D (toSpace y)
    obtain ⟨c', rfl⟩ : ∃ c', point D c' = v := ⟨_, point_latCoef h hv⟩
    refine (PMF.pr_map ..).trans_le
      (le_trans ?_ (hC y c' ((gap_eq y c').trans_le (closest.trans_le (sq_sqrt factor ▸ near)))))
    refine PMF.pr_mono _ fun a wrong (e : a = c') => wrong ?_
    exact ⟨_, e ▸ rfl, hv, closest.trans_le (one_mul _).ge⟩
  have within : (LM09.decodeOn D d).IsInstance x := (distanceTo_le (point_mem D c) _).trans ((gap_eq x c).ge.trans le)
  have rounds := (LM09.det_roundsOn (k := 2) h hn hd within).pr_party LM09.unfolds_roundsOn hδ call
  rw [Nat.cast_one, one_mul] at rounds
  refine (PMF.pr_map ..).trans_le (le_trans ?_ rounds)
  refine PMF.pr_mono _ fun o wrong ⟨v, hv, mem, near⟩ => wrong ?_
  have short : ‖toSpace (point D c) - toSpace x‖ < successiveMinimum (latticeOf D) 1 / 2 :=
    ((gap_eq x c).ge.trans le).trans_lt hd
  obtain rfl := toSpace_injective
    (closest_unique (point_mem D c) mem short (near.trans_eq (one_mul _)))
  show latCoef D (o.getD 0) = c
  rw [Option.mem_def.1 hv, Option.getD_some, latCoef_point h]

/-- PRS17 Lemma 5.4, for `d = α q/(√2 r)`. -/
theorem bdd_spec (h0 : 0 < α) (h1 : α < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hκ : 100 * n ^ 2 * m ≤ κ)
    (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 24)
    (hr : √2 * q * smoothingParameter ε (latticeOf B) ≤ √w) (hW : Distinguishes (m := m) (p := p) κ α W) :
    Decodes (dualB B) (α * q / (√2 * √w)) (bddErr n m κ ε) fun x =>
      (bddText m q p κ α B w x).party.call (both (S := distSig n m q p) (S' := wideSig n κ) W (wide κ B √w)) := by
  simp only [party_bddText h, call_bind, call_subst, call_ret]
  exact decodes_rounds (isBasis_dualB h) hn (radius_lt_half h0 h1 hn h hε hε' hr)
    (bddNear_spec h0 h1 hn hm hκ h hε hε' hr hW)

end QL.PRS17

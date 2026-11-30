/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Klein.Centers
import QL.Data.Real.Fun
public import QL.Data.Real.Rounding
import QL.Text.Alg.Course.Meets
import QL.Num.Logs.Basic
import QL.Prob.Pmf.Bits
import QL.Text.Alg.Loops.Reject
import QL.Gauss.Int.Law
import QL.Gauss.Int.Mass

/-! # Integers from a discrete Gaussian, by rejection sampling from an interval [GPV08, Section 4.1] -/

public section

namespace QL.Draw

open Alg Real

noncomputable instance : Reals := ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance⟩

/-- The distribution of the outcome of a repetition. -/
@[expose] noncomputable def intTryLaw [Reals] (sq c : ℚ) (lo : ℤ) (w j : ℕ) : PMF (Option ℤ) :=
  attempt ((unifApx w j).map fun u : ℕ => lo + u) fun x => bernApx (app _ (h := Reals.weight sq c x) j) j

section
variable {sq c : ℚ} {lo d : ℤ} {w j r : ℕ} {a : ℝ}

theorem dist_intTry [Reals] : (intTry sq c lo w j).Dist .fair (intTryLaw sq c lo w j) :=
  ((dist_unif _ j).map_step _).bind fun _ _ => (dist_bern _ j).map_step _

theorem dist_intFrom [Reals] : (intFrom sq c lo w j r d).Dist .fair (PMF.firstOf (intTryLaw sq c lo w j) r d) :=
  (dist_intTry.tries r).map_step _

theorem sure_intFrom [Reals] {ans} (hw : 1 ≤ w) :
    (intFrom sq c lo w j r d).Sure ans fun z => z = d ∨ z ∈ Set.Ico lo (lo + w) := by
  rintro _ ⟨_ | x, o, _, -, rfl⟩
  · exact .inl rfl
  obtain ⟨_, ⟨u, o, _, -, rfl⟩, b, -, _, -, e⟩ := out_tries o
  have := sure_unif hw u o
  cases b <;> cases e
  exact .inr (by simp; omega)

theorem weight_mem (sq c : ℚ) (x : ℤ) : weight sq c x ∈ Set.Icc 0 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by positivity))⟩

theorem real_window {n : ℕ} (hn : 1 ≤ n) (lo z : ℤ) :
    ((uniformBelow n).map fun j : ℕ => lo + j).real z = (Set.Ico lo (lo + n)).indicator (fun _ => (n : ℝ)⁻¹) z := by
  rw [← PMF.pr_singleton, PMF.pr_map]
  rcases le_or_gt lo z with h | h
  · have fiber : (fun j : ℕ => lo + j) ⁻¹' {z} = {(z - lo).toNat} := by
      ext
      simp
      omega
    rw [fiber, PMF.pr_singleton, real_uniformBelow hn, Set.indicator_apply]
    exact if_congr (by simp; omega) rfl rfl
  · have fiber : (fun j : ℕ => lo + j) ⁻¹' {z} = ∅ := by
      ext
      simp
      omega
    rw [fiber, PMF.pr_empty, Set.indicator_of_notMem (by simp; omega)]

/-- With exact draws, a repetition gives `x` with probability `a D(x)`, where `D` is `D_(ℤ, s, c)` conditioned on the
interval. -/
private theorem exact_try (hs : 0 < sq) (hw : 1 ≤ w) :
    ∃ D : PMF ℤ, D.totalVariation (integerGaussianAt √sq c) ≤ (integerGaussianAt √sq c).prob (Set.Ico lo (lo + w))ᶜ ∧
    ∀ x, ((uniformBelow w).map fun u : ℕ => lo + u).real x * weight sq c x =
      intMass √sq c * (integerGaussianAt √sq c).prob (Set.Ico lo (lo + w)) / w * D.real x := by
  have q0 : (0 : ℝ) < sq := mod_cast hs
  have mass_pos := intMass_pos (sqrt_pos.2 q0) c
  have real (x : ℤ) : (integerGaussianAt √sq c).real x = weight sq c x / intMass √sq c := by
    rw [integerGaussianAt_eq (sqrt_pos.2 q0), gaussianLaw_real (gaussSummable_int (sqrt_pos.2 q0) c), intMass,
        sq_sqrt q0.le, weight, abs_of_pos hs]
    push_cast
    rfl
  have ne : ∃ x ∈ Set.Ico lo (lo + w), x ∈ (integerGaussianAt √sq c).support :=
    ⟨lo, by simp; omega, fun e => (div_pos (exp_pos _) mass_pos).ne (by rw [← real, PMF.real, e]; rfl)⟩
  refine ⟨_, (integerGaussianAt √sq c).tv_filter ne, fun x => ?_⟩
  rw [PMF.real_filter, real_window hw, Set.indicator_apply, real]
  split_ifs
  · field_simp
  · simp

/-- The three errors: approximate draws, failure of all repetitions, integers outside the interval. -/
theorem tv_intFrom [Reals] (hs : 0 < sq) (hw : 1 ≤ w)
    (ha : a ≤ intMass √sq c * (integerGaussianAt √sq c).prob (Set.Ico lo (lo + w)) / w) :
    (PMF.firstOf (intTryLaw sq c lo w j) r d).totalVariation (integerGaussianAt √sq c) ≤
      r * (3 * 2⁻¹ ^ j) + exp (-(a * r)) + (integerGaussianAt √sq c).prob (Set.Ico lo (lo + w))ᶜ := by
  obtain ⟨D, far, key⟩ := exact_try (c := c) (lo := lo) hs hw
  have mem := accept_mem key (e := 0) (fun x => (weight_mem sq c x).1) fun x =>
    (abs_exp _).trans_le (weight_mem sq c x).2
  have draws := tv_firstOf_attempt ((PMF.tv_map_le _ _ fun u : ℕ => lo + u).trans (tv_unifApx hw j))
    (fun x => tv_bernApx (weight_mem sq c x) (app_spec _ (h := Reals.weight sq c x) j) j) r d
  have fail := (tv_firstOf (weight_mem sq c) key r d).trans (Real.one_sub_pow_le_exp_of_le mem.2 ha r)
  refine (PMF.tv_triangle ..).trans (add_le_add ((PMF.tv_triangle ..).trans (add_le_add (draws.trans_eq ?_) fail)) far)
  ring

/-- The probability that a repetition succeeds. -/
theorem le_pr_intTryLaw [Reals] (hs : 0 < sq) (hw : 1 ≤ w)
    (ha : a ≤ intMass √sq c * (integerGaussianAt √sq c).prob (Set.Ico lo (lo + w)) / w) :
    a - 3 * 2⁻¹ ^ j ≤ (intTryLaw sq c lo w j).prob {none}ᶜ := by
  obtain ⟨D, -, key⟩ := exact_try (c := c) (lo := lo) hs hw
  have draws := tv_attempt ((PMF.tv_map_le _ _ fun u : ℕ => lo + u).trans (tv_unifApx hw j))
    fun x _ => tv_bernApx (weight_mem sq c x) (app_spec _ (h := Reals.weight sq c x) j) j
  have le := (PMF.pr_le_add_tv _ _ {none}ᶜ).trans (add_le_add_right ((PMF.tv_comm ..).trans_le draws) _)
  rw [pr_attempt_compl] at le
  simp only [(PMF.real_bernoulliReal (weight_mem ..)).1, PMF.expectation, key, tsum_mul_left,
    D.hasSum_real.tsum_eq] at le
  unfold intTryLaw
  linarith

end

@[poly] theorem swift_intFrom {Γ : Ctx} {sq c : Γ.ι → ℚ} {lo d : Γ.ι → ℤ} {w j r : Γ.ι → ℕ} (hs : Poly Γ sq)
    (hc : Poly Γ c) (hl : Poly Γ lo) (hw : Poly Γ w) (hj : PolyU Γ j) (hr : PolyU Γ r) (hd : Poly Γ d) :
    Brisk Γ (fun _ => ⊤) fun i => intFrom (sq i) (c i) (lo i) (w i) (j i) (r i) (d i) := by
  have weight {P} : PolyA (Γ.ext (fun _ => ℤ) P) fun p => app (weight (sq p.1) (c p.1) p.2.1) :=
    (PolyA.pi.neg.mul (.ratCast (by poly))).exp_of_nonpos fun i =>
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by positivity)
  refine (Feas.tries hr (((swift_unif hw hj).bind (.step _ (by poly))).bind
    ((swift_bern (weight.at hj.weaken) hj.weaken).bind (.step _ ?_)))).bind (.step _ ?_)
  all_goals poly

/-! ## The interval `I` of P02 Lemma A.2 (a) -/

/-- The distribution of the output of `integer`. -/
@[expose] noncomputable def integerLaw [Reals] (sq c : ℚ) (h r j : ℕ) : PMF ℤ :=
  PMF.firstOf (intTryLaw sq c (low sq c h) (width sq c h) j) r (round c)

variable {sq c : ℚ} {h r j k L : ℕ}

theorem dist_integer [Reals] (sq c : ℚ) (h r j : ℕ) : (integer sq c h r j).Dist .fair (integerLaw sq c h r j) :=
  fun f => dist_intFrom f

theorem one_le_mul_sqrtUp (hh : 1 ≤ h) (sq : ℚ) : (1 : ℚ) ≤ h * sqrtUp sq := by
  exact_mod_cast Nat.mul_pos hh (sqrtUp_pos _)

theorem mem_window {x : ℤ} : |x - c| ≤ h * sqrtUp sq ↔ x ∈ Set.Ico (low sq c h) (low sq c h + width sq c h) := by
  have : |x - c| ≤ h * sqrtUp sq ↔ low sq c h ≤ x ∧ x ≤ ⌊c + h * sqrtUp sq⌋ := by
    rw [low, Int.ceil_le, Int.le_floor, abs_le]
    exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  rw [this, width, Set.mem_Ico]
  omega

theorem abs_round_le (hh : 1 ≤ h) : |(round c : ℚ) - c| ≤ h * sqrtUp sq := by
  linarith [abs_sub_comm c (round c), abs_sub_round c, one_le_mul_sqrtUp hh sq]

theorem width_pos (hh : 1 ≤ h) : 1 ≤ width sq c h := by
  obtain ⟨_, _⟩ := mem_window.1 (abs_round_le (sq := sq) (c := c) hh)
  omega

theorem width_le (hh : 1 ≤ h) : width sq c h ≤ 2 * (h * sqrtUp sq) + 1 := by
  have w := width_pos (sq := sq) (c := c) hh
  have first := abs_le.1 (mem_window.2 (show low sq c h ≤ low sq c h ∧ low sq c h < low sq c h + width sq c h by omega))
  have last := abs_le.1 (mem_window.2 (show low sq c h ≤ low sq c h + width sq c h - 1 ∧
    low sq c h + width sq c h - 1 < low sq c h + width sq c h by omega))
  push_cast at last
  exact_mod_cast show (width sq c h : ℚ) ≤ 2 * (h * sqrtUp sq) + 1 by linarith

/-- On every run `|z - c| ≤ h s̄`. -/
theorem sure_integer [Reals] {ans} (hh : 1 ≤ h) : (integer sq c h r j).Sure ans fun z => |z - c| ≤ h * sqrtUp sq :=
  .step_bind ((sure_intFrom (width_pos hh)).mono fun _ hz => hz.elim (· ▸ abs_round_le hh) mem_window.2)

/-- An exact sample lies outside `I` with probability at most `6 e^(-π h²)`. -/
theorem pr_compl_window (hk : 1 ≤ k) (hs : log (2 * k + 4) / π ≤ sq) :
    (integerGaussianAt √sq c).prob (Set.Ico (low sq c h) (low sq c h + width sq c h))ᶜ ≤ 6 * exp (-π * h ^ 2) := by
  refine pr_integerGaussianAt_far hk hs h.cast_nonneg fun x hx => ?_
  have far : (h * sqrtUp sq : ℚ) < |x - c| := not_le.1 (mem_window.not.2 hx)
  exact (mul_le_mul_of_nonneg_left ((sqrtUp_bounds sq).1) h.cast_nonneg).trans (mod_cast far.le)

/-- Each repetition accepts with probability at least `1 / (C h)`, because `s ≥ 0.7`. -/
private theorem le_accept (hk : 1 ≤ k) (hs : log (2 * k + 4) / π ≤ sq) (hh : 1 ≤ h) : 1 / (28 * h) ≤
    intMass √sq c * (integerGaussianAt √sq c).prob (Set.Ico (low sq c h) (low sq c h + width sq c h)) /
      width sq c h := by
  have square := le_of_log_le hk hs
  have pos : (0 : ℝ) < sq := by linarith
  have root : 0.7 ≤ √sq := le_sqrt_of_sq_le (by linarith)
  have one_le : (1 : ℝ) ≤ h := mod_cast hh
  have count_pos : (0 : ℝ) < width sq c h := mod_cast width_pos hh
  have inside : 1 / 2 ≤ (integerGaussianAt √sq c).prob (Set.Ico (low sq c h) (low sq c h + width sq c h)) := by
    linarith [(integerGaussianAt √sq c).pr_compl (Set.Ico (low sq c h) (low sq c h + width sq c h)),
      exp_neg_pi_mul_sq_le one_le, pr_compl_window (c := c) (h := h) hk hs]
  have mass : √sq / 2 ≤ intMass √sq c := by rw [intMass_eq_intTheta pos]; nlinarith [(intTheta_mem_one hk hs c).1]
  have count : (width sq c h : ℝ) ≤ 7 * (h * √sq) :=
    calc (width sq c h : ℝ) ≤ 2 * (h * sqrtUp sq) + 1 := mod_cast width_le hh
      _ ≤ 2 * (h * (√sq + 1)) + 1 := by grw [(sqrtUp_bounds sq).2]
      _ ≤ 7 * (h * √sq) := by nlinarith
  calc 1 / (28 * h : ℝ) = √sq / 2 * (1 / 2) / (7 * (h * √sq)) := by field_simp; norm_num
    _ ≤ _ := by gcongr

theorem tv_integerLaw_le [Reals] (hk : 1 ≤ k) (hs : log (2 * k + 4) / π ≤ sq) (hh : 1 ≤ h) :
    (integerLaw sq c h r j).totalVariation (integerGaussianAt √sq c) ≤ r * (3 * 2⁻¹ ^ j) + exp (-(1 / (28 * h) * r)) +
      6 * exp (-π * h ^ 2) :=
  have q0 : (0 : ℝ) < sq := by linarith [le_of_log_le hk hs]
  (tv_intFrom (mod_cast q0) (width_pos hh) (le_accept hk hs hh)).trans (add_le_add_right (pr_compl_window hk hs) _)

/-! ## The numbers of P02 Lemma A.2 (a) -/

variable {p : ℕ}

theorem one_le_hOf (k p : ℕ) : 1 ≤ hOf k p := sqrtUp_pos _

/-- PAPER. P02 Lemma A.2, proof of (a): the number `h = ⌈C √(p + lg k)⌉`, with `C = 2`. -/
theorem hOf_eq (hp : 1 ≤ p) : hOf k p = ⌈2 * √(p + logb 2 k)⌉₊ := by
  have rounded : 4 * p + Nat.clog 2 (k ^ 4) = ⌈4 * (p + logb 2 k)⌉₊ := by
    rw [clog_eq_ceil_logb, add_comm, ← Nat.ceil_add_natCast (logb_natCast_nonneg _)]
    push_cast
    rw [logb_pow]
    congr 1
    push_cast
    ring
  refine eq_of_forall_ge_iff fun h => ?_
  calc hOf k p ≤ h ↔ 4 * p + Nat.clog 2 (k ^ 4) ≤ h ^ 2 := by
        rw [hOf, sqrtUp_eq, Nat.ceil_natCast, Nat.succ_le_iff, Nat.sqrt_lt']
        omega
    _ ↔ (2 * √(p + logb 2 k)) ^ 2 ≤ (h : ℝ) ^ 2 := by
        rw [rounded, Nat.ceil_le, mul_pow, sq_sqrt (by positivity)]
        norm_num
    _ ↔ _ := by rw [Nat.ceil_le, sq_le_sq₀ (by positivity) (by positivity)]

/-- PAPER. P02 Lemma A.2, proof of (a): up to `C h (p + lg k)` repetitions, with `C = 100`. -/
theorem repsOf_eq (k p : ℕ) : repsOf k p = ⌊100 * hOf k p * (p + logb 2 k)⌋₊ := by
  have floor : Nat.log 2 (k ^ (100 * hOf k p)) = ⌊100 * hOf k p * logb 2 k⌋₊ := by
    simpa [logb_pow] using (natFloor_logb_natCast 2 (k ^ (100 * hOf k p))).symm
  rw [repsOf, floor, add_comm, ← Nat.floor_add_natCast (by positivity [logb_natCast_nonneg k])]
  congr 1
  push_cast
  ring

section
variable (hp : 8 ≤ p)
include hp

private theorem eight_le : (8 : ℝ) ≤ p + logb 2 k := le_add_of_le_of_nonneg (mod_cast hp) (logb_natCast_nonneg k)

private theorem le_hOf_sq : 4 * (p + logb 2 k) ≤ hOf k p ^ 2 := by
  have root : 2 * √(p + logb 2 k) ≤ hOf k p := hOf_eq (k := k) (p := p) (by omega) ▸ Nat.le_ceil _
  logs [eight_le (k := k) hp]

private theorem hOf_sq_le : (hOf k p : ℝ) ^ 2 ≤ 9 * (p + logb 2 k) := by
  have root : (hOf k p : ℝ) ≤ 3 * √(p + logb 2 k) := by
    rw [hOf_eq (by omega)]
    logs [eight_le (k := k) hp, 1 ≤ √(p + logb 2 k)]
  logs [eight_le (k := k) hp]

theorem exp_hOf_le : exp (-π * (hOf k p ^ 2 / 2)) ≤ 2⁻¹ ^ (4 * (p + k.size)) := by
  logs [le_hOf_sq (k := k) hp, eight_le (k := k) hp, (Real.size_bounds k).2]

theorem hOf_le : hOf k p ≤ p + k.size := by
  rw [hOf_eq (by omega), Nat.ceil_le]
  logs [eight_le (k := k) hp, 2 ≤ √(p + logb 2 k), (Real.size_bounds k).1]

end

/-- PAPER. P02 Lemma A.2, proof of (a): the arguments of `exp` in the acceptance probabilities `ρ_s(x - c)`, `x ∈ I`,
are at least `-C (p + lg k)`, as P02 Fact A.1 (b) asks. The method for `exp` that the programs use is fast at all
nonpositive arguments (`exp_of_nonpos`). -/
theorem le_arg_weight {sq c : ℚ} {k p : ℕ} (hp : 8 ≤ p) (hk : 1 ≤ k) (hs : log (2 * k + 4) / π ≤ sq) {x : ℤ}
    (hx : |x - c| ≤ hOf k p * sqrtUp sq) : -(200 * (p + logb 2 k)) ≤ -π * ((x - c) ^ 2 / sq : ℚ) := by
  have root : 0.7 ≤ √sq := by logs [le_of_log_le hk hs]
  have near : |(x : ℝ) - c| ≤ hOf k p * (2.5 * √sq) := by logs [(sqrtUp_bounds sq).2]
  have square : ((x : ℝ) - c) ^ 2 / sq ≤ 2.5 ^ 2 * hOf k p ^ 2 := by logs
  logs [hOf_sq_le (k := k) hp]

/-- PAPER. P02 Lemma A.2, proof of (a): the same for the terms `x_i^(j²) = e^(-π y) ≥ e^(-π h²)` of the series, which
are not omitted. -/
theorem le_arg_term {k p : ℕ} (hp : 8 ≤ p) {y : ℚ} (hy : y ≤ hOf k p ^ 2) : -(200 * (p + logb 2 k)) ≤ -π * y := by
  logs [hOf_sq_le (k := k) hp, eight_le (k := k) hp]

theorem sixteen_mul_le (hL : 8 ≤ L) : 16 * L ≤ 2 ^ L := by logs

/-- The draw of `z_i` in P02 Lemma A.2 (a). -/
theorem tv_integerLaw [Reals] (hk : 1 ≤ k) (hs : log (2 * k + 4) / π ≤ sq) (hp : 8 ≤ p) :
    (integerLaw sq c (hOf k p) (repsOf k p) (placesOf k p)).totalVariation (integerGaussianAt √sq c) ≤
      10 * 2⁻¹ ^ (3 * (p + k.size)) := by
  refine (tv_integerLaw_le hk hs (one_le_hOf k p)).trans ?_
  have large := eight_le (k := k) hp
  have one_le : (1 : ℝ) ≤ hOf k p := mod_cast one_le_hOf k p
  have h_le := hOf_le (k := k) hp
  have tail := exp_hOf_le (k := k) hp
  have lower : (p + k.size : ℕ) ≤ p + logb 2 k + 1 := by push_cast; linarith [(Real.size_bounds k).2]
  have upper : p + logb 2 k ≤ (p + k.size : ℕ) := by push_cast; linarith [(Real.size_bounds k).1]
  rw [placesOf]
  generalize hL : p + k.size = L at *
  have few : (repsOf k p : ℝ) ≤ 2 ^ (2 * L) :=
    calc (repsOf k p : ℝ) ≤ 100 * hOf k p * (p + logb 2 k) := repsOf_eq k p ▸ Nat.floor_le (by positivity)
      _ ≤ 100 * L * L := by gcongr
      _ ≤ _ := by logs [8 ≤ L]
  have many : 100 * hOf k p * (p + logb 2 k) ≤ repsOf k p + 1 := repsOf_eq k p ▸ (Nat.lt_floor_add_one _).le
  have rejected : exp (-(1 / (28 * hOf k p) * repsOf k p)) ≤ 2⁻¹ ^ (3 * L) := by
    logs [(3 * L : ℝ) ≤ 1 / (28 * hOf k p) * repsOf k p]
  have far : exp (-π * hOf k p ^ 2) ≤ 2⁻¹ ^ (3 * L) := by logs
  have drawn : repsOf k p * (2⁻¹ : ℝ) ^ (5 * L) ≤ 2⁻¹ ^ (3 * L) := by logs
  linarith

variable {Γ : Ctx} {sq c : Γ.ι → ℚ} {h r j : Γ.ι → ℕ}

@[poly] theorem poly_low (hs : Poly Γ sq) (hc : Poly Γ c) (hh : Poly Γ h) : Poly Γ fun i => low (sq i) (c i) (h i) := by
  unfold low; poly

@[poly] theorem poly_width (hs : Poly Γ sq) (hc : Poly Γ c) (hh : Poly Γ h) :
    Poly Γ fun i => width (sq i) (c i) (h i) := by
  unfold width; poly

section
variable {k p : Γ.ι → ℕ} (hk : Poly Γ k) (hp : PolyU Γ p)
include hk hp

@[poly] theorem polyU_hOf : PolyU Γ fun i => hOf (k i) (p i) := by
  have square : PolyU Γ fun i => 4 * p i + Nat.clog 2 (k i ^ 4) := by poly
  refine .of_bd (by poly [hOf]) ((square.bd.add (.const 1)).of_le fun i => ?_)
  rw [hOf, sqrtUp_eq, Nat.ceil_natCast]
  exact Nat.succ_le_succ ((Nat.sqrt_le_self _).trans (Nat.sub_le ..))

derive_poly unary repsOf placesOf

end

theorem swift_integer (hs : Poly Γ sq) (hc : Poly Γ c) (hh : Poly Γ h) (hr : PolyU Γ r) (hj : PolyU Γ j) :
    Brisk Γ (fun _ => ⊤) fun i => integer (sq i) (c i) (h i) (r i) (j i) := by
  have radius : Poly Γ fun i => (h i * sqrtUp (sq i) : ℚ) := by poly
  have interval : Poly Γ fun i => (c i, low (sq i) (c i) (h i), width (sq i) (c i) (h i)) := by
    unfold width
    have least : Poly Γ fun i => low (sq i) (c i) (h i) := by unfold low; poly
    poly
  exact .step_share interval fun recorded => swift_intFrom hs.weaken hc.weaken recorded.snd.fst recorded.snd.snd
    hj.weaken hr.weaken (by poly)

end QL.Draw

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Notions
public import QL.P03.Reals
public import QL.Quantum.Built.Estimate.Basic
public import QL.P02.QTurns
public import QL.Run.Texts.Compose
import QL.Run.Texts.Repeat
import QL.Prob.Tail.Fractions
public import QLStatement.P03.Text.One.Estimation
import Mathlib.Algebra.Order.Interval.Set.Group
import QL.Num.Logs.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import QL.Comb.List.Median
import QL.Comb.List.Count

/-! # Estimation of the expectation of a random sign (proof of Proposition 11.4, Appendix A, first three steps)

The sign `Z` is the value of a deterministic algorithm `F` that maps a bit string `ω` to a point and two signs: `ω` is
drawn, the distinguisher is run on the point, and the sign for its answer is taken. `true` stands for `1`, `false` for
`-1`. -/

public section

namespace QL.P03

open QL.Common Ket Real Alg
open scoped ENNReal

attribute [sign] Errs

/-- Fair bits; the answer at `y` has the law `a y`. -/
@[expose] noncomputable def testLaws {G : Type} (a : G → PMF Bool) : Laws (RunSig G) :=
  askLaws (fun _ => 2) (RandomFunction.spec fun y => (a y).map some)

variable {G : Type} {len : ℕ}

/-- The expectation of a random sign. -/
@[expose] noncomputable def signMean (μ : PMF Bool) : ℝ := 2 * μ.real true - 1

/-! ## Classical estimation -/

variable {ε ε' : ℚ} {F : (Fin len → Bool) → Shot G}

theorem Errs.log_two_lt (h : Errs ε ε') : log 2 < log (2 / ε' : ℝ) := by logs [h.pos', h.lt_one]

private theorem Errs.clog_mem (h : Errs ε ε') :
    log (2 / ε' : ℝ) ≤ ceilLog (2 / ε') ∧ ceilLog (2 / ε') ≤ 4 * log (2 / ε' : ℝ) := by
  logs [h.pos', h.lt_one, ceilLog_rat_bounds (q := 2 / ε') (by num [h.pos', h.lt_one])]

/-- The number of copies is `O(ε₀⁻² log(2/ε₀'))`. -/
theorem copies_le (h : Errs ε ε') : (copies ε ε' : ℝ) ≤ 40 / ε ^ 2 * log (2 / ε') := by
  have ceil_le : (⌈8 / ε ^ 2⌉₊ : ℝ) ≤ 9 / ε ^ 2 := by logs [h.pos, h.le_one]
  logs [copies, h.clog_mem.2, h.log_two_lt, h.pos]

private theorem le_copies (h : Errs ε ε') : 8 / (ε : ℝ) ^ 2 * log (2 / ε') ≤ copies ε ε' := by
  have le_ceil : 8 / (ε : ℝ) ^ 2 ≤ ⌈8 / ε ^ 2⌉₊ := mod_cast Nat.le_ceil (8 / ε ^ 2)
  grw [copies, Nat.cast_mul, h.clog_mem.1, le_ceil]

variable {T : (Fin len → Bool) → Alg (RunSig G) (Shot G)}

variable (T F) in
/-- The text `T ω` computes `F ω` in steps. -/
@[expose] def Computes : Prop := ∀ ω, Always (T ω) (F ω)

private theorem dist_shoot (hT : Computes F T) (a : G → PMF Bool) : (shoot T).Dist (testLaws a) (valueLaw a F) := by
  refine (dist_toss len).bind fun ω _ => (hT ω).dist_bind (Law.congr ((dist_query _).map _) ?_)
  rw [RandomFunction.clip, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun b => by cases b <;> rfl)

/-- The copies are independent. -/
private theorem dist_tally {S : Interface} {L : Laws S} {t : Alg S Bool} {μ : PMF Bool} (h : t.Dist L μ) (s : ℕ × ℕ) :
    (loop (tally t) s).Dist L ((μ.samples s.1).map fun u => s.2 + u.count true) := by
  refine .loop (X := fun s : ℕ × ℕ => (μ.samples s.1).map fun u => s.2 + u.count true)
    (κ := fun s => if s.1 = 0 then .pure (.inr s.2) else μ.map fun z => .inl (s.1 - 1, bif z then s.2 + 1 else s.2))
    ⊤ (·.1) trivial (fun s _ => .ite (fun _ => .pure _) fun _ => h.map_step _) ?_ ?_
  · rintro ⟨_ | l, c⟩ s' - mem
    · simp at mem
    · obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff ..).1 mem
      cases e
      exact ⟨trivial, l.lt_succ_self⟩
  · rintro ⟨_ | l, c⟩ -
    · simp [PMF.samples_zero, PMF.pure_map]
    · simp only [PMF.samples_succ, PMF.map_bind, PMF.map_comp, l.succ_ne_zero, ite_false, PMF.bind_map]
      refine congrArg _ (funext fun z => congrArg (PMF.map · _) (funext fun u => ?_))
      cases z <;> simp [add_assoc, add_comm 1]

/-- P03 Proposition 11.4, the step «Classical estimation»: Hoeffding's inequality. -/
theorem meanRuns_prob (hT : Computes F T) (a : G → PMF Bool) (h : Errs ε ε') :
    (meanRuns T ε ε').prob (testLaws a) (fun q => (ε : ℝ) / 2 < |q - signMean (valueLaw a F)|) ≤ .ofReal ε' := by
  have one := dist_shoot hT a
  have hoeffding_le : 2 * exp (-2 * (ε / 4) ^ 2 * copies ε ε') ≤ ε' :=
    by logs [le_copies h, h.pos, h.pos']
  simp only [meanRuns, bind_eq]
  rw [((dist_tally one _).map_step _).prob, PMF.pr_map, PMF.pr_map]
  refine ENNReal.ofReal_le_ofReal ((PMF.pr_mono _ fun u hu => ?_).trans
    ((PMF.pr_samples_fraction_far _ _ (by positivity)).trans hoeffding_le))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, signMean, zero_add, PMF.pr_singleton] at hu ⊢
  push_cast at hu
  rw [sub_sub_sub_cancel_right, mul_div_assoc, ← mul_sub, abs_mul, abs_two] at hu
  linarith

private theorem sure_tally {S : Interface} {t : Alg S Bool} {ans} {l : ℕ} (s : ℕ × ℕ) (hs : s.1 + s.2 ≤ l) :
    (tally t s).Sure ans (Sum.elim (fun s => s.1 + s.2 ≤ l) (· ≤ l)) := by
  unfold tally
  split_ifs
  · exact .pure (le_of_add_le_right hs)
  · exact .bind (P := ⊤) (fun _ _ => trivial) fun z _ => .step (by cases z <;> simp <;> omega)

theorem meanRuns_sure {ans} :
    (meanRuns T ε ε').Sure ans fun q => |q| ≤ 1 ∧ ∃ c : ℕ, q = 2 * (c : ℚ) / copies ε ε' - 1 := by
  refine (Sure.loop (fun s : ℕ × ℕ => s.1 + s.2 ≤ copies ε ε') le_rfl sure_tally).bind fun c hc => .step ⟨?_, c, rfl⟩
  have : (c : ℚ) / copies ε ε' ≤ 1 := div_le_one_of_le₀ (mod_cast hc) (by positivity)
  have : 0 ≤ (c : ℚ) / copies ε ε' := by positivity
  rw [mul_div_assoc, abs_le]
  constructor <;> linarith

private theorem wp_meanRuns {L : Laws (RunSig G)} {p : (RunSig G).Query → ℝ≥0∞} {τ x : ℝ≥0∞}
    (h : ∀ y, p (.inr y) = 1) (hx : ∀ ω, (T ω).wp (L.fn p) τ 0 ≤ x) :
    (meanRuns T ε ε').wp (L.fn p) τ 0 ≤ τ + copies ε ε' * (τ + (p (.inl len) + (1 + x))) := by
  have run (y) : L.fn p (.inr y) 0 ≤ 1 + 0 := (Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans_eq (by rw [h])
  have one : (shoot T).wp (L.fn p) τ 0 ≤ p (.inl len) + (1 + x) := by
    refine Laws.fn_le_const (L := L) (q := .inl len) fun ω _ => (wp_bind ..).trans_le ?_
    exact (wp_le_add (g := 0) (Laws.good_top _ p) fun z _ => run z.1).trans (add_le_add_right (hx ω) 1)
  refine wp_loop_le (b := tally (shoot T)) (f := 0) (fun s => τ + s.1 * (τ + (p (.inl len) + (1 + x)))) ?_
    (copies ε ε', 0)
  rintro ⟨_ | l, c⟩
  · simp [tally]
  · simp only [tally, ite_eq_right l.succ_ne_zero, wp_bind, wp_step, Sum.elim_inl, Nat.add_sub_cancel]
    grw [wp_le_add (c := τ + l * (τ + (p (.inl len) + (1 + x)))) (g := 0) (Laws.good_top _ p) (by simp), one]
    push_cast
    exact le_of_eq (by ring)

/-- The number of runs, for all random bits and all answers. -/
theorem meanRuns_runs (hT : Computes F T) {L} : (meanRuns T ε ε').wp (Laws.fn L queryPrice) 0 0 ≤ copies ε ε' := by
  simpa [queryPrice] using wp_meanRuns (ε := ε) (ε' := ε') (p := queryPrice) (fun _ => rfl) fun ω => (hT ω).wp_laws.le

theorem meanRuns_events {L} {x : ℝ≥0∞} (hx : ∀ ω, (T ω).events L ≤ x) :
    (meanRuns T ε ε').events L ≤ 1 + (3 + x) * copies ε ε' :=
  (wp_meanRuns (fun _ => rfl) hx).trans_eq (by rw [Pi.one_apply]; ring)

/-- Each run pays for the events up to the next one. -/
theorem meanRuns_unpaid {ans} {x : ℝ≥0∞} (hx : ∀ ω, (T ω).events (.on ans) ≤ x) :
    (meanRuns T ε ε').unpaid ans ((3 + x) • queryPrice) ≤ 3 + x := by
  refine wp_loop_le (b := tally (shoot T)) (f := 0) (fun _ => 3 + x) ?_ (copies ε ε', 0)
  rintro ⟨_ | l, c⟩
  · simpa [tally] using le_add_right (by norm_num)
  · have round (ω) : ((T ω).bind fun z => (Common.query z.1).bind fun χ => .pure (z.sign (χ.getD false))).wp
        ((Fn.paying ans ((3 + x) • queryPrice)).price 1) 1 (fun _ => 3 + x) ≤ 1 + x :=
      (wp_bind ..).trans_le (wp_unpaid_le (hx ω) fun z _ =>
        (add_le_add_right (Fn.paying_le (x := 3 + x) fun _ _ => le_rfl) 1).trans (by simp [queryPrice]))
    simp only [tally, ite_eq_right l.succ_ne_zero, wp_bind, wp_step, Sum.elim_inl]
    exact (add_le_add_right (add_le_add_right ((Fn.paying_le fun ω _ => round ω).trans tsub_le_self) 1) 1).trans_eq
      (by ring)

theorem feas_meanRuns {Γ : Ctx} {G : Γ.ι → Type} [∀ i, Enc (G i)] {len : Γ.ι → ℕ} {ε ε' : Γ.ι → ℚ}
    {T : ∀ i, (Fin (len i) → Bool) → Alg (RunSig (G i)) (Shot (G i))} (hl : PolyU Γ len)
    (hT : Feas (Γ.all fun i => Fin (len i) → Bool) (fun _ => askAns fun _ => 2) fun z => T z.1 z.2.1)
    (hε : Poly Γ ε) (hε' : Poly Γ ε') : Feas Γ (fun _ => askAns fun _ => 2) fun i => meanRuns (T i) (ε i) (ε' i) := by
  have hN : Poly Γ fun i => copies (ε i) (ε' i) := by poly [copies]
  have hs : Feas Γ (fun _ => askAns fun _ => 2) fun i => shoot (T i) := by poly [shoot, Shot.sign]
  poly [meanRuns, tally]
  refine ((Small.nat_le hN).prod (Small.nat_le hN)).mono fun i s r => ?_
  have sum_le : s.1 + s.2 ≤ copies (ε i) (ε' i) :=
    Reach.inv (I := fun s : ℕ × ℕ => s.1 + s.2 ≤ _) r le_rfl fun s s' hs o => sure_tally s hs _ o
  exact ⟨le_of_add_le_left sum_le, le_of_add_le_right sum_le⟩

/-! ## Quantum estimation -/

/-- The outcome of one run of the circuit of Fact A.3, with the Fourier transforms made of gates. -/
@[expose]
noncomputable def outcomeLaw {S : Type} [Fintype S] [DecidableEq S] [P02.Turns] (A : Matrix S S ℂ) (z : S)
    (good : S → Bool) (ε ε' : ℚ) : PMF (ZMod (2 ^ lgT ε)) :=
  AE.law (P02.fourierOp (phaseBits ε ε') 1 (lgT ε)).op A z good

/-- The law of the estimate from `l` runs. -/
@[expose] noncomputable def meanLaw {S : Type} [Fintype S] [DecidableEq S] [P02.Turns] (A : Matrix S S ℂ) (z : S)
    (good : S → Bool) (ε ε' : ℚ) : PMF ℚ :=
  (PMF.pi fun _ : Fin (reps ε') => outcomeLaw A z good ε ε').map readMean

theorem abs_dyad_sub_le (x : ℝ) [HasApp x] (m : ℕ) : |dyad x m - x| ≤ 2⁻¹ ^ m := by
  rw [show dyad x m = toPlaces (m + 1) (app x (m + 1)) from rfl, cast_toPlaces]
  exact abs_toPlaces_succ_sub_le (app_spec x (m + 1))

/-- `dyad x m` is a multiple of `2^(-c)` for all `c > m`. -/
theorem exists_dyad_eq (x : ℝ) [known : HasApp x] {m c : ℕ} (h : m < c) : ∃ z : ℤ, dyad x m = z / 2 ^ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨⌊app x (m + 1) * 2 ^ (m + 1)⌋ * 2 ^ d, ?_⟩
  rw [dyad]
  push_cast
  field

/-- `T` is the power of two with `16/ε₀ ≤ T < 32/ε₀`. -/
theorem lgT_spec (h : 0 < ε) : 16 / ε ≤ 2 ^ lgT ε ∧ (ε ≤ 1 → 2 ^ lgT ε < 32 / ε) :=
  ⟨le_two_pow_ceilLog _,
    fun h1 => (two_pow_ceilLog_lt ((le_div_iff₀ h).2 (by linarith))).trans_eq (by ring)⟩

/-- `0 ≤ l - 5.2 ln(2/ε₀') ≤ 2` -/
theorem reps_spec (h : Errs ε ε') :
    0 ≤ reps ε' - 5.2 * log (2 / ε' : ℝ) ∧ reps ε' - 5.2 * log (2 / ε' : ℝ) ≤ 2 := by
  let known := Reals.reps (2 / ε')
  have upward : reps ε' = ⌈appUp (5.2 * log ((2 / ε' : ℚ) : ℝ)) 1⌉₊ := by norm_num [reps, appUp]
  have lo := le_natCeil_appUp (5.2 * log ((2 / ε' : ℚ) : ℝ)) 1
  have hi := natCeil_appUp_le (x := 5.2 * log ((2 / ε' : ℚ) : ℝ))
    (by push_cast; linarith [h.log_two_lt, log_two_gt_d9]) 1
  rw [← upward] at lo hi
  push_cast at lo hi
  constructor <;> linarith

/-- `2 l T = O(ε₀⁻¹ log(2/ε₀'))` -/
theorem calls_le (h : Errs ε ε') : (2 * reps ε' * 2 ^ lgT ε : ℝ) ≤ 520 / ε * log (2 / ε') := by
  have runs : (reps ε' : ℝ) ≤ 8.125 * log (2 / ε') := by linarith [(reps_spec h).2, h.log_two_lt, log_two_gt_d9]
  logs [(lgT_spec h.pos).2 h.le_one, h.log_two_lt, h.pos]

theorem Errs.reps_pos (h : Errs ε ε') : 0 < reps ε' :=
  Nat.cast_pos (α := ℝ).1 (by linarith [(reps_spec h).1, h.log_two_lt, log_two_gt_d9])

private theorem sinSq_err {l : ℕ} (y : ZMod (2 ^ l)) : |sinSq y - AE.value y| ≤ 2⁻¹ ^ (l + 4) := by
  refine le_of_eq_of_le ?_ (abs_dyad_sub_le (sin (π * ((y.val / 2 ^ l : ℚ) : ℝ)) ^ 2) (l + 4))
  simp only [sinSq, AE.value, mul_div_assoc, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

/-- The number `sin²(π y/T)` is within `π/T + π²/T² ≤ 0.24 ε₀` of `a₀`, and it is computed within `ε₀/100`. -/
private theorem sinSq_close (h : Errs ε ε') {a₀ : ℝ} {y : ZMod (2 ^ lgT ε)} (hy : y ∈ AE.Close a₀) :
    |sinSq y - a₀| ≤ 0.25 * ε := by
  have inv_steps : ((2 : ℝ) ^ lgT ε)⁻¹ ≤ ε / 16 := by logs [(lgT_spec h.pos).1, h.pos]
  have root : √(a₀ * (1 - a₀)) ≤ 1 / 2 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (a₀ - 1 / 2)]⟩
  have estimate : |AE.value y - a₀| ≤ 0.24 * ε :=
    calc _ ≤ 2 * π * √(a₀ * (1 - a₀)) / 2 ^ lgT ε + π ^ 2 / (2 ^ lgT ε) ^ 2 := hy
      _ ≤ 2 * π * (1 / 2) / 2 ^ lgT ε + π ^ 2 / (2 ^ lgT ε) ^ 2 := by gcongr
      _ = π / 2 ^ lgT ε + π ^ 2 / (2 ^ lgT ε) ^ 2 := by ring
      _ ≤ 0.24 * ε := by logs [inv_steps, h.pos, h.le_one]
  have rounding : |sinSq y - AE.value y| ≤ ε / 100 := (sinSq_err y).trans (by logs [inv_steps])
  linarith [abs_sub_le (sinSq y : ℝ) (AE.value y) a₀]

open Classical in
/-- If the median is far, then at most half of the outcomes are close. -/
private theorem two_mul_card_close_le (h : Errs ε ε') {a₀ : ℝ} {r : ℕ} {y : Fin r → ZMod (2 ^ lgT ε)}
    (far : 0.25 * ε < |median (List.ofFn fun i => sinSq (y i)) - a₀|) :
    2 * (Finset.univ.filter fun i => y i ∈ AE.Close a₀).card ≤ r := by
  have interval : {q : ℚ | |q - a₀| ≤ 0.25 * ε}.OrdConnected := by
    simp only [abs_sub_comm _ a₀, Set.mem_Icc_iff_abs_le]
    exact Set.ordConnected_Icc.preimage_mono Rat.cast_mono
  have few := not_lt.1 (mt (median_mem interval (q := fun q => |q - a₀| ≤ 0.25 * ε) (by simp)) far.not_ge)
  rw [List.length_ofFn, List.countP_ofFn] at few
  refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ close => ?_))) few
  exact decide_eq_true (sinSq_close h close)

/-- The median of `l` runs, if each outcome is close with probability at least `8/π²`: Hoeffding's inequality. -/
private theorem pr_median {μ : PMF (ZMod (2 ^ lgT ε))} {a₀ : ℝ} (hμ : 8 / π ^ 2 ≤ μ.prob (AE.Close a₀))
    (h : Errs ε ε') : (PMF.pi fun _ : Fin (reps ε') => μ).prob
      {y | 0.25 * ε < |median (List.ofFn fun i => sinSq (y i)) - a₀|} ≤ ε' / 2 := by
  classical
  have margin : 0 ≤ 8 / π ^ 2 - 1 / 2 := by interval
  have rate : 1 / 5.19 ≤ 2 * (8 / π ^ 2 - 1 / 2) ^ 2 := by interval
  have hoeffding := PMF.pr_pi_minority (fun _ : Fin (reps ε') => μ) (q := fun _ y => y ∈ AE.Close a₀) margin
    fun _ => (μ.pr_compl _).trans_le (by linarith)
  rw [Fintype.card_fin] at hoeffding
  refine (PMF.pr_mono _ fun y => two_mul_card_close_le h).trans (hoeffding.trans ?_)
  calc exp (-2 * (8 / π ^ 2 - 1 / 2) ^ 2 * reps ε') = exp (-(2 * (8 / π ^ 2 - 1 / 2) ^ 2 * reps ε')) := by ring_nf
    _ ≤ exp (-(1 / 5.19 * reps ε')) := by gcongr
    _ = exp (-reps ε' / 5.19) := by ring_nf
    _ ≤ ε' / 2 := by logs [(reps_spec h).1, h.pos', h.lt_one]

/-- The errors in operator norm of the phase shifts of the `l` runs add up to at most `ε₀'/2`: each run has two Fourier
transforms over `ℤ/Tℤ` (one coordinate), each with `(lg T choose 2) = O(lg² T)` phase shifts. -/
private theorem phase_err (h' : 0 < ε') :
    reps ε' * (2 * ((1 : ℕ) * (lgT ε).choose 2 * 2⁻¹ ^ phaseBits ε ε' : ℝ)) ≤ ε' / 2 := by
  have bits : (2 * reps ε' * lgT ε ^ 2 / ε' : ℚ) ≤ 2 ^ phaseBits ε ε' := le_two_pow_ceilLog _
  have pairs : 2 * ((lgT ε).choose 2 : ℝ) ≤ lgT ε ^ 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [(lgT ε).cast_nonneg (α := ℝ)]
  logs

/-- `2 ã₀ - 1` is within `ε₀/2` of `2 a₀ - 1`, except with probability `ε₀'/2 + ε₀'/2`: by Fact A.3 for the exact
transforms, and by (Close states) for the phase shifts. -/
theorem pr_meanLaw {S : Type} [Fintype S] [DecidableEq S] [P02.Turns] {A : Matrix S S ℂ} (hA : IsUnitary A) (z : S)
    (good : S → Bool) (h : Errs ε ε') :
    (meanLaw A z good ε ε').prob {q | (ε : ℝ) / 2 < |q - (2 * AE.amp A z good - 1)|} ≤ ε' := by
  have ideal := pr_median (AE.le_pr_close (N := P02.Further) (z := z) (good := good) hA) h
  have phases := (AE.tv_runs_le (z := z) (good := good) hA
    (P02.good_fourierOp (k := 1) (l := lgT ε) (phaseBits ε ε')) (reps ε')).trans (phase_err h.pos')
  rw [P02.ideal_fourierOp] at phases
  rw [meanLaw, PMF.pr_map, ← add_halves (ε' : ℝ)]
  refine (PMF.pr_le_add_tv ..).trans (add_le_add ((PMF.pr_mono _ fun y hy => ?_).trans ideal) phases)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, readMean] at hy ⊢
  push_cast at hy
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_two] at hy
  linarith

private theorem abs_two_mul_sinSq_sub_le {l : ℕ} (y : ZMod (2 ^ l)) : |2 * sinSq y - 1| ≤ 2 := by
  obtain ⟨lo, hi⟩ := abs_le.1 ((sinSq_err y).trans (half_pow_le (show 1 ≤ l + 4 by omega)))
  have nonneg : 0 ≤ AE.value y := sq_nonneg _
  have le_one : AE.value y ≤ 1 := sin_sq_le_one _
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [abs_le]
  constructor <;> linarith

private theorem median_mem_cons (u : List ℚ) : median u ∈ 0 :: u := by
  rw [median, List.getD_eq_getElem?_getD]
  rcases e : (u.insertionSort (· ≤ ·))[_]? with _ | q
  · simp
  · exact .tail _ ((List.perm_insertionSort ..).subset (List.mem_of_getElem? e))

/-- The estimate is a multiple of `2^(-lg T - 4)` of absolute value at most `2`. -/
theorem readMean_spec {r l : ℕ} (y : Fin r → ZMod (2 ^ l)) :
    |readMean y| ≤ 2 ∧ ∃ m : ℤ, readMean y = m / 2 ^ (l + 4) := by
  rw [readMean]
  obtain zero | mem := List.mem_cons.1 (median_mem_cons (List.ofFn fun i => sinSq (y i)))
  · rw [zero]
    exact ⟨by norm_num, -2 ^ (l + 4), by simp⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.1 mem
    rw [← hi]
    refine ⟨abs_two_mul_sinSq_sub_le _, ?_⟩
    rw [sinSq, dyad]
    generalize ⌊(_ : ℚ)⌋ = m
    exact ⟨m - 2 ^ (l + 4), by push_cast; field_simp; ring⟩

variable {Γ : Ctx} {ε' : Γ.ι → ℚ}

derive_poly unary lgT

@[poly] theorem polyU_reps (h : Poly Γ ε') : PolyU Γ fun i => reps (ε' i) := by
  have hq : Poly Γ fun i => 2 / ε' i := by poly
  refine .of_bd (by poly [reps]) ((((PBdR.ofNat 6).mul (PLog.ratCast hq).abs).ceil.add (.const 1)).of_le
    fun i => Nat.ceil_le.2 ?_)
  have near := (abs_le.1 (app_spec (5.2 * log ((2 / ε' i : ℚ) : ℝ)) 1)).2
  rw [← Rat.cast_le (K := ℝ)]
  generalize app (5.2 * log ((2 / ε' i : ℚ) : ℝ)) 1 = q at *
  generalize log ((2 / ε' i : ℚ) : ℝ) = x at *
  push_cast
  linarith [Nat.le_ceil (6 * |x|), le_abs_self x, abs_nonneg x]

derive_poly unary phaseBits

@[poly] theorem poly_dyad {x : Γ.ι → ℝ} [∀ i, HasApp (x i)] {m : Γ.ι → ℕ} (hx : PolyA Γ fun i => app (x i))
    (hm : PolyU Γ m) : Poly Γ fun i => dyad (x i) (m i) := by
  poly [dyad, hx.at (hm.un_add (.const (UnaryNumber.mk 1)))]

@[poly] theorem poly_readMean {r l : Γ.ι → ℕ} {y : ∀ i, Fin (r i) → ZMod (2 ^ l i)} (hl : PolyU Γ l)
    (hy : Poly Γ y) : Poly Γ fun i => readMean (y i) := by
  have values : Poly Γ fun i => List.ofFn fun j => sinSq (y i j) := by poly [sinSq]
  poly [readMean, median]

end QL.P03

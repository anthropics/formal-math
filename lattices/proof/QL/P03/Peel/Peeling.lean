/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Background.Basic
public import QLStatement.Base.Math.Mixture
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.P03.Lemmas.Peel.Close
import QL.Prob.Pmf.Mean
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Euclid.Dual.Duality
import QL.Prob.Measure.Interval

/-! # Paper 3, Section 17.1: peelings and the comparison process

A history lists the signs (`true` is `+`) and vectors drawn so far, the latest first. A strategy consists of the
choices for fixed coins and fixed `det X`; families of strategies are indexed by these. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open MeasureTheory ProbabilityTheory Euclid Submodule
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ofReal_inv_two_pow (k : ℕ) : ENNReal.ofReal (2⁻¹ ^ k) = 2⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-! ## Blocks -/

section
variable {X M : Submodule ℤ E} {h : Hist E} {ς : Bool} {x : E} {k : ℕ}

theorem Hist.All.suffix {V : Type} {R : Hist V → Bool → V → Prop} {h h' : Hist V} (s : h' <:+ h) (hh : h.All R) :
    h'.All R := by
  obtain ⟨l, rfl⟩ := s
  induction l with
  | nil => exact hh
  | cons _ _ ih => exact ih hh.1

theorem Hist.All.mono {V : Type} {R R' : Hist V → Bool → V → Prop} (e : ∀ h ς x, R h ς x → R' h ς x) :
    ∀ {h : Hist V}, h.All R → h.All R'
  | [], _ => trivial
  | _ :: _, hh => ⟨hh.1.mono e, e _ _ _ hh.2⟩

theorem Defined.ne_zero : ∀ {h}, Defined X h → ∀ p ∈ h, p.2 ≠ 0
  | [], _ => nofun
  | _ :: _, hh => List.forall_mem_cons.2 ⟨hh.2.1, ne_zero hh.1⟩

theorem isLat_side (hM : IsDiscreteLattice M) (ς) : IsDiscreteLattice (side M ς) := by
  cases ς
  exacts [hM.isLat_dual, hM]

theorem rk_side (hM : IsDiscreteLattice M) (ς) : latticeRank (side M ς) = latticeRank M := by
  cases ς
  exacts [hM.rk_dual, rfl]

theorem sp_side (hM : IsDiscreteLattice M) (ς) : linearSpan (side M ς) = linearSpan M := by
  cases ς
  exacts [hM.linearSpan_dual, rfl]

theorem covol_side (hM : IsDiscreteLattice M) (ς) :
    covolume (side M ς) = bif ς then covolume M else (covolume M)⁻¹ := by
  cases ς
  exacts [eq_inv_of_mul_eq_one_left hM.covol_dual, rfl]

theorem nd_side (hM : IsDiscreteLattice M) (ς) :
    normalizedDet (side M ς) = bif ς then normalizedDet M else (normalizedDet M)⁻¹ := by
  rw [normalizedDet, rk_side hM, covol_side hM]
  cases ς
  exacts [Real.inv_rpow hM.covol_pos.le _, rfl]

/-- PAPER. P03, after Definition 17.3: a step with the sign `-` is a step with the sign `+` for the dual, followed by
the passage to the dual. -/
theorem peelOff_false (hM : IsDiscreteLattice M) (hx : IsPrim (dual M) x) :
    peelOff M false x = dual (peelOff (dual M) true x) := by
  simp only [peelOff, Bool.cond_true, Bool.cond_false]
  rw [dual_along hx.2.le, ann, hM.dual_dual, linearSpan_span_singleton, hyper]

theorem peelOff_eq_side (hM : IsDiscreteLattice M) (hx : IsPrim (side M ς) x) :
    peelOff M ς x = side (quotientLattice (span ℤ {x}) (side M ς)) ς := by
  cases ς
  exacts [peelOff_false hM hx, rfl]

omit [FiniteDimensional ℝ E] in
theorem gs_single (x : E) : gramSchmidt ℝ ![x] 0 = x := InnerProductSpace.gramSchmidt_bot ..

theorem along_line_spec (hM : IsDiscreteLattice M) (hx : IsPrim M x) :
    IsDiscreteLattice (quotientLattice (span ℤ {x}) M) ∧
    latticeRank (quotientLattice (span ℤ {x}) M) + 1 = latticeRank M ∧ linearSpan (quotientLattice (span ℤ {x}) M) =
      linearSpan M ⊓ (span ℝ {x})ᗮ ∧ covolume (quotientLattice (span ℤ {x}) M) = covolume M / ‖x‖ :=
  ⟨hx.2.isLat_along hM, latticeRank_span_singleton hx.1 ▸ hx.2.rk_along_add hM,
    by rw [sp_along _ _ hx.2.le, linearSpan_span_singleton],
    by rw [hx.2.covol_along hM, covol_span_singleton hx.1]⟩

/-- The first vector of a basis is primitive, and the other vectors project to a basis of the quotient. -/
theorem first_spec {b : Fin (k + 1) → E} (hb : IsBasis b M) :
    IsPrim M (b 0) ∧
      IsBasis (fun j : Fin k => projAlong (span ℤ {b 0}) (b j.succ)) (quotientLattice (span ℤ {b 0}) M) := by
  obtain ⟨isLat, rank, -⟩ := along_line_spec hb.isLat hb.isPrim_first
  refine ⟨hb.isPrim_first, isBasis_of_spannedLattice_eq isLat ?_ (by simpa using rank.trans hb.latticeRank_eq)⟩
  rw [quotientLattice, ← hb.spannedLattice_eq, linearImage, spannedLattice, spannedLattice, map_span, ← Set.range_comp,
    Fin.range_fin_succ, span_insert]
  exact (sup_eq_right.2 (le_of_eq_of_le (span_singleton_eq_bot.2 (projAlong_of_mem (mem_span_singleton_self _)))
    bot_le)).symm

/-- PAPER. P03, after Definition 17.3: `det M_i = det M_(i-1) ‖x_i‖^(∓1)`; the rank and the span of a block. -/
theorem Defined.block_spec (hX : IsDiscreteLattice X) (hh : Defined X h) :
    IsDiscreteLattice (block X h) ∧ latticeRank (block X h) + h.length = latticeRank X ∧
    linearSpan (block X h) = space (linearSpan X) h ∧ covolume (block X h) = vol (covolume X) h := by
  induction h with
  | nil => exact ⟨hX, rfl, rfl, rfl⟩
  | cons p h ih =>
    obtain ⟨isLat, rank, spans, det⟩ := ih hh.1
    obtain ⟨isLat', rank', spans', det'⟩ := along_line_spec (isLat_side isLat p.1) hh.2
    rw [block, peelOff_eq_side isLat hh.2, rk_side isLat', sp_side isLat', covol_side isLat', spans', det',
      sp_side isLat, covol_side isLat, spans, det, vol]
    rw [rk_side isLat] at rank'
    refine ⟨isLat_side isLat' _, by rw [List.length_cons]; omega, rfl, ?_⟩
    cases p.1 <;> simp [div_eq_mul_inv, mul_comm]

end

/-! ## Markov chains -/

theorem markov_succ {α : Type} (κ : α → PMF α) (i : ℕ) (a : α) :
    markov κ (i + 1) a = (markov κ i a).bind κ := by
  induction i generalizing a with
  | zero => simp [markov]
  | succ i ih => exact (congrArg (κ a).bind (funext ih)).trans (PMF.bind_bind ..).symm

/-! ## Signs that are chosen at random -/

/-- The uniform distribution on `[0, 1)`. -/
@[expose] noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure unitUniform := ⟨by simp [unitUniform]⟩

theorem measurable_cmp (p : ℝ) : Measurable fun u : ℝ => decide (p ≤ u) :=
  measurable_to_bool (by convert measurableSet_Ici (a := p); ext; simp)

/-- A dual step is performed if the uniform number is less than `p`. -/
theorem map_cmp (p : ℝ) : unitUniform.map (fun u => decide (p ≤ u)) = (sign p).toMeasure := by
  have below : unitUniform (Set.Iio p) = min 1 (.ofReal p) := by
    rw [unitUniform, Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ico_inter_Iio, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_min, ENNReal.ofReal_one]
  have above : unitUniform (Set.Ici p) = 1 - min 1 (.ofReal p) := by
    rw [← below, ← prob_compl_eq_one_sub measurableSet_Iio, Set.compl_Iio]
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_cmp p) (.singleton b), PMF.toMeasure_apply_singleton _ _ (.singleton b)]
  cases b
  · exact (congrArg unitUniform (Set.ext fun u => by simp)).trans below
  · exact (congrArg unitUniform (Set.ext fun u => by simp)).trans above

/-- If `p` is a multiple of `2^(-k)`, the comparison depends only on the first `k` binary digits of the number. -/
theorem div_two_pow_le_iff_floor (m : ℤ) (k : ℕ) (u : ℝ) :
    (m / 2 ^ k : ℝ) ≤ u ↔ (m / 2 ^ k : ℝ) ≤ ⌊u * 2 ^ k⌋ / 2 ^ k := by
  rw [div_le_div_iff_of_pos_right (by positivity), Int.cast_le, Int.le_floor, div_le_iff₀ (by positivity)]

/-- The coins: independent uniform numbers in `[0, 1)`, one for each step. -/
@[expose] noncomputable def uniforms : Measure (ℕ → ℝ) := .infinitePi fun _ => unitUniform

instance : IsProbabilityMeasure uniforms := inferInstanceAs (IsProbabilityMeasure (.infinitePi _))

namespace RandStrategy

variable (ρ : RandStrategy E) (X : Submodule ℤ E)

/-- The choices for the coins `u`: the sign is `-` if the uniform number of the step is less than `p`. -/
@[expose] noncomputable def fix (u : ℕ → ℝ) : Strategy E where
  go := ρ.go
  sign h := decide (ρ.p h ≤ u h.length)
  s h := ρ.s h (decide (ρ.p h ≤ u h.length))

/-- The distribution of the history after `i` steps of the peeling of `X` with these coins. -/
@[expose] noncomputable def law (i : ℕ) : PMF (Hist E) := .avg uniforms fun u => traj X (ρ.fix u) i

variable {ρ X} {f : Hist E → ℝ≥0∞}

/-- The expectation of `f` after `i` further steps. -/
private noncomputable def later (κ : Hist E → PMF (Hist E)) (f : Hist E → ℝ≥0∞) (i : ℕ) (h : Hist E) : ℝ≥0∞ :=
  ∑' g, markov κ i h g * f g

/-- The indicator of the event that the comparison of `y` with `p` gives the sign `ς`. -/
private noncomputable def hit (p : ℝ) (ς : Bool) (y : ℝ) : ℝ≥0∞ := if decide (p ≤ y) = ς then 1 else 0

private theorem measurable_hit (p : ℝ) (ς : Bool) : Measurable (hit p ς) :=
  .ite (measurable_cmp p (.singleton ς)) measurable_const measurable_const

private theorem lintegral_hit (p : ℝ) (ς : Bool) : ∫⁻ y, hit p ς y ∂unitUniform = sign p ς := by
  rw [← PMF.toMeasure_apply_singleton _ _ (.singleton ς), ← map_cmp,
    Measure.map_apply (measurable_cmp p) (.singleton ς), ← lintegral_indicator_one (measurable_cmp p (.singleton ς))]
  exact lintegral_congr fun y => by simp [hit, Set.indicator]

open Classical in
private theorem later_fix_succ (u i h) : later (peelStep X (ρ.fix u)) f (i + 1) h =
    if Defined X h ∧ ρ.go h then ∑ ς, hit (ρ.p h) ς (u h.length) *
      ∑' x, cosetLaw (side (block X h) ς) (ρ.s h ς) 0 x * later (peelStep X (ρ.fix u)) f i ((ς, x) :: h)
    else later (peelStep X (ρ.fix u)) f i h := by
  simp only [later, markov, PMF.tsum_bind_mul]
  rw [peelStep]
  split_ifs with go go' go'
  · have other (ς) (ne : ς ≠ (ρ.fix u).sign h) : hit (ρ.p h) ς (u h.length) = 0 := ite_eq_right ne.symm
    rw [PMF.tsum_map_mul, Finset.sum_eq_single _ (fun ς _ ne => by rw [other ς ne, zero_mul]) (by simp)]
    simp [hit, fix]
  · exact (go' go).elim
  · exact (go go').elim
  · exact PMF.tsum_pure_mul ..

private theorem tsum_mul_eq_support {γ : Type} (μ : PMF γ) (g : γ → ℝ≥0∞) :
    ∑' x, μ x * g x = ∑' x : μ.support, μ x * g x :=
  (tsum_subtype_eq_of_support_subset (f := fun x => μ x * g x) (Function.support_mul_subset_left ..)).symm

private theorem measurable_tsum_mul {γ Ω : Type} {m : MeasurableSpace Ω} (μ : PMF γ) {g : γ → Ω → ℝ≥0∞}
    (hg : ∀ x, Measurable (g x)) : Measurable fun ω => ∑' x, μ x * g x ω := by
  have countable := μ.support_countable.to_subtype
  simp only [tsum_mul_eq_support]
  exact .tsum fun x => (hg x).const_mul _

private theorem lintegral_tsum_mul {γ Ω : Type} [MeasurableSpace Ω] (μ : PMF γ) (Q : Measure Ω) {g : γ → Ω → ℝ≥0∞}
    (hg : ∀ x, Measurable (g x)) : ∫⁻ ω, ∑' x, μ x * g x ω ∂Q = ∑' x, μ x * ∫⁻ ω, g x ω ∂Q := by
  have countable := μ.support_countable.to_subtype
  simp only [tsum_mul_eq_support]
  rw [lintegral_tsum fun x : μ.support => ((hg x).const_mul _).aemeasurable]
  exact tsum_congr fun x => lintegral_const_mul _ (hg x)

/-- The further steps read the coins of these steps only. -/
private theorem measurable_later {Ω : Type} {m : MeasurableSpace Ω} {u : Ω → ℕ → ℝ} :
    ∀ i h, (∀ j, h.length ≤ j → Measurable (u · j)) → Measurable fun ω => later (peelStep X (ρ.fix (u ω))) f i h
  | 0, _, _ => by simp [later, markov]
  | i + 1, h, hu => by
    simp only [later_fix_succ]
    split_ifs
    · refine Finset.measurable_fun_sum _ fun ς _ => .mul ?_ (?_)
      · exact (measurable_hit _ ς).comp (hu _ le_rfl)
      · exact measurable_tsum_mul _ fun x => measurable_later i _ fun j hj => hu j (Nat.le_of_succ_le hj)
    · exact measurable_later i h hu

/-- The events that are determined by the coins with the numbers in `s`. -/
private abbrev coinsOf (s : Set ℕ) : MeasurableSpace (ℕ → ℝ) := ⨆ j ∈ s, .comap (fun u : ℕ → ℝ => u j) inferInstance

private theorem measurable_coin {s : Set ℕ} {j} (hj : j ∈ s) : Measurable[coinsOf s] fun u => u j :=
  .of_comap_le (le_iSup₂_of_le j hj le_rfl)

private theorem coinsOf_le (s : Set ℕ) : coinsOf s ≤ MeasurableSpace.pi :=
  iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

/-- The sign of a step is independent of the later coins. -/
private theorem lintegral_sign_mul (p : ℝ) (k : ℕ) (ς : Bool) {g : (ℕ → ℝ) → ℝ≥0∞}
    (hg : Measurable[coinsOf (Set.Ioi k)] g) :
    ∫⁻ u, hit p ς (u k) * g u ∂uniforms = sign p ς * ∫⁻ u, g u ∂uniforms := by
  have indep : Indep (coinsOf {k}) (coinsOf (Set.Ioi k)) uniforms :=
    indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le)
      (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id).iIndep (by simp)
  have own : Measurable[coinsOf {k}] fun u => hit p ς (u k) := (measurable_hit p ς).comp (measurable_coin rfl)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (coinsOf_le _) (coinsOf_le _) indep
    own hg, ← lintegral_hit]
  exact congrArg (· * _) ((measurePreserving_eval_infinitePi _ k).lintegral_comp (measurable_hit p ς))

private theorem lintegral_later : ∀ i h,
    ∫⁻ u, later (peelStep X (ρ.fix u)) f i h ∂uniforms = later (ρ.step X) f i h
  | 0, _ => by simp [later, markov]
  | i + 1, h => by
    have meas (s : Set ℕ) (hs : Set.Ioi h.length ⊆ s) ς x :
        Measurable[coinsOf s] fun u => later (peelStep X (ρ.fix u)) f i ((ς, x) :: h) :=
      measurable_later i _ fun j hj => measurable_coin (hs hj)
    simp only [later_fix_succ]
    rw [later, markov, PMF.tsum_bind_mul, step]
    split_ifs
    · have all ς x := (meas .univ (Set.subset_univ _) ς x).mono (coinsOf_le _) le_rfl
      rw [PMF.tsum_bind_mul, tsum_fintype, lintegral_finsetSum _ fun ς _ =>
        ((measurable_hit _ ς).fun_comp (measurable_pi_apply _)).fun_mul (measurable_tsum_mul _ (all ς))]
      refine Finset.sum_congr rfl fun ς _ => ?_
      rw [lintegral_sign_mul _ _ _ (measurable_tsum_mul _ (meas _ subset_rfl ς)), lintegral_tsum_mul _ _ (all ς),
        PMF.tsum_map_mul]
      simp only [lintegral_later i]
      rfl
    · exact (lintegral_later i h).trans (PMF.tsum_pure_mul ..).symm

private theorem markov_step_apply (i : ℕ) (A : Set (Hist E)) :
    (markov (ρ.step X) i []).toOuterMeasure A = ∫⁻ u, (traj X (ρ.fix u) i).toOuterMeasure A ∂uniforms := by
  simpa [later, PMF.toOuterMeasure_apply, Set.indicator, traj] using
    (lintegral_later (ρ := ρ) (X := X) (f := A.indicator 1) i []).symm

/-- The coin of a step may be drawn in this step. -/
theorem law_eq_markov (i : ℕ) : ρ.law X i = markov (ρ.step X) i [] := by
  have weight (h) : ∫⁻ u, traj X (ρ.fix u) i h ∂uniforms = markov (ρ.step X) i [] h := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using (markov_step_apply i {h}).symm
  have total : HasSum (fun h => ∫⁻ u, traj X (ρ.fix u) i h ∂uniforms) 1 := by
    simpa only [weight] using (markov (ρ.step X) i []).hasSum_coe_one
  exact PMF.ext fun h => (congrArg (fun μ : PMF _ => μ h) (dite_eq_left total)).trans (weight h)

/-- The probability of an event is the mean over the coins of its probability for fixed coins. -/
theorem law_apply (i : ℕ) (A : Set (Hist E)) :
    (ρ.law X i).toOuterMeasure A = ∫⁻ u, (traj X (ρ.fix u) i).toOuterMeasure A ∂uniforms := by
  rw [law_eq_markov, markov_step_apply]

end RandStrategy

end QL.P03

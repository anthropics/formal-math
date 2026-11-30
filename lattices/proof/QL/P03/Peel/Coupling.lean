/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Peel.Chain
import QL.P03.Peel.Algorithm
import QL.P03.Peel.TransferClose
public import QL.Prob.Coupling.Pmf
import QL.Lattice.Gauss.Law.Basic
import QL.Analysis.Matrix.OpNorm
public import QL.P03.Peel.Peeling
import QL.Num.Real.LogNear
import QL.Num.Logs.Basic

/-! # Paper 3: good peelings (Definition 17.11) and the proof of Proposition B.4

The idealized peeling of a Haar-random lattice `Y` is good with high probability, and it is coupled with the peeling of
the perturbed lattice `X`. -/

public section

namespace QL.P03

open MeasureTheory Module Euclid P02 Haar Real Matrix
open PMF (Coupled)
open scoped ENNReal Matrix.Norms.L2Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-! ## Fair steps -/

/-- What follows for the peeling of `X` (end of Appendix B.3). -/
structure FairStep (Λ : Submodule ℤ E) (s : ℝ) (x : E) : Prop where
  prim : IsPrim Λ x
  conc : Conc (s ^ 2) (latticeRank Λ) x
  bal : Balanced 8.28 Λ

/-- All `N` steps of the peeling and its last block are fair. -/
@[expose] def AllFair (N : ℕ) (c : RandStrategy E) (X : Submodule ℤ E) (h : Hist E) : Prop :=
  h.length = N ∧ AllSteps FairStep c X h ∧ Balanced 8.28 (block X h)

/-! ## The step «Haar-random lattices» of the proof of Lemma 17.12 -/

section
variable {P : PeelPar n} {t s : ℝ} {X Λ : Submodule ℤ E} {h : Hist E} {x : E} {i r : ℕ}

/-- The first `i` steps are good; in step 1 of Peel the signs are `+`. -/
private structure GoodUpTo (P : PeelPar n) (t : ℝ) (X : Submodule ℤ E) (i : ℕ) (h : Hist E) : Prop where
  length : h.length = i
  good : AllSteps GoodStep (P.strategy t 0 (covolume X)) X h
  plus : h.All fun h ς _ => P.r₁ < n - h.length → ς = true

private theorem AllSteps.defined {c : RandStrategy E} (good : AllSteps GoodStep c X h) : Defined X h :=
  good.mono fun _ _ _ => (·.prim)

/-- The five events of Lemma 17.6 in rank `r`. -/
private def Flaw (r : ℕ) : Fin 5 → Submodule ℤ E → ℝ → E → Prop :=
  ![fun Λ s x => 8 * normalizedDet Λ ≤ s ∧ x = 0, fun Λ _ x => x ≠ 0 ∧ ¬IsPrim Λ x, fun _ s x => 0.99 * s * √r < ‖x‖,
    fun Λ s x => IsPrim Λ x ∧ ‖x‖ ^ 2 ≤ 0.26 * s ^ 2 * r / (2 * π),
    fun Λ _ _ => 8.27 * √r * normalizedDet Λ < successiveMinimum Λ r]

/-- The bounds of Lemma 17.6 for their probabilities. -/
private noncomputable def flawBound (r : ℕ) : Fin 5 → ℝ≥0∞ :=
  ![8⁻¹ ^ r, 2⁻¹ ^ (r - 1), .ofReal (0.2 ^ r), .ofReal (0.74 ^ r), 2⁻¹ ^ r]

/-- The probability that one of the first `i` steps is not good. -/
private noncomputable def notGood (P : PeelPar n) (t : ℝ) (X : Submodule ℤ E) (i : ℕ) : ℝ≥0∞ :=
  ((P.strategy t 0 (covolume X)).law X i).toOuterMeasure {h | ¬GoodUpTo P t X i h}

/-- `R` holds in the step `i + 1`. -/
private def DrawnBy (i : ℕ) (R : Submodule ℤ E → ℝ → E → Prop) (c : RandStrategy E) (X : Submodule ℤ E) (h : Hist E) :
    Prop := ∃ ς x h', h = (ς, x) :: h' ∧ h'.length = i ∧ R (side (block X h') ς) (c.s h' ς) x

/-- The probability that `R` holds in the step `i + 1`. -/
private noncomputable def drawnProb (P : PeelPar n) (t : ℝ) (X : Submodule ℤ E) (i : ℕ)
    (R : Submodule ℤ E → ℝ → E → Prop) : ℝ≥0∞ :=
  ((P.strategy t 0 (covolume X)).law X (i + 1)).toOuterMeasure {h | DrawnBy i R (P.strategy t 0 (covolume X)) X h}

private theorem drawnProb_eq {R} : drawnProb P t X i R = ∫⁻ u, (traj X ((P.strategy t 0 (covolume X)).fix u)
    (i + 1)).toOuterMeasure {h | Drawn i R ((P.strategy t 0 (covolume X)).fix u) X h} ∂uniforms := by
  refine (RandStrategy.law_apply ..).trans (lintegral_congr fun u => ?_)
  refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ (Set.ext fun h => and_congr_left fun mem => ?_)
  refine exists₃_congr fun ς x h' => and_congr_right ?_
  rintro rfl
  obtain rfl : ς = _ := (of_mem_traj mem).2.2
  rfl

omit [FiniteDimensional ℝ E] in
private theorem goodStep_of_not_flaw (rank : latticeRank Λ = r) (wide : 8 * normalizedDet Λ ≤ s)
    (none : ∀ k, ¬Flaw r k Λ s x) :
    GoodStep Λ s x := by
  subst rank
  have nonzero : x ≠ 0 := fun zero => none 0 ⟨wide, zero⟩
  have prim : IsPrim Λ x := not_not.1 fun imprimitive => none 1 ⟨nonzero, imprimitive⟩
  have short : ‖x‖ ≤ 0.99 * s * √(latticeRank Λ) := not_lt.1 (none 2)
  exact ⟨prim, not_le.1 fun le => none 3 ⟨prim, le⟩, by logs [norm_pos_iff.2 nonzero], not_lt.1 (none 4)⟩

/-- «`2^w/√nb ≥ 8.3 ω r_*/√nb ≥ 8`» -/
private theorem eight_mul_sqrt_le (hP : P.Valid) (hr : r ≤ n) : 8 * √r ≤ 2 ^ P.w :=
  calc 8 * √r ≤ 8 * √P.nb := by gcongr; exact hr.trans hP.le
    _ ≤ 8.3 * omega P.nb * rstar P.nb := by logs [hP.one_le_omega, le_rstar_sq P.nb]
    _ ≤ 8.3 * omega P.nb * P.r₁ * P.γ := by logs [hP.one_le, hP.rstar_le, hP.forty_le]
    _ ≤ 2 ^ P.w := hP.pow

variable (hP : P.Valid) (ht : P.w ≤ t) (hX : IsDiscreteLattice X) (hn : latticeRank X = n)
include hP ht hX hn

/-- A good vector of step 1 is longer than `nd(X)`. -/
private theorem nd_le_norm {ς} (hh : Defined X h) (first : P.r₁ < n - h.length)
    (step : GoodStep (side (block X h) ς) ((P.strategy t 0 (covolume X)).s h ς) x) : normalizedDet X ≤ ‖x‖ := by
  have long := step.lt
  rw [strategy_s hX hn hh, hh.rk_side hX hn, ite_eq_left first] at long
  logs [hP.seven, hX.nd_pos, norm_pos_iff.2 step.prim.1, 0 < n - h.length]

/-- As long as the earlier steps of the peeling are good, `U ≤ 0` in step 1. -/
private theorem vol_le (hh : GoodUpTo P t X i h) (first : P.r₁ < n - i) :
    vol (covolume X) h ≤ normalizedDet X ^ (n - i) := by
  induction h generalizing i with
  | nil =>
    rw [← hh.length, ← hn]
    exact hX.nd_pow.ge
  | cons p h ih =>
    obtain ⟨rfl, ⟨good, step⟩, plus, sign_eq⟩ := hh
    rw [List.length_cons] at first ⊢
    have first' : P.r₁ < n - h.length := by omega
    have nd_pos := hX.nd_pos
    have le_norm : normalizedDet X ≤ ‖p.2‖ := nd_le_norm hP ht hX hn (AllSteps.defined good) first' step
    rw [vol, sign_eq first', Bool.cond_true, div_le_iff₀ (nd_pos.trans_le le_norm)]
    calc _ ≤ normalizedDet X ^ (n - h.length) := ih ⟨rfl, good, plus⟩ first'
      _ = normalizedDet X ^ (n - (h.length + 1)) * normalizedDet X := by
        rw [← pow_succ, ← Nat.sub_add_comm (by omega), Nat.succ_sub_succ]
      _ ≤ _ := by gcongr

/-- The ratio of the width to the normalized determinant is at least `8`. -/
private theorem eight_mul_nd_le (hh : GoodUpTo P t X i h) (lt : i < n) {ς : Bool} (hς : P.r₁ < n - i → ς = true) :
    8 * normalizedDet (side (block X h) ς) ≤ (P.strategy t 0 (covolume X)).s h ς := by
  have defined := hh.good.defined
  obtain ⟨hM, -, -, vol_eq⟩ := defined.block_spec hX
  have eight := eight_mul_sqrt_le hP (Nat.sub_le n i)
  have side_pos := (isLat_side hM ς).nd_pos
  rw [strategy_s hX hn defined, hh.length, le_div_iff₀ (sqrt_pos.2 (Nat.cast_pos.2 (by omega))), mul_right_comm]
  split_ifs with first
  · have rank : latticeRank (block X h) = n - i := hh.length ▸ defined.rk_side hX hn true
    have nd_le := vol_le hP ht hX hn hh first
    rw [← vol_eq, ← hM.nd_pow, rank, pow_le_pow_iff_left₀ hM.nd_pos.le hX.nd_pos.le (by omega)] at nd_le
    obtain rfl := hς first
    exact mul_le_mul (eight.trans (rpow_le_rpow_of_exponent_le one_le_two ht)) nd_le side_pos.le (by positivity)
  · gcongr

/-- After good steps, the step in rank `r` is good or has one of the five flaws. -/
private theorem exists_flaw (hr : r + i = n) (le : rstar P.nb ≤ r) (hh : GoodUpTo P t X i h) {g}
    (mem : g ∈ ((P.strategy t 0 (covolume X)).step X h).support) (bad : ¬GoodUpTo P t X (i + 1) g) :
    ∃ k, DrawnBy i (Flaw r k) (P.strategy t 0 (covolume X)) X g := by
  have ranks := hP.ranks
  have length := hh.length
  have go : (P.strategy t 0 (covolume X)).go h := by simp only [PeelPar.strategy]; omega
  simp only [RandStrategy.step, ite_eq_left (And.intro hh.good.defined go), PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at mem
  obtain ⟨ς, possible, x, -, rfl⟩ := mem
  have plus (first : P.r₁ < n - i) : ς = true := by
    cases ς
    · simp [PeelPar.strategy, length, first, sign] at possible
    · rfl
  have rank : latticeRank (side (block X h) ς) = r := (hh.good.defined.rk_side hX hn ς).trans (by omega)
  by_contra! none
  have good := goodStep_of_not_flaw rank (eight_mul_nd_le hP ht hX hn hh (by omega) plus)
    fun k flaw => none k ⟨ς, x, h, rfl, length, flaw⟩
  exact bad ⟨congrArg (· + 1) length, ⟨hh.good, good⟩, hh.plus, fun first => plus (length ▸ first)⟩

/-- The step in rank `r` is the first that is not good. -/
private theorem notGood_succ_le (hr : r + i = n) (le : rstar P.nb ≤ r) :
    notGood P t X (i + 1) ≤ notGood P t X i + ∑ k, drawnProb P t X i (Flaw r k) := by
  refine le_trans ?_ (add_le_add_right (measure_iUnion_fintype_le ..) _)
  rw [notGood, notGood, ← tsum_mul_ite (RandStrategy.law _ X i)]
  simp only [RandStrategy.law_eq_markov, markov_succ, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun h => mul_le_mul_right ?_ _
  by_cases hh : GoodUpTo P t X i h
  · exact le_add_left (PMF.toOuterMeasure_mono _ fun g ⟨bad, mem⟩ =>
      Set.mem_iUnion.2 (exists_flaw hP ht hX hn hr le hh mem bad))
  · rw [ite_eq_left hh, ← PMF.ofReal_pr]
    exact (ENNReal.ofReal_le_one.2 (PMF.pr_le_one ..)).trans le_self_add

omit ht in
/-- A step or the last block is not good. -/
private theorem badProb_le :
    badProb P t X ≤ notGood P t X P.steps + ∫⁻ u, (traj X ((P.strategy t 0 (covolume X)).fix u) P.steps).toOuterMeasure
    {h | Ended P.steps (fun Λ => 8.27 * √(rstar P.nb - 1 : ℕ) * normalizedDet Λ < successiveMinimum Λ (rstar P.nb - 1))
      ((P.strategy t 0 (covolume X)).fix u) X h} ∂uniforms := by
  let last := {h | Ended P.steps
    (fun Λ => 8.27 * √(rstar P.nb - 1 : ℕ) * normalizedDet Λ < successiveMinimum Λ (rstar P.nb - 1))
    ((P.strategy t 0 (covolume X)).fix 0) X h}
  rw [badProb, ← RandStrategy.law_eq_markov]
  refine ((PMF.toOuterMeasure_mono _ ?_).trans (measure_union_le _ last)).trans_eq
    (congrArg _ (RandStrategy.law_apply ..))
  rintro h ⟨bad, -⟩
  refine or_iff_not_imp_left.2 fun good => ?_
  obtain ⟨length, good, -⟩ : GoodUpTo P t X P.steps h := not_not.1 good
  have ranks := hP.ranks
  have steps : h.length = n + 1 - rstar P.nb := length
  have rank : latticeRank (block X h) = rstar P.nb - 1 := (good.defined.rk_side hX hn true).trans (by omega)
  refine ⟨length, good.defined, fun go => ?_, not_le.1 fun bal => bad ⟨length, good, by rwa [Balanced, rank]⟩⟩
  simp only [PeelPar.strategy, RandStrategy.fix] at go
  omega

end

/-- The sum of this bound and the bound `2^(-r)` is at most `1.01 · 0.74^r`. -/
private theorem sum_flawBound_le {r : ℕ} (hr : 39 ≤ r) : ∑ k, flawBound r k + 2⁻¹ ^ r ≤ .ofReal (1.01 * 0.74 ^ r) := by
  have eighth : (8⁻¹ : ℝ≥0∞) ^ r ≤ 2⁻¹ ^ r := by gcongr; norm_num
  have fifth : (0.2 : ℝ) ^ r ≤ 2⁻¹ ^ r := by logs
  have double : (2⁻¹ : ℝ) ^ (r - 1) = 2 * 2⁻¹ ^ r := by logs
  have half : (2⁻¹ : ℝ) ^ r ≤ 1 / 600 * 0.74 ^ r := by logs
  simp only [flawBound, Fin.sum_univ_five, cons_val_zero, cons_val_one, cons_val]
  grw [eighth]
  simp (disch := positivity) only [← ofReal_inv_two_pow, ← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Each rank occurs once; so these sums add up. -/
private theorem add_sum_le {r : ℕ} {a b : ℝ≥0∞} (hr : 39 ≤ r) (le : r ≤ n) (step : a ≤ b + ∑ k, flawBound r k)
    (hb : b + ∑ k ∈ Finset.Icc (r + 1) n, 2⁻¹ ^ k ≤ .ofReal (1.01 / 0.26 * 0.74 ^ (r + 1))) :
    a + ∑ k ∈ Finset.Icc r n, 2⁻¹ ^ k ≤ .ofReal (1.01 / 0.26 * 0.74 ^ r) := by
  rw [← Finset.sum_Ioc_add_eq_sum_Icc le, ← Finset.Icc_add_one_left_eq_Ioc]
  calc _ ≤ b + ∑ k ∈ Finset.Icc (r + 1) n, 2⁻¹ ^ k + (∑ k, flawBound r k + 2⁻¹ ^ r) := by grw [step, add_add_add_comm]
    _ ≤ .ofReal (1.01 / 0.26 * 0.74 ^ (r + 1)) + .ofReal (1.01 * 0.74 ^ r) := add_le_add hb (sum_flawBound_le hr)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), pow_succ]
        ring_nf

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem valid_strategy {P : PeelPar n} (hP : P.Valid) (t : ℝ) {v : ℝ} (hv : 0 < v) {m : ℕ} (hm : m = n)
    (u : ℕ → ℝ) : ((P.strategy t 0 v).fix u : Strategy E).Valid m := by
  have large := hP.forty_le
  refine ⟨fun h go => ?_, fun h go ne => ?_⟩ <;> replace go : h.length + rstar P.nb ≤ n := go
  · omega
  suffices ∀ ς, 0 < (P.strategy t 0 v).s h ς from this _
  intro ς
  simp only [PeelPar.strategy]
  have rank_pos : 0 < n - h.length := by omega
  split_ifs
  · positivity
  · cases ς <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity

section
variable [MeasurableSpace E] [BorelSpace E] {Ω : Type} [MeasurableSpace Ω] {P : PeelPar n}
  {t : ℝ} {Q : Measure Ω} {Y : Ω → Submodule ℤ E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measurable_vol (i : ℕ) :
    Measurable fun p : (ℝ × (ℕ → ℝ)) × (Fin i → Bool × E) => vol p.1.1 (List.ofFn p.2) := by
  induction i with
  | zero => simpa [vol] using measurable_fst.fst
  | succ i ih =>
    have tail := ih.comp (f := fun p : (ℝ × (ℕ → ℝ)) × (Fin (i + 1) → Bool × E) => (p.1, fun j : Fin i => p.2 j.succ))
      (by fun_prop)
    simp only [List.ofFn_succ, vol, Bool.cond_eq_ite]
    exact .ite (measurableSet_eq_fun (by fun_prop) measurable_const) (tail.div (by fun_prop)) (tail.mul (by fun_prop))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem stratMeas_strategy :
    StratMeas fun p : ℝ × (ℕ → ℝ) => ((P.strategy t 0 p.1).fix p.2 : Strategy E) := by
  have prob i : Measurable fun p : (ℝ × (ℕ → ℝ)) × (Fin i → Bool × E) => (P.strategy t 0 p.1.1).p (List.ofFn p.2) := by
    have vol := measurable_vol (E := E) i
    simp only [PeelPar.strategy, List.length_ofFn, logb]
    split_ifs <;> fun_prop
  have width i ς :
      Measurable fun p : (ℝ × (ℕ → ℝ)) × (Fin i → Bool × E) => (P.strategy t 0 p.1.1).s (List.ofFn p.2) ς := by
    have vol := measurable_vol (E := E) i
    simp only [PeelPar.strategy, List.length_ofFn]
    split_ifs
    · fun_prop
    · cases ς <;> simp only [Bool.cond_true, Bool.cond_false] <;> fun_prop
  have sign i : Measurable fun p : (ℝ × (ℕ → ℝ)) × (Fin i → Bool × E) =>
      ((P.strategy t 0 p.1.1).fix p.1.2).sign (List.ofFn p.2) := by
    simp only [RandStrategy.fix, List.length_ofFn]
    exact measurable_to_bool (by simpa [Set.preimage] using measurableSet_le (prob i) (by fun_prop))
  exact ⟨fun i => by simp [PeelPar.strategy, RandStrategy.fix], sign, fun i => measurable_at_sign (width i) (sign i)⟩

variable (hP : P.Valid) (hE : finrank ℝ E = n) (ht : P.w ≤ t) [IsProbabilityMeasure Q]
  (hY : UpToScaling Q Y)
include hP hE hY

omit [FiniteDimensional ℝ E] in
/-- The idealized choices define a peeling. -/
private theorem peeling_strategy : Peeling Q Y uniforms fun p => (P.strategy t 0 p.1).fix p.2 :=
  have ranks := hP.ranks
  ⟨inferInstance, inferInstance, hY, by omega, stratMeas_strategy, fun _ u hv => valid_strategy hP t hv hE u⟩

private theorem measurable_flaw (i r k) : Measurable fun ω => drawnProb P t (Y ω) i (Flaw r k) := by
  have events : EvMeas (Flaw (E := E) r k) := by
    fin_cases k
    exacts [evMeas_zero, evMeas_prim, evMeas_long, evMeas_short, evMeas_bal]
  simpa only [drawnProb_eq] using (peeling_strategy hP hE hY).measurable_drawn events

/-- Lemma 17.6 for the idealized peeling. -/
private theorem lintegral_flaw_le {i r : ℕ} (hr : r + i = n) (k) :
    ∫⁻ ω, drawnProb P t (Y ω) i (Flaw r k) ∂Q ≤ flawBound r k := by
  have peeling := peeling_strategy (t := t) hP hE hY
  have rank : r + i = finrank ℝ E := hr.trans hE.symm
  have bound : peelPr Q Y uniforms (fun p => (P.strategy t 0 p.1).fix p.2) (i + 1) (Drawn i (Flaw r k)) ≤
      flawBound r k := by
    fin_cases k
    exacts [peeling.zero rank, peeling.prim rank, peeling.long rank, peeling.short rank, peeling.bal rank]
  simpa only [drawnProb_eq, peelPr] using bound

include ht

private theorem lintegral_notGood_le (i : ℕ) {r : ℕ} (hr : r + i = n + 1) (le : rstar P.nb ≤ r) :
    ∫⁻ ω, notGood P t (Y ω) i ∂Q + ∑ k ∈ Finset.Icc r n, 2⁻¹ ^ k ≤ .ofReal (1.01 / 0.26 * 0.74 ^ r) := by
  have large := hP.forty_le
  have isLat := (peeling_strategy (t := t) hP hE hY).isLat
  induction i generalizing r with
  | zero =>
    have good (ω) : GoodUpTo P t (Y ω) 0 [] := ⟨rfl, trivial, trivial⟩
    simp [notGood, RandStrategy.law_eq_markov, markov, good, Finset.Icc_eq_empty (show ¬r ≤ n by omega)]
  | succ i ih =>
    refine add_sum_le (by omega) (by omega) ?_ (ih (by omega) (by omega))
    calc _ ≤ ∫⁻ ω, notGood P t (Y ω) i + ∑ k, drawnProb P t (Y ω) i (Flaw r k) ∂Q :=
          lintegral_mono fun ω => notGood_succ_le hP ht (isLat ω).1 ((isLat ω).2.trans hE) (by omega) le
      _ = ∫⁻ ω, notGood P t (Y ω) i ∂Q + ∑ k, ∫⁻ ω, drawnProb P t (Y ω) i (Flaw r k) ∂Q := by
          rw [lintegral_add_right _ (Finset.measurable_sum _ fun k _ => measurable_flaw hP hE hY i r k),
            lintegral_finsetSum _ fun k _ => measurable_flaw hP hE hY i r k]
      _ ≤ _ := by gcongr with k; exact lintegral_flaw_le hP hE hY (by omega) k

omit hP hE ht hY

/-- PAPER. P03, the step «Haar-random lattices» in the proof of Lemma 17.12: the probabilities that a step or the last
block is not good, and the bounds `2^(-r)` for the runs of `𝒜`, add up to at most `5.3 · 0.74^(r_*)`. -/
theorem lintegral_badProb_le {Q : Measure Ω} [IsProbabilityMeasure Q] (hP : P.Valid) (hE : finrank ℝ E = n)
    (ht : P.w ≤ t) (hY : UpToScaling Q Y) :
    ∫⁻ ω, badProb P t (Y ω) ∂Q + ∑ r ∈ Finset.Icc (rstar P.nb - 1) n, 2⁻¹ ^ r ≤ .ofReal (5.3 * 0.74 ^ rstar P.nb) := by
  have peeling := peeling_strategy (t := t) hP hE hY
  have ranks := hP.ranks
  have steps : rstar P.nb - 1 + P.steps = finrank ℝ E := by unfold PeelPar.steps; omega
  have measurable_last := peeling.measurable_ended (i := P.steps)
    (R := fun Λ => 8.27 * √(rstar P.nb - 1 : ℕ) * normalizedDet Λ < successiveMinimum Λ (rstar P.nb - 1))
      measurableSet_bal
  have last_le := peeling.bal_last steps
  rw [peelPr] at last_le
  have bad_le : ∫⁻ ω, badProb P t (Y ω) ∂Q ≤ ∫⁻ ω, notGood P t (Y ω) P.steps ∂Q + 2⁻¹ ^ (rstar P.nb - 1) := by
    grw [lintegral_mono fun ω => badProb_le hP (peeling.isLat ω).1 ((peeling.isLat ω).2.trans hE),
      lintegral_add_right _ measurable_last, last_le]
  obtain ⟨r, hr⟩ : ∃ r, rstar P.nb = r + 1 := ⟨rstar P.nb - 1, by omega⟩
  have last_bound : (2⁻¹ : ℝ≥0∞) ^ r ≤ ∑ k, flawBound r k :=
    Finset.single_le_sum (f := flawBound r) (fun _ _ => zero_le) (Finset.mem_univ 4)
  have steps_le := lintegral_notGood_le hP hE ht hY P.steps (r := r + 1) (by omega) hr.le
  rw [hr, Nat.add_sub_cancel] at bad_le ⊢
  have geometric : (1.01 / 0.26 * 0.74 ^ r : ℝ) ≤ 5.3 * 0.74 ^ (r + 1) := by
    linarith [pow_pos (show (0 : ℝ) < 0.74 by norm_num) r, pow_succ (0.74 : ℝ) r]
  exact (add_sum_le (by omega) (by omega) (bad_le.trans (by gcongr)) steps_le).trans
    (ENNReal.ofReal_le_ofReal geometric)

end

/-! ## Corresponding peelings -/

variable {X Y : Submodule ℤ E}

/-- The choices `c` for `X` follow the rules of Appendix B.3, with the tolerances `ε` and `η`. -/
structure NearStrat (P : PeelPar n) (t ε η : ℝ) (X : Submodule ℤ E) (c : RandStrategy E) : Prop where
  go : ∀ h, c.go h ↔ h.length + rstar P.nb ≤ n
  p : ∀ h, Defined X h → c.go h →
    c.p h ∈ Set.Icc ((P.strategy t η (covolume X)).p h) ((P.strategy t 0 (covolume X)).p h)
  s : ∀ h ς, Defined X h → c.go h →
    c.s h ς ∈ Set.Icc (exp (-ε) * (P.strategy t 0 (covolume X)).s h ς) ((P.strategy t 0 (covolume X)).s h ς)

/-- The vectors of the peeling `stepTill X c A` are sampled from distributions within `η` of the exact ones. -/
@[expose] def NearSamples (X : Submodule ℤ E) (c : RandStrategy E) (A : Hist E → Bool → PMF (Option (PMF E))) (η : ℝ) :
    Prop :=
  ∀ (p : Hist E × Bool) ς, Defined X p.1 → c.go p.1 → ∀ o ∈ (bif p.2 then A p.1 ς else .pure none).support,
    (o.getD (cosetLaw (side (block X p.1) ς) (c.s p.1 ς) 0)).totalVariation
      (cosetLaw (side (block X p.1) ς) (c.s p.1 ς) 0) ≤ η

variable {P : PeelPar n} {t ε η : ℝ} {c : RandStrategy E} {h h' : Hist E}

theorem NearSamples.mono {A η'} (h : NearSamples X c A η) (le : η ≤ η') : NearSamples X c A η' :=
  fun p ς hp go o ho => (h p ς hp go o ho).trans le

/-! ## Couplings of signs and of vectors -/

/-- Both peelings compare their probabilities with the same uniform number. -/
private theorem cpl_sign (p p' : ℝ) : Coupled Eq (sign p) (sign p') |p - p'| := by
  let both (u : ℝ) : Bool × Bool := (decide (p ≤ u), decide (p' ≤ u))
  have measurable : Measurable both := (measurable_cmp p).prodMk (measurable_cmp p')
  have : IsProbabilityMeasure (unitUniform.map both) :=
    ⟨by rw [Measure.map_apply measurable .univ, Set.preimage_univ, measure_univ]⟩
  have differ : both ⁻¹' {z | ¬z.1 = z.2} ⊆ Set.Ico (min p p') (max p p') := fun u hu => by
    simp only [both, Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_decide] at hu
    simp only [Set.mem_Ico, min_le_iff, ← not_le, max_le_iff]
    tauto
  refine ⟨(unitUniform.map both).toPMF, PMF.toMeasure_injective ?_, PMF.toMeasure_injective ?_, ?_⟩
  · rw [← PMF.toMeasure_map _ _ measurable_fst, Measure.toPMF_toMeasure, Measure.map_map measurable_fst measurable,
      ← map_cmp]
    rfl
  · rw [← PMF.toMeasure_map _ _ measurable_snd, Measure.toPMF_toMeasure, Measure.map_map measurable_snd measurable,
      ← map_cmp]
    rfl
  · rw [PMF.prob, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete, Measure.toPMF_toMeasure,
      Measure.map_apply measurable .of_discrete]
    refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ?_
    calc _ ≤ volume (both ⁻¹' {z | ¬z.1 = z.2}) := Measure.restrict_apply_le ..
      _ ≤ volume (Set.Ico (min p p') (max p p')) := measure_mono differ
      _ = _ := by rw [volume_Ico, max_sub_min_eq_abs']

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A sample from `D_(Λ,s)` and one from a distribution close to its image under `g` correspond under `g`. -/
private theorem cpl_draw {Λ Λ' : Submodule ℤ E} (g : Λ ≃+ Λ') {s e : ℝ} {κ : PMF E}
    (h : ((latticeGaussian Λ s 0).map fun y => (g y).1).totalVariation κ ≤ e) :
    Coupled (fun x x' => ∃ y : Λ, y.1 = x ∧ (g y).1 = x') (cosetLaw Λ s 0) κ e := by
  have inverse := Function.leftInverse_invFun (f := fun y => (g y).1) (Subtype.val_injective.comp g.injective)
  rw [cosetLaw_zero, ← (latticeGaussian Λ s 0).map_id, ← inverse.comp_eq_id, ← PMF.map_comp]
  refine .mapL (.mapL (((Coupled.of_tv ..).le h).mono ?_))
  rintro _ image _ - rfl
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 image
  exact ⟨y, congrArg _ (inverse y).symm, rfl⟩

/-! ## The choices after corresponding histories -/

/-- The lattices `Λ` and `Λ'` are related by an `e^(ε/2)`-bi-Lipschitz isomorphism. -/
private def Similar (ε : ℝ) (Λ Λ' : Submodule ℤ E) : Prop := ∃ f : Λ ≃+ Λ', BiLip ε f

/-- What follows from `Corr`. -/
private structure Corr.Spec (ε : ℝ) (Y X : Submodule ℤ E) (h h' : Hist E) : Prop where
  length : h.length = h'.length
  defined : Defined Y h ↔ Defined X h'
  top : Similar ε Y X
  block : Defined Y h → Similar ε (block Y h) (block X h')

private theorem Corr.spec (hY : IsDiscreteLattice Y) (hX : IsDiscreteLattice X) :
    ∀ {h h'}, Corr ε Y X h h' → Spec ε Y X h h'
  | [], [], co => ⟨rfl, iff_of_true trivial trivial, co, fun _ => co⟩
  | p :: h, p' :: h', ⟨co, _, ⟨f, hf, x, drawn, drawn'⟩, block⟩ => by
    have before := co.spec hY hX
    refine ⟨congrArg (· + 1) before.length, ?_, before.top, block⟩
    refine (and_congr_right fun hd => ?_).trans (and_congr_left' before.defined)
    beta_reduce
    rw [← drawn, ← drawn']
    exact hf.isPrim_iff (isLat_side (Defined.block_spec hY hd).1 _)
      (isLat_side ((before.defined.1 hd).block_spec hX).1 _) x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Similar.rk_eq {Λ Λ' : Submodule ℤ E} (h : Similar ε Λ Λ') :
    latticeRank Λ' = latticeRank Λ :=
  h.choose.toIntLinearEquiv.finrank_eq.symm

private theorem Similar.logNear_nd {Λ Λ' : Submodule ℤ E} (h : Similar ε Λ Λ') (hΛ : IsDiscreteLattice Λ) (hε : 0 ≤ ε) :
    LogNear (ε / 2) (normalizedDet Λ') (normalizedDet Λ) :=
  have ⟨lower, upper⟩ := (h.choose_spec.norms hΛ hε).2.2
  .of_bounds (neg_div 2 ε ▸ lower) upper (by positivity) hΛ.nd_pos.le

private theorem abs_clamp_sub_le {a b d : ℝ} (close : |a - b| ≤ d) :
    |min 1 (2 ^ n * max a 0) - min 1 (2 ^ n * max b 0)| ≤ 2 ^ n * d := by
  grw [abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul,
    abs_max_sub_max_le_abs, close, abs_of_pos (by positivity)]

section
variable (hY : IsDiscreteLattice Y) (hX : IsDiscreteLattice X) (hrk : latticeRank Y = n) (hε : 0 ≤ ε)
  (hc : NearStrat P t ε η X c) (co : Corr ε Y X h h') (hd : Defined Y h) (go : h.length + rstar P.nb ≤ n)
include hY hX hε co hd

/-- The numbers `U` of the two peelings differ by at most `ε lg e`. -/
private theorem abs_relU_sub_le : |relU Y (block Y h) - relU X (block X h')| ≤ ε / log 2 := by
  have spec := co.spec hY hX
  have hM := (hd.block_spec hY).1
  have ratio := ((spec.block hd).logNear_nd hM hε).div (spec.top.logNear_nd hY hε)
  rw [relU, relU, logb, logb, ← sub_div, abs_div, abs_of_pos (log_pos one_lt_two), abs_sub_comm]
  gcongr
  exact (ratio.abs_log_sub_le (div_pos hM.nd_pos hY.nd_pos).ne').trans_eq (add_halves ε)

include hrk hc go

/-- The probabilities of a dual step differ by at most `2^n (ε lg e + η)`; the rules have `η = 2^(-5n)`. -/
private theorem abs_p_le (hη : 0 ≤ η) : |(P.strategy t 0 (covolume Y)).p h - c.p h'| ≤ 2 ^ n * (ε / log 2 + η) := by
  have spec := co.spec hY hX
  have hd' := spec.defined.1 hd
  have near := hc.p h' hd' ((hc.go h').2 (spec.length ▸ go))
  simp only [strategy_p hX (spec.top.rk_eq.trans hrk) hd', ← spec.length] at near
  rw [strategy_p hY hrk hd]
  split_ifs at near ⊢
  · rw [near.2.antisymm near.1, sub_self, abs_zero]
    positivity
  obtain ⟨U_ge, U_le⟩ := abs_le.1 (abs_relU_sub_le hY hX hε co hd)
  refine abs_le.2 ⟨le_trans ?_ (sub_le_sub_left near.2 _), le_trans (sub_le_sub_left near.1 _) ?_⟩
  · exact neg_le_of_abs_le (abs_clamp_sub_le (abs_le.2 ⟨by linarith, by linarith⟩))
  · exact le_of_abs_le (abs_clamp_sub_le (abs_le.2 ⟨by linarith, by linarith⟩))

/-- The widths are the same multiples of the normalized determinants, up to a factor in `[e^(-ε), 1]`. -/
private theorem s_mem (ς) : 0 < (P.strategy t 0 (covolume Y)).s h ς ∧
    LogNear (ε + ε / 2) (c.s h' ς) ((P.strategy t 0 (covolume Y)).s h ς) := by
  have spec := co.spec hY hX
  have hd' := spec.defined.1 hd
  have hM := (hd.block_spec hY).1
  have hM' := (hd'.block_spec hX).1
  obtain ⟨g, hg, -⟩ := (spec.block hd).choose_spec.peelOff hM hM' ς
  have root_pos : 0 < √(n - h.length : ℕ) := sqrt_pos.2 (Nat.cast_pos.2 (by have := sixteen_le_rstar P.nb; omega))
  have side_pos := (isLat_side hM ς).nd_pos
  have ⟨pos, exact⟩ : 0 < (P.strategy t 0 (covolume Y)).s h ς ∧
      LogNear (ε / 2) ((P.strategy t 0 (covolume X)).s h' ς) ((P.strategy t 0 (covolume Y)).s h ς) := by
    rw [strategy_s hX (spec.top.rk_eq.trans hrk) hd', strategy_s hY hrk hd, ← spec.length]
    split_ifs <;> refine ⟨by positivity, .div_const (.const_mul ?_ _) _⟩
    exacts [spec.top.logNear_nd hY hε, Similar.logNear_nd ⟨g, hg⟩ (isLat_side hM ς) hε]
  obtain ⟨near_ge, near_le⟩ := hc.s h' ς hd' ((hc.go h').2 (spec.length ▸ go))
  have nonneg := exact.nonneg pos.le
  exact ⟨pos, (LogNear.of_bounds near_ge (near_le.trans (le_mul_of_one_le_left nonneg (one_le_exp hε)))).trans exact⟩

end

/-! ## The perturbation `T` and the good steps -/

/-- The map `y ↦ T y` is `e^(ε/2)`-bi-Lipschitz. -/
theorem exists_biLip_act {T : Matrix (Fin n) (Fin n) ℝ} {Y : Submodule ℤ (Vec (Fin n))} (hn : 1 ≤ n)
    (hT : ‖T - 1‖ ≤ 2⁻¹ ^ (5 * n)) : ∃ f : Y ≃+ linearImage (lin T) Y, BiLip (epsB n) f ∧ ∀ y, (f y).1 = lin T y := by
  have small : (2⁻¹ : ℝ) ^ (5 * n) ≤ 1 / 3 := by logs
  have nonneg : 0 ≤ (2⁻¹ : ℝ) ^ (5 * n) := by positivity
  rw [epsB]
  generalize (2⁻¹ : ℝ) ^ (5 * n) = δ at *
  have close (v : Vec (Fin n)) : |‖lin T v‖ - ‖v‖| ≤ δ * ‖v‖ :=
    calc _ ≤ ‖lin T v - v‖ := abs_norm_sub_norm_le ..
      _ = ‖lin (T - 1) v‖ := by simp [lin]
      _ ≤ _ := by grw [norm_lin_le, hT]
  have shrink : exp (-(3 * δ) / 2) ≤ 1 - δ := by logs [exp_neg_le_quadratic (x := 3 * δ / 2) (by positivity)]
  have grow : 1 + δ ≤ exp (3 * δ / 2) := by logs
  refine exists_biLip_img rfl ⟨exp_pos _, exp_pos _, fun v _ => ?_, fun v _ => ?_⟩
  · grw [shrink, LinearMap.id_apply]; linarith [abs_le.1 (close v)]
  · grw [← grow, LinearMap.id_apply]; linarith [abs_le.1 (close v)]

/-- `a'` differs from `a ≥ 0` by a factor in `[1 - 2^(-4n), 1 + 2^(-4n)]`. -/
@[expose] def NearFactor (n : ℕ) (a a' : ℝ) : Prop := a' ∈ Set.Icc ((1 - 2⁻¹ ^ (4 * n)) * a) ((1 + 2⁻¹ ^ (4 * n)) * a)

/-- The ratio `λ_r(Λ)/nd(Λ)` for a lattice `Λ` of rank `r`. -/
@[expose] noncomputable def shapeRatio (Λ : Submodule ℤ E) : ℝ :=
  successiveMinimum Λ (latticeRank Λ) / normalizedDet Λ

private theorem NearFactor.of_logNear {a a' : ℝ} (hn : 16 ≤ n) (ha : 0 ≤ a) (near : LogNear (2 * epsB n) a' a) :
    NearFactor n a a' := by
  have small : 2 * (2 * epsB n) ≤ 2⁻¹ ^ (4 * n) := by logs [epsB]
  have close := near.abs_sub_le (by linarith [half_pow_le_one (K := ℝ) (4 * n), epsB_pos n])
  grw [small, abs_of_nonneg ha, abs_le] at close
  exact ⟨by linarith, by linarith⟩

private theorem NearFactor.mem {a a' : ℝ} (hn : 16 ≤ n) (ha : 0 ≤ a) (near : NearFactor n a a') :
    a' ∈ Set.Icc (0.9999 * a) (1.0001 * a) := by
  have small : (2⁻¹ : ℝ) ^ (4 * n) ≤ 0.0001 := by logs
  exact ⟨le_trans (by gcongr; linarith) near.1, near.2.trans (by gcongr; linarith)⟩

section
variable {Λ Λ' : Submodule ℤ E} (hn : 16 ≤ n) (hΛ : IsDiscreteLattice Λ) (hΛ' : IsDiscreteLattice Λ')
include hn hΛ hΛ'

/-- These factors do not affect the conclusion, because `8.27 < 8.3`; Appendix B.3 has `8.28`. -/
private theorem Balanced.of_near (rank : latticeRank Λ' = latticeRank Λ)
    (near : NearFactor n (shapeRatio Λ) (shapeRatio Λ')) (h : Balanced 8.27 Λ) : Balanced 8.28 Λ' := by
  have nd_pos := hΛ.nd_pos
  rw [Balanced, ← div_le_iff₀ nd_pos] at h
  rw [Balanced, ← div_le_iff₀ hΛ'.nd_pos]
  calc shapeRatio Λ' ≤ 1.0001 * shapeRatio Λ := (near.mem hn (div_nonneg (lam_nonneg ..) nd_pos.le)).2
    _ ≤ 1.0001 * (8.27 * √(latticeRank Λ)) := by gcongr; exact h
    _ ≤ _ := by rw [rank]; linarith [sqrt_nonneg (latticeRank Λ : ℝ)]

/-- «These factors do not affect the conclusion, because `0.26 > 1/4`, `0.99 < 1` and `8.27 < 8.3`.» -/
private theorem GoodStep.fair {x x' : E} {s s' : ℝ} (pos : 0 < s) (rank : latticeRank Λ' = latticeRank Λ)
    (prim : IsPrim Λ' x') (norm : NearFactor n (‖x‖ / s) (‖x'‖ / s'))
    (shape : NearFactor n (shapeRatio Λ) (shapeRatio Λ')) (good : GoodStep Λ s x) : FairStep Λ' s' x' := by
  have ratio_pos : 0 < ‖x‖ / s := div_pos (norm_pos_iff.2 good.prim.1) pos
  obtain ⟨lower, upper⟩ := norm.mem hn ratio_pos.le
  have ratio_pos' : 0 < ‖x'‖ / s' := lt_of_lt_of_le (by positivity) lower
  have pos' : 0 < s' := (div_pos_iff_of_pos_left (norm_pos_iff.2 prim.1)).1 ratio_pos'
  have long : 0.26 * (latticeRank Λ / (2 * π)) ≤ (‖x‖ / s) ^ 2 := by logs [good.lt]
  have short : (‖x‖ / s) ^ 2 ≤ 0.99 ^ 2 * latticeRank Λ := by logs [good.le]
  refine ⟨prim, ?_, good.bal.of_near hn hΛ hΛ' rank shape⟩
  rw [rank, Conc, ← le_div_iff₀' (by positivity), ← div_le_iff₀' (by positivity), ← div_pow]
  constructor
  · calc latticeRank Λ / (8 * π) = 1 / 4 * (latticeRank Λ / (2 * π)) := by ring
      _ ≤ 0.9999 ^ 2 * 0.26 * (latticeRank Λ / (2 * π)) := by gcongr; norm_num
      _ ≤ 0.9999 ^ 2 * (‖x‖ / s) ^ 2 := by rw [mul_assoc]; gcongr
      _ ≤ (‖x'‖ / s') ^ 2 := by rw [← mul_pow]; gcongr
  · calc (‖x'‖ / s') ^ 2 ≤ 1.0001 ^ 2 * (‖x‖ / s) ^ 2 := by rw [← mul_pow]; gcongr
      _ ≤ 1.0001 ^ 2 * 0.99 ^ 2 * (latticeRank Λ : ℝ) := by rw [mul_assoc]; gcongr
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)

variable {f : Λ ≃+ Λ'} (hf : BiLip (epsB n) f)
include hf

omit hΛ' in
private theorem BiLip.nearFactor_shape : NearFactor n (shapeRatio Λ) (shapeRatio Λ') := by
  have pos := epsB_pos n
  have nd_pos := hΛ.nd_pos
  obtain ⟨rank, minima, -⟩ := hf.norms hΛ pos.le
  have last : LogNear (epsB n / 2) (successiveMinimum Λ' (latticeRank Λ))
      (successiveMinimum Λ (latticeRank Λ)) := by
    obtain zero | one_le := (latticeRank Λ).eq_zero_or_pos
    · simpa [zero, successiveMinimum] using .refl 0
    · have ⟨lower, upper⟩ := minima _ one_le le_rfl
      exact .of_bounds (neg_div 2 (epsB n) ▸ lower) upper (by positivity) (lam_nonneg ..)
  rw [shapeRatio, shapeRatio, rank]
  exact .of_logNear hn (div_nonneg (lam_nonneg ..) nd_pos.le)
    ((last.div (Similar.logNear_nd ⟨f, hf⟩ hΛ pos.le)).mono (by linarith))

omit hΛ hΛ' [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem BiLip.nearFactor_norm (x : Λ) {s s' : ℝ} (pos : 0 < s) (hs : LogNear (epsB n + epsB n / 2) s' s) :
    NearFactor n (‖x.1‖ / s) (‖(f x).1‖ / s') :=
  have ⟨lower, upper⟩ := biLip_iff.1 hf x
  have norms := LogNear.of_bounds (neg_div 2 (epsB n) ▸ lower) upper (half_pos (epsB_pos n)).le
  .of_logNear hn (by positivity) ((norms.div hs).mono (by linarith))

omit hn hΛ hΛ' hf in
/-- PAPER. P03 Appendix B.3, for one lattice: `λ_r(Λ') ≤ 8.28 √r nd(Λ')`. -/
theorem Balanced.biLip (hn : 16 ≤ n) (hΛ : IsDiscreteLattice Λ) (hΛ' : IsDiscreteLattice Λ') (hf : BiLip (epsB n) f)
    (h : Balanced 8.27 Λ) :
    Balanced 8.28 Λ' :=
  h.of_near hn hΛ hΛ' (Similar.rk_eq ⟨f, hf⟩) (hf.nearFactor_shape hn hΛ)

end

/-- For corresponding steps (a vector is drawn if the block is defined and the peeling goes on) the ratios `‖x‖/s` and
`λ_r(Λ)/nd(Λ)` differ by factors in `[1 - 2^(-4n), 1 + 2^(-4n)]`. -/
@[expose] def NearSteps (n : ℕ) (c₀ c : RandStrategy E) (Y X : Submodule ℤ E) : Hist E → Hist E → Prop
  | [], [] => True
  | p :: h, p' :: h' => NearSteps n c₀ c Y X h h' ∧ (Defined Y h → c₀.go h →
    NearFactor n (‖p.2‖ / c₀.s h p.1) (‖p'.2‖ / c.s h' p'.1) ∧
      NearFactor n (shapeRatio (side (block Y h) p.1)) (shapeRatio (side (block X h') p'.1)))
  | _, _ => False

/-- What the step «The general case» of the proof of Lemma 17.12 uses of corresponding peelings. -/
structure NearPeelings (n : ℕ) (c₀ c : RandStrategy E) (Y X : Submodule ℤ E) (h h' : Hist E) : Prop where
  length : h.length = h'.length
  defined : Defined Y h → Defined X h'
  steps : NearSteps n c₀ c Y X h h'
  last : Defined Y h → NearFactor n (shapeRatio (block Y h)) (shapeRatio (block X h'))

/-- The errors of at most `n` steps add up to at most `2^(-3n)`. -/
theorem mul_stepError_le (hn : 16 ≤ n) :
    n * (2 ^ (n + 1) * epsB n + (8 * n * epsB n + 2⁻¹ ^ (5 * n))) ≤ 2⁻¹ ^ (3 * n) := by logs [epsB]

/-! ## The coupling -/

variable (hP : P.Valid) (hY : IsDiscreteLattice Y) (hX : IsDiscreteLattice X) (hrk : latticeRank Y = n)
  (hc : NearStrat P t (epsB n) (2⁻¹ ^ (5 * n)) X c)
include hP hY hX hrk hc

private theorem Corr.nearSteps : ∀ {h h'}, Corr (epsB n) Y X h h' → NearSteps n (P.strategy t 0 (covolume Y)) c Y X h h'
  | [], [], _ => trivial
  | p :: h, p' :: h', ⟨co, same_sign, ⟨f, hf, x, drawn, drawn'⟩, _⟩ => by
    have ranks := hP.ranks
    refine ⟨co.nearSteps, fun hd go => ?_⟩
    have hd' : Defined X h' := (co.spec hY hX).defined.1 hd
    obtain ⟨pos, width⟩ := s_mem hY hX hrk (epsB_pos n).le hc co hd go p.1
    rw [← drawn, ← drawn']
    exact ⟨hf.nearFactor_norm (by omega) x pos (same_sign ▸ width),
      hf.nearFactor_shape (by omega) (isLat_side (hd.block_spec hY).1 _)⟩

/-- The ratios for corresponding steps and for the last blocks of corresponding peelings. -/
theorem Corr.near (co : Corr (epsB n) Y X h h') : NearPeelings n (P.strategy t 0 (covolume Y)) c Y X h h' := by
  have ranks := hP.ranks
  have spec := co.spec hY hX
  refine ⟨spec.length, spec.defined.1, co.nearSteps hP hY hX hrk hc, fun hd => ?_⟩
  obtain ⟨f, hf⟩ := spec.block hd
  exact hf.nearFactor_shape (by omega) (hd.block_spec hY).1

section
omit hc
variable (hrk' : latticeRank X = n)
include hrk'

private theorem NearSteps.fair : ∀ {h h'}, NearSteps n (P.strategy t 0 (covolume Y)) c Y X h h' → h.length = h'.length →
    h.length ≤ P.steps → Defined X h' → AllSteps GoodStep (P.strategy t 0 (covolume Y)) Y h → AllSteps FairStep c X h'
  | [], [], _, _, _, _, _ => trivial
  | p :: h, p' :: h', ⟨near, step⟩, same, len, ⟨hd', prim⟩, ⟨good, goodStep⟩ => by
    have ranks := hP.ranks
    have hd : Defined Y h := AllSteps.defined good
    rw [List.length_cons, PeelPar.steps] at len
    replace same : h.length = h'.length := Nat.succ_injective same
    obtain ⟨norm, shape⟩ := step hd (show h.length + rstar P.nb ≤ n by omega)
    have hΛ := isLat_side (hd.block_spec hY).1 p.1
    have pos : 0 < (P.strategy t 0 (covolume Y)).s h p.1 := by
      have rank_pos : 0 < n - h.length := by omega
      rw [strategy_s hY hrk hd]
      split_ifs <;> positivity
    refine ⟨near.fair same (by rw [PeelPar.steps]; omega) hd' good, GoodStep.fair (n := n) (by omega) hΛ
      (isLat_side (Defined.block_spec hX hd').1 _) pos ?_ prim norm shape goodStep⟩
    rw [Defined.rk_side hX hrk' hd', hd.rk_side hY hrk, same]

/-- P03, after Proposition B.4: if the peeling of `Y` is good, then that of `X` is fair. -/
theorem NearPeelings.allFair (near : NearPeelings n (P.strategy t 0 (covolume Y)) c Y X h h')
    (good : AllGood P.steps (P.strategy t 0 (covolume Y)) Y h) : AllFair P.steps c X h' := by
  have ranks := hP.ranks
  obtain ⟨len, steps, bal⟩ := good
  have hd' := near.defined steps.defined
  refine ⟨near.length ▸ len, near.steps.fair hP hY hX hrk hrk' near.length len.le hd' steps, ?_⟩
  refine bal.of_near (n := n) (by omega) (steps.defined.block_spec hY).1 (hd'.block_spec hX).1 ?_
    (near.last steps.defined)
  exact (hd'.rk_side hX hrk' true).trans (near.length ▸ (steps.defined.rk_side hY hrk true).symm)

end

/-- The exact samples of corresponding steps are close: Lemma B.3 (c). -/
private theorem tv_step_le (co : Corr (epsB n) Y X h h') (hd : Defined Y h) (go : h.length + rstar P.nb ≤ n) {ς}
    {g : side (block Y h) ς ≃+ side (block X h') ς} (hg : BiLip (epsB n) g) :
    ((latticeGaussian _ ((P.strategy t 0 (covolume Y)).s h ς) 0).map g).totalVariation
      (latticeGaussian _ (c.s h' ς) 0) ≤ 8 * n * epsB n := by
  have ranks := hP.ranks
  have hε := (epsB_pos n).le
  have hd' : Defined X h' := (co.spec hY hX).defined.1 hd
  obtain ⟨pos, width⟩ := s_mem hY hX hrk hε hc co hd go ς
  have pos' := width.pos pos
  have ratio := width.abs_log_div_le pos.ne'
  have rank : (latticeRank (side (block Y h) ς) : ℝ) ≤ n := by
    exact_mod_cast (hd.rk_side hY hrk ς).trans_le (by omega)
  have le : latticeRank (side (block Y h) ς) *
      (epsB n + 2 * |log (c.s h' ς / (P.strategy t 0 (covolume Y)).s h ς)|) ≤
      n * (4 * epsB n) := mul_le_mul rank (by linarith) (by positivity) (by positivity)
  have small : n * (4 * epsB n) ≤ 1 := by logs [epsB, 40 ≤ n]
  linarith [hg.tv_le (isLat_side (hd.block_spec hY).1 ς) (isLat_side (hd'.block_spec hX).1 ς) hε pos pos'
    (le.trans small)]

omit hP in
/-- «`2^n (ε lg e + 2^(-5n)) ≤ 2^(n+1) ε`» -/
private theorem abs_p_le_epsB (co : Corr (epsB n) Y X h h') (hd : Defined Y h) (go : h.length + rstar P.nb ≤ n) :
    |(P.strategy t 0 (covolume Y)).p h - c.p h'| ≤ 2 ^ (n + 1) * epsB n :=
  calc _ ≤ 2 ^ n * (epsB n / log 2 + 2⁻¹ ^ (5 * n)) := abs_p_le hY hX hrk (epsB_pos n).le hc co hd go (by positivity)
    _ ≤ _ := by logs [epsB]

variable {A : Hist E → Bool → PMF (Option (PMF E))} (hA : NearSamples X c A (2⁻¹ ^ (5 * n)))
include hA

/-- One step: first the signs, then the vectors. -/
private theorem coupled_step {p : Hist E × Bool} (co : Corr (epsB n) Y X h p.1) :
    Coupled (fun h p => Corr (epsB n) Y X h p.1) ((P.strategy t 0 (covolume Y)).step Y h) (stepTill X c A p)
      (2 ^ (n + 1) * epsB n + (8 * n * epsB n + 2⁻¹ ^ (5 * n))) := by
  have spec := co.spec hY hX
  have same_go : (P.strategy t 0 (covolume Y)).go h ↔ c.go p.1 := by rw [hc.go, ← spec.length]; rfl
  have goes := and_congr spec.defined same_go
  obtain stop | ⟨hd, go⟩ := em' (Defined Y h ∧ (P.strategy t 0 (covolume Y)).go h)
  · rw [RandStrategy.step, stepTill, ite_eq_right stop, ite_eq_right (mt goes.2 stop)]
    exact .le (.pure co) (by positivity)
  have hd' := spec.defined.1 hd
  rw [RandStrategy.step, stepTill, ite_eq_left ⟨hd, go⟩, ite_eq_left ⟨hd', same_go.1 go⟩]
  refine ((cpl_sign ..).le (abs_p_le_epsB hY hX hrk hc co hd go)).bind_add (by positivity) ?_
  rintro ς _ rfl
  obtain ⟨g, hg, next⟩ := (spec.block hd).choose_spec.peelOff (hd.block_spec hY).1 (hd'.block_spec hX).1 ς
  have exact := (PMF.tv_map_le _ _ Subtype.val).trans (tv_step_le hP hY hX hrk hc co hd go hg)
  rw [PMF.map_comp, ← cosetLaw_zero] at exact
  refine .bind_right fun o ho => .map ((cpl_draw g ((PMF.tv_triangle ..).trans (add_le_add exact ?_))).imp ?_)
  · exact (PMF.tv_comm ..).trans_le (hA p ς hd' (same_go.1 go) o ho)
  · rintro _ _ ⟨y, rfl, rfl⟩
    exact ⟨co, rfl, ⟨g, hg, y, rfl, rfl⟩, fun defined => (next y).2 defined.2⟩

/-- The proof of Proposition B.4: the peelings of `Y` and of `X` are coupled step by step. -/
theorem coupled_law (hf : ∃ f : Y ≃+ X, BiLip (epsB n) f) (i : ℕ) :
    Coupled (Corr (epsB n) Y X) ((P.strategy t 0 (covolume Y)).law Y i)
      ((markov (stepTill X c A) i ([], true)).map Prod.fst)
      (i * (2 ^ (n + 1) * epsB n + (8 * n * epsB n + 2⁻¹ ^ (5 * n)))) := by
  rw [RandStrategy.law_eq_markov]
  refine .mapR ?_
  induction i with
  | zero => exact .le (.pure hf) (by simp)
  | succ i ih =>
    rw [Nat.cast_succ, add_one_mul, markov_succ, markov_succ]
    exact ih.bind_add (by positivity) fun h p co => coupled_step hP hY hX hrk hc hA co

end QL.P03

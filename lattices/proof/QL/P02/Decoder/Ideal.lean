/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Special.Exp
import QL.P02.Lwe.GaussPoint
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Prob.Measure.Interval
import QL.Gauss.Subgauss.Tail
public import QL.P02.Decoder.Segment

/-! # Idealized experiments (Section 21.2; proof of Proposition B.2)

Gaussians of nearby widths, rejection sampling, and the exceptional experiments. The output of the test on a query `y`
is `1` if a uniform number in `[0, 1]` is less than the probability that the test accepts `y`. -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory
open scoped ENNReal

/-! ## Gaussians of nearby widths -/

/-- P02, proof of Proposition B.2: the derivative of `ln D_(Y,σ)(z)` with respect to `ln σ` is `2π (‖z/σ‖² - E
‖z/σ‖²)`. -/
theorem hasDerivAt_log_dgauss {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : Submodule ℤ F} {s : ℝ} (h : IsDiscreteLattice Λ) (hs : 0 < s) {z : F} (hz : z ∈ Λ) (l : ℝ) :
    HasDerivAt (fun l => log ((cosetLaw Λ (s * exp l) 0).real z))
    (2 * π * (‖(s * exp l)⁻¹ • z‖ ^ 2 - (cosetLaw Λ (s * exp l) 0).expectation fun x => ‖(s * exp l)⁻¹ • x‖ ^ 2))
    l := by
  have ne : (cosetLaw Λ (s * exp l) 0).real z ≠ 0 :=
    PMF.mem_support_iff_real.1 ((mem_support_cosetLaw h (by positivity)).2 (by simpa using hz))
  have deriv := hasDerivAt_ex_cosetLaw h hs (Φ := ({z} : Set F).indicator 1)
    (fun x => by by_cases e : x = z <;> simp [e]) l
  simp only [PMF.ex_indicator_one, PMF.pr_singleton] at deriv
  convert deriv.log ne using 1
  rw [PMF.expectation, PMF.expectation, tsum_eq_single (f := fun x => _ * (_ * _)) z fun x e => by simp [e]]
  simp only [Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply]
  field_simp

/-- The coupling of `ν_χ'` and `ν_χ` by scaling. -/
theorem measurePreserving_scale {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MeasurePreserving (b / a * ·) (gaussianMeasure ℝ a) (gaussianMeasure ℝ b) :=
  ⟨measurable_const_mul _, (gaussianMeasure_map_smul (b / a) a).trans (by rw [div_mul_cancel₀ _ ha.ne'])⟩

/-! ## Rejection sampling -/

/-- The first `s τ` with `a τ`, or `0`. -/
@[expose] def firstBy {M : Type} [Zero M] : {t : ℕ} → (Fin t → Bool) → (Fin t → M) → M
  | 0, _, _ => 0
  | _ + 1, a, s => if a 0 then s 0 else firstBy (Fin.tail a) (Fin.tail s)

theorem measurable_firstBy {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M] [Zero M] {a : Ω → Bool} {s : Ω → M}
    (ha : Measurable a) (hs : Measurable s) :
    ∀ t, Measurable fun ω : Fin t → Ω => firstBy (fun τ => a (ω τ)) fun τ => s (ω τ)
  | 0 => measurable_const
  | t + 1 => .ite ((ha.comp (measurable_pi_apply 0)) (measurableSet_singleton true)) (hs.comp (measurable_pi_apply 0))
    ((measurable_firstBy ha hs t).comp (f := fun (ω : Fin (t + 1) → Ω) (τ : Fin t) => ω τ.succ) (by fun_prop))

/-- Rejection sampling: a trial is accepted with probability `F ≥ 1/2`, and given that, its value has the law `ν`. -/
theorem map_firstBy_le {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M] [Zero M] {a : Ω → Bool} {s : Ω → M}
    (ha : Measurable a) (hs : Measurable s) (ρ : Measure Ω) [IsProbabilityMeasure ρ] {ν : Measure M} {B : Set M}
    (hB : MeasurableSet B) {F : ℝ≥0∞} (hF : ρ {ω | a ω} = F) (half : 2⁻¹ ≤ F) (h : ρ {ω | a ω ∧ s ω ∈ B} = F * ν B)
    (t : ℕ) :
    (Measure.pi fun _ : Fin t => ρ) ((fun ω => firstBy (fun τ => a (ω τ)) fun τ => s (ω τ)) ⁻¹' B) ≤ ν B + 2⁻¹ ^ t := by
  have reject : ρ {ω | a ω}ᶜ = 1 - F := hF ▸ prob_compl_eq_one_sub (ha (measurableSet_singleton true))
  have reject_le : 1 - F ≤ 2⁻¹ := tsub_le_iff_right.2 (ENNReal.inv_two_add_inv_two.ge.trans (by gcongr))
  induction t with
  | zero => exact prob_le_one.trans (by simp)
  | succ t ih =>
    set later := (fun ω : Fin t → Ω => firstBy (fun τ => a (ω τ)) fun τ => s (ω τ)) ⁻¹' B
    rw [← (measurePreserving_cons fun _ => ρ).measure_preimage (measurable_firstBy ha hs _ hB).nullMeasurableSet]
    calc _ ≤ ρ.prod (Measure.pi fun _ => ρ) ({ω | a ω ∧ s ω ∈ B} ×ˢ Set.univ ∪ {ω | a ω}ᶜ ×ˢ later) :=
          measure_mono fun x hx => by by_cases e : a x.1 <;> simpa [later, firstBy, e, Fin.tail_def] using hx
      _ ≤ F * ν B + (1 - F) * (ν B + 2⁻¹ ^ t) := by
          grw [measure_union_le, Measure.prod_prod, Measure.prod_prod, h, reject, measure_univ, mul_one, ih]
      _ = ν B + (1 - F) * 2⁻¹ ^ t := by
          rw [mul_add, ← add_assoc, ← add_mul, add_tsub_cancel_of_le (hF ▸ prob_le_one), one_mul]
      _ ≤ _ := by grw [reject_le, pow_succ']

variable {n k m q p : ℕ} {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (T : Test k m q p)

theorem Test.real_law (y) : (T.law y).real true = T.acc y := by
  rw [Test.law, Test.acc, ← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map]
  congr 1
  ext
  simp

theorem volume_lt_acc (y) : volume.restrict (Set.Icc 0 1) {U | U < T.acc y} = .ofReal (T.acc y) := by
  have le : T.acc y ≤ 1 := T.acc_le_one y
  have cell : {U | U < T.acc y} ∩ Set.Icc 0 1 = Set.Ico 0 (T.acc y) := by
    ext
    simp
    grind
  simp [Measure.restrict_apply (show MeasurableSet {U | U < T.acc y} from measurableSet_Iio), cell]

/-- The random choices of an idealized experiment, before the test is run. -/
abbrev Choice (m : ℕ) : Type := ((Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) × Bool × Rerand k m q

instance : MeasurableSpace (Choice O m) := inferInstance

namespace Choice

variable {O} (ω : Choice O m)

/-- The `(zᵢ, eᵢ)`. -/
abbrev pts : Fin m → O.Y × ℝ := ω.1.1
/-- The `(zᵢ', eᵢ')`. -/
abbrev pts' : Fin m → O.Y × ℝ := ω.1.2
/-- The uniform bit. -/
abbrev bit : Bool := ω.2.1
/-- The uniform vectors. -/
abbrev rerand : Rerand k m q := ω.2.2

end Choice

section
variable [NeZero q]

/-- The distribution of the bit and of the uniform vectors. -/
@[expose] noncomputable def rerandLaw (k m q : ℕ) [NeZero q] : Measure (Bool × Rerand k m q) :=
  (PMF.uniformOfFintype Bool).toMeasure.prod (uniformLaw _).toMeasure

instance : IsProbabilityMeasure (rerandLaw k m q) := by unfold rerandLaw; infer_instance

/-- The distribution of the choices. -/
noncomputable abbrev choiceLaw (m : ℕ) (c : Conf n) : Measure (Choice O m) := (expLaw O m c).prod (rerandLaw k m q)

/-- The query of an idealized experiment at the offset `x`. -/
@[expose] noncomputable def idQuery (p : ℕ) (x : Vec (Fin n)) (y : Fin m → O.Y × ℝ) (r : Rerand k m q) :
    Query k m q p :=
  truncAll p (rerandBy r.1 r.2 fun i => O.pair x (y i).1 (y i).2)

/-- Acceptance, for the choices `ω.1` and the uniform number `ω.2`. -/
@[expose] noncomputable def idAcc (x : Vec (Fin n)) (ω : Choice O m × ℝ) : Bool :=
  decide (ω.2 < T.acc (idQuery O p x ω.1.pts ω.1.rerand)) || ω.1.bit

theorem measurable_idAcc (x : Vec (Fin n)) : Measurable (idAcc O T x) := by
  have pairs : Measurable fun (ω : Choice O m × ℝ) i => O.pair x (ω.1.pts i).1 (ω.1.pts i).2 :=
    .of_eval fun i => O.measurable_pair.comp (f := fun ω : Choice O m × ℝ => (x, ω.1.1.1 i)) (by fun_prop)
  have acc : Measurable fun ω : Choice O m × ℝ => T.acc (idQuery O p x ω.1.pts ω.1.rerand) :=
    (T.isAccept_truncAll.measurable.comp measurable_rerandBy).comp (f := fun ω : Choice O m × ℝ => (_, ω.1.rerand))
      (pairs.prodMk measurable_fst.snd.snd)
  have bit : Measurable fun ω : Choice O m × ℝ => ω.1.bit := measurable_fst.snd.fst
  refine measurable_to_bool ?_
  simp only [idAcc, Set.preimage, Set.mem_singleton_iff, Bool.or_eq_true, decide_eq_true_eq]
  exact (measurableSet_lt measurable_snd acc).union (bit (measurableSet_singleton true))

private theorem cond_idAcc (x : Vec (Fin n)) (y : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) :
    ((rerandLaw k m q).prod (volume.restrict (Set.Icc 0 1))) {w | idAcc O T x ((y, w.1), w.2)} =
      .ofReal (accept O T x y.1) := by
  have meas : MeasurableSet {w : (Bool × Rerand k m q) × ℝ | idAcc O T x ((y, w.1), w.2)} :=
    (measurable_idAcc O T x).comp (by fun_prop) (measurableSet_singleton true)
  rw [Measure.prod_apply meas, rerandLaw, lintegral_prod _ .of_discrete, PMF.lintegral_toMeasure, tsum_fintype,
    Fintype.sum_bool, accept, accR_eq_integral, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_add zero_le_one (integral_nonneg fun _ => T.acc_nonneg _),
    ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun _ => T.acc_nonneg _)]
  simp only [idAcc, Choice.bit, Set.preimage_ofPred_eq, Bool.or_true, Bool.or_false, decide_eq_true_eq, volume_lt_acc]
  simp [ENNReal.div_eq_inv_mul, mul_add, idQuery]

/-- The joint distribution of the indicator of acceptance and of the score matrix, for an experiment with the widths of
`c` at the offset `x`. -/
@[expose] noncomputable def outcomeLaw (c : Conf n) (x : Vec (Fin n)) : Measure (Bool × EMat n) :=
  ((choiceLaw O m c).prod (volume.restrict (Set.Icc 0 1))).map fun ω => (idAcc O T x ω, score O c ω.1.1)

private theorem measurable_outcome (c : Conf n) (x : Vec (Fin n)) :
    Measurable fun ω : Choice O m × ℝ => (idAcc O T x ω, score O c ω.1.1) :=
  (measurable_idAcc O T x).prodMk ((measurable_score O).comp measurable_fst.fst)

/-- Given the points, the experiment accepts with probability `accept`. -/
private theorem outcomeLaw_apply (c : Conf n) (x : Vec (Fin n)) {A} (hA : MeasurableSet A) : outcomeLaw O T c x A =
    ∫⁻ y, A.indicator 1 (true, score O c y) * .ofReal (accept O T x y.1) +
      A.indicator 1 (false, score O c y) * (1 - .ofReal (accept O T x y.1)) ∂expLaw O m c := by
  have meas := measurable_outcome O T c x hA
  have assoc :=
    (measurePreserving_prodAssoc (expLaw O m c) (rerandLaw k m q) (volume.restrict (Set.Icc (0 : ℝ) 1))).symm
  rw [outcomeLaw, Measure.map_apply (measurable_outcome O T c x) hA, ← assoc.measure_preimage meas.nullMeasurableSet,
    Measure.prod_apply (assoc.measurable meas)]
  refine lintegral_congr fun y => ?_
  have accepts : Measurable fun w : (Bool × Rerand k m q) × ℝ => idAcc O T x ((y, w.1), w.2) :=
    (measurable_idAcc O T x).comp (by fun_prop)
  refine (Measure.map_apply accepts (s := {b | (b, score O c y) ∈ A}) .of_discrete).symm.trans ?_
  rw [← lintegral_indicator_one .of_discrete, lintegral_fintype, Fintype.sum_bool,
    show ({false} : Set Bool) = {true}ᶜ from (Bool.compl_singleton true).symm, prob_compl_eq_one_sub .of_discrete,
    Measure.map_apply accepts .of_discrete, ← cond_idAcc]
  rfl

/-- P02 Section 21, before Lemma 21.8: given the points, the offset matters only modulo `X^*`. -/
theorem accept_eq_of_mem_dual {x u : Vec (Fin n)} (hx : x - u ∈ dual X) : accept O T x = accept O T u := by
  funext y
  simp only [accept, accR, O.rerand_pair_eq hx]

omit [NeZero q] in
/-- PAPER. P02 Section 21. An experiment of stage `i` has the width `4^i e^μ ϱ`, the error width `e^μ χ₀` and the offset
`x₁ - ξ`. The law of its points, its score matrix and its probability of acceptance given the points, hence the joint
distribution of acceptance and score matrix, are those at the triple `𝔠_μ` of `(4^i ϱ, (e - ξ)/dᵢ)`. -/
theorem stage_eq {n k m q p : ℕ} [NeZero q] {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (T : Test k m q p)
    {χ₀ ϱ d μ : ℝ} (hχ : 0 < χ₀) (hϱ : 0 < ϱ) {i : ℕ} (hd : d = 4⁻¹ ^ i * (χ₀ / ϱ)) {x₁ e ξ : Vec (Fin n)}
    (coset : x₁ - e ∈ dual X) {c : Conf n} (width : c.σ = 4 ^ i * exp μ * ϱ) (noise : c.χ = exp μ * χ₀) :
    let c' := segConf χ₀ (4 ^ i * ϱ) (d⁻¹ • (e - ξ)) μ
    expLaw O m c = expLaw O m c' ∧ score (m := m) O c = score O c' ∧ accept O T (x₁ - ξ) = accept O T c'.offset := by
  have offset : (segConf χ₀ (4 ^ i * ϱ) (d⁻¹ • (e - ξ)) μ).offset = e - ξ := by
    rw [Conf.offset, segConf, smul_smul, hd, inv_pow]
    convert one_smul ℝ (e - ξ)
    field_simp
  obtain ⟨σ, u, χ⟩ := c
  obtain rfl : σ = exp μ * (4 ^ i * ϱ) := width.trans (by ring)
  obtain rfl : χ = exp μ * χ₀ := noise
  exact ⟨rfl, rfl, offset.symm ▸ accept_eq_of_mem_dual O T (by rwa [sub_sub_sub_cancel_right])⟩

/-- The same for the joint distributions; the triple is on a segment if `‖e - ξ‖ ≤ dᵢ` (`Setup.Good.isSeg`). -/
theorem outcomeLaw_stage {χ₀ ϱ d μ : ℝ} (hχ : 0 < χ₀) (hϱ : 0 < ϱ) {i : ℕ} (hd : d = 4⁻¹ ^ i * (χ₀ / ϱ))
    {x₁ e ξ : Vec (Fin n)} (coset : x₁ - e ∈ dual X) {c : Conf n} (width : c.σ = 4 ^ i * exp μ * ϱ)
    (noise : c.χ = exp μ * χ₀) : outcomeLaw O T c (x₁ - ξ) =
      outcomeLaw O T (segConf χ₀ (4 ^ i * ϱ) (d⁻¹ • (e - ξ)) μ) (segConf χ₀ (4 ^ i * ϱ) (d⁻¹ • (e - ξ)) μ).offset :=
  have ⟨points, scores, accepts⟩ := stage_eq O T hχ hϱ hd (ξ := ξ) coset width noise
  Measure.ext fun _ hA => by simp only [outcomeLaw_apply O T _ _ hA, points, scores, accepts]

omit [NeZero q] in
/-- PAPER. P02 Section 21: none of `t ≥ ⌈lg (32 N₀)⌉` experiments accepts with probability at most `2^(-t)`; over the
`N₀` score matrices of a batch this is at most `1/32`. -/
theorem rejected_le {n k m q p : ℕ} [NeZero q] {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (T : Test k m q p)
    {N₀ t : ℕ} (ht : Nat.clog 2 (32 * N₀) ≤ t) :
    (∀ c, (1 - accProb O T c) ^ t ≤ 2⁻¹ ^ t) ∧ (N₀ * 2⁻¹ ^ t : ℝ) ≤ 1 / 32 := by
  refine ⟨fun c => pow_le_pow_left₀ (sub_nonneg.2 (accProb_mem O T c).2) (by linarith [(accProb_mem O T c).1]) t, ?_⟩
  have many : ((32 * N₀ : ℕ) : ℝ) ≤ 2 ^ t := mod_cast (Nat.clog_le_iff_le_pow one_lt_two).1 ht
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  push_cast at many
  linarith

/-- The score matrix of the first idealized experiment that accepts, or `0`. -/
@[expose] noncomputable def firstScore (c : Conf n) (x : Vec (Fin n)) {t : ℕ} (ω : Fin t → Choice O m × ℝ) : EMat n :=
  firstBy (fun i => idAcc O T x (ω i)) fun i => score O c (ω i).1.1

variable {c : Conf n} {x : Vec (Fin n)}

theorem measurable_firstScore {t : ℕ} : Measurable (firstScore O T c x (t := t)) :=
  measurable_firstBy (measurable_idAcc O T x) ((measurable_score O).comp measurable_fst.fst) t

variable (hx : outcomeLaw O T c x = outcomeLaw O T c c.offset)
include hx

private theorem accept_and {B} (hB : MeasurableSet B) :
    ((choiceLaw O m c).prod (volume.restrict (Set.Icc 0 1))) {ω | idAcc O T x ω ∧ score O c ω.1.1 ∈ B} =
      .ofReal (accProb O T c) * accLaw O T c B := by
  have event : MeasurableSet ({true} ×ˢ B) := (measurableSet_singleton true).prod hB
  refine (Measure.map_apply (measurable_outcome O T c x) event).symm.trans ?_
  rw [← outcomeLaw, hx, outcomeLaw_apply O T c _ event, ofReal_accProb_mul O T hB,
    ← lintegral_indicator (measurable_score O hB)]
  refine lintegral_congr fun y => ?_
  by_cases hy : score O c y ∈ B <;> simp [hy]

/-- The law of the score matrix of the first of `t` idealized experiments that accepts is within `2^(-t)` of the law
given acceptance. -/
theorem tv_map_firstScore (t : ℕ) :
    ((Measure.pi fun _ : Fin t => (choiceLaw O m c).prod (volume.restrict (Set.Icc 0 1))).map
      (firstScore O T c x)).totalVariation (accLaw O T c) ≤ 2⁻¹ ^ t := by
  have score_meas : Measurable fun ω : Choice O m × ℝ => score O c ω.1.1 := (measurable_score O).comp measurable_fst.fst
  have half : 2⁻¹ ≤ ENNReal.ofReal (accProb O T c) := by simpa using ENNReal.ofReal_le_ofReal (accProb_mem O T c).1
  refine Measure.tv_le_of_real_le _ _ fun B hB => ?_
  have first := map_firstBy_le (measurable_idAcc O T x) score_meas _ hB (by simpa using accept_and O T hx .univ) half
    (accept_and O T hx hB) t
  rw [map_measureReal_apply (measurable_firstScore O T) hB]
  refine (ENNReal.toReal_mono (by finiteness) first).trans_eq ?_
  simp [ENNReal.toReal_add, Measure.real]

end

/-! ## Tails, and the discontinuities of the truncation -/

/-- P02, proof of Proposition B.2: `‖z/σ‖² ≤ n + p₁` for `z ∼ D_(Y,σ)`, except with probability `2^(-p₁)`, by Fact 2.3
(c) and Markov's inequality. -/
theorem latticeGaussian_norm_tail {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    (latticeGaussian O.Y σ 0).prob {z | (n + j : ℝ) < ‖σ⁻¹ • (z : Vec (Fin n))‖ ^ 2} ≤ 2⁻¹ ^ j := by
  have rank : latticeRank O.Y ≤ n := O.isLat.rk_le_fin
  obtain ⟨-, -, hasEx, moment⟩ := cosetLaw_ex_exp O.isLat hσ 0
  calc _ = (cosetLaw O.Y σ 0).prob {z | (n + j : ℝ) < ‖σ⁻¹ • z‖ ^ 2} := by rw [cosetLaw_zero, PMF.pr_map]; rfl
    _ ≤ (cosetLaw O.Y σ 0).prob {z | exp (π / 2) ^ (n + j) ≤ exp (π * ‖z‖ ^ 2 / (2 * σ ^ 2))} :=
        PMF.pr_mono _ fun z (hz : _ < _) => by
          rw [norm_smul, norm_of_nonneg (inv_pos.2 hσ).le, mul_pow, inv_pow, inv_mul_eq_div] at hz
          rw [Set.mem_ofPred, ← exp_nat_mul, exp_le_exp, ← div_mul_div_comm, mul_comm]
          push_cast
          gcongr
    _ ≤ √2 ^ n / exp (π / 2) ^ (n + j) := by
        grw [PMF.pr_le_ex_div (fun _ _ => exp_nonneg _) (by positivity) hasEx, moment, rank]
        simp
    _ ≤ _ := by logs

theorem two_mul_exp_le {j : ℕ} (hj : 1 ≤ j) : 2 * exp (-π * j ^ 2) ≤ 2⁻¹ ^ j := by logs [j ≤ j ^ 2]

/-! ## The exceptional experiments -/

variable {c : Conf n} {x : Vec (Fin n)}

/-- The second component of the re-randomized exact pair, as a real number. -/
@[expose] noncomputable def second (x : Vec (Fin n)) (r : Rerand k m q) (i : Fin m) (y : O.Y × ℝ) : ℝ :=
  ⟪x, (y.1 : Vec (Fin n))⟫_ℝ + ((extend (O.lab y.1) (r.1 i) ⬝ᵥ r.2).val : ℝ) / q + y.2

/-- The exact pairs whose truncation may differ from that of the rounded pair: `|e|/χ` or `|⟨ū, z/σ⟩|` is large, or the
second component is close to a discontinuity of the truncation. -/
@[expose] def PairExc (p : ℕ) (c : Conf n) (x : Vec (Fin n)) (t d : ℝ) (r : Rerand k m q) (i : Fin m)
    (y : O.Y × ℝ) : Prop :=
  t < |y.2 / c.χ| ∨ t < |⟪c.u, (y.1 : Vec (Fin n))⟫_ℝ / c.σ| ∨ ↑(second O x r i y) ∈ Common.cellEdge (2 ^ p) 0 d

/-- `‖z/σ‖² > n + t` -/
@[expose] def LongPt (c : Conf n) (t : ℝ) (y : O.Y × ℝ) : Prop := n + t < ‖c.σ⁻¹ • (y.1 : Vec (Fin n))‖ ^ 2

/-- The idealized experiments that are not compared with the experiments of the algorithm. -/
@[expose] def Exc (p : ℕ) (c : Conf n) (x : Vec (Fin n)) (t d : ℝ) (ω : Choice O m) : Prop := ∃ i,
  PairExc O p c x t d ω.rerand i (ω.pts i) ∨ LongPt O c t (ω.pts i) ∨ LongPt O c t (ω.pts' i) ∨ t < |(ω.pts' i).2 / c.χ|

section
variable [NeZero q]

private theorem measurable_second (i : Fin m) : Measurable fun w : Rerand k m q × O.Y × ℝ => second O x w.1 i w.2 := by
  have discrete : Measurable fun w : Rerand k m q × O.Y =>
      ⟪x, (w.2 : Vec (Fin n))⟫_ℝ + ((extend (O.lab w.2) (w.1.1 i) ⬝ᵥ w.1.2).val : ℝ) / q := measurable_of_countable _
  exact (discrete.comp (f := fun w : Rerand k m q × O.Y × ℝ => (w.1, w.2.1)) (by fun_prop)).add measurable_snd.snd

private theorem measurableSet_pairExc (t d : ℝ) (i : Fin m) :
    MeasurableSet {w : Rerand k m q × O.Y × ℝ | PairExc O p c x t d w.1 i w.2} := by
  have inner : Measurable fun z : O.Y => |⟪c.u, (z : Vec (Fin n))⟫_ℝ / c.σ| := measurable_of_countable _
  have noise : Measurable fun w : Rerand k m q × O.Y × ℝ => |w.2.2 / c.χ| := by fun_prop
  exact (measurableSet_lt measurable_const noise).union
    ((measurableSet_lt measurable_const (inner.comp measurable_snd.fst)).union
      (AddCircle.measurable_mk'.comp (measurable_second O i) Common.measurableSet_cellEdge))

end

variable (hχ : 0 < c.χ) (hσ : 0 < c.σ) {j : ℕ}
include hχ hσ

/-- Fact 2.3 (c) for a sample from `D_𝒢`: the tail in a direction. -/
theorem ptLaw_tail {v : Vec (Fin (n + 1))} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    (ptLaw O c.σ c.χ).real {y | t < |⟪v, O.pt c y⟫_ℝ|} ≤ 2 * exp (-π * t ^ 2) := by
  have point := isGaussPoint_pt O hσ hχ
  have := point.1
  obtain rfl | ne := eq_or_ne v 0
  · simpa [ht.not_gt] using by positivity
  have tail :=
    ((point.subgauss (O.isClosedEmbedding_pt hσ hχ).isClosed_range).tail aemeasurable_id' one_pos).2 t ht v ne
  rw [map_measureReal_apply O.continuous_pt.measurable (measurableSet_le (by fun_prop) (by fun_prop))] at tail
  refine (measureReal_mono fun y (hy : t < _) => ?_).trans tail
  exact (mul_le_of_le_one_right (by positivity) hv).trans (by simpa using hy.le)

omit hχ in
private theorem ptLaw_long : (ptLaw O c.σ c.χ).real {y | LongPt O c j y} ≤ 2⁻¹ ^ j := by
  rw [ptLaw, show {y | LongPt O c j y} = {z : O.Y | (n + j : ℝ) < ‖c.σ⁻¹ • (z : Vec (Fin n))‖ ^ 2} ×ˢ Set.univ by
    simp [LongPt, Set.prod_univ], measureReal_prod_prod, probReal_univ, mul_one, PMF.real_toMeasure _ .of_discrete]
  exact latticeGaussian_norm_tail O hσ j

variable (hj : 1 ≤ j)
include hj

/-- P02, proof of Proposition B.2: `|e|/χ ≤ p₁`, except with probability `2^(-p₁)` (the print has `p₁ + 1`). -/
private theorem ptLaw_noise : (ptLaw O c.σ c.χ).real {y | (j : ℝ) < |y.2 / c.χ|} ≤ 2⁻¹ ^ j := by
  simpa [EuclideanSpace.inner_single_left, Over.pt_apply] using
    (ptLaw_tail O hχ hσ (v := .single (.last n) 1) (by simp) (Nat.cast_pos.2 hj)).trans (two_mul_exp_le hj)

variable (hu : ‖c.u‖ ≤ 1)
include hu

/-- P02, proof of Proposition B.2: `|⟨ū, z/σ⟩| ≤ p₁`, except with probability `2^(-p₁)`. -/
theorem ptLaw_inner_le : (ptLaw O c.σ c.χ).real {y | (j : ℝ) < |⟪c.u, (y.1 : Vec (Fin n))⟫_ℝ / c.σ|} ≤ 2⁻¹ ^ j := by
  have norm_le : ‖WithLp.toLp 2 (Fin.snoc c.u.ofLp 0 : Fin (n + 1) → ℝ)‖ ≤ 1 := by
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc] using hu
  have inner_eq (y : O.Y × ℝ) :
      ⟪WithLp.toLp 2 (Fin.snoc c.u.ofLp 0), O.pt c y⟫_ℝ = ⟪c.u, (y.1 : Vec (Fin n))⟫_ℝ / c.σ := by
    simp [PiLp.inner_apply, Fin.sum_univ_castSucc, Over.pt_apply, Finset.sum_div, div_mul_eq_mul_div]
  simpa only [inner_eq] using (ptLaw_tail O hχ hσ norm_le (Nat.cast_pos.2 hj)).trans (two_mul_exp_le hj)

/-- P02, proof of Proposition B.2: the two truncations differ with probability at most `2^(p₀ + 8 - p₁) p₁ (1 + χ)`; the
second term on the left is the probability that the coupling of `e` with `e'` fails. -/
theorem ptLaw_pairExc_le [NeZero q] (r : Rerand k m q) (i : Fin m) :
    (ptLaw O c.σ c.χ).real {y | PairExc O p c x j (12 * 2⁻¹ ^ j * c.χ * j) r i y} + 2⁻¹ ^ j ≤
      2 ^ (p + 8) * 2⁻¹ ^ j * j * (1 + c.χ) := by
  have measurable : Measurable fun y => second O x r i y := by
    simpa only [Function.comp_def] using (measurable_second (x := x) O i).comp (measurable_prodMk_left (x := r))
  have density : DensityMod (ptLaw O c.σ c.χ) (second O x r i ·) (1 + 1 / c.χ) := .prod (by fun_prop) fun z => by
    simpa only [second, AddCircle.coe_add, gaussianMeasure_real] using (Common.densityMod_realGaussian hχ).const_add _
  have jump : (ptLaw O c.σ c.χ).real {y | ↑(second O x r i y) ∈ Common.cellEdge (2 ^ p) 0 (12 * 2⁻¹ ^ j * c.χ * j)} ≤
      (1 + 1 / c.χ) * (2 * 2 ^ p * (12 * 2⁻¹ ^ j * c.χ * j)) := mod_cast density.real_cellEdge_le 0 (by positivity)
  have one_le : (1 : ℝ) ≤ 2 ^ p * j * (1 + c.χ) := by logs
  simp only [PairExc, Set.ofPred_or]
  grw [measureReal_union_le, measureReal_union_le, ptLaw_noise O hχ hσ hj, ptLaw_inner_le O hχ hσ hj hu, jump]
  calc _ = 2⁻¹ ^ j * (3 * 1 + 24 * (2 ^ p * j * (1 + c.χ))) := by field_simp; ring
    _ ≤ 2⁻¹ ^ j * (256 * (2 ^ p * j * (1 + c.χ))) := by gcongr; linarith
    _ = _ := by ring

theorem choice_exc_le [NeZero q] : (choiceLaw O m c).real {ω | Exc O p c x j (12 * 2⁻¹ ^ j * c.χ * j) ω} ≤
    m * (2 ^ (p + 8) * 2⁻¹ ^ j * j * (1 + c.χ) + 3 * 2⁻¹ ^ j) := by
  have eval (i : Fin m) := measurePreserving_eval (fun _ => ptLaw O c.σ c.χ) i
  have first (i : Fin m) : MeasurePreserving (fun ω : Choice O m => (ω.rerand, ω.pts i)) (choiceLaw O m c)
      ((uniformLaw _).toMeasure.prod (ptLaw O c.σ c.χ)) :=
    Measure.measurePreserving_swap.comp (((eval i).comp measurePreserving_fst).prod measurePreserving_snd)
  have second (i : Fin m) : MeasurePreserving (fun ω : Choice O m => ω.pts' i) (choiceLaw O m c) (ptLaw O c.σ c.χ) :=
    ((eval i).comp measurePreserving_snd).comp measurePreserving_fst
  have pull {f : Choice O m → O.Y × ℝ} (hf : MeasurePreserving f (choiceLaw O m c) (ptLaw O c.σ c.χ)) (B) :
      (choiceLaw O m c).real (f ⁻¹' B) ≤ (ptLaw O c.σ c.χ).real B :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le B)
  have pair (i) : (choiceLaw O m c).real {ω | PairExc O p c x j (12 * 2⁻¹ ^ j * c.χ * j) ω.rerand i (ω.pts i)} ≤
      2 ^ (p + 8) * 2⁻¹ ^ j * j * (1 + c.χ) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((first i).measure_preimage_le
      {w | PairExc O p c x j (12 * 2⁻¹ ^ j * c.χ * j) w.1 i w.2}).trans ?_)
    rw [Measure.prod_apply (measurableSet_pairExc O ..)]
    refine lintegral_le_const (.of_forall fun r => (ofReal_measureReal ..).ge.trans (ENNReal.ofReal_le_ofReal ?_))
    exact (le_add_of_nonneg_right (by positivity)).trans (ptLaw_pairExc_le O hχ hσ hj hu r i)
  have long (i) : (choiceLaw O m c).real {ω | LongPt O c j (ω.pts i)} ≤ 2⁻¹ ^ j :=
    (pull (measurePreserving_snd.comp (first i)) _).trans (ptLaw_long O hσ)
  have long' (i) : (choiceLaw O m c).real {ω | LongPt O c j (ω.pts' i)} ≤ 2⁻¹ ^ j :=
    (pull (second i) _).trans (ptLaw_long O hσ)
  have noise (i) : (choiceLaw O m c).real {ω | j < |(ω.pts' i).2 / c.χ|} ≤ 2⁻¹ ^ j :=
    (pull (second i) _).trans (ptLaw_noise O hχ hσ hj)
  simp only [Exc, Set.ofPred_exists, Set.ofPred_or]
  grw [measureReal_iUnion_fintype_le, measureReal_union_le, measureReal_union_le, measureReal_union_le, pair, long,
    long', noise]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

end QL.P02

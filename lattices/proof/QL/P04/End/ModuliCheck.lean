/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Text.Moduli
public import QL.P04.Machine.Sample
import QL.Cited.BLPRS13.End
import QL.P04.Hybrid.Haar
import QL.Prob.Measure.Kernel
import QL.Cited.BLPRS13.Prog
public import QL.Cited.BLPRS13.Switch
public import QL.Cited.BLPRS13.Main
public import QL.Algo.Draw.Gaussian.Real.Model
import QL.Prob.Measure.Interval

/-! # Paper 4, proof of Corollary 8.3: the test and its queries

The distinguisher is a test of samples as in [BLPRS13]; step 1 of the oracles `O_i`; the programs over real numbers that
form the queries, their laws and their time. -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Common
open BLPRS hiding round
open scoped ENNReal

/-! ## The distinguisher as a test of samples in `𝕋_q^(n') × 𝕋` -/

section
variable {k n q : ℕ} [NeZero q]

/-- The isomorphism `ℝ/ℤ → ℝ/qℤ`. -/
noncomputable def scale (q : ℕ) [NeZero q] : UnitAddCircle ≃+ AddCircle (q : ℝ) :=
  AddCircle.equivAddCircle (1 : ℝ) q one_ne_zero (NeZero.ne _)

private theorem scale_coe (x : ℝ) : scale q x = ((q * x : ℝ) : AddCircle (q : ℝ)) := by
  rw [scale, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul, mul_comm]

private theorem measurePreserving_scale : MeasurePreserving (scale q) volume AddCircle.haarAddCircle := by
  let e := AddCircle.homeomorphAddCircle (1 : ℝ) q one_ne_zero (NeZero.ne _)
  have := (scale q).isAddHaarMeasure_map volume e.continuous e.symm.continuous
  exact ⟨e.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- A sample of [BLPRS13] as a sample of Definition 3.1. -/
@[expose] noncomputable def conv (y : Common.Pair (k * n) q) : Sample k n q :=
  (fun p => y.1 (finProdFinEquiv p), scale q y.2)

private theorem measurable_conv : Measurable (conv : _ → Sample k n q) :=
  .prodMk (by fun_prop) (measurePreserving_scale.measurable.comp measurable_snd)

private theorem measurePreserving_renumber :
    MeasurePreserving (fun (a : Fin (k * n) → ZMod q) (p : Fin k × Fin n) => a (finProdFinEquiv p))
      (uniformLaw _).toMeasure (uniformOn Set.univ) := by
  refine ⟨.of_discrete, ?_⟩
  rw [toMeasure_uniform]
  exact uniformOn_map_bijective (finProdFinEquiv.symm.arrowCongr (.refl _)).bijective

/-- Samples with a fixed secret arise from samples with distribution `ℛ_k(β² q²)` by multiplication by an element of
`𝒰`. -/
private theorem map_conv_torusSample (s : Fin (k * n) → ZMod q) {β : ℝ} (hβ : 0 < β) : ∃ E ∈ Tri k n q,
    (torusSample β s).map conv = (topHybrid k n q ((q * β) ^ 2)).map (act · E) := by
  have hq : (0 : ℝ) < q := Fact.out
  refine ⟨fromBlocks 1 (.of fun p _ => s (finProdFinEquiv p)) 0 1, fun a b h => ?_, ?_⟩
  · rcases a with a | a <;> rcases b with b | b
    exacts [by simp [one_apply], absurd h a.1.2.not_ge, by simp, by simp]
  have error :
      MeasurePreserving (fun e : ℝ => ((q * e : ℝ) : AddCircle (q : ℝ))) (realGaussian β)
        ((realGaussian (q * β)).map (↑)) :=
    (MeasurePreserving.mk AddCircle.measurable_mk' rfl).comp ⟨measurable_const_mul _, realGaussian_map_const_mul q β⟩
  have top := (measurePreserving_renumber (k := k) (n := n) (q := q)).prod error
  have lwe := measurePreserving_torusSample s β
  rw [topHybrid_eq (by positivity), sqrt_sq (by positivity), ← top.map_eq, ← lwe.map_eq,
    Measure.map_map measurable_conv lwe.measurable,
    Measure.map_map (measurable_act.fun_comp measurable_prodMk_right) top.measurable]
  congr 1 with x : 1
  have inner : (fun p => x.1 (finProdFinEquiv p)) ⬝ᵥ (fun p => s (finProdFinEquiv p)) = x.1 ⬝ᵥ s :=
    comp_equiv_dotProduct_comp_equiv ..
  simp [conv, act, inner, ZMod.toAddCircle_apply, scale_coe, mul_div_cancel₀ _ hq.ne', incl, add_comm,
    -ZMod.natCast_val]

end

namespace Par

variable {P : Par} {O : Oracle P.Query} {m : ℕ} {idx : P.Place → Fin m}

variable (P O idx) in
/-- The distinguisher, run on the samples with the numbers `idx _`. -/
noncomputable def test (y : Fin m → Common.Pair (P.k * P.n) P.q) : ℝ := P.distinguish O fun a => conv (y (idx a))

theorem isAccept_test : IsAcceptanceFunction (P.test O idx) :=
  .comp (.of_mem measurable_distinguish distinguish_mem)
    (.of_eval fun _ => measurable_conv.comp (measurable_pi_apply _))

private theorem integral_test (h : idx.Injective) (μ : Measure (Common.Pair (P.k * P.n) P.q)) [IsProbabilityMeasure μ] :
    ∫ y, P.test O idx y ∂(Measure.pi fun _ => μ) = P.acc O (μ.map conv) := by
  have chosen : Measurable fun (y : Fin m → Common.Pair (P.k * P.n) P.q) a => conv (y (idx a)) :=
    .of_eval fun _ => measurable_conv.comp (measurable_pi_apply _)
  rw [acc, ← pi_map_comp (fun _ => μ) h fun _ => measurable_conv,
    integral_map chosen.aemeasurable measurable_distinguish.aestronglyMeasurable]
  rfl

/-- P04, proof of Corollary 8.3: the distinguisher accepts samples with any secret and any noise rate in `(0, α]` with
probability at least `7/8`, and uniform samples with probability at most `1/8`. -/
private theorem test_accepts (h : idx.Injective) (hO : P.Good O) :
    (∀ (s : Fin (P.k * P.n) → ℤ) (β : ℝ), 0 < β → β ≤ P.α →
      7 / 8 ≤ ∫ y, P.test O idx y ∂.pi fun _ => torusSample β (q := P.q) fun j => s j) ∧
    ∫ y, P.test O idx y ∂unifLaw _ m P.q ≤ 1 / 8 := by
  refine ⟨fun s β pos le => ?_, ?_⟩
  · obtain ⟨E, hE, sheared⟩ := map_conv_torusSample (k := P.k) (n := P.n) (q := P.q) (fun j => s j) pos
    have : IsProbabilityMeasure (topHybrid P.k P.n P.q ((P.q * β) ^ 2)) := isProb_topHybrid (by positivity)
    rw [integral_test h, sheared, acc_act _ hE]
    refine lem_window.2 hO _ (by positivity) ?_
    rw [← mul_pow, mul_comm P.α]
    gcongr
  · rw [unifLaw, integral_test h]
    exact (congrArg _ (measurePreserving_renumber.prod measurePreserving_scale).map_eq).trans_le lem_window.1

/-- Hence the advantage is at least `3/4`, for every distribution of the secret. -/
theorem wins_test (h : idx.Injective) (hO : P.Good O) (D : PMF (Fin (P.k * P.n) → ℤ)) :
    Wins (P.test O idx) D P.α (3 / 4) := by
  intro β hβ
  obtain ⟨accepts, uniform⟩ := test_accepts h hO
  have fixed (s) := accepts s (β s) (hβ s).1 (hβ s).2
  have lwe : 7 / 8 ≤ ∫ y, P.test O idx y ∂lweLaw m P.q D β := by
    rw [lweLaw_eq_mix, isAccept_test.integral_mix]
    exact PMF.le_ex (fun s _ => fixed s) (.of_bdd (.of_mem_Icc fun _ => isAccept_test.integral_mem _))
  exact le_trans (by linarith) (le_abs_self _)

/-! ## The distinguisher, with `rd` applied before the re-randomization -/

/-- Noise is added to the last entry of a sample of a list for `c`, and `rd` is applied. -/
private noncomputable def noisyPair (P : Par) (c : ℕ) (ϱ : P.Sample) : Measure (Pair (Fin P.k × Fin P.n) P.q) :=
  (realGaussian (P.α * P.q * √(c / P.cs))).map fun g : ℝ => (ϱ.1, rd (ϱ.2 + (g : AddCircle (P.q : ℝ))))

private instance (c : ℕ) (ϱ : P.Sample) : IsProbabilityMeasure (P.noisyPair c ϱ) := by
  unfold noisyPair
  infer_instance

/-- The query of a call is formed from a list `l`. -/
private noncomputable def formed (P : Par) (l : P.Query) : Option (Fin (P.cs + 1)) → PMF P.Query
  | some _ => (uniformOn (Tri P.k P.n P.q)).toPMF.map fun E j =>
      ((l j).1 ᵥ* E.toBlocks₁₁, (l j).2 + (l j).1 ⬝ᵥ fun b => E (.inl b) (.inr ()))
  | none => .uniformOfFintype _

/-- The lists for different calls are independent. -/
private theorem map_listOf (κ : P.Place → PMF (Pair (Fin P.k × Fin P.n) P.q)) :
    (PMF.pi κ).map P.listOf = PMF.pi fun t : P.Call => t.1.elim (.pure 0) fun c => .pi fun j => κ (c, t.2, j) := by
  refine PMF.ext_real fun y => ?_
  rw [← PMF.pr_singleton, PMF.pr_map, PMF.real_pi, Fintype.prod_prod_type, Fintype.prod_option]
  by_cases h : ∀ r, y (none, r) = 0
  · have fiber : P.listOf ⁻¹' {y} = {fun a => y (some a.1, a.2.1) a.2.2} := by
      ext w
      simp [funext_iff, listOf, Option.forall, h]
    simp [fiber, h, PMF.pr_singleton, PMF.pi_apply, Fintype.prod_prod_type, PMF.real]
  · obtain ⟨r, hr⟩ := not_forall.1 h
    have fiber : P.listOf ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun w e => hr (congrFun e (none, r)).symm
    rw [fiber, Finset.prod_eq_zero (Finset.mem_univ r) (by simp [PMF.real, hr]), zero_mul]
    simp [PMF.prob]

variable (𝒪 : RandomFunction P.Asked fun _ => Bool)

/-- The probability that the distinguisher accepts, given its queries; `none` stands for the abort in step 2. -/
@[expose] noncomputable def accepting (o : Option (P.Call → P.Query)) : ℝ :=
  o.elim 0 fun Q => (answers 𝒪 Q).prob {β | P.Accepts β}

private theorem accepting_mem : ∀ o, accepting 𝒪 o ∈ Set.Icc 0 1
  | none => ⟨le_rfl, zero_le_one⟩
  | some _ => PMF.pr_mem_Icc ..

variable (P) in
/-- The law of the queries, given the rounded samples. -/
private noncomputable def queriesOf (w : P.Place → Pair (Fin P.k × Fin P.n) P.q) : PMF (Option (P.Call → P.Query)) :=
  (PMF.pi fun t : P.Call => P.formed (P.listOf w t) t.1).map some

private theorem bit_formed (ϱ : P.Place → P.Sample) (t : P.Call) :
    P.bit 𝒪 ((t.1.elim (.pure 0) fun c => PMF.pi fun j => (P.noisyPair c (ϱ (c, t.2, j))).toPMF).bind
      (P.formed · t.1)) =
      .bernoulliReal (P.callPr (P.oracle 𝒪) ϱ t) := by
  rw [bit_eq]
  obtain ⟨_ | c, r⟩ := t
  · simp [formed, callPr, toMeasure_uniform]
  simp only [callPr, queryLaw_eq_pairs, formed, Option.elim, toMeasure_rerandPairs _ (Measure.toPMF_toMeasure _),
    PMF.toMeasure_pi, Measure.toPMF_toMeasure, noisyPair]

/-- The order of rounding and re-randomization does not matter. -/
private theorem integral_accepting (ϱ : P.Place → P.Sample) :
    ∫ w, (P.queriesOf w).expectation (accepting 𝒪) ∂(.pi fun a => P.noisyPair a.1 (ϱ a)) =
      P.distinguish (P.oracle 𝒪) ϱ := by
  let κ (a : P.Place) := (P.noisyPair a.1 (ϱ a)).toPMF
  have given (w) : (P.queriesOf w).expectation (accepting 𝒪) =
      (PMF.pi fun t : P.Call => P.bit 𝒪 (P.formed (P.listOf w t) t.1)).prob {β | P.Accepts β} := by
    simp only [queriesOf, PMF.ex_map_eq, bit]
    rw [PMF.pi_bind _ fun _ y => (𝒪 (P.write y)).map (· == some true), PMF.pr_bind]
    rfl
  calc _ = (PMF.pi κ).expectation fun w => (P.queriesOf w).expectation (accepting 𝒪) := by
        simp only [← PMF.integral_eq_ex (PMF.pi κ), PMF.toMeasure_pi, κ, Measure.toPMF_toMeasure]
    _ = (((PMF.pi κ).map P.listOf).bind fun l => .pi fun t : P.Call => P.bit 𝒪 (P.formed (l t) t.1)).prob
          {β | P.Accepts β} := by simp only [given, PMF.bind_map, PMF.pr_bind, Function.comp_def]
    _ = _ := by
        rw [map_listOf, ← PMF.pi_bind _ fun (t : P.Call) l => P.bit 𝒪 (P.formed l t.1), distinguish]
        simp only [← bit_formed, bit, PMF.bind_bind, κ]

end Par

/-! ## Step 1 of the oracles -/

/-- The uniform distribution on `[0, 1)`. -/
noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (.Ico 0 1)

private theorem map_unitLaw (z : ℤ) :
    unitLaw.map (fun u : ℝ => z + (u - 1 / 2)) = volume.restrict (round ⁻¹' {z}) := by
  have shift := (measurePreserving_add_left volume (z - 1 / 2 : ℝ)).restrict_preimage (measurable_round (.singleton z))
  convert shift.map_eq using 2
  · funext u
    ring
  · refine congrArg _ (Set.ext fun u => ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, round_eq_iff, Set.mem_Ico]
    num

private theorem volume_round (z : ℤ) : volume ((round : ℝ → ℤ) ⁻¹' {z}) = 1 := by
  rw [← Measure.restrict_apply_univ, ← map_unitLaw, Measure.map_apply (by fun_prop) .univ]
  simp

/-- The measure whose density on `[z - 1/2, z + 1/2)` is `f z`. -/
private noncomputable def steps (f : ℤ → ℝ≥0∞) : Measure ℝ := volume.withDensity fun x => f (round x)

private theorem steps_apply (f : ℤ → ℝ≥0∞) {A : Set ℝ} (hA : MeasurableSet A) :
    steps f A = ∑' z, f z * volume (A ∩ round ⁻¹' {z}) := by
  rw [steps, withDensity_apply _ hA, ← lintegral_map .of_discrete measurable_round, lintegral_countable']
  simp [Measure.map_apply measurable_round, measurable_round (.singleton _), Set.inter_comm]

/-- For a density `x ↦ p |x|` with decreasing `p`, the oscillations on these intervals add up to at most `2 p 0`. -/
private theorem tsum_upper_le {p : ℝ → ℝ≥0∞} (h : p (1 / 2) ≤ p 0) :
    ∑' z : ℤ, p (max (|(z : ℝ)| - 1 / 2) 0) ≤ ∑' z : ℤ, p (|(z : ℝ)| + 1 / 2) + 2 * p 0 := by
  have even (f : ℝ → ℝ≥0∞) : ∑' z : ℤ, f |(z : ℝ)| = f 0 + 2 * ∑' i : ℕ, f (i + 1) := by
    rw [(ENNReal.summable.hasSum.of_nat_of_neg_add_one ENNReal.summable.hasSum).tsum_eq,
      tsum_eq_zero_add' ENNReal.summable, two_mul, add_assoc]
    norm_cast
  have shift : ∑' i : ℕ, p (max (i + 1 - 1 / 2) 0) = p (1 / 2) + ∑' i : ℕ, p (i + 1 + 1 / 2) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    congr 2
    · norm_num
    · funext i
      rw [max_eq_left (by num)]
      push_cast
      ring_nf
  rw [even fun x => p (max (x - 1 / 2) 0), even fun x => p (x + 1 / 2), shift, max_eq_right (by norm_num), zero_add]
  calc p 0 + 2 * (p (1 / 2) + ∑' i : ℕ, p (i + 1 + 1 / 2))
      = p (1 / 2) + 2 * ∑' i : ℕ, p (i + 1 + 1 / 2) + (p 0 + p (1 / 2)) := by ring
    _ ≤ p (1 / 2) + 2 * ∑' i : ℕ, p (i + 1 + 1 / 2) + (p 0 + p 0) := by gcongr
    _ = _ := by ring

/-- `rd(e) + u`, with `u` uniform in `[-1/2, 1/2)`, is close to `e`: on each interval `[z - 1/2, z + 1/2)`, both
densities lie between the infimum and the supremum of the density of `e`. -/
theorem tv_round_add {w : ℝ} (hw : 0 < w) :
    ((floorLaw w (1 / 2)).mix fun z => unitLaw.map fun u : ℝ => z + (u - 1 / 2)).totalVariation (realGaussian w) ≤
      1 / w := by
  let p (x : ℝ) : ℝ≥0∞ := .ofReal (w⁻¹ * exp (-π * x ^ 2 / w ^ 2))
  let lower (z : ℤ) := p (|(z : ℝ)| + 1 / 2)
  let upper (z : ℤ) := p (max (|(z : ℝ)| - 1 / 2) 0)
  have anti {x y : ℝ} (h : |y| ≤ |x|) : p x ≤ p y := by
    have squares : y ^ 2 ≤ x ^ 2 := sq_le_sq.2 h
    simp only [p, neg_mul, neg_div]
    gcongr
  have gauss : realGaussian w ∈ Set.Icc (steps lower) (steps upper) := by
    rw [show realGaussian w = volume.withDensity p by
      simp only [p, realGaussian_eq_withDensity hw, gaussianWeight, norm_eq_abs, sq_abs, inv_mul_eq_div, mul_div_assoc]]
    constructor <;> refine withDensity_mono (.of_forall fun x => anti ?_)
    · num [abs_sub_round x]
    · rw [abs_of_nonneg (le_max_right ..), max_le_iff]
      num [abs_sub_round x, abs_sub_abs_le_abs_sub (round x : ℝ) x, abs_sub_comm x (round x)]
  have cell (f : ℤ → ℝ≥0∞) (z) : steps f (round ⁻¹' {z}) = f z := by
    rw [steps_apply _ (measurable_round (.singleton z)), tsum_eq_single z fun z' ne => ?_]
    · simp [volume_round]
    · simp [← Set.preimage_inter, ne.symm]
  have mean (z) : floorLaw w (1 / 2) z ∈ Set.Icc (lower z) (upper z) := by
    rw [← PMF.toMeasure_apply_singleton _ z .of_discrete, toMeasure_floorLaw_half,
      Measure.map_apply measurable_round .of_discrete, ← cell lower, ← cell upper]
    exact ⟨gauss.1 _, gauss.2 _⟩
  have density : ((floorLaw w (1 / 2)).mix fun z => unitLaw.map fun u : ℝ => z + (u - 1 / 2)) =
      steps (floorLaw w (1 / 2)) := by
    ext A hA
    simp only [map_unitLaw, PMF.mix_apply _ _ hA, steps_apply _ hA, Measure.restrict_apply hA]
  have variation : ENNReal.ofReal (2 * (1 / w)) = 2 * p 0 := by simp [p]
  refine Measure.tv_le_of_mem_Icc ?_ gauss (by positivity) ?_
  · rw [density]
    exact ⟨withDensity_mono (.of_forall fun _ => (mean _).1), withDensity_mono (.of_forall fun _ => (mean _).2)⟩
  · simp only [steps_apply _ .univ, Set.univ_inter, volume_round, mul_one, variation]
    exact tsum_upper_le (anti (by simp))

section
variable {k m q : ℕ}

/-- A uniform element of `[-1/2, 1/2)` is added to the last entry of a pair, which is then divided by `q`. -/
noncomputable def blurOne (z : (Fin k → ZMod q) × ZMod q) : Measure (Common.Pair k q) :=
  unitLaw.map fun u => (z.1, ((z.2.val + (u - 1 / 2)) / q : ℝ))

/-- The same for `m` pairs, independently. -/
noncomputable def blur (x : Samples (ZMod q) (ZMod q) m k) : Measure (Fin m → Common.Pair k q) :=
  .pi fun l => blurOne (x.1 l, x.2 l)

instance (z : (Fin k → ZMod q) × ZMod q) : IsProbabilityMeasure (blurOne z) := by
  unfold blurOne
  infer_instance

instance (x : Samples (ZMod q) (ZMod q) m k) : IsProbabilityMeasure (blur x) := by
  unfold blur
  infer_instance

variable [NeZero q]

private theorem mix_blur (κ : PMF ((Fin k → ZMod q) × ZMod q)) :
    ((iid κ m).map ofRows).mix blur = .pi fun _ => κ.mix blurOne := by
  rw [PMF.mix_map, pi_mix (fun _ => κ) fun _ => blurOne]
  rfl

private theorem blurOne_add (a : Fin k → ZMod q) (c : ZMod q) (z : ℤ) : blurOne (a, c + z) =
    unitLaw.map fun u : ℝ => (a, ZMod.toAddCircle c + (((z + (u - 1 / 2)) / q : ℝ) : UnitAddCircle)) := by
  simp only [blurOne, add_div, AddCircle.coe_add, ← ZMod.toAddCircle_apply, map_add, ZMod.toAddCircle_intCast,
    add_assoc]

/-- Step 1 turns uniform pairs into uniform samples. -/
theorem mix_blur_uniformLaw : (uniformLaw _).mix blur = unifLaw k m q := by
  have offset : Measurable fun u : ℝ => (((u - 1 / 2) / q : ℝ) : UnitAddCircle) := by fun_prop
  have multiple : (unitLaw.map fun u => (((u - 1 / 2) / q : ℝ) : UnitAddCircle)).map ((q : ℤ) • ·) = volume := by
    have circle : MeasurePreserving ((↑) : ℝ → UnitAddCircle) unitLaw volume := by
      simpa [Measure.restrict_congr_set Ico_ae_eq_Ioc] using UnitAddCircle.measurePreserving_mk 0
    have shifted := (measurePreserving_sub_right volume ((1 / 2 : ℝ) : UnitAddCircle)).comp circle
    rw [Measure.map_map (by fun_prop) offset, ← shifted.map_eq]
    congr 1 with u
    simp only [Function.comp, ← AddCircle.coe_zsmul, ← AddCircle.coe_sub, zsmul_eq_mul, Int.cast_natCast]
    rw [mul_div_cancel₀ _ (NeZero.ne _)]
  rw [uniformLaw_eq_map_ofRows, mix_blur, unifLaw, unifPair_eq_mix, PMF.uniform_prod, PMF.mix_bind]
  congr with _ : 2
  congr with a : 1
  rw [← mix_map_add_eq_volume multiple, PMF.map_mix _ _ measurable_prodMk_left, PMF.mix_map]
  congr with b : 1
  rw [Measure.map_map (measurable_const_add _) offset, Measure.map_map measurable_prodMk_left (by fun_prop)]
  simpa [Function.comp_def] using blurOne_add a b 0

/-- Step 1 turns LWE samples nearly into samples with continuous errors. -/
theorem tv_mix_blur {α : ℝ} (hα : 0 < α) :
    ((lweRounded k m q α).mix blur).totalVariation (lweLaw m q (anySecret k q) fun _ => α) ≤ m * (1 / (α * q)) := by
  have hq : (0 : ℝ) < q := Fact.out
  have one (s : Fin k → ZMod q) :
      ((lweSample ((floorLaw (α * q) (1 / 2)).map (↑)) s).mix blurOne).totalVariation (torusSample α s) ≤
        1 / (α * q) := by
    rw [lweSample, PMF.mix_bind, torusSample_eq_mix]
    refine PMF.tv_mix_mix_le _ _ _ fun a => ?_
    let sample (e : ℝ) : Common.Pair k q := (a, ZMod.toAddCircle (a ⬝ᵥ s) + ((e / q : ℝ) : UnitAddCircle))
    have measurable : Measurable sample := by fun_prop
    have close := (Measure.tv_map_le _ _ measurable).trans (tv_round_add (mul_pos hα hq))
    rw [PMF.map_mix _ _ measurable, mul_comm α, ← realGaussian_map_const_mul,
      Measure.map_map measurable (measurable_const_mul _)] at close
    rw [PMF.mix_map, PMF.mix_map, mul_comm α]
    convert close using 3
    · funext z
      rw [Measure.map_map measurable (by fun_prop), blurOne_add]
      rfl
    · funext e
      simp [sample, hq.ne']
  rw [lweLaw_anySecret, lweRounded, Common.lweSamples, PMF.mix_bind]
  refine PMF.tv_mix_mix_le _ _ _ fun s => ?_
  rw [lweSamplesAt_errors, mix_blur]
  exact (Measure.tv_pi_le ..).trans (by simpa using mul_le_mul_of_nonneg_left (one s) m.cast_nonneg)

/-! ## The queries are formed with real numbers -/

private theorem impl_blurProg (x : Samples (ZMod q) (ZMod q) m k) :
    BLPRS.Impl (blurProg x) (regs Empty) get fun _ => blur x := by
  refine ((impl_lay _).append (impl_cells _ _)).congr fun s => ?_
  have one (l) : Measurable fun u : ℝ => ((x.1 l, (((x.2 l).val + (u - 1 / 2)) / q : ℝ)) : Common.Pair k q) := by
    fun_prop
  unfold blur blurOne
  rw [← Measure.pi_map_pi fun l => (one l).aemeasurable,
    ← Measure.bind_dirac_eq_map _ (.of_eval fun l => (one l).fun_comp (measurable_pi_apply l))]
  congr 1
  · simp [layLaw]
  funext u
  rw [map_ofSlots_cells, ← Measure.pi_dirac]
  congr 1 with l : 1
  rw [residues_keep (w := fun j => (x.1 l j).val) fun j => by simp [-ZMod.natCast_val], law_keep,
    Measure.map_dirac' AddCircle.measurable_mk', Measure.dirac_prod_dirac]
  congr 3
  · simp
  · simp [-ZMod.natCast_val]
    ring

/-- The last entries, in `[0, 1)`, are multiplied by `q` and rounded; they stand first. -/
private noncomputable def roundInts (y : Fin m → Common.Pair k q) (p : Slot m k) : ℤ :=
  (Fin.cons ⌊q * (y p.1).2.rep + 1 / 2⌋ fun j => ((y p.1).1 j).val : Fin (k + 1) → ℤ) p.2

private theorem measurable_roundInts : Measurable (roundInts : (Fin m → Common.Pair k q) → _) := by
  refine .of_eval fun (l, j) => ?_
  cases j using Fin.cases with
  | zero => exact (((measurable_rep.comp (measurable_pi_apply l).snd).const_mul _).add_const _).floor
  | succ j => exact (measurable_of_countable fun a : Fin k → ZMod q => ((a j).val : ℤ)).comp (measurable_pi_apply l).fst

private theorem abs_roundInts_le (y : Fin m → Common.Pair k q) (p) : |roundInts y p| ≤ q := by
  obtain ⟨l, j⟩ := p
  cases j using Fin.cases with
  | zero =>
    have scaled : q * (y l).2.rep ∈ Set.Icc (0 : ℝ) q :=
      ⟨mul_nonneg q.cast_nonneg (rep_nonneg _), mul_le_of_le_one_right q.cast_nonneg (rep_lt_one _).le⟩
    simp only [roundInts, Fin.cons_zero]
    num [scaled.1, scaled.2]
  | succ j => simpa [roundInts, -ZMod.natCast_val] using (ZMod.val_lt _).le

private theorem impl_roundProg :
    BLPRS.Impl (roundProg m k q) get (ints (Slot m k)) fun y : Fin m → Common.Pair k q => .dirac (roundInts y) := by
  have floors : Measurable fun (y : Slot m k → ℝ) p => ⌊y p⌋ := by fun_prop
  refine (impl_reduceProg.pre ((impl_lay _).out floors)).congr fun y => ?_
  rw [layLaw_of_dirac
    (y := fun p => (Fin.cons (q * (y p.1).2.rep + 1 / 2) fun j => ((y p.1).1 j).val : Fin (k + 1) → ℝ) p.2),
    Measure.map_dirac' floors]
  · congr 1 with ⟨l, j⟩
    cases j using Fin.cases <;> simp [roundInts, -ZMod.natCast_val]
  · rintro ⟨l, j⟩
    cases j using Fin.cases <;> simp [cells, -ZMod.natCast_val]

omit [NeZero q] in
/-- A program that ends with the rounding is long enough for the number and the size of its outputs. -/
private theorem le_leafCount_roundProg (R : RProg) : Enumeration.card (Slot m k) ≤ leafCount (R ++ roundProg m k q) ∧
    ∀ _ : Fin m, (q : ℤ) ≤ 2 ^ leafCount (R ++ roundProg m k q) := by
  have last := leafCount_le_of_mem (l := R ++ roundProg m k q)
    (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  refine ⟨(length_layer ..).ge.trans ((length_lt_leafCount _).le.trans last), fun l => ?_⟩
  let row := (Enumeration.list : List (Slot m k)).map (Pi.single (l, 0) (q : ℚ))
  have entry : leafCount (q : ℚ) ≤ leafCount row :=
    leafCount_le_of_mem (List.mem_map.2 ⟨(l, 0), Enumeration.complete _, by simp⟩)
  have cell : leafCount (row, (1 / 2 : ℚ), ROp.keep) ≤ leafCount (R ++ roundProg m k q) :=
    (leafCount_le_of_mem (List.mem_map.2 ⟨(l, 0), Enumeration.complete _, rfl⟩)).trans last
  exact_mod_cast num_le_of_leafCount (entry.trans ((Nat.le_add_right _ _).trans cell))

/-- The law of the integers that are read after a program that starts with an empty layer of inputs. -/
private theorem dist_askRound {R : RProg} {Y : Measure (Fin m → Common.Pair k q)} [IsProbabilityMeasure Y]
    (h : BLPRS.Impl R (regs Empty) get fun _ => Y) :
    (askReal (Slot m k) (R ++ roundProg m k q)).Dist (askLaws realBd realSpec) (Y.map roundInts).toPMF := by
  refine dist_askReal ?_ (le_leafCount_roundProg R).1 (fun z hz p => ?_) fun _ => le_rfl
  · rw [Measure.map_map (by fun_prop) measurable_regs, Measure.toPMF_toMeasure,
      ← Measure.bind_dirac_eq_map _ measurable_roundInts]
    exact (h.append impl_roundProg).law 0
  · rw [PMF.mem_support_iff, Measure.toPMF_apply, Measure.map_apply measurable_roundInts .of_discrete] at hz
    obtain ⟨y, rfl⟩ := nonempty_of_measure_ne_zero hz
    exact (abs_roundInts_le y p).trans ((le_leafCount_roundProg R).2 p.1)

end

namespace Par

variable (P : Par) {m : ℕ} (h : Enumeration.card P.Place ≤ m) (b : ℚ)

/-- The first `m_*` samples are arranged in lists. -/
@[expose] noncomputable def first (a : P.Place) : Fin m := ((Enumeration.equiv P.Place).symm a).castLE h

/-- The random map of step 3, for `b = β²`. -/
noncomputable abbrev switch (m q : ℕ) :
    (Fin m → Common.Pair (P.k * P.n) q) → Measure (Fin m → Common.Pair (P.k * P.n) P.q) :=
  switchAll P.q √(b / (4 * (P.k * P.n : ℕ)) : ℚ) √((P.k * P.n : ℕ) : ℚ)

/-- Independent Gaussians of widths `β √(c/c_*)` are added to the last entries of the first `m_*` samples. -/
private noncomputable def noise (y : Fin m → Common.Pair (P.k * P.n) P.q) :
    Measure (Fin (Enumeration.card P.Place) → Common.Pair (P.k * P.n) P.q) :=
  .pi fun l => (realGaussian √(b * (Enumeration.equiv P.Place l).1 / P.cs : ℚ)).map fun e : ℝ =>
    ((y (l.castLE h)).1, (y (l.castLE h)).2 + (e : UnitAddCircle))

private theorem impl_noiseProg : BLPRS.Impl (P.noiseProg h b) get get (P.noise h b) := by
  refine impl_after_reduce fun y => ?_
  rw [map_ofSlots_cells, noise]
  congr 1 with l : 1
  rw [residues_keep (w := fun j => ((y (l.castLE h)).1 j).val) fun j => by simp [-ZMod.natCast_val], law_gauss,
    map_coe_add, dirac_prod_map _ _ (measurable_add_coe _)]
  simp

private theorem isRandom_noise : IsRandom (P.noise h b) := by
  refine ⟨(P.impl_noiseProg h b).measurable, fun _ => ?_⟩
  unfold noise
  infer_instance

variable {P b} in
/-- The noise and the rounding are those of the distinguisher. -/
private theorem map_noise (hb : (b : ℝ) = P.α ^ 2) (y) : (P.noise h b y).map (P.pairsOf ∘ roundInts) =
    .pi fun a => P.noisyPair a.1 (conv (y (P.first h a))) := by
  have rounded : P.pairsOf ∘ roundInts = fun y a => rdLast (conv (y ((Enumeration.equiv P.Place).symm a))) := by
    funext y a
    rw [rdLast, conv, ← coe_rep (y _).2, scale_coe, rd_coe, round_eq]
    simp [pairsOf, roundInts]
  have one : Measurable fun y : Common.Pair (P.k * P.n) P.q => rdLast (conv y) := measurable_rdLast.comp measurable_conv
  have width (c : ℕ) : P.α * P.q * √(c / P.cs) = P.q * √(b * c / P.cs : ℚ) := by
    push_cast
    rw [mul_div_assoc, hb, sqrt_mul (sq_nonneg _), sqrt_sq P.α_pos.le, mul_left_comm, mul_assoc]
  rw [rounded, noise, pi_map_comp _ (Enumeration.equiv P.Place).symm.injective fun _ => one]
  congr 1 with a : 1
  rw [Measure.map_map one (measurable_const.prodMk (measurable_add_coe _)), Equiv.apply_symm_apply, noisyPair, width,
    ← realGaussian_map_const_mul, Measure.map_map (measurable_const.prodMk
      (measurable_rd.fun_comp (AddCircle.measurable_mk'.const_add _))) (measurable_const_mul _)]
  simp only [Function.comp_def, rdLast, conv, map_add, scale_coe, first]

private theorem dist_form {P : Par} (l c) : (P.form l c).Dist (askLaws realBd realSpec) (P.formed l c) := by
  obtain _ | c := c
  · refine ((Common.dist_drawMod _).map_step _).congr ?_
    refine PMF.map_uniform_of_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun y p => Sum.elim (y p.1).1 (fun _ => (y p.1).2) p.2, fun r => funext ?_, fun _ => rfl⟩)
    rintro ⟨j, _ | _⟩ <;> rfl
  have entries : (uniformLaw (P.Coord × P.Coord → ZMod P.q)).map
      (fun r p => if blk p.1 < blk p.2 then r p else if p.1 = p.2 then 1 else 0) =
      .pi fun p => if blk p.1 < blk p.2 then uniformLaw _ else .pure (if p.1 = p.2 then 1 else 0) := by
    simpa only [PMF.pi_uniform, ite_not] using PMF.map_pi_ite (fun _ => PMF.uniformOfFintype (ZMod P.q))
      (fun p : P.Coord × P.Coord => ¬blk p.1 < blk p.2) fun p => if p.1 = p.2 then 1 else 0
  refine .congr (.bind (dist_drawWhere _ _) fun _ _ => .step_bind (.step _)) ?_
  change PMF.map _ _ = _
  same_draws [formed, (PMF.toPMF_eq_iff_toMeasure_eq ..).2 toMeasure_tri.symm, ← entries] with r
  simp +contextual only [ite_eq_left]

variable {k q : ℕ} [NeZero (P.k * P.n)] [NeZero q] (h' : P.k * P.n ≤ m) (a : ℚ) (i : Fin 3)
  (x : Samples (ZMod q) (ZMod q) m k) {P}

theorem asks_lists {ans} : (P.lists h' h a b i x).Asks ans (Sum.elim ⊥ RFits) := by
  refine .step_bind (.bind (BLPRS.Par.asks_text _ _) fun o _ => ?_)
  cases o
  · exact .pure
  refine .step_bind (.step_bind (.bind (asks_askReal (le_leafCount_roundProg _).1 _) fun z _ => ?_))
  refine .bind (.tab fun t => ?_) fun _ _ => .pure
  cases t.1
  · exact .bind (asks_drawMod _ _) fun _ _ => .step
  · exact .bind (.bind (asks_drawMod _ _) fun _ _ => .pure) fun _ _ => .step_bind .step

/-- The number `E` of computations with real numbers. -/
theorem events_lists {L : Laws RAsk} : (P.lists h' h a b i x).events L ≤ (2 * Enumeration.card P.Call + 9 : ℕ) := by
  have choices : (P.second h' a i k q).text.events L ≤ (7 : ℕ) :=
    (Alg.events_mono fun _ _ => id).trans (BLPRS.Par.costs_text _ fun _ _ _ r => asks_drawMod r _).events
  refine (Alg.wp_bind_le (r' := 1 + (1 + Fintype.card P.Call * (1 + 1))) (L.good _) choices fun o _ => ?_).trans_eq
    (by rw [Enumeration.card_eq]; push_cast; ring)
  cases o
  · exact zero_le
  refine Alg.wp_bind_le (t := askReal _ _) (L.good _) (events_askReal _ _) fun z _ => ?_
  refine (Alg.Spends.tab (ans := L.ans) (fun t => .of_cost (r := 1) ?_) le_rfl).cost.trans_eq (add_comm ..)
  cases t.1 <;> exact events_drawMod _ _

variable {b a}

theorem wide_lists {w : ℝ} (pos : 0 < a) (ha : w ≤ q ^ 2 * a) (hb : w ≤ P.q ^ 2 * (b / (4 * (P.k * P.n : ℕ)) : ℚ))
    {ans} : (P.lists h' h a b i x).Asks ans (Sum.elim ⊤ (·.1.Above w)) := by
  refine .step_bind (.bind (BLPRS.Par.wide_text _ _) fun o out => ?_)
  obtain _ | R := o
  · exact .pure
  have second : R.Above w := (BLPRS.Par.sure_text pos _ _ out R rfl).2.mono ha
  refine .step_bind (.step_bind (.bind (.bind (.ask ?_) fun _ _ => .pure) fun z _ => ?_))
  · simp only [Sum.elim_inr, wide_append, second, wide_switchProg hb]
    simp [blurProg, noiseProg, roundProg]
  refine .bind (.tab fun t => ?_) fun _ _ => .pure
  cases t.1
  · exact .bind (wide_drawMod _ _ _) fun _ _ => .step
  · exact .bind (.bind (wide_drawMod _ _ _) fun _ _ => .pure) fun _ _ => .step_bind .step

/-- The probability that the distinguisher accepts is that of the test after the three maps. -/
theorem dist_lists [NeZero m] (ha : 0 < a) (hb : (b : ℝ) = P.α ^ 2) :
    ∃ μ, (P.lists h' h a b i x).Dist (askLaws realBd realSpec) μ ∧ ∀ 𝒪, μ.expectation (accepting 𝒪) =
      ∫ y, afterRed h' √a i (after (P.switch b m q) (P.test (P.oracle 𝒪) (P.first h))) y ∂blur x := by
  have width_pos : 0 < b / (4 * (P.k * P.n : ℕ)) :=
    div_pos (Rat.cast_pos.1 (hb ▸ pow_pos P.α_pos 2)) (mod_cast Nat.mul_pos four_pos (NeZero.pos _))
  have written := (P.second h' a i k q).dist_text
  have second (R) : IsRandom (runOn (m := m) (n := k) (q := q) (n' := P.k * P.n) (q' := q) R) := isRandom_runOn R
  have third : IsRandom (P.switch b m q) := isRandom_switchAll ..
  have fourth : IsRandom (P.noise h b) := P.isRandom_noise h b
  let samples (R) := (blur x).bind fun y => (runOn R y).bind fun y => (P.switch b m q y).bind (P.noise h b)
  have prob (R : RProg) : IsProbabilityMeasure (samples R) :=
    ((second R).bind (third.bind fourth)).isProbabilityMeasure_bind
  let rest (R) := ((samples R).map roundInts).toPMF.bind fun z => P.queriesOf (P.pairsOf z)
  refine ⟨(P.second h' a i k q).law.bind (·.elim (.pure none) rest), written.bind fun o ho => ?_, fun 𝒪 => ?_⟩
  · obtain _ | R := o
    · exact .pure none
    have impl := (impl_blurProg x).append ((BLPRS.Par.sure_text ha _ _ (written.out ho) R rfl).1.append
      ((impl_switchProg P.q width_pos (P.k * P.n : ℕ)).append (P.impl_noiseProg h b)))
    simp only [← List.append_assoc] at impl
    exact (dist_askRound impl).bind fun z _ => (Alg.Law.tab fun t : P.Call => dist_form _ t.1).map some
  let T (y : Fin _ → Common.Pair (P.k * P.n) P.q) := (P.queriesOf (P.pairsOf (roundInts y))).expectation (accepting 𝒪)
  have hT : IsAcceptanceFunction T :=
    (IsAcceptanceFunction.of_countable fun z =>
      (P.queriesOf (P.pairsOf z)).ex_mem_Icc (accepting_mem 𝒪)).comp measurable_roundInts
  have test_eq : P.test (P.oracle 𝒪) (P.first h) = after (P.noise h b) T := by
    funext y
    rw [after, test, ← integral_accepting, ← map_noise h hb, integral_map
      (Measurable.of_discrete.comp measurable_roundInts).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    rfl
  have switched := (hT.after fourth).after third
  rw [PMF.HasEx.ex_bind (PMF.Bdd.of_mem_Icc (accepting_mem 𝒪)).hasEx, test_eq,
    ← BLPRS.Par.pull_law (p := P.second h' a i k q) ha switched]
  simp only [pull_eq_ex _ switched]
  rw [IsAcceptanceFunction.integral_ex (isAccept_run switched)]
  refine PMF.ex_congr fun o _ => ?_
  obtain _ | R := o
  · simp [accepting]
  simp only [Option.elim_some, rest]
  rw [PMF.HasEx.ex_bind (PMF.Bdd.of_mem_Icc (accepting_mem 𝒪)).hasEx, ← hT.after_bind third fourth,
    ← hT.after_bind (second R) (third.bind fourth), hT.integral_after ((second R).bind (third.bind fourth))]
  exact (PMF.integral_comp_eq_ex measurable_roundInts (Measure.toPMF_toMeasure _).symm _).symm

end Par

/-! ## Time -/

private derive_poly askReal as Feas (askAns realBd)

variable {Γ : Ctx} {P : Γ.ι → Par} {k m q : Γ.ι → ℕ} {a b : Γ.ι → ℚ} [∀ i, NeZero ((P i).k * (P i).n)]
  [∀ i, NeZero (q i)] {h' : ∀ i, (P i).k * (P i).n ≤ m i} {h : ∀ i, Enumeration.card (P i).Place ≤ m i}
  {j : Γ.ι → Fin 3} {x : ∀ i, Samples (ZMod (q i)) (ZMod (q i)) (m i) (k i)}

theorem feas_lists (given : Given Γ P b) (hk : PolyU Γ k) (hm : PolyU Γ m) (hq : Poly Γ q) (ha : Poly Γ a)
    (hj : Poly Γ j) (hx : Poly Γ x) :
    Feas Γ (fun _ => askAns (O := RAns) realBd) fun i => (P i).lists (h' i) (h i) (a i) (b i) (j i) (x i) := by
  have hc := given.cs
  obtain ⟨hk', hm', -, hn', hq', hb, -, hr⟩ := given
  have dimension : PolyU Γ fun i => (P i).k * (P i).n := hk'.un_mul hn'
  have places : PolyEnum Γ fun i => (P i).Place := by poly
  have count := places.enumCard
  have drawTri := (brisk_drawWhere (I := fun i => (P i).Coord × (P i).Coord) (p := fun _ p => blk p.1 < blk p.2)
    (by poly) (by poly [blk]) hq').feas
  have drawUniform := feas_drawMod (I := fun i => Fin (P i).m × (P i).Coord) (by poly) hq'
  have blurring : Poly Γ fun i => blurProg (x i) := by poly [blurProg]
  have noising : Poly Γ fun i => (P i).noiseProg (h i) (b i) := by poly [Par.noiseProg]
  have rounding : Poly Γ fun i => roundProg (Enumeration.card (P i).Place) ((P i).k * (P i).n) (P i).q := by
    poly [roundProg]
  have zero : Poly Γ fun i => (0 : (P i).Query) :=
    show Poly Γ fun i => (fun _ => (fun _ => 0, 0) : (P i).Query) by poly
  have second :=
    (BLPRS.Par.brisk_text (p := fun i => (P i).second (h' i) (a i) (j i) (k i) (q i)) hj hk hm dimension hq ha).feas
  poly [Par.lists, Par.form, Par.listOf, Par.pairsOf, blk]

end QL.P04

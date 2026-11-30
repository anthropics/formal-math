/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Overlattice
public import QL.Lattice.Lwe.Torus
public import QL.Prob.Test.Accept
import QL.Prob.Test.Solvers
public import QL.Prob.Coupling.Lifts
import QL.Lattice.Euclid.Dual.Basic
import QL.Gauss.Int.Mass
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import QL.Prob.Distance.Pinsker
import QL.Num.Logs.Basic
import QL.Prob.Pmf.Indep
import QL.Prob.Coupling.LiftsLaw
import QL.Algebra.Circle.Characters

/-! # Overlattices, associated pairs and acceptance probabilities (paper 2, Sections 20.1 and 20.3) -/

public section

namespace QL.P02

open Real MeasureTheory InformationTheory Euclid
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F} {k k' q m p : ℕ}

/-- The coordinates of the `a''_i` that are read, and `𝐳`. -/
@[expose] def Rerand.read (k' : ℕ) (r : Rerand k m q) : (Fin m → Fin (k - k') → ZMod q) × (Fin k → ZMod q) :=
  (fun i j => r.1 i ⟨j + k', by omega⟩, r.2)

@[simp] theorem Rerand.read_of (a'' z) : (Rerand.of k' a'' z : Rerand k m q).read k' = (a'', z) := by
  simp [read, of]

theorem Rerand.extend_congr {r r' : Rerand k m q} (h : r.read k' = r'.read k') (a : Fin k' → ZMod q) (i) :
    extend a (r.1 i) = extend a (r'.1 i) := by
  funext j
  unfold extend
  split
  · rfl
  · have same : r.1 i ⟨j - k' + k', _⟩ = r'.1 i ⟨j - k' + k', _⟩ := congrArg (·.1 i ⟨j - k', by omega⟩) h
    simpa [Nat.sub_add_cancel (not_lt.1 ‹_›)] using same

theorem Rerand.map_read_uniformLaw [NeZero q] : (uniformLaw (Rerand k m q)).map (read k') = uniformLaw _ :=
  PMF.map_uniform_of_surjective (AddMonoidHom.mk' (read k') fun _ _ => rfl) fun x => ⟨of k' x.1 x.2, read_of ..⟩

/-- The law of the vectors of a re-randomization is within `η` of the uniform law. -/
@[expose] def Rerand.Near [NeZero q] (k' : ℕ) (μ : PMF (Rerand k m q)) (η : ℝ) : Prop :=
  (μ.map (read k')).totalVariation (uniformLaw _) ≤ η

theorem Rerand.near_of_tv [NeZero q] {μ : PMF (Rerand k m q)} {η : ℝ}
    (h : μ.totalVariation ((PMF.uniformOfFintype _).map fun x : _ × _ => .of k' x.1 x.2) ≤ η) : Near k' μ η := by
  refine le_trans (le_of_eq_of_le ?_ (PMF.tv_map_le _ _ (read k'))) h
  simp only [PMF.map_comp, Function.comp_def, read_of]
  exact congrArg _ (PMF.map_id _).symm

theorem Rerand.Near.lifts [NeZero q] {μ : PMF (Rerand k m q)} {η : ℝ} (h : Near k' μ η) :
    Lifts μ.lex (uniformLaw (Rerand k m q)).toMeasure (fun r r' => r.read k' = r'.read k') η := by
  have same : Lifts (uniformLaw (Rerand k m q)).lex (uniformLaw _).toMeasure Eq 0 := by
    simpa only [PMF.map_id] using! Lifts.toMeasure (uniformLaw _) id
  have exact := same.comap (read k') (Q := fun x r' => x = r'.read k') fun _ _ e => e ▸ rfl
  have near : Lifts (μ.map (read k')).lex _ _ (0 + η) :=
    .pmf_of_tv (μ := (uniformLaw _).map (read k')) (by rwa [PMF.lex_map]) le_rfl
      (by rwa [map_read_uniformLaw])
  intro f g hg le_one le
  have bound := near (fun x => ⨆ (r : Rerand k m q) (_ : r.read k' = x), f r) g hg
    (fun _ => iSup₂_le fun r _ => le_one r) fun x r' e => iSup₂_le fun r e' => le r r' (e'.trans e)
  rw [PMF.lex_map, zero_add] at bound
  refine le_trans (μ.tsum_mul_mono fun r _ => ?_) bound
  exact le_iSup₂_of_le r rfl le_rfl

/-- The probability that the test accepts the truncated samples `y`. -/
@[expose] noncomputable def Test.acc (T : Test k m q p) (y : Common.Samples (ZMod q) (ZMod (2 ^ p)) m k) : ℝ :=
  (T y).real (some true)

theorem Test.acc_nonneg (T : Test k m q p) (y) : 0 ≤ T.acc y := PMF.real_nonneg ..

theorem Test.acc_le_one (T : Test k m q p) (y) : T.acc y ≤ 1 := PMF.real_le_one ..

private theorem extend_dotProduct (hk : k' ≤ k) (a s : Fin k' → ZMod q) (a'' : Fin k → ZMod q) :
    extend a a'' ⬝ᵥ extend s 0 = a ⬝ᵥ s := by
  refine (Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk) _ _ (fun j hj => ?_) fun j => ?_).symm
  · have beyond : ¬j.1 < k' := fun h => hj ⟨⟨j, h⟩, rfl⟩
    simp [extend, beyond]
  · simp [extend]

variable [NeZero q]

theorem sample₀_eq (ς : ℝ) :
    sample₀ k q ς = (uniformLaw _).toMeasure.prod ((gaussianMeasure ℝ ς).map (↑)) := by
  rw [sample₀, Common.torusSample_zero, Lwe.torusNoise, gaussianMeasure_real]

/-! ## The re-randomization -/

private theorem toMeasure_uniformLaw_prod (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (uniformLaw (α × β)).toMeasure = (uniformLaw α).toMeasure.prod (uniformLaw β).toMeasure := by
  refine Measure.ext_of_singleton fun (a, b) => ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), ENNReal.mul_inv]

private theorem measurePreserving_extend (hk : k' ≤ k) :
    MeasurePreserving (fun a : (Fin k' → ZMod q) × (Fin k → ZMod q) => extend a.1 a.2)
      ((uniformLaw _).toMeasure.prod (uniformLaw _).toMeasure) (uniformLaw _).toMeasure := by
  let φ : (Fin k' → ZMod q) × (Fin k → ZMod q) →+ Fin k → ZMod q :=
    .mk' (fun a => extend a.1 a.2) fun _ _ => funext fun j => by by_cases h : j.1 < k' <;> simp [extend, h]
  have onto : Function.Surjective φ := fun t => ⟨(fun j => t (j.castLE hk), t), funext fun j => by simp [φ, extend]⟩
  refine ⟨.of_discrete, ?_⟩
  rw [← toMeasure_uniformLaw_prod, PMF.toMeasure_map _ _ .of_discrete]
  exact congrArg _ (PMF.map_uniform_of_surjective φ onto)

/-- The extension to dimension `k`. -/
private theorem measurePreserving_extendAll (hk : k' ≤ k) (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun (w : (Fin m → Pair k' q) × (Fin m → Fin k → ZMod q)) i => (extend (w.1 i).1 (w.2 i), (w.1 i).2))
      ((Measure.pi fun _ => (uniformLaw _).toMeasure.prod ν).prod (uniformLaw _).toMeasure)
      (Measure.pi fun _ => (uniformLaw _).toMeasure.prod ν) := by
  have one : MeasurePreserving (fun w : Pair k' q × (Fin k → ZMod q) => (extend w.1.1 w.2, w.1.2))
      (((uniformLaw _).toMeasure.prod ν).prod (uniformLaw _).toMeasure)
        ((uniformLaw _).toMeasure.prod ν) :=
    ((measurePreserving_extend hk).prod (.id ν)).comp ((measurePreserving_prodAssoc ..).symm.comp
      (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc ..)))
  rw [show uniformLaw (Fin m → Fin k → ZMod q) = _ from PMF.pi_uniform.symm, PMF.toMeasure_pi]
  exact (measurePreserving_pi _ _ fun _ : Fin m => one).comp (measurePreserving_zip _ _)

theorem measurable_rerandBy :
    Measurable fun w : (Fin m → Pair k' q) × (Fin m → Fin k → ZMod q) × (Fin k → ZMod q) =>
      rerandBy w.2.1 w.2.2 w.1 := by
  refine measurable_from_prod_countable_left fun r => .of_eval fun i => ?_
  have first : Measurable fun y : Fin m → Pair k' q => (y i).1 := by fun_prop
  have extended : Measurable fun a : Fin k' → ZMod q => extend a (r.1 i) := .of_discrete
  exact (Common.measurable_shiftPair r.2).comp ((extended.comp first).prodMk (measurable_pi_apply i).snd)

/-- The re-randomization of pairs with a uniform first entry and an independent second entry. -/
private theorem map_rerandBy (hk : k' ≤ k) (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : Fin m => (uniformLaw (Fin k' → ZMod q)).toMeasure.prod ν).prod
      (uniformLaw ((Fin m → Fin k → ZMod q) × (Fin k → ZMod q))).toMeasure).map
        (fun y => rerandBy y.2.1 y.2.2 y.1) =
      (uniformLaw (Fin k → ZMod q)).mix fun s => Measure.pi fun _ => Common.noisySample ν s := by
  let shiftAll (w : (Fin k → ZMod q) × (Fin m → Pair k q)) (i) := Common.shiftPair w.1 (w.2 i)
  have meas : Measurable shiftAll := measurable_from_prod_countable_right fun z =>
    .of_eval fun i => (Common.measurable_shiftPair z).comp (measurable_pi_apply i)
  have extension := Measure.measurePreserving_swap.comp (((measurePreserving_extendAll (m := m) (q := q) hk ν).prod
    (.id (uniformLaw (Fin k → ZMod q)).toMeasure)).comp (measurePreserving_prodAssoc ..).symm)
  have shifted := congrArg (Measure.map shiftAll) extension.map_eq
  rw [Measure.map_map meas extension.measurable, PMF.toMeasure_prod_eq_mix _ (Measure.pi _), PMF.map_mix _ _ meas,
    ← toMeasure_uniformLaw_prod] at shifted
  convert shifted using 3 with y s
  · funext i
    simp [rerandBy, shiftAll, MeasurableEquiv.prodAssoc]
  · rw [Measure.map_map meas measurable_prodMk_left, Common.noisySample,
      ← Measure.pi_map_pi fun _ => (Common.measurable_shiftPair s).aemeasurable]
    rfl

/-- PAPER. P02, after Definition 20.6 (3.4 in paper 3): re-randomized samples with secret `0` are an instance with a
uniform secret. -/
theorem map_rerandBy_sample₀ {q : ℕ} [NeZero q] (hk : k' ≤ k) {ς : ℝ} :
    ((Measure.pi fun _ : Fin m => sample₀ k' q ς).prod
      (uniformLaw ((Fin m → Fin k → ZMod q) × (Fin k → ZMod q))).toMeasure).map
        (fun y => rerandBy y.2.1 y.2.2 y.1) =
      (uniformLaw (Fin k → ZMod q)).mix fun s => Measure.pi fun _ => Common.torusSample ς s := by
  rw [sample₀, Common.torusSample_zero, map_rerandBy hk]

/-- Adding `⟨a, 𝐬⟩/q` to the second entries does not change the distribution of the re-randomization. -/
theorem rerand_shift (hk : k' ≤ k) (s : Fin k' → ZMod q) (y : Fin m → Pair k' q) :
    rerand k (fun i => Common.shiftPair s (y i)) = rerand k y := by
  have translate : (uniformLaw _).map _ = uniformLaw _ := PMF.map_uniform_of_bijective
    ((Equiv.refl (Fin m → Fin k → ZMod q)).prodCongr (Equiv.addLeft (extend s 0 : Fin k → ZMod q))).bijective
  rw [rerand, rerand]
  conv_rhs => rw [← translate, PMF.map_comp]
  congr 1
  funext r i
  simp [rerandBy, Common.shiftPair, extend_dotProduct hk, add_assoc]

/-! ## Acceptance probabilities -/

variable (T : Test k m q p)

theorem F0_mem (ς : ℝ) : F0 T ς ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have nonneg : 0 ≤ aT T ς := T.accepts_nonneg _
  have le_one : aT T ς ≤ 1 := T.accepts_le_one _
  constructor <;> unfold F0 <;> linarith

theorem accR_shift (hk : k' ≤ k) (s : Fin k' → ZMod q) (y : Fin m → Pair k' q) :
    accR T (fun i => Common.shiftPair s (y i)) = accR T y := by rw [accR, rerand_shift hk, accR]

theorem accR_eq_integral (y : Fin m → Pair k' q) :
    accR T y = ∫ r : (Fin m → Fin k → ZMod q) × (Fin k → ZMod q),
      T.acc (truncAll p (rerandBy r.1 r.2 y)) ∂(uniformLaw _).toMeasure := by
  same_draws [accR, rerand, T.accepts_map, Common.RandomFunction.accepts_eq_ex, PMF.integral_eq_ex]

theorem Test.isAccept_truncAll : IsAcceptanceFunction fun w : Fin m → Pair k q => T.acc (truncAll p w) :=
  (IsAcceptanceFunction.of_countable fun y => ⟨T.acc_nonneg y, T.acc_le_one y⟩).comp
    (Common.measurable_readAll (Common.measurable_trunc p))

theorem isAccept_accR : IsAcceptanceFunction (accR T : (Fin m → Pair k' q) → ℝ) := by
  rw [funext (accR_eq_integral T)]
  exact (T.isAccept_truncAll.comp measurable_rerandBy).integral_right _

/-- The random choices of the re-randomization may be made first. -/
theorem integral_accR_eq_ex (ρ : Measure (Fin m → Pair k' q)) [IsProbabilityMeasure ρ] : ∫ y, accR T y ∂ρ =
    (uniformLaw _).expectation fun r : (Fin m → Fin k → ZMod q) × (Fin k → ZMod q) =>
      ∫ y, (T (truncAll p (rerandBy r.1 r.2 y))).real (some true) ∂ρ := by
  simp only [accR_eq_integral]
  rw [integral_integral_swap (T.isAccept_truncAll.comp measurable_rerandBy).integrable, PMF.integral_eq_ex]
  rfl

private theorem integral_accR_of_map {ρ : Measure (Fin m → Pair k' q)} [IsProbabilityMeasure ρ]
    {κ : (Fin k → ZMod q) → Measure (Fin m → Pair k q)} [∀ s, IsProbabilityMeasure (κ s)]
    (law : (ρ.prod (uniformLaw ((Fin m → Fin k → ZMod q) × (Fin k → ZMod q))).toMeasure).map
      (fun y => rerandBy y.2.1 y.2.2 y.1) = (uniformLaw _).mix κ) :
    ∫ y, accR T y ∂ρ = (uniformLaw _).expectation fun s => ∫ w, T.acc (truncAll p w) ∂κ s := by
  simp only [accR_eq_integral]
  rw [← integral_prod _ (T.isAccept_truncAll.comp measurable_rerandBy).integrable,
    ← PMF.integral_mix _ _ T.isAccept_truncAll.integrable, ← law,
    integral_map measurable_rerandBy.aemeasurable T.isAccept_truncAll.measurable.aestronglyMeasurable]

/-- PAPER. P02 Section 20: hence the test accepts them with probability `a_𝒯(ς)`. -/
theorem integral_accR_sample₀ {q : ℕ} [NeZero q] (T : Test k m q p) (hk : k' ≤ k) {ς : ℝ} :
    ∫ y, accR T y ∂Measure.pi (fun _ : Fin m => sample₀ k' q ς) = aT T ς := by
  rw [integral_accR_of_map T (map_rerandBy_sample₀ hk), aT, Common.lweTorus, T.accepts_bind]
  simp only [Common.RandomFunction.accepts_lweTorusAt, Test.acc]

/-- PAPER. P02, before Proposition 20.9: `F₀(ς)` is the probability that an experiment accepts if its pairs are replaced
by LWE samples with secret `0` and noise rate `ς`. -/
theorem integral_acceptPairs_sample₀ {q : ℕ} [NeZero q] (T : Test k m q p) (hk : k' ≤ k) {ς : ℝ} :
    ∫ y, (1 + accR T y) / 2 ∂Measure.pi (fun _ : Fin m => sample₀ k' q ς) = F0 T ς := by
  rw [integral_div, integral_add (integrable_const _) (isAccept_accR T).integrable, integral_accR_sample₀ T hk]
  simp [F0]

/-- The re-randomization of uniform pairs consists of uniform samples. -/
theorem integral_accR_unifPair (hk : k' ≤ k) : ∫ y, accR T y ∂Measure.pi (fun _ : Fin m => unifPair k' q) = aTop T := by
  rw [unifPair, integral_accR_of_map T (map_rerandBy hk _), aTop, T.accepts_uniformLaw]
  simp only [Common.noisySample, ← Common.unifPair.eq_1, Common.unifPair_map_shiftPair, PMF.ex_const, Test.acc]

/-! ## Lemma 20.2 -/

private theorem klDiv_prod_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α) (μ' ν' : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod μ') (ν.prod ν') ≤ klDiv μ ν + klDiv μ' ν' := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add, Measure.compProd_const,
    Measure.compProd_const, ← Measure.prod_swap, ← Measure.prod_swap (μ := ν')]
  refine add_le_add_right ((klDiv_map_le _ _ measurable_swap).trans_eq ?_) _
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

private theorem klDiv_pi_le {α : Type} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (n : ℕ) :
    klDiv (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ => ν) ≤ n * klDiv μ ν := by
  induction n with
  | zero => simp [Subsingleton.elim (fun _ : Fin 0 => μ) fun _ => ν]
  | succ n ih =>
    have cons (ρ : Measure α) [IsProbabilityMeasure ρ] := measurePreserving_cons fun _ : Fin (n + 1) => ρ
    rw [← (cons μ).map_eq, ← (cons ν).map_eq, Nat.cast_succ, add_mul, one_mul, add_comm _ (klDiv μ ν)]
    exact (klDiv_map_le _ _ (cons μ).measurable).trans ((klDiv_prod_le ..).trans (add_le_add_right ih _))

/-- The Kullback-Leibler divergence of `ν_ς'` with respect to `ν_ς` is at most `x²/2`, where `x = 1 - ς'²/ς² ≤ 1/2`. -/
private theorem klDiv_sample₀_le {ς ς' x : ℝ} (hς : 0 < ς) (hς' : 0 < ς') (hx : (ς' / ς) ^ 2 = 1 - x) (h0 : 0 ≤ x)
    (near : x ≤ 1 / 2) : klDiv (sample₀ k q ς') (sample₀ k q ς) ≤ .ofReal (x ^ 2 / 2) := by
  rw [sample₀, sample₀, Common.torusSample_zero, Common.torusSample_zero]
  refine (klDiv_prod_le ..).trans ?_
  rw [klDiv_self, zero_add]
  refine (klDiv_map_le _ _ AddCircle.measurable_mk').trans ?_
  have entropy : klDiv (Common.realGaussian ς') (Common.realGaussian ς) = .ofReal (1 / 2 * (-x - log (1 - x))) := by
    rw [klDiv_realGaussian hς hς', hx]
    congr 1
    ring
  have entropy_le : 1 / 2 * (-x - log (1 - x)) ≤ x ^ 2 / 2 := by linarith [Real.le_log_one_sub h0 near]
  exact entropy.trans_le (ENNReal.ofReal_le_ofReal entropy_le)

/-- The case `x = 1 - ς'² / ς² ≤ 1/2`: Pinsker's inequality. -/
private theorem abs_aT_sub_le_of_near {ς ς' : ℝ} (hς' : 0 < ς') (le : ς' ≤ ς) (near : 1 - (ς' / ς) ^ 2 ≤ 1 / 2) :
    |aT T ς - aT T ς'| ≤ √m * log (ς / ς') := by
  have hς := hς'.trans_le le
  set x := 1 - (ς' / ς) ^ 2 with hx
  have ratio : (ς' / ς) ^ 2 = 1 - x := by ring
  have x_nonneg : 0 ≤ x := sub_nonneg.2 (pow_le_one₀ (by positivity) ((div_le_one hς).2 le))
  have x_le : x ≤ 2 * log (ς / ς') := by logs [log_le_sub_one_of_pos (pow_pos (div_pos hς' hς) 2)]
  have kl : klDiv (Measure.pi fun _ : Fin m => sample₀ k q ς') (Measure.pi fun _ => sample₀ k q ς) ≤
      .ofReal (m * (x ^ 2 / 2)) := by
    rw [ENNReal.ofReal_mul m.cast_nonneg, ENNReal.ofReal_natCast]
    exact (klDiv_pi_le _ _ m).trans (mul_le_mul_right (klDiv_sample₀_le hς hς' ratio x_nonneg near) _)
  rw [← integral_accR_sample₀ T le_rfl, ← integral_accR_sample₀ T le_rfl, abs_sub_comm]
  refine ((isAccept_accR T).abs_integral_sub_le_tv _ _).trans
    ((Measure.tv_le_sqrt_klDiv _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top kl)).trans ?_)
  calc _ ≤ √(m * (x / 2) ^ 2) := sqrt_le_sqrt (by linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) kl])
    _ = √m * (x / 2) := by rw [sqrt_mul m.cast_nonneg, sqrt_sq (by positivity)]
    _ ≤ _ := by gcongr; linarith

/-- The triangle inequality along the noise rates `ς'`, `4/3 ς'`, `(4/3)² ς'`, … -/
private theorem abs_aT_sub_le_of_le (n : ℕ) {ς ς' : ℝ} (hς' : 0 < ς') (le : ς' ≤ ς) (le' : ς ≤ (4 / 3) ^ n * ς') :
    |aT T ς - aT T ς'| ≤ √m * log (ς / ς') := by
  induction n generalizing ς' with
  | zero => simp [le_antisymm le (by simpa using le')]
  | succ n ih =>
    have near {ς : ℝ} (le : ς' ≤ ς) (le' : ς ≤ 4 / 3 * ς') : |aT T ς - aT T ς'| ≤ √m * log (ς / ς') :=
      abs_aT_sub_le_of_near T hς' le (by logs)
    rcases le_total ς (4 / 3 * ς') with close | far
    · exact near le close
    have hς := hς'.trans_le le
    calc _ ≤ |aT T ς - aT T (4 / 3 * ς')| + |aT T (4 / 3 * ς') - aT T ς'| := abs_sub_le ..
      _ ≤ √m * log (ς / (4 / 3 * ς')) + √m * log (4 / 3 * ς' / ς') :=
          add_le_add (ih (by positivity) far (by rwa [← mul_assoc, ← pow_succ])) (near (by linarith) le_rfl)
      _ = _ := by rw [← mul_add, ← log_mul (by positivity) (by positivity), div_mul_div_cancel₀ (by positivity)]

/-- PAPER. P02 Lemma 20.2, first inequality; P03 Lemma 3.2. -/
theorem abs_aT_sub_le {q : ℕ} [NeZero q] (T : Test k m q p) {ς ς' : ℝ} (hς : 0 < ς) (hς' : 0 < ς') :
    |aT T ς - aT T ς'| ≤ √m * |log (ς / ς')| := by
  wlog le : ς' ≤ ς generalizing ς ς'
  · rw [abs_sub_comm, ← inv_div, log_inv, abs_neg]
    exact this hς' hς (le_of_not_ge le)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ς / ς') (show (1 : ℝ) < 4 / 3 by norm_num)
  exact (abs_aT_sub_le_of_le T n hς' le ((div_le_iff₀ hς').1 hn.le)).trans (by gcongr; exact le_abs_self _)

/-- PAPER. P02 Lemma 20.2, second inequality. -/
theorem abs_aT_sub_aTop_le {q : ℕ} [NeZero q] (T : Test k m q p) {ς : ℝ} (hς : 1 ≤ ς) :
    |aT T ς - aTop T| ≤ 1.01 * m * exp (-π * ς ^ 2) := by
  have mass : intMass ς⁻¹ 0 - 1 ≤ 2.02 * exp (-π * ς ^ 2) := by linarith [intMass_inv_le hς, exp_pos (-π * ς ^ 2)]
  have density : (Lwe.torusNoise ς).totalVariation volume ≤ 2.02 * exp (-π * ς ^ 2) / 2 :=
    Common.tv_torusNoise_le (one_pos.trans_le hς) mass
  have one : (sample₀ k q ς).totalVariation (unifPair k q) ≤ 1.01 * exp (-π * ς ^ 2) :=
    (Common.tv_noisySample_unifPair_le _ _).trans (density.trans_eq (by ring))
  rw [← integral_accR_sample₀ T le_rfl, ← integral_accR_unifPair T le_rfl]
  refine ((isAccept_accR T).abs_integral_sub_le_tv _ _).trans ((Measure.tv_pi_le _ _).trans ?_)
  simpa [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left one m.cast_nonneg

/-! ## The pairing of `Y/X` with `X^*` -/

variable {x u w : F}

/-- PAPER. P02 (20.1); P03 (3.1): the vector `𝐬(w)`. -/
theorem Over.existsUnique_secret {q : ℕ} [NeZero q] (O : Over X k q) (hw : w ∈ dual X) :
    ∃! s : Fin O.k' → ZMod q, ∀ z : O.Y, ((⟪(z : F), w⟫_ℝ : ℝ) : UnitAddCircle) = ZMod.toAddCircle (O.lab z ⬝ᵥ s) := by
  let χ : O.Y →+ UnitAddCircle := (QuotientAddGroup.mk' _).comp
    ((innerₛₗ ℝ w).toAddMonoidHom.comp O.Y.subtype.toAddMonoidHom)
  have trivial_on_X (z : O.Y) (h : O.lab z = 0) : χ z = 0 := by
    obtain ⟨i, hi⟩ := (mem_dual.1 hw).2 z ((O.ker z).1 h)
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨i, by simpa using hi.symm⟩
  simpa only [real_inner_comm w] using! existsUnique_character O.surj trivial_on_X

/-- PAPER. After P02 Lemma 20.7; after P03 Lemma 3.5: the pair for `x = w + u` is `(a, b + ⟨a, 𝐬(w)⟩/q)`, if `(a, b)` is
the pair for `u`; `s = 𝐬(w)` is the vector of `existsUnique_secret`. -/
theorem Over.pair_add {q : ℕ} [NeZero q] (O : Over X k q) {s : Fin O.k' → ZMod q}
    (hs : ∀ z : O.Y, ((⟪(z : F), w⟫_ℝ : ℝ) : UnitAddCircle) = ZMod.toAddCircle (O.lab z ⬝ᵥ s)) (z : O.Y) (e : ℝ) :
    O.pair (w + u) z e = Common.shiftPair s (O.pair u z e) := by
  refine Prod.ext rfl ?_
  simp only [Over.pair, Common.shiftPair, ← hs, ← AddCircle.coe_add, inner_add_left, real_inner_comm w]
  congr 1
  ring

/-- PAPER. After P02 Lemma 20.7; after P03 Lemma 3.5: the law of the re-randomized pairs depends on `x` only through the
coset `x + X^*`. -/
theorem Over.rerand_pair_eq {q : ℕ} [NeZero q] (O : Over X k q) (hx : x - u ∈ dual X) (z : Fin m → O.Y)
    (e : Fin m → ℝ) :
    rerand k (fun i => O.pair x (z i) (e i)) = rerand k fun i => O.pair u (z i) (e i) := by
  obtain ⟨s, hs, -⟩ := O.existsUnique_secret hx
  rw [← sub_add_cancel x u]
  simp only [O.pair_add hs]
  exact rerand_shift O.k'_le s fun i => O.pair u (z i) (e i)

end QL.P02

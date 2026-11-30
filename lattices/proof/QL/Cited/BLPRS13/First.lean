/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.BLPRS13.Basic
import QL.LinAlg.Hermite.Basic
import QL.Poly.Tactic.Enc.Derive
public import QL.Data.Ring.ZMod
public import QL.LinAlg.Integer.Content
import QL.Prob.Measure.PiMix

/-! # BLPRS13, Section 4.1: first-is-errorless LWE

The dimension is `k`, the number of samples is `n`; elements of `𝕋_q` are held times `q`. -/

public section

namespace QL.BLPRS

open MeasureTheory Matrix Common

variable {k n m q : ℕ} [NeZero q]

/-! ## The problem -/

/-- BLPRS13 Definition 4.2, second scenario. -/
@[expose] noncomputable def firstLwe (k n q : ℕ) [NeZero q] (φ : Measure UnitAddCircle) : Measure (Fin n → Pair k q) :=
  (uniformLaw (Fin k → ZMod q)).mix fun s => .pi fun i => noisySample (if i.1 = 0 then .dirac 0 else φ) s

/-- BLPRS13 Definition 4.2, first scenario. -/
@[expose] noncomputable def firstUnif (k n q : ℕ) [NeZero q] : Measure (Fin n → Pair k q) :=
  .pi fun i => (uniformLaw (Fin k → ZMod q)).toMeasure.prod
    (if i.1 = 0 then (uniformLaw (ZMod q)).toMeasure.map ZMod.toAddCircle else volume)

instance (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] : IsProbabilityMeasure (firstLwe k n q φ) := by
  unfold firstLwe
  infer_instance

instance : IsProbabilityMeasure (firstUnif k n q) := by
  unfold firstUnif
  infer_instance

/-- The first sample is `(a, s₀/q)`, the others have the law `μ`. -/
private noncomputable def given (n : ℕ) (a : Fin k → ZMod q) (s₀ : ZMod q) (μ : Measure (Pair k q)) :
    Measure (Fin n → Pair k q) :=
  .pi fun i => if i.1 = 0 then .dirac (a, ZMod.toAddCircle s₀) else μ

private instance (a : Fin k → ZMod q) (s₀) (μ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (given n a s₀ μ) := by
  unfold given
  infer_instance

/-- The first sample is chosen first. -/
private theorem pi_ite_mix {α Y : Type} [MeasurableSpace Y] (c : PMF α) (K : α → Measure Y)
    [∀ a, IsProbabilityMeasure (K a)] (μ : Measure Y) [IsProbabilityMeasure μ] :
    (Measure.pi fun i : Fin n => if i.1 = 0 then c.mix K else μ) =
      c.mix fun a => .pi fun i => if i.1 = 0 then K a else μ := by
  cases n with
  | zero => exact (c.mix_const _).symm.trans (PMF.mix_congr fun _ _ => congrArg _ (Subsingleton.elim ..))
  | succ n =>
    rw [pi_eq_mix_update (j := 0) (c := c) (K := K) rfl]
    congr 1 with a : 1
    congr 1 with i : 1
    cases i using Fin.cases <;> simp

private theorem firstLwe_eq (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] : firstLwe k n q φ =
    (uniformLaw (Fin k → ZMod q)).mix fun a =>
      (uniformLaw (Fin k → ZMod q)).mix fun s => given n a (a ⬝ᵥ s) (noisySample φ s) := by
  have errorless (s : Fin k → ZMod q) :
      noisySample (.dirac 0) s = (uniformLaw _).mix fun a => .dirac (a, ZMod.toAddCircle (a ⬝ᵥ s)) := by
    simp [noisySample_eq_mix]
  rw [PMF.mix_comm, firstLwe]
  congr 1 with s : 1
  simp only [given, apply_ite (noisySample · s), errorless, pi_ite_mix]

private theorem firstUnif_eq : firstUnif k n q =
    (uniformLaw (Fin k → ZMod q)).mix fun a => (uniformLaw (ZMod q)).mix fun s₀ => given n a s₀ (unifPair k q) := by
  have discrete : (uniformLaw (Fin k → ZMod q)).toMeasure.prod ((uniformLaw (ZMod q)).toMeasure.map ZMod.toAddCircle) =
      (uniformLaw _).mix fun a => (uniformLaw (ZMod q)).mix fun s₀ => .dirac (a, ZMod.toAddCircle s₀) := by
    simp [PMF.toMeasure_prod_eq_mix, PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.toMeasure_map_eq_mix_dirac,
      PMF.map_mix _ _ measurable_prodMk_left]
  simp only [firstUnif, given, unifPair, apply_ite (Measure.prod _), discrete, pi_ite_mix]

/-! ## A matrix with a given leftmost column -/

private theorem exists_prime_of_not_primitive {q : ℕ} {a : Fin k → ZMod q} (ha : ¬Primitive a) :
    ∃ p, p.Prime ∧ p ∣ q ∧ ∀ j, p ∣ (a j).val := by
  obtain ⟨p, prime, dvd_gcd, dvd⟩ := Nat.Prime.not_coprime_iff_dvd.1 ha
  exact ⟨p, prime, dvd, fun j => mod_cast dvd_content.1 dvd_gcd j⟩

private theorem pr_dvd_val {p : ℕ} (dvd : p ∣ q) : (uniformLaw (ZMod q)).prob {x | p ∣ x.val} = 1 / p := by
  have : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) dvd⟩
  have reduce : (uniformLaw (ZMod q)).map (ZMod.castHom dvd (ZMod p)) = uniformLaw (ZMod p) :=
    PMF.map_uniform_of_surjective (ZMod.castHom dvd (ZMod p)).toAddMonoidHom (ZMod.castHom_surjective dvd)
  have kernel : {x : ZMod q | p ∣ x.val} = ZMod.castHom dvd (ZMod p) ⁻¹' {0} := by
    ext x
    simp [← ZMod.natCast_eq_zero_iff]
  rw [kernel, ← PMF.pr_map, reduce, PMF.pr_singleton, PMF.real_uniform, ZMod.card, one_div]

/-- The probability that the reduction of Lemma 4.3 aborts. -/
theorem pr_not_primitive : (uniformLaw (Fin k → ZMod q)).prob {a | ¬Primitive a} ≤ ∑ p ∈ q.primeFactors,
    (1 / p : ℝ) ^ k :=
  calc (uniformLaw (Fin k → ZMod q)).prob {a | ¬Primitive a}
      ≤ (uniformLaw _).prob (⋃ p ∈ q.primeFactors, Set.univ.pi fun _ : Fin k => {x : ZMod q | p ∣ x.val}) := by
        refine PMF.pr_mono _ fun a ha => ?_
        obtain ⟨p, prime, dvd, all⟩ := exists_prime_of_not_primitive ha
        exact Set.mem_biUnion (Nat.mem_primeFactors.2 ⟨prime, dvd, NeZero.ne q⟩) fun j _ => all j
    _ ≤ ∑ p ∈ q.primeFactors, (uniformLaw _).prob (Set.univ.pi fun _ : Fin k => {x : ZMod q | p ∣ x.val}) :=
        PMF.pr_biUnion_le ..
    _ = _ := Finset.sum_congr rfl fun p hp => by
        rw [← PMF.pi_uniform, PMF.pr_pi_univ_pi, Finset.prod_const, pr_dvd_val (Nat.dvd_of_mem_primeFactors hp),
          Finset.card_fin]

theorem linearIndependent_bordered (a : Fin k → ℤ) : LinearIndependent ℤ (bordered a).row :=
  vecMul_injective_iff.1 fun x y h => funext fun j => by
    simpa [bordered, vecMul, dotProduct, Pi.single_apply] using congrFun h j.succ

/-- `a = R⁻¹ (r, 0, …, 0)` -/
private theorem hnfTransform_mul_hnf (a : Fin (k + 1) → ℤ) (i) :
    hnfTransform (bordered a) i 0 * hnf (bordered a) 0 0 = a i := by
  obtain ⟨pivot, echelon⟩ := (isHNF_hnf (linearIndependent_bordered a)).exists_with
  have below (l : Fin k) : hnf (bordered a) l.succ 0 = 0 :=
    echelon.zero _ _ ((Fin.zero_le _).trans_lt (echelon.mono l.succ_pos))
  calc _ = (hnfTransform (bordered a) * hnf (bordered a)) i 0 := by simp [mul_apply, Fin.sum_univ_succ, below]
    _ = a i := congrFun₂ (hnfTransform_mul (linearIndependent_bordered a)) i 0

/-- The printed form `R⁻¹ diag(r, 1, …, 1)`. -/
theorem completeZ_eq (a : Fin (k + 1) → ℤ) :
    completeZ a = hnfTransform (bordered a) * diagonal fun i => if i = 0 then hnf (bordered a) 0 0 else 1 := by
  ext i j
  by_cases first : j = 0 <;> simp [completeZ, first, hnfTransform_mul_hnf]

theorem col_complete (a : Fin (k + 1) → ZMod q) : (complete a).col 0 = a := by
  funext i
  simp [complete, completeZ]

theorem isUnit_complete {q : ℕ} {a : Fin (k + 1) → ZMod q} (h : Primitive a) : IsUnit (complete a) := by
  set r := hnf (bordered fun j => ((a j).val : ℤ)) 0 0
  have dvd_gcd : r.natAbs ∣ content fun j => (a j).val := dvd_content.2 fun j =>
    Int.natAbs_dvd.2 (Dvd.intro_left _ (hnfTransform_mul_hnf (fun j => ((a j).val : ℤ)) j))
  have unit_r : IsUnit (r : ZMod q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime r q).2 (Int.isCoprime_iff_gcd_eq_one.2 (h.coprime_dvd_left dvd_gcd).symm)
  have unimodular : IsUnit (((hnfTransform (bordered fun j => ((a j).val : ℤ))).det : ℤ) : ZMod q) :=
    (isUnit_det_hnfTransform (linearIndependent_bordered _)).map (Int.castRingHom (ZMod q))
  rw [isUnit_iff_isUnit_det, complete, ← Int.cast_det, completeZ_eq, det_mul, det_diagonal]
  simpa using unimodular.mul unit_r

/-! ## The reduction -/

deriving instance Enc for FirstCoins

/-- The choices as a tuple. -/
@[expose] def FirstCoins.equiv : (Fin (k + 1) → ZMod q) × ZMod q × (Fin n → ZMod q) ≃ FirstCoins k n q where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun c := (c.vec, c.secret, c.fresh)

instance : Fintype (FirstCoins k n q) := .ofEquiv _ FirstCoins.equiv

instance : Nonempty (FirstCoins k n q) := ⟨⟨0, 0, 0⟩⟩

/-- The map of Lemma 4.3 on a sample other than the first: `(U (d | a), b + s₀ d)`. -/
@[expose] noncomputable def enlarge (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (s₀ d : ZMod q) (x : Pair k q) :
    Pair (k + 1) q :=
  (U *ᵥ Fin.cons d x.1, x.2 + ZMod.toAddCircle (s₀ * d))

/-- The map of Lemma 4.3, on `n` out of `m` samples. -/
@[expose] noncomputable def first (h : n ≤ m) (c : FirstCoins k n q) (x : Fin m → Pair k q) :
    Fin n → Pair (k + 1) q := fun i =>
  if i.1 = 0 then (c.vec, ZMod.toAddCircle c.secret)
  else enlarge (complete c.vec) c.secret (c.fresh i) (x (i.castLE h))

@[fun_prop] theorem measurable_enlarge (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (s₀ d : ZMod q) :
    Measurable (enlarge U s₀ d) :=
  ((measurable_of_countable fun a => U *ᵥ Fin.cons d a).comp measurable_fst).prodMk (by fun_prop)

@[fun_prop] theorem measurable_first (h : n ≤ m) (c : FirstCoins k n q) : Measurable (first h c) := by
  refine .of_eval fun i => ?_
  unfold first
  split
  · exact measurable_const
  · exact (measurable_enlarge ..).comp (measurable_pi_apply _)

/-- The test after the reduction of Lemma 4.3, which rejects when it aborts. -/
@[expose] noncomputable def afterFirst (h : n ≤ m) (T : (Fin n → Pair (k + 1) q) → ℝ) (x : Fin m → Pair k q) : ℝ :=
  (uniformLaw (FirstCoins k n q)).expectation fun c => if Primitive c.vec then T (first h c x) else 0

variable {U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)} {Y : Type} [MeasurableSpace Y]

/-- `U (d | a)` is uniform. -/
private theorem mix_uniformLaw_mulVec_cons (hU : IsUnit U) (K : (Fin (k + 1) → ZMod q) → Measure Y) :
    (uniformLaw _).mix K =
      (uniformLaw (ZMod q)).mix fun d => (uniformLaw (Fin k → ZMod q)).mix fun a => K (U *ᵥ Fin.cons d a) := by
  have bijective : Function.Bijective fun p : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons p.1 p.2 :=
    (Finite.injective_iff_bijective.1 (mulVec_injective_of_isUnit hU)).comp (Fin.consEquiv fun _ => ZMod q).bijective
  rw [← PMF.mix_uniform_comp bijective, PMF.mix_uniform_prod]

/-- `s' = (U⁻¹)ᵀ (s₀ | s)` is uniform. -/
theorem mix_uniformLaw_vecMul (hU : IsUnit U) (K : ZMod q → (Fin k → ZMod q) → Measure Y) :
    ((uniformLaw _).mix fun s₀ => (uniformLaw _).mix (K s₀)) =
      (uniformLaw _).mix fun s' => K ((s' ᵥ* U) 0) (Fin.tail (s' ᵥ* U)) := by
  have bijective : Function.Bijective fun s' : Fin (k + 1) → ZMod q => ((s' ᵥ* U) 0, Fin.tail (s' ᵥ* U)) :=
    (Fin.consEquiv fun _ => ZMod q).symm.bijective.comp
      (Finite.injective_iff_bijective.1 (vecMul_injective_of_isUnit hU))
  rw [PMF.mix_uniform_comp bijective fun p => K p.1 p.2, PMF.mix_uniform_prod]

theorem mix_enlarge_lwe (hU : IsUnit U) (s' : Fin (k + 1) → ZMod q) (φ : Measure UnitAddCircle)
    [IsProbabilityMeasure φ] :
    ((uniformLaw (ZMod q)).mix fun d => (noisySample φ (Fin.tail (s' ᵥ* U))).map (enlarge U ((s' ᵥ* U) 0) d)) =
      noisySample φ s' := by
  have inner (d a) : (U *ᵥ Fin.cons d a) ⬝ᵥ s' = a ⬝ᵥ Fin.tail (s' ᵥ* U) + (s' ᵥ* U) 0 * d := by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct, Fin.sum_univ_succ, add_comm, dotProduct_comm]
    rfl
  rw [noisySample_eq_mix s', mix_uniformLaw_mulVec_cons hU]
  congr 1 with d : 1
  rw [noisySample_eq_mix, PMF.map_mix _ _ (by fun_prop)]
  congr 1 with a : 1
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, enlarge, inner, map_add, add_right_comm]

theorem mix_enlarge_uniformLaw (hU : IsUnit U) (s₀ : ZMod q) :
    ((uniformLaw (ZMod q)).mix fun d => (unifPair k q).map (enlarge U s₀ d)) = unifPair (k + 1) q := by
  rw [unifPair_eq_mix (k := k + 1), mix_uniformLaw_mulVec_cons hU]
  congr 1 with d : 1
  rw [unifPair_eq_mix, PMF.map_mix _ _ (by fun_prop)]
  congr 1 with a : 1
  conv_rhs => rw [← map_add_right_eq_self volume (ZMod.toAddCircle (s₀ * d))]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The law of the output for an input of law `μ`, given `a'`. -/
private noncomputable def output (h : n ≤ m) (a : Fin (k + 1) → ZMod q) (μ : Measure (Fin m → Pair k q)) :
    Measure (Fin n → Pair (k + 1) q) :=
  (uniformLaw (ZMod q)).mix fun s₀ => (uniformLaw (Fin n → ZMod q)).mix fun d => μ.map (first h ⟨a, s₀, d⟩)

section
variable (h : n ≤ m) {a : Fin (k + 1) → ZMod q}

/-- Independent samples are sent to independent samples. -/
private theorem mix_map_first (s₀ : ZMod q) (μ : Measure (Pair k q)) [IsProbabilityMeasure μ] :
    ((uniformLaw (Fin n → ZMod q)).mix fun d => (Measure.pi fun _ => μ).map (first h ⟨a, s₀, d⟩)) =
      given n a s₀ ((uniformLaw (ZMod q)).mix fun d => μ.map (enlarge (complete a) s₀ d)) := by
  let entry (i : Fin n) (d : ZMod q) (x : Pair k q) : Pair (k + 1) q :=
    if i.1 = 0 then (a, ZMod.toAddCircle s₀) else enlarge (complete a) s₀ d x
  have measurable_entry (i d) : Measurable (entry i d) := by
    unfold entry
    split <;> fun_prop
  have indep (d : Fin n → ZMod q) :
      (Measure.pi fun _ => μ).map (first h ⟨a, s₀, d⟩) = .pi fun i => μ.map (entry i (d i)) :=
    pi_map_comp (fun _ => μ) (Fin.castLE_injective h) fun i => measurable_entry i (d i)
  simp only [indep]
  rw [← PMF.pi_uniform, ← pi_mix (fun _ => uniformLaw (ZMod q)) fun i d => μ.map (entry i d), given]
  congr 1 with i : 1
  split <;> simp [entry, *]

private theorem output_lwe (ha : Primitive a) (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    output h a ((uniformLaw (Fin k → ZMod q)).mix fun s => .pi fun _ => noisySample φ s) =
      (uniformLaw (Fin (k + 1) → ZMod q)).mix fun s' => given n a (a ⬝ᵥ s') (noisySample φ s') := by
  have first_entry (s' : Fin (k + 1) → ZMod q) : (s' ᵥ* complete a) 0 = a ⬝ᵥ s' := by
    conv_rhs => rw [← col_complete a, dotProduct_comm]
    rfl
  simp only [output, PMF.map_mix _ _ (measurable_first ..), PMF.mix_comm (uniformLaw (Fin n → ZMod q)), mix_map_first]
  rw [mix_uniformLaw_vecMul (isUnit_complete ha)]
  simp only [mix_enlarge_lwe (isUnit_complete ha)]
  simp only [first_entry]

private theorem output_uniformLaw (ha : Primitive a) :
    output h a (unifLaw k m q) = (uniformLaw (ZMod q)).mix fun s₀ => given n a s₀ (unifPair (k + 1) q) := by
  simp only [output, unifLaw, mix_map_first, mix_enlarge_uniformLaw (isUnit_complete ha)]

private theorem integral_afterFirst {T : (Fin n → Pair (k + 1) q) → ℝ} (hT : IsAcceptanceFunction T) (μ)
    [IsProbabilityMeasure μ] :
    ∫ x, afterFirst h T x ∂μ =
      (uniformLaw (Fin (k + 1) → ZMod q)).expectation fun a => if Primitive a then ∫ y, T y ∂output h a μ else 0 := by
  unfold afterFirst
  rw [IsAcceptanceFunction.integral_ex fun c => (hT.comp (measurable_first h c)).ite _,
    ← PMF.ex_uniform_comp FirstCoins.equiv.bijective, PMF.ex_uniform_prod]
  congr 1 with a : 1
  by_cases ha : Primitive a
  · simp [PMF.ex_uniform_prod, FirstCoins.equiv, ha, output, hT.integral_mix,
      integral_map (measurable_first ..).aemeasurable hT.measurable.aestronglyMeasurable]
  · simp [FirstCoins.equiv, ha]

end

/-- Rejecting outside `P` changes a difference of means by at most the probability that `P` fails. -/
private theorem abs_ex_sub_ex_le_ite {α : Type} [Finite α] (c : PMF α) (P : α → Prop) [DecidablePred P] {u v : α → ℝ}
    (hu : ∀ a, u a ∈ Set.Icc 0 1) (hv : ∀ a, v a ∈ Set.Icc 0 1) :
    |c.expectation u - c.expectation v| ≤
      |(c.expectation fun a => if P a then u a else 0) - c.expectation fun a => if P a then v a else 0| +
        c.prob {a | ¬P a} := by
  have lost : |c.expectation fun a => if P a then 0 else u a - v a| ≤ c.prob {a | ¬P a} := by
    refine (PMF.HasEx.abs_ex_le).trans ((PMF.ex_le_add_pr (d := 0) (fun a => ?_) le_rfl ?_).trans_eq (zero_add _))
    · grind
    · simp +contextual
  have split :
      c.expectation u - c.expectation v =
        ((c.expectation fun a => if P a then u a else 0) - c.expectation fun a => if P a then v a else 0) +
      c.expectation fun a => if P a then 0 else u a - v a := by
    rw [← PMF.HasEx.ex_sub, ← PMF.HasEx.ex_sub, ← PMF.HasEx.ex_add]
    congr 1 with a
    split <;> simp
  rw [split]
  exact (abs_add_le ..).trans (add_le_add_right lost _)

/-- BLPRS13 Lemma 4.3, in dimension `k + 1`, for `n` out of `m` samples. -/
theorem adv_afterFirst (h : n ≤ m) (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {T : (Fin n → Pair (k + 1) q) → ℝ} (hT : IsAcceptanceFunction T) :
    adv T (firstLwe (k + 1) n q φ) (firstUnif (k + 1) n q) - ∑ p ∈ q.primeFactors, (1 / p : ℝ) ^ (k + 1) ≤
      adv (afterFirst h T) ((uniformLaw (Fin k → ZMod q)).mix fun s => .pi fun _ => noisySample φ s)
      (unifLaw k m q) := by
  rw [sub_le_iff_le_add, adv, adv, integral_afterFirst h hT, integral_afterFirst h hT, firstLwe_eq, firstUnif_eq,
    hT.integral_mix, hT.integral_mix]
  simp +contextual only [output_lwe, output_uniformLaw]
  refine le_trans (abs_ex_sub_ex_le_ite _ Primitive ?_ ?_) (add_le_add_right pr_not_primitive _)
  all_goals exact fun _ => hT.integral_mem _

end QL.BLPRS

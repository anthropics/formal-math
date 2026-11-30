/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.EulerFunction
import QL.Num.Logs.Basic
public import QLStatement.P01.Data.Modules
import QL.Prob.Uniform.Group
import QL.Comb.Sums
public import QL.Algebra.Negacyclic.Mod
public import QL.NumberField.Cyclo.Integers
import QL.Algebra.Negacyclic.Embed
import QL.NumberField.Cyclo.Divisors
public import QL.NumberField.Dedekind.Primes
public import QL.Prob.Uniform.Measure
public import PaperDefs.P01.PartTwo
import QL.Num.Prime.Factors
import Mathlib.NumberTheory.PrimeCounting

/-! # Module-LWE: instances (Definition 12.1); uniform matrices and uniform elements of ideals -/

/-! ## Definition 12.1: instances and solutions of Module-LWE, the module `Λ_A`, the norm `‖·‖_ω`, the number `λ_q`; the
bijection (12.1) from the solutions onto `Λ_A`. -/

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open Matrix Negacyclic

variable {n q d m : ℕ}

/-- The vector `A s + e` modulo `q`. -/
@[expose] public noncomputable def sample (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (s : Fin d → Negacyclic ℤ n)
    (e : Fin m → Negacyclic ℤ n) : Fin m → NegacyclicMod n q := A *ᵥ reduceVector q s + reduceVector q e

/-- Definition 12.1: `(s, e)` is a solution of the instance `(A, u)`: `u ≡ A s + e` modulo `q`. -/
@[expose] public def IsSolution (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q)
    (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n) : Prop := u = sample A s e

public theorem mem_qary {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {z : Fin d ⊕ Fin m → Negacyclic ℤ n} :
    z ∈ qary A ↔ reduceVector q (z ∘ Sum.inr) = A *ᵥ reduceVector q (z ∘ Sum.inl) := Iff.rfl

@[sign] public theorem lamq_pos {ω : ℝ} (hq : q ≠ 0) (hω : 0 < ω) : 0 < lamq d m q ω := by
  unfold lamq
  positivity

public theorem lamq_pow {ω : ℝ} (hk : d + m ≠ 0) (hω : 0 ≤ ω) : lamq d m q ω ^ (d + m) = ω ^ d * (q : ℝ) ^ m := by
  have h : (d : ℝ) + m ≠ 0 := by exact_mod_cast hk
  rw [lamq, mul_pow, ← Real.rpow_mul_natCast hω, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  simp [div_mul_cancel₀ _ h]

/-- PAPER. (12.1): for a representative `û` of `u`, `(s, e) ↦ (s, û - e)` is a bijection from the solutions onto
`Λ_A`. -/
public theorem bijOn_solutions (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (û : Fin m → Negacyclic ℤ n) :
    Set.BijOn (fun p : (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n) => Sum.elim p.1 (û - p.2))
      {p | reduceVector q û = A *ᵥ reduceVector q p.1 + reduceVector q p.2} (qary A) := by
  refine ⟨fun p hp => ?_, fun p _ p' _ e => ?_, fun z hz => ⟨(z ∘ Sum.inl, û - z ∘ Sum.inr), ?_, ?_⟩⟩
  · exact (map_sub (reduceVectorHom q) û p.2).trans (sub_eq_iff_eq_add.2 hp)
  · exact Prod.ext (funext fun i => congrFun e (.inl i)) (funext fun i => sub_right_injective (congrFun e (.inr i)))
  · change _ = _ + reduceVectorHom q (û - _)
    rw [map_sub, ← mem_qary.1 hz]
    exact (add_sub_cancel ..).symm
  · simp

variable [NeZero n]

/-- The point `(ω x, y)` of Euclidean space, by coefficients. -/
public noncomputable abbrev point (ω : ℝ) (x : Fin d → Negacyclic ℤ n) (y : Fin m → Negacyclic ℤ n) :
    EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n) := embedVec (weight d m ω) (Sum.elim x y)

/-- Definition 12.1: `‖(x, y)‖_ω = ‖(ω x, y)‖`. -/
@[expose] public noncomputable def normW (ω : ℝ) (x : Fin d → Negacyclic ℤ n) (y : Fin m → Negacyclic ℤ n) : ℝ :=
  ‖point ω x y‖

/-- The `k n` coefficients of a pair `(s, e)`. -/
@[expose] public noncomputable def coef (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n)
    (p : (Fin d ⊕ Fin m) × Fin n) : ℤ := (Sum.elim s e p.1).coefficients p.2

public theorem normW_sq (ω : ℝ) (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n) :
    normW ω s e ^ 2 = ∑ p, (weight d m ω p.1 * coef s e p) ^ 2 := by
  simp [normW, EuclideanSpace.real_norm_sq_eq, coef]

/-- (12.1): `t - x = (-s, e)` for `t = (0, û)` and `x = (s, û - e)`; for the norm see `norm_point_sub`. -/
public theorem point_sub (ω : ℝ) (û : Fin m → Negacyclic ℤ n) (s : Fin d → Negacyclic ℤ n)
    (e : Fin m → Negacyclic ℤ n) :
    point ω 0 û - point ω s (û - e) = point ω (-s) e := by
  rw [← map_sub]
  congr 1
  ext (i | i) <;> simp

public theorem normW_neg (ω : ℝ) (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n) :
    normW ω (-s) e = normW ω s e := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((normW_sq ..).trans ?_ |>.trans
    (normW_sq ω s e).symm)
  refine Finset.sum_congr rfl ?_
  rintro ⟨i | i, j⟩ - <;> simp [coef, mul_pow]

public theorem norm_point_sub (ω : ℝ) (û : Fin m → Negacyclic ℤ n) (s : Fin d → Negacyclic ℤ n)
    (e : Fin m → Negacyclic ℤ n) :
    ‖point ω 0 û - point ω s (û - e)‖ = normW ω s e := by
  rw [point_sub, ← normW_neg]
  rfl

/-! ## Uniform matrices over `R_q`

The law of `A x` (Step 1 of Proposition 12.7), the probability that a square matrix is invertible (Theorem C (b)), and
Lemma 12.9 in terms of the norm. -/

section

open MeasureTheory ProbabilityTheory Ideal

public instance : MeasurableSpace (Negacyclic ℤ n) := ⊤
public instance : DiscreteMeasurableSpace (Negacyclic ℤ n) := ⟨fun _ => trivial⟩
public instance : DiscreteMeasurableSpace (NegacyclicMod n q) := ⟨fun _ => trivial⟩

/-- The uniform distribution on a finite type. -/
public noncomputable abbrev unif (α : Type) [MeasurableSpace α] : Measure α := uniformOn Set.univ

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Finite α] [MeasurableSingletonClass α]

public theorem unif_real (S : Set α) : (unif α).real S = Nat.card S / Nat.card α := by
  simp [uniformOn_real]

/-- A homomorphism of finite groups takes the uniform distribution to the uniform distribution on its image. -/
public theorem hasLaw_unif_range [AddGroup α] [AddGroup β] [Finite β] [MeasurableSingletonClass β] (f : α →+ β) :
    HasLaw f (uniformOn (Set.range f)) (unif α) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite f.range
  have image := congrArg PMF.toMeasure (PMF.map_uniform_hom f rfl)
  simp only [← PMF.toMeasure_map _ _ Measurable.of_discrete, toMeasure_uniform] at image
  exact ⟨.of_discrete, image.trans (uniformOn_map_bijOn
    ⟨fun y _ => y.2, Subtype.val_injective.injOn, fun y hy => ⟨⟨y, hy⟩, trivial, rfl⟩⟩)⟩

/-- A surjective homomorphism of finite groups takes the uniform distribution to the uniform distribution. -/
public theorem hasLaw_unif_of_surjective [AddGroup α] [AddGroup β] [MeasurableSingletonClass β] (f : α →+ β)
    (hf : Function.Surjective f) : HasLaw f (unif β) (unif α) := by
  have := Finite.of_surjective f hf
  simpa only [hf.range_eq] using hasLaw_unif_range f

public theorem hasLaw_unif_equiv [MeasurableSingletonClass β] (f : α ≃ β) : HasLaw f (unif β) (unif α) :=
  have := Finite.of_equiv α f
  ⟨.of_discrete, uniformOn_map_bijective f.bijective⟩

variable {a q d m : ℕ}

/-- `𝔞_x = x₁ R + … + x_d R + q R`. -/
@[expose] public noncomputable def idealOf {n : ℕ} (q : ℕ) (x : Fin d → Negacyclic ℤ n) : Ideal (Negacyclic ℤ n) :=
  span (Set.range x) ⊔ span {(q : Negacyclic ℤ n)}

public theorem idealOf_mem_idealDivisors (hq : q ≠ 0) (x : Fin d → Negacyclic ℤ (2 ^ a)) :
    idealOf q x ∈ idealDivisors (2 ^ a) q :=
  (mem_idealDivisors hq).2 (dvd_iff_le.2 le_sup_right)

theorem map_idealOf {n : ℕ} [NeZero n] (x : Fin d → Negacyclic ℤ n) :
    (idealOf q x).map (Negacyclic.reduceCoefficients q) = span (Set.range (reduceVector q x)) := by
  rw [idealOf, Ideal.map_sup, (map_eq_bot_iff_le_ker _).2 Negacyclic.ker_reduce.ge, sup_bot_eq, Ideal.map_span,
    ← Set.range_comp]
  rfl

/-- `𝔞 / q R` has `qⁿ / Nm 𝔞` elements. -/
public theorem card_map_mul_absNorm {I : Ideal (Negacyclic ℤ (2 ^ a))} (hle : span {(q : Negacyclic ℤ (2 ^ a))} ≤ I) :
    Nat.card (I.map (Negacyclic.reduceCoefficients q)) * absNorm I = q ^ 2 ^ a := by
  have index : (I.toAddSubgroup.map (Negacyclic.reduceCoefficients q).toAddMonoidHom).index = absNorm I :=
    I.toAddSubgroup.index_map_eq Negacyclic.reduce_surjective (Negacyclic.ker_reduce.trans_le hle)
  rw [← Negacyclic.card_mod (N := 2 ^ a),
    ← (I.toAddSubgroup.map (Negacyclic.reduceCoefficients q).toAddMonoidHom).card_mul_index, index]
  exact congrArg (· * _)
    (Nat.card_congr (.subtypeEquivRight fun _ => mem_map_iff_of_surjective _ Negacyclic.reduce_surjective))

variable [NeZero q]

/-- Step 1 of Proposition 12.7: the product of a row with `x` is the image of the row under a homomorphism of `R_q^d`
onto `𝔞_x / q R`. -/
theorem hasLaw_dotProduct {n : ℕ} [NeZero n] (x : Fin d → Negacyclic ℤ n) :
    HasLaw (fun row : Fin d → NegacyclicMod n q => row ⬝ᵥ reduceVector q x)
      (uniformOn ((idealOf q x).map (Negacyclic.reduceCoefficients q) : Set (NegacyclicMod n q))) (unif _) := by
  have onto : Set.range (fun row : Fin d → NegacyclicMod n q => row ⬝ᵥ reduceVector q x) =
      (idealOf q x).map (Negacyclic.reduceCoefficients q) := by
    ext y
    simp only [map_idealOf, SetLike.mem_coe, mem_span_range_iff_exists_fun, Set.mem_range]
    rfl
  exact onto ▸ hasLaw_unif_range (.mk' (· ⬝ᵥ reduceVector q x) fun _ _ => add_dotProduct ..)

/-- Step 1 of Proposition 12.7: hence `A x` is uniform in `(𝔞_x / q R)^m`. -/
public theorem hasLaw_mulVec {n : ℕ} [NeZero n] (x : Fin d → Negacyclic ℤ n) :
    HasLaw (fun A : Matrix (Fin m) (Fin d) (NegacyclicMod n q) => A *ᵥ reduceVector q x)
      (uniformOn {y | ∀ i, y i ∈ (idealOf q x).map (Negacyclic.reduceCoefficients q)}) (unif _) := by
  have row := hasLaw_dotProduct (q := q) x
  have rows := Measure.pi_map_pi (ι := Fin m) fun _ => row.aemeasurable
  simp only [row.map_eq, ← uniformOn_pi, Set.pi_univ] at rows
  exact ⟨Measurable.aemeasurable .of_discrete, rows.trans (congrArg _ (Set.ext fun _ => Set.mem_univ_pi))⟩

open scoped Classical in
/-- Step 1 of Proposition 12.7: the probability that `(x, y)` lies in `Λ_A`, by `hasLaw_mulVec`. -/
public theorem prob_mem_qary (z : Fin d ⊕ Fin m → Negacyclic ℤ (2 ^ a)) :
    (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | z ∈ qary A} =
      if ∀ i, z (.inr i) ∈ idealOf q (z ∘ Sum.inl) then
        ((absNorm (idealOf q (z ∘ Sum.inl)) : ℝ) / (q : ℝ) ^ 2 ^ a) ^ m else 0 := by
  have hl := (hasLaw_mulVec (m := m) (q := q) (z ∘ Sum.inl)).measureReal_eq (p := (· = reduceVector q (z ∘ Sum.inr)))
    .of_discrete
  have hle : span {(q : Negacyclic ℤ (2 ^ a))} ≤ idealOf q (z ∘ Sum.inl) := le_sup_right
  simp only [mem_qary, eq_comm (a := reduceVector q (z ∘ Sum.inr))]
  rw [hl, uniformOn_real, Set.ofPred_eq_eq_singleton]
  generalize idealOf q (z ∘ Sum.inl) = I at *
  have hmem : reduceVector q (z ∘ Sum.inr) ∈ {y | ∀ i, y i ∈ I.map (Negacyclic.reduceCoefficients q)} ↔
      ∀ i, z (.inr i) ∈ I :=
    forall_congr' fun i => Negacyclic.reduce_mem_map hle
  have hc := card_map_mul_absNorm hle
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (hmem.2 h)), Set.coe_ofPred,
      Nat.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : Fin m) y => y ∈ I.map (Negacyclic.reduceCoefficients q))),
      Nat.card_fun]
    have h0 : (absNorm I : ℝ) ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul (hc ▸ pow_ne_zero _ (NeZero.ne q))
    rw [← Nat.cast_pow, ← hc]
    simp [div_mul_cancel_right₀ h0]
  · rw [Set.inter_singleton_eq_empty.2 (hmem.not.2 h)]
    simp

end

/-! Lemma 12.9, in terms of the norm of the ideal: half of the coefficients of a uniform element of `𝔞 / q R` are
uniform and independent. -/

section

open ProbabilityTheory Ideal Polynomial

/-- The indices `j < n/2` (`low = true`) or `n/2 ≤ j` (`low = false`). -/
public abbrev Half (n : ℕ) (low : Bool) : Type := {j : Fin n // decide (2 * (j : ℕ) < n) = low}

private theorem mk_ofFn {n q : ℕ} [NeZero n] (w : NegacyclicMod n q) : AdjoinRoot.mk _ (ofFn n w.coefficients) = w := by
  rw [← Negacyclic.ofCoefficients_eq_mk, Negacyclic.ofCoefficients_coefficients]

section

variable {n q : ℕ} [NeZero n] [Fact q.Prime] {I : Ideal (NegacyclicMod n q)}

/-- An ideal of `R_q` is generated by a divisor `g` of `xⁿ + 1`, and it has `q^(n - deg g)` elements. -/
theorem exists_generator (I : Ideal (NegacyclicMod n q)) : ∃ g : (ZMod q)[X], g.Monic ∧ g ∣ X ^ n + 1 ∧
    Nat.card I * q ^ g.natDegree = q ^ n ∧ ∀ w, g ∣ w ↔ AdjoinRoot.mk _ w ∈ I := by
  let θ := (Ideal.Quotient.mk I).comp (AdjoinRoot.mk _)
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (RingHom.ker θ)).principal
  have hw (w) : g ∣ w ↔ AdjoinRoot.mk _ w ∈ I := by
    rw [← mem_span_singleton, ← Quotient.eq_zero_iff_mem (I := I)]
    exact (SetLike.ext_iff.1 hg w).symm
  have hd : g ∣ X ^ n + 1 := (hw _).2 (by rw [AdjoinRoot.mk_self]; exact zero_mem _)
  have h0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (Negacyclic.monic _ n).ne_zero hd
  refine ⟨normalize g, monic_normalize h0, normalize_dvd_iff.2 hd, ?_, fun w => normalize_dvd_iff.trans (hw w)⟩
  have : Module.Finite (ZMod q) ((ZMod q)[X] ⧸ span {g}) := (AdjoinRoot.powerBasis h0).finite
  rw [← Negacyclic.card_mod (N := n), Submodule.card_eq_card_quotient_mul_card I,
    ← Nat.card_congr (RingHom.quotientKerEquivOfSurjective (f := θ)
      (Quotient.mk_surjective.comp AdjoinRoot.mk_surjective)).toEquiv, hg,
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (normalize_associated g)),
    ← finrank_quotient_span_eq_natDegree]
  exact congrArg _ ((Module.natCard_eq_pow_finrank (K := ZMod q)).trans (by rw [Nat.card_zmod])).symm

section Items

variable {g : (ZMod q)[X]} {κ : ℕ} (hg : g.Monic) (hκ : g.natDegree + κ = n)
  (hI : ∀ w, g ∣ w ↔ AdjoinRoot.mk _ w ∈ I)
include hg hκ hI

/-- Proof of Lemma 12.9, first item: an element of the ideal in which the coefficients of the `xʲ` with `j ≥ n - κ`
vanish is a multiple of `g` of degree less than `deg g`, hence `0`. -/
theorem eq_zero_of_top {w : NegacyclicMod n q} (hw : w ∈ I) (h : ∀ j : Fin n, n - κ ≤ j → w.coefficients j = 0) :
    w = 0 := by
  have e := mk_ofFn w
  refine e.symm.trans ((congrArg _ (eq_zero_of_dvd_of_degree_lt ((hI _).2 (e.symm ▸ hw)) ?_)).trans (map_zero _))
  rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
  intro j hj
  rcases lt_or_ge j n with hn | hn
  · rw [ofFn_coeff_eq_val_of_lt _ hn, h _ (by simp only; omega)]
  · exact ofFn_coeff_eq_zero_of_ge _ hn

/-- Proof of Lemma 12.9, second item: apply the first item to `x^(-κ) w`. -/
theorem eq_zero_of_low {w : NegacyclicMod n q} (hw : w ∈ I) (h : ∀ j : Fin n, j < κ → w.coefficients j = 0) :
    w = 0 := by
  have e := mk_ofFn w
  obtain ⟨p, hp⟩ : X ^ κ ∣ ofFn n w.coefficients := X_pow_dvd_iff.2 fun j hj => by
    rw [ofFn_coeff_eq_val_of_lt _ (by omega), h _ hj]
  have h0 (j : ℕ) (hj : n - κ ≤ j) : p.coeff j = 0 := by
    rw [← coeff_X_pow_mul p κ, ← hp, ofFn_coeff_eq_zero_of_ge _ (by omega)]
  let u : NegacyclicMod n q := AdjoinRoot.mk _ (-X ^ (n - κ))
  have inverse : u * AdjoinRoot.mk _ (X ^ κ) = 1 := by
    rw [← map_mul, neg_mul, ← pow_add, Nat.sub_add_cancel (by omega), map_neg, neg_eq_iff_add_eq_zero,
      ← map_one (AdjoinRoot.mk _), ← map_add, AdjoinRoot.mk_self]
  have huw : u * w = AdjoinRoot.mk _ p := by rw [← e, hp, map_mul, ← mul_assoc, inverse, one_mul]
  have := eq_zero_of_top hg hκ hI (I.mul_mem_left u hw) fun j hj => by
    rw [huw, Negacyclic.coefficients_mk ((degree_lt_iff_coeff_zero ..).2 fun j hj => h0 j (by omega)), h0 j hj]
  rw [← one_mul w, ← inverse, mul_right_comm, this, zero_mul]

end Items

end

/-- PAPER. After Lemma 12.9: in a negacyclic code of dimension `κ`, that is, an ideal of `R_q` with `q^κ` elements, any
`κ` consecutive positions form an information set. -/
public theorem eq_zero_of_consecutive {n q : ℕ} [NeZero n] [Fact q.Prime] {I : Ideal (NegacyclicMod n q)} {κ i : ℕ}
    (hI : Nat.card I = q ^ κ) (hi : i + κ ≤ n) {w : NegacyclicMod n q} (hw : w ∈ I)
    (h : ∀ j : Fin n, i ≤ j → j < i + κ → w.coefficients j = 0) : w = 0 := by
  obtain ⟨g, hg, -, card, mem⟩ := exists_generator I
  rw [hI, ← pow_add, Nat.pow_right_inj (Fact.out : q.Prime).one_lt, add_comm] at card
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hi
  let low := ∑ j ∈ Finset.range i, monomial j ((ofFn n w.coefficients).coeff j)
  have coeff_low (j : ℕ) : low.coeff j = if j < i then (ofFn n w.coefficients).coeff j else 0 := by
    simp [low, coeff_monomial]
  obtain ⟨high, split⟩ : X ^ (i + κ) ∣ ofFn n w.coefficients - low := X_pow_dvd_iff.2 fun j hj => by
    rw [coeff_sub, coeff_low]
    split_ifs with lt
    exacts [sub_self _, (sub_zero _).trans ((ofFn_coeff_eq_val_of_lt _ (by omega)).trans (h _ (not_lt.1 lt) hj))]
  have top (j : ℕ) (hj : n - κ ≤ j) : (X ^ s * low - high).coeff j = 0 := by
    rw [coeff_sub, coeff_X_pow_mul', ite_eq_left (by omega), ← coeff_X_pow_mul high (i + κ), ← split, coeff_sub,
      coeff_low, coeff_low, ite_eq_right (by omega), ite_eq_right (by omega), ofFn_coeff_eq_zero_of_ge _ (by omega)]
    simp
  have power : AdjoinRoot.mk (X ^ n + 1 : (ZMod q)[X]) (X ^ s) * AdjoinRoot.mk _ (X ^ (i + κ)) = -1 := by
    rw [← map_mul, ← pow_add, add_comm s, ← hs, eq_neg_iff_add_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_add,
      AdjoinRoot.mk_self]
  have shifted : AdjoinRoot.mk _ (X ^ s) * w = AdjoinRoot.mk _ (X ^ s * low - high) := by
    conv_lhs => rw [← mk_ofFn w, eq_add_of_sub_eq split]
    rw [map_add, map_mul, mul_add, ← mul_assoc, power, map_sub, map_mul]
    ring
  have zero := eq_zero_of_top hg card mem (I.mul_mem_left (AdjoinRoot.mk _ (X ^ s)) hw) fun j hj => by
    rw [shifted, Negacyclic.coefficients_mk ((degree_lt_iff_coeff_zero ..).2 fun j hj => top j (by omega)), top j hj]
  rw [← neg_eq_zero, ← neg_one_mul, ← power, mul_right_comm, zero, zero_mul]

/-- If an element of an ideal `I` of `R_q` with `q^κ` elements is determined by the coefficients at `κ` places `S`,
these coefficients are uniform and independent in a uniform element of `I`. -/
theorem hasLaw_coeffs {n q κ : ℕ} [NeZero n] [NeZero q] {I : Ideal (NegacyclicMod n q)} (hI : Nat.card I = q ^ κ)
    {S : Fin n → Prop} (hS : Nat.card {j // S j} = κ) (h : ∀ w ∈ I, (∀ j, S j → w.coefficients j = 0) → w = 0) :
    HasLaw (fun (w : NegacyclicMod n q) (j : {j // S j}) => w.coefficients j) (unif _)
      (uniformOn (I : Set (NegacyclicMod n q))) := by
  let f : I →+ {j // S j} → ZMod q := AddMonoidHom.mk' (fun w j => w.1.coefficients j) fun _ _ => by ext; simp
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
    ⟨(injective_iff_map_eq_zero f).2 fun w hw => Subtype.ext (h w w.2 fun j hj => congrFun hw ⟨j, hj⟩),
      by rw [hI, Nat.card_fun, Nat.card_zmod, hS]⟩
  exact ⟨.of_discrete, uniformOn_map_bijOn
    ⟨Set.mapsTo_univ .., Set.injOn_iff_injective.2 hf.1, Set.surjOn_iff_surjective.2 hf.2⟩⟩

/-- Some of the coordinates of a uniform vector are uniform and independent. -/
theorem hasLaw_restrict {n q : ℕ} [NeZero q] {S T : Fin n → Prop} (h : ∀ j, T j → S j) :
    HasLaw (fun (v : {j // S j} → ZMod q) (j : {j // T j}) => v ⟨j, h j j.2⟩) (unif _) (unif _) := by
  classical
  exact hasLaw_unif_of_surjective (AddMonoidHom.mk' (fun (v : {j // S j} → ZMod q) (j : {j // T j}) => v ⟨j, h j j.2⟩)
    fun _ _ => rfl) fun v => ⟨fun j => if e : T j then v ⟨j, e⟩ else 0, funext fun j => dite_eq_left j.2⟩

variable {a q : ℕ}

public theorem card_half (ha : 1 ≤ a) (low : Bool) : 2 * Fintype.card (Half (2 ^ a) low) = 2 ^ a := by
  obtain ⟨h, e⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have ht : Fintype.card (Half (2 ^ a) true) = h := by
    have (j : Fin (2 ^ a)) : 2 * (j : ℕ) < 2 ^ a ↔ (j : ℕ) < h := by omega
    simp only [Fintype.card_subtype, decide_eq_true_eq, this, Fin.card_filter_val_lt]
    omega
  cases low
  · have := Fintype.card_subtype_compl fun j : Fin (2 ^ a) => decide (2 * (j : ℕ) < 2 ^ a) = true
    simp only [Bool.not_eq_true, Fintype.card_fin] at this
    unfold Half at *
    omega
  · omega

/-- Proof of Lemma 12.9, from `Nm 𝔞 ≤ q^(n/2)`: the `κ ≥ n/2` top coefficients, and the `κ` bottom ones, are uniform
and independent. -/
public theorem hasLaw_half_of_absNorm [NeZero q] (hq : q.Prime) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))}
    (h𝔞 : span {(q : Negacyclic ℤ (2 ^ a))} ≤ 𝔞) (hN : absNorm 𝔞 ^ 2 ≤ q ^ 2 ^ a) (low : Bool) :
    HasLaw (fun (w : NegacyclicMod (2 ^ a) q) (j : Half (2 ^ a) low) => w.coefficients j) (unif _)
      (uniformOn (𝔞.map (Negacyclic.reduceCoefficients q) : Set (NegacyclicMod (2 ^ a) q))) := by
  have := Fact.mk hq
  obtain ⟨g, hg, hd, hc, hI⟩ := exists_generator (𝔞.map (Negacyclic.reduceCoefficients q))
  have norm_eq : absNorm 𝔞 = q ^ g.natDegree :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_map_mul_absNorm h𝔞).trans hc.symm)
  rw [norm_eq, ← pow_mul, Nat.pow_le_pow_iff_right hq.one_lt] at hN
  obtain ⟨κ, hκ⟩ : ∃ κ, g.natDegree + κ = 2 ^ a := ⟨_, Nat.add_sub_cancel' (by omega)⟩
  have hcard : Nat.card (𝔞.map (Negacyclic.reduceCoefficients q)) = q ^ κ := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos g.natDegree) ?_
    rw [← pow_add, add_comm κ, hκ, hc]
  cases low
  · refine (hasLaw_restrict fun j hj => ?_).comp (hasLaw_coeffs hcard ?_ fun w => eq_zero_of_top hg hκ hI)
    · simp only [decide_eq_false_iff_not] at hj
      omega
    · have := Fintype.card_subtype_compl fun j : Fin (2 ^ a) => (j : ℕ) < 2 ^ a - κ
      simp only [not_lt, Fintype.card_fin, Fintype.card_subtype, Fin.card_filter_val_lt] at this
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
  · refine (hasLaw_restrict fun j hj => ?_).comp (hasLaw_coeffs hcard ?_ fun w => eq_zero_of_low hg hκ hI)
    · simp only [decide_eq_true_eq] at hj
      omega
    · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Fin.card_filter_val_lt]
      omega

end

/-! Theorem C (b), last sentence: the probability that a uniform square matrix over `R_q` is invertible. -/

open Finset Ideal

variable {a q d : ℕ} [NeZero q]

/-- The probability is the product of the `1 - Nm(𝔭)^(-l)` over `1 ≤ l ≤ d` and the primes `𝔭 ∣ q`. -/
public theorem prob_isUnit_eq : (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | IsUnit A} =
    ∏ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) q, ∏ l ∈ Icc 1 d, (1 - ((absNorm 𝔭 : ℝ) ^ l)⁻¹) := by
  simp only [prod_Icc_one_eq_prod_range, unif_real]
  exact card_isUnit_div_eq_prod_primesOf (NeZero.pos q) Negacyclic.reduce_surjective Negacyclic.ker_reduce d

theorem one_sub_inv_nonneg (a : ℕ) {x : ℝ} (h : 1 ≤ x) : 0 ≤ 1 - (2 * 2 ^ a * x)⁻¹ :=
  sub_nonneg.2 (inv_le_one_of_one_le₀ (by nlinarith [one_le_pow₀ (n := a) (one_le_two (α := ℝ))]))

/-- The contribution of the prime above 2 is at least `1/4`, and that of the at most `n` primes of norm `p^f = 2 n b +
1` is at least `(1 - 1/(p^f - 1))^n`. -/
theorem exists_le_prob_isUnit : ∃ B : Finset ℕ, 0 ∉ B ∧ #B = #(q.primeFactors.erase 2) ∧
    (if 2 ∣ q then 1 / 4 else 1) * ∏ b ∈ B, (1 - (2 * 2 ^ a * b : ℝ)⁻¹) ^ 2 ^ a ≤
      (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | IsUnit A} := by
  classical
  obtain ⟨B, h0, hB, h⟩ := exists_sum_primes_le (a := a) (NeZero.ne q)
  refine ⟨B, h0, hB, ?_⟩
  let g (Q : ℕ) : ℝ := if Q = 2 then 1 / 4 else 1 - ((Q - 1 : ℕ) : ℝ)⁻¹
  have hg (Q : ℕ) : 0 < g Q ∧ g Q ≤ 1 := by
    unfold g
    split_ifs with h2
    · norm_num
    refine ⟨sub_pos.2 ?_, sub_le_self _ (by positivity)⟩
    rcases Nat.lt_or_ge Q 2 with h | h
    · simp [show Q - 1 = 0 by omega]
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < Q - 1))
  have h := Real.exp_le_exp.2 (neg_le_neg (h (fun Q => -Real.log (g Q)) fun Q =>
    neg_nonneg.2 (Real.log_nonpos (hg Q).1.le (hg Q).2)))
  simp only [sum_neg_distrib, neg_neg, neg_add, mul_neg, mul_sum, Real.exp_add, Real.exp_sum,
    Real.exp_log (hg _).1] at h
  rw [prob_isUnit_eq]
  refine le_trans ?_ (h.trans (prod_le_prod₀ (fun 𝔭 _ => (hg _).1.le) fun 𝔭 h𝔭 => ?_))
  · have hb {b : ℕ} (hb : b ∈ B) : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => h0 (e ▸ hb))
    have hb' {b : ℕ} (h : b ∈ B) := pow_nonneg (one_sub_inv_nonneg a (hb h)) (2 ^ a)
    refine mul_le_mul (le_of_eq ?_) (prod_le_prod₀ (fun b => hb') fun b h => ?_) (prod_nonneg fun b => hb')
      (Real.exp_nonneg _)
    · split_ifs <;> simp [g, Real.exp_neg, Real.exp_log]
    · have h2 : 2 * 2 ^ a * b + 1 ≠ 2 := by grind
      rw [← Nat.cast_ofNat, ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (hg _).1]
      simp [g, h2]
  · have h2 : 2 ≤ absNorm 𝔭 := two_le_absNorm_of_mem h𝔭
    unfold g
    split_ifs with e
    · simpa [e, prod_Icc_one_eq_prod_range] using
        le_trans (by norm_num : (4⁻¹ : ℝ) ≤ 0.288) (Real.lt_prod_one_sub_inv_pow le_rfl d).le
    · simpa [Nat.cast_sub (by omega : 1 ≤ absNorm 𝔭), prod_Icc_one_eq_prod_range] using
        Real.one_sub_le_prod_one_sub (Nat.one_lt_cast.2 h2) d

/-- The `i`-th smallest of distinct positive integers `b` is at least `i`; so `(1 - 1/(p^f - 1))^n ≥ (1 - 1/(2 n i))^n`
for the `i`-th smallest `p^f = 2 n b + 1`. -/
theorem prod_Icc_le_prod {B : Finset ℕ} (h0 : 0 ∉ B) :
    ∏ i ∈ Icc 1 #B, (1 - (2 * 2 ^ a * i : ℝ)⁻¹) ^ 2 ^ a ≤ ∏ b ∈ B, (1 - (2 * 2 ^ a * b : ℝ)⁻¹) ^ 2 ^ a := by
  have hi {i : ℕ} (h : 1 ≤ i) := one_sub_inv_nonneg a (Nat.one_le_cast.2 h)
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert b B hb ih =>
    rw [mem_insert, not_or] at h0
    have hB : #B + 1 ≤ b := by
      have := card_le_card (t := Ico 1 b) fun x hx => mem_Ico.2 ⟨Nat.pos_of_ne_zero fun e => h0.2 (e ▸ hx), hb x hx⟩
      rw [Nat.card_Ico] at this
      omega
    have hn : b ∉ B := fun h => (hb b h).false
    rw [prod_insert hn, card_insert_of_notMem hn, prod_Icc_succ_top (by omega), mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (hi (by omega)) (by gcongr) _) (ih h0.2)
      (prod_nonneg fun i h => pow_nonneg (hi (mem_Icc.1 h).1) _) (pow_nonneg (hi (by omega)) _)

/-- Proof of Theorem C (b): `(1 - 1/(2 n i))^n ≥ 1 - 1/(2 i)`. -/
theorem one_sub_le_pow {i : ℕ} (hi : 1 ≤ i) : 1 - (2 * i : ℝ)⁻¹ ≤ (1 - (2 * 2 ^ a * i : ℝ)⁻¹) ^ 2 ^ a := by
  refine le_trans (le_of_eq ?_) (one_add_mul_sub_le_pow (by linarith [one_sub_inv_nonneg a (Nat.one_le_cast.2 hi)]) _)
  push_cast
  field_simp
  ring

/-- Proof of Theorem C (b): the probability is at least `∏_(i ≤ ℓ) (1 - 1/(2 i))`, times `1/4` if `q` is even. -/
theorem prod_le_prob_isUnit :
    (if 2 ∣ q then 1 / 4 else 1) * ∏ i ∈ Icc 1 #(q.primeFactors.erase 2), (1 - (2 * i : ℝ)⁻¹) ≤
      (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | IsUnit A} := by
  obtain ⟨B, h0, hB, h⟩ := exists_le_prob_isUnit (a := a) (q := q) (d := d)
  refine le_trans (mul_le_mul_of_nonneg_left (hB ▸ le_trans (prod_le_prod₀ (fun i hi => ?_) fun i hi =>
    one_sub_le_pow (mem_Icc.1 hi).1) (prod_Icc_le_prod h0)) (by split_ifs <;> norm_num)) h
  simpa using one_sub_inv_nonneg 0 (Nat.one_le_cast.2 (mem_Icc.1 hi).1)

/-- Theorem C (b), last sentence: at least `1/2` for an odd prime `q`. -/
public theorem half_le_prob_isUnit (hq : q.Prime) (h2 : q ≠ 2) :
    1 / 2 ≤ (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | IsUnit A} := by
  have h := prod_le_prob_isUnit (a := a) (q := q) (d := d)
  rw [hq.primeFactors, erase_eq_of_notMem (by simpa using h2.symm), card_singleton,
    ite_eq_right fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h).symm] at h
  exact le_trans (by norm_num) h

/-- Proof of Theorem C (b): `∏_(i ≤ ℓ) (1 - 1/(2 i)) ≥ 1/(2 √ℓ)` if `ℓ ≥ 1`. -/
theorem inv_sqrt_le_prod {l : ℕ} (hl : 1 ≤ l) : 1 / (2 * √l) ≤ ∏ i ∈ Icc 1 l, (1 - (2 * i : ℝ)⁻¹) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have one_le : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have factor : 1 - (2 * (l + 1) : ℝ)⁻¹ = (2 * l + 1) / (2 * l + 2) := by
      field_simp
      ring
    rw [prod_Icc_succ_top (by omega), Nat.cast_succ, factor]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ l by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ l + 1 by positivity)]
    nlinarith

/-- Theorem C (b), last sentence: at least `1/(8 log^(1/2) 2q)` for every `q ≥ 2`. -/
public theorem le_prob_isUnit (hq : 2 ≤ q) :
    1 / (8 * √(Real.log (2 * q))) ≤ (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | IsUnit A} := by
  have h := prod_le_prob_isUnit (a := a) (q := q) (d := d)
  set B := q.primeFactors.erase 2
  have three_pow_le : 3 ^ #B ≤ q := Nat.three_pow_card_odd_primeFactors_le (by omega)
  have hl : (#B : ℝ) ≤ Real.log q := by logs
  have hL : 1 ≤ Real.log (2 * q) ∧ #B ≤ Real.log (2 * q) := ⟨by logs, hl.trans (by logs)⟩
  have hs : 1 / (2 * √(Real.log (2 * q))) ≤ ∏ i ∈ Icc 1 #B, (1 - (2 * i : ℝ)⁻¹) := by
    rcases (#B).eq_zero_or_pos with e | e
    · rw [e, Icc_eq_empty (by omega), prod_empty, div_le_one (by linarith [Real.one_le_sqrt.2 hL.1])]
      linarith [Real.one_le_sqrt.2 hL.1]
    · refine le_trans ?_ (inv_sqrt_le_prod e)
      gcongr
      exact hL.2
  refine le_trans (le_of_eq (by ring))
    (le_trans (mul_le_mul (a := 1 / 4) ?_ hs (by positivity) ?_) h)
  all_goals split_ifs <;> norm_num

end QL.MLWE

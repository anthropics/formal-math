/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.MLWE.Data
public import QL.P01.MLWE.Uniform
import QL.Lattice.Module.Ideals
public import QL.Lattice.Module.Filtration
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Slopes
import QL.NumberField.Cyclo.Divisors
public import QL.Lattice.ReverseMinkowski.RS24

/-! # The lattice `Λ_A^ω` and its Gaussian mass (Sections 12.1 and 12.3; Lemma 12.9) -/

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

/-! ## The expectation of the Gaussian mass: the three steps of the proof of Proposition 12.7 -/

section

open MeasureTheory Ideal Real Finset

variable {a q d m : ℕ}

public theorem normRoot_pow (𝔞 : Ideal (Negacyclic ℤ (2 ^ a))) : normRoot 𝔞 ^ 2 ^ a = absNorm 𝔞 :=
  rpow_inv_natCast_pow (Nat.cast_nonneg _) (by positivity)

@[sign] public theorem normRoot_pos {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔞 ≠ ⊥) : 0 < normRoot 𝔞 :=
  rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 h)) _

/-- `T_𝔞 = (a/q)^(mn) ρ_{ς₁}(𝔞)^d ρ_{ς₂}(𝔞)^m`. -/
@[expose] public noncomputable def term (q d m : ℕ) (ς₁ ς₂ : ℝ) (𝔞 : Ideal (Negacyclic ℤ (2 ^ a))) : ℝ :=
  (normRoot 𝔞 / q) ^ (m * 2 ^ a) * gaussianMass ς₁ (SetLike.coe (idealLat 𝔞)) ^ d *
    gaussianMass ς₂ (SetLike.coe (idealLat 𝔞)) ^ m

private theorem term_nonneg (q d m : ℕ) (ς₁ ς₂ : ℝ) (𝔞 : Ideal (Negacyclic ℤ (2 ^ a))) : 0 ≤ term q d m ς₁ ς₂ 𝔞 :=
  have mass (ς : ℝ) := gaussianMass_nonneg ς (SetLike.coe (idealLat 𝔞))
  mul_nonneg (mul_nonneg (by unfold normRoot; positivity) (pow_nonneg (mass _) _)) (pow_nonneg (mass _) _)

theorem gaussianWeight_embedVec {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] (ς : ℝ) (w : ι → ℝ) (z : ι → Negacyclic ℤ n) :
    gaussianWeight ς (embedVec w z) = ∏ i, gaussianWeight (ς / w i) (embed (z i)) := by
  simp only [gaussianWeight, norm_embedVec_sq, ← exp_sum, ← mul_sum, sum_div, div_pow, div_div_eq_mul_div,
    mul_comm (w _ ^ 2)]

/-- The Gaussian mass of a lattice that is the image of `Z`, as a sum over all preimages. -/
private theorem ofReal_gaussianMass {M F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Submodule ℤ F} (h : Euclid.IsDiscreteLattice X) {f : M → F} (hf : f.Injective) {Z : Set M}
    (image : ↑X = f '' Z) {ς : ℝ} (hς : 0 < ς) :
    ENNReal.ofReal (gaussianMass ς (X : Set F)) =
      ∑' x, Z.indicator (fun x => ENNReal.ofReal (gaussianWeight ς (f x))) x := by
  rw [← _root_.tsum_subtype, gaussianMass,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos ..).le)
      (summable_gaussianWeight_subset h hς subset_rfl), image]
  exact tsum_image (fun y => ENNReal.ofReal (gaussianWeight ς y)) hf.injOn

/-- Step 1: `𝔼_A ρ_ς(Λ_A^ω) ≤ ∑_{𝔞 ∣ q} T_𝔞` for `ς₁ = ς/ω` and `ς₂ = ς`. -/
public theorem integral_gaussianMass_le [NeZero q] {ω ς : ℝ} (hω : 0 < ω) (hς : 0 < ς) :
    ∫ A, gaussianMass ς (SetLike.coe (latA ω A)) ∂unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) ≤
      ∑ 𝔞 ∈ idealDivisors (2 ^ a) q, term q d m (ς / ω) ς 𝔞 := by
  have hw : ∀ i, 0 < weight d m ω i := by rintro (i | i) <;> simp [weight, hω]
  have hw' (i) := (hw i).ne'
  have he (𝔞 : Ideal (Negacyclic ℤ (2 ^ a))) : term q d m (ς / ω) ς 𝔞 = ((absNorm 𝔞 : ℝ) / (q : ℝ) ^ 2 ^ a) ^ m *
      ∏ i, gaussianMass (ς / weight d m ω i) (SetLike.coe (idealLat 𝔞)) := by
    simp [term, weight, pow_mul', div_pow, normRoot_pow, mul_assoc]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => gaussianMass_nonneg ..)
    Measurable.of_discrete.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun _ _ => term_nonneg ..) ?_
  calc _ ≤ ∫⁻ A,
    ∑' z, {A | z ∈ qary A}.indicator (fun _ => ENNReal.ofReal (gaussianWeight ς (embedVec (weight d m ω) z))) A
        ∂unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) :=
        lintegral_mono fun A => (ofReal_gaussianMass (isLat_modLat hw' _) (embedVec_injective hw') rfl hς).le
    _ = ∑' z, ENNReal.ofReal (gaussianWeight ς (embedVec (weight d m ω) z)) * unif _ {A | z ∈ qary A} := by
        rw [lintegral_tsum fun _ => Measurable.of_discrete.aemeasurable]
        exact tsum_congr fun _ => lintegral_indicator_const .of_discrete _
    _ ≤ ∑' z : Fin d ⊕ Fin m → _, ∑ 𝔞 ∈ idealDivisors (2 ^ a) q,
      ENNReal.ofReal (((absNorm 𝔞 : ℝ) / (q : ℝ) ^ 2 ^ a) ^ m) *
        ∏ i, (SetLike.coe 𝔞).indicator (fun x => ENNReal.ofReal (gaussianWeight (ς / weight d m ω i) (embed x)))
          (z i) := by
        refine ENNReal.tsum_le_tsum fun z => le_trans ?_
          (single_le_sum (fun _ _ => zero_le) (idealOf_mem_idealDivisors (NeZero.ne q) (z ∘ Sum.inl)))
        rw [← ofReal_measureReal, prob_mem_qary]
        split_ifs with h
        · have hz : ∀ i, z i ∈ SetLike.coe (idealOf q (z ∘ Sum.inl)) :=
            Sum.forall.2 ⟨fun i => mem_sup_left (subset_span ⟨i, rfl⟩), h⟩
          simp only [Set.indicator_of_mem (hz _)]
          rw [mul_comm, gaussianWeight_embedVec, ENNReal.ofReal_prod_of_nonneg fun _ _ => (gaussianWeight_pos ..).le]
        · simp
    _ = _ := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.ofReal_sum_of_nonneg fun _ _ => term_nonneg ..]
        refine sum_congr rfl fun 𝔞 _ => ?_
        rw [ENNReal.tsum_mul_left, PMF.tsum_prod, he, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_prod_of_nonneg fun _ _ => gaussianMass_nonneg ..]
        simp only [ofReal_gaussianMass (isLat_idealLat 𝔞) embed_injective (Z := 𝔞) rfl (div_pos hς (hw _))]

private theorem term_le {ς₁ ς₂ u v : ℝ} {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h0 : 𝔞 ≠ ⊥)
    (h₁ : 2 / 3 * gaussianMass ς₁ (SetLike.coe (idealLat 𝔞)) ≤ u ^ 2 ^ a)
    (h₂ : 2 / 3 * gaussianMass ς₂ (SetLike.coe (idealLat 𝔞)) ≤ v ^ 2 ^ a) :
    term q d m ς₁ ς₂ 𝔞 ≤ (3 / 2) ^ (d + m) * ((normRoot 𝔞 / q) ^ m * u ^ d * v ^ m) ^ 2 ^ a := by
  have r (ς : ℝ) := gaussianMass_nonneg ς (SetLike.coe (idealLat 𝔞))
  calc _ ≤ (normRoot 𝔞 / q) ^ (m * 2 ^ a) * (3 / 2 * u ^ 2 ^ a) ^ d * (3 / 2 * v ^ 2 ^ a) ^ m := by
        have := r ς₁
        have : 0 ≤ 3 / 2 * u ^ 2 ^ a := by linarith
        unfold term
        gcongr <;> linarith
    _ = _ := by simp only [mul_pow, pow_add, ← pow_mul, mul_comm (2 ^ a)]; ring

/-- The map `𝔞 ↦ q 𝔞⁻¹` permutes the ideals that divide `q`. -/
private theorem sum_absNorm_div (hq : q ≠ 0) :
    ∑ 𝔞 ∈ idealDivisors (2 ^ a) q, (absNorm 𝔞 : ℝ) / q ^ 2 ^ a = ∑ 𝔠 ∈ idealDivisors (2 ^ a) q, (absNorm 𝔠 : ℝ)⁻¹ := by
  choose f hf using fun 𝔞 (h : 𝔞 ∈ idealDivisors (2 ^ a) q) => exists_eq_mul_right_of_dvd ((mem_idealDivisors hq).1 h)
  have hN 𝔞 h : (q : ℝ) ^ 2 ^ a = absNorm 𝔞 * absNorm (f 𝔞 h) := by
    exact_mod_cast absNorm_span_natCast_negacyclic.symm.trans ((congrArg absNorm (hf 𝔞 h)).trans (map_mul ..))
  have h0 𝔞 h : absNorm 𝔞 ≠ 0 ∧ absNorm (f 𝔞 h) ≠ 0 := by
    exact_mod_cast mul_ne_zero_iff.1 ((hN 𝔞 h).symm.trans_ne (by positivity))
  have hm 𝔞 h : f 𝔞 h ∈ idealDivisors (2 ^ a) q := (mem_idealDivisors hq).2 (hf 𝔞 h ▸ dvd_mul_left ..)
  have hi 𝔞 h : f (f 𝔞 h) (hm 𝔞 h) = 𝔞 := mul_left_cancel₀ (absNorm_eq_zero_iff.not.1 (h0 𝔞 h).2)
    ((hf _ _).symm.trans ((hf 𝔞 h).trans (mul_comm ..)))
  refine sum_bij' f f hm hm hi hi fun 𝔞 h => ?_
  have := (h0 𝔞 h).1
  rw [hN 𝔞 h]
  field_simp

/-- Step 2: `ς₁^d ς₂^m = q^m` and `(ς₂/q)^m = (q/ω)^(-dm/k)` for `ς₁ = λ_q/ω`, `ς₂ = λ_q`. -/
private theorem lamq_identities (hk : d + m ≠ 0) (hq : q ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    (lamq d m q ω / ω) ^ d * lamq d m q ω ^ m = q ^ m ∧
      (lamq d m q ω / q) ^ m = (q / ω) ^ (-((d * m : ℝ) / (d + m))) := by
  have hp := lamq_pow (q := q) hk hω.le
  refine ⟨by rw [div_pow, div_mul_eq_mul_div, ← pow_add, hp, mul_div_cancel_left₀ _ (by positivity)],
    (pow_left_inj₀ (by positivity) (by positivity) hk).1 ?_⟩
  rw [← rpow_mul_natCast (by positivity), Nat.cast_add, neg_mul, div_mul_cancel₀ _ (mod_cast hk), ← Nat.cast_mul,
    rpow_neg (by positivity), rpow_natCast, ← pow_mul, mul_comm m, pow_mul _ (d + m), div_pow _ _ (d + m), hp,
    pow_mul, ← inv_pow, pow_add, div_pow _ _ d]
  congr 1
  field_simp

section Ranges

variable (hk : d + m ≠ 0) (hq : q ≠ 0) {ω t₀ : ℝ} (hω : 1 ≤ ω) (ht : 1 ≤ t₀) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))}
  (h0 : 𝔞 ≠ ⊥) (first : ∀ ς > 0, 2 / 3 * gaussianMass ς (SetLike.coe (idealLat 𝔞)) ≤
    max 1 (t₀ * ς / normRoot 𝔞) ^ 2 ^ a) (second :
      ∀ ς > 0, 2 / 3 * gaussianMass ς (SetLike.coe (idealLat 𝔞)) ≤ max (ς / normRoot 𝔞) t₀ ^ 2 ^ a)
include hq hω ht h0

include hk second in
/-- Step 2, `a ≤ ς₁ / t₀`: by the second bound, `T_𝔞 ≤ (3/2)^k Nm(𝔞)^(-d)`. -/
private theorem term_le_of_small (range : normRoot 𝔞 ≤ lamq d m q ω / ω / t₀) :
    term q d m (lamq d m q ω / ω) (lamq d m q ω) 𝔞 ≤ (3 / 2) ^ (d + m) * (absNorm 𝔞 : ℝ)⁻¹ ^ d := by
  have ω_pos : 0 < ω := by positivity
  have ς₂_pos := lamq_pos (d := d) (m := m) hq ω_pos
  have le₁ : t₀ ≤ lamq d m q ω / ω / normRoot 𝔞 := (le_div_comm₀ (by positivity) (by positivity)).1 range
  have le₂ : t₀ ≤ lamq d m q ω / normRoot 𝔞 := le₁.trans (by gcongr; exact div_le_self ς₂_pos.le hω)
  refine (term_le h0 (max_eq_left le₁ ▸ second _ (by positivity)) (max_eq_left le₂ ▸ second _ ς₂_pos)).trans_eq ?_
  have product : (normRoot 𝔞 / q) ^ m * (lamq d m q ω / ω / normRoot 𝔞) ^ d * (lamq d m q ω / normRoot 𝔞) ^ m =
      (normRoot 𝔞)⁻¹ ^ d := by
    rw [div_pow _ (normRoot 𝔞), div_pow _ (normRoot 𝔞), mul_assoc, div_mul_div_comm, (lamq_identities hk hq ω_pos).1,
      div_pow, inv_pow]
    field_simp
  rw [product, pow_right_comm, inv_pow (normRoot 𝔞), normRoot_pow]

include first in
/-- Step 2, `a ≥ t₀ ς₂`: by the first bound, `T_𝔞 ≤ (3/2)^k (a/q)^(mn) = (3/2)^k Nm(q 𝔞⁻¹)^(-m)`, where
`Nm(q 𝔞⁻¹) = qⁿ / Nm(𝔞)`. -/
private theorem term_le_of_large (range : t₀ * lamq d m q ω ≤ normRoot 𝔞) :
    term q d m (lamq d m q ω / ω) (lamq d m q ω) 𝔞 ≤ (3 / 2) ^ (d + m) * (absNorm 𝔞 / q ^ 2 ^ a : ℝ) ^ m := by
  have ς₂_pos := lamq_pos (d := d) (m := m) hq (one_pos.trans_le hω)
  have le₂ : t₀ * lamq d m q ω / normRoot 𝔞 ≤ 1 := (div_le_one (by positivity)).2 range
  have le₁ : t₀ * (lamq d m q ω / ω) / normRoot 𝔞 ≤ 1 := le₂.trans' (by gcongr; exact div_le_self ς₂_pos.le hω)
  refine (term_le h0 (max_eq_left le₁ ▸ first _ (by positivity)) (max_eq_left le₂ ▸ first _ ς₂_pos)).trans_eq ?_
  rw [one_pow, one_pow, mul_one, mul_one, pow_right_comm, div_pow (normRoot 𝔞), normRoot_pow]

include hk first second in
/-- Step 2, `ς₁ / t₀ < a < t₀ ς₂`: by the second bound for `ς₁` and the first for `ς₂`. -/
private theorem term_le_of_between (lower : lamq d m q ω / ω / t₀ < normRoot 𝔞)
    (upper : normRoot 𝔞 < t₀ * lamq d m q ω) : term q d m (lamq d m q ω / ω) (lamq d m q ω) 𝔞 ≤
      (3 / 2) ^ (d + m) * (t₀ ^ (d + m) * (q / ω) ^ (-((d * m : ℝ) / (d + m)))) ^ 2 ^ a := by
  have ω_pos : 0 < ω := by positivity
  have ς₂_pos := lamq_pos (d := d) (m := m) hq ω_pos
  have le₁ : lamq d m q ω / ω / normRoot 𝔞 ≤ t₀ := (div_le_comm₀ (by positivity) (by positivity)).1 lower.le
  have le₂ : 1 ≤ t₀ * lamq d m q ω / normRoot 𝔞 := (one_le_div (by positivity)).2 upper.le
  refine (term_le h0 (max_eq_right le₁ ▸ second _ (by positivity)) (max_eq_right le₂ ▸ first _ ς₂_pos)).trans_eq ?_
  rw [← (lamq_identities hk hq ω_pos).2]
  congr 2
  simp only [div_pow, mul_pow, pow_add]
  field_simp

end Ranges

theorem ne_bot_of_mem_idealDivisors (hq : q ≠ 0) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔞 ∈ idealDivisors (2 ^ a) q) :
    𝔞 ≠ ⊥ := by
  rintro rfl
  exact hq (by simpa using (mem_idealDivisors_iff_mem hq).1 h)

/-- Step 3, from the two bounds of Lemma 12.6 (a): the contributions of the three ranges. -/
public theorem sum_term_le (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {ω t₀ : ℝ} (hω : 1 ≤ ω) (ht : 1 ≤ t₀)
    (h : ∀ 𝔞 ∈ idealDivisors (2 ^ a) q, ∀ ς > 0,
      2 / 3 * gaussianMass ς (SetLike.coe (idealLat 𝔞)) ≤ max 1 (t₀ * ς / normRoot 𝔞) ^ 2 ^ a ∧
      2 / 3 * gaussianMass ς (SetLike.coe (idealLat 𝔞)) ≤ max (ς / normRoot 𝔞) t₀ ^ 2 ^ a)
    (hl : LargeModulus (2 ^ a) q d m ω t₀) :
    ∑ 𝔞 ∈ idealDivisors (2 ^ a) q, term q d m (lamq d m q ω / ω) (lamq d m q ω) 𝔞 ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) := by
  have hq0 : q ≠ 0 := by omega
  have hk : d + m ≠ 0 := by omega
  set D := idealDivisors (2 ^ a) q
  set T : Ideal (Negacyclic ℤ (2 ^ a)) → ℝ := term q d m (lamq d m q ω / ω) (lamq d m q ω)
  have ne {𝔞} (h𝔞 : 𝔞 ∈ D) := ne_bot_of_mem_idealDivisors hq0 h𝔞
  have norm_dvd {𝔞} (h𝔞 : 𝔞 ∈ D) : absNorm 𝔞 ∣ q ^ 2 ^ a :=
    absNorm_span_natCast_negacyclic (a := a) ▸ map_dvd absNorm ((mem_idealDivisors hq0).1 h𝔞)
  have part (p : Ideal (Negacyclic ℤ (2 ^ a)) → Prop) [DecidablePred p] {g : Ideal (Negacyclic ℤ (2 ^ a)) → ℝ}
      (pos : ∀ 𝔞, 0 ≤ g 𝔞)
      (le : ∀ 𝔞 ∈ D, p 𝔞 → T 𝔞 ≤ (3 / 2) ^ (d + m) * g 𝔞) : ∑ 𝔞 ∈ D with p 𝔞, T 𝔞 ≤ (3 / 2) ^ (d + m) * ∑ 𝔞 ∈ D, g 𝔞 :=
    calc _ ≤ ∑ 𝔞 ∈ D with p 𝔞, (3 / 2) ^ (d + m) * g 𝔞 :=
          sum_le_sum fun 𝔞 h𝔞 => le 𝔞 (mem_filter.1 h𝔞).1 (mem_filter.1 h𝔞).2
      _ ≤ ∑ 𝔞 ∈ D, (3 / 2) ^ (d + m) * g 𝔞 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => mul_nonneg (by positivity) (pos _)
      _ = _ := (mul_sum ..).symm
  have small : ∑ 𝔞 ∈ D with normRoot 𝔞 ≤ lamq d m q ω / ω / t₀, T 𝔞 ≤ (3 / 2) ^ (d + m) * (5 * log (2 * q)) := by
    refine (part _ (g := fun 𝔞 => (absNorm 𝔞 : ℝ)⁻¹) (fun _ => by positivity) fun 𝔞 h𝔞 range => ?_).trans
      (by gcongr; exact sum_inv_absNorm_le hq)
    refine (term_le_of_small hk hq0 hω ht (ne h𝔞) (fun ς hς => (h 𝔞 h𝔞 ς hς).2) range).trans ?_
    gcongr
    exact pow_le_of_le_one (by positivity) (Nat.cast_inv_le_one _) (by omega)
  have large : ∑ 𝔞 ∈ D with t₀ * lamq d m q ω ≤ normRoot 𝔞, T 𝔞 ≤ (3 / 2) ^ (d + m) * (5 * log (2 * q)) := by
    refine (part _ (g := fun 𝔞 => (absNorm 𝔞 / q ^ 2 ^ a : ℝ)) (fun _ => by positivity) fun 𝔞 h𝔞 range => ?_).trans
      (by gcongr; exact (sum_absNorm_div hq0).trans_le (sum_inv_absNorm_le hq))
    refine (term_le_of_large hq0 hω ht (ne h𝔞) (fun ς hς => (h 𝔞 h𝔞 ς hς).1) range).trans ?_
    gcongr
    exact pow_le_of_le_one (by positivity)
      (div_le_one_of_le₀ (mod_cast Nat.le_of_dvd (by positivity) (norm_dvd h𝔞)) (by positivity)) (by omega)
  have between : ∑ 𝔞 ∈ D with lamq d m q ω / ω / t₀ < normRoot 𝔞 ∧ normRoot 𝔞 < t₀ * lamq d m q ω, T 𝔞 ≤
      (3 / 2) ^ (d + m) * 1 := by
    have θ_pos := one_pos.trans_le (one_le_thetaQ (a := a) hq0)
    refine (part _ (g := fun _ => (thetaQ (2 ^ a) q)⁻¹ ^ 2 ^ a) (fun _ => by positivity) fun 𝔞 h𝔞 range => ?_).trans ?_
    · refine (term_le_of_between hk hq0 hω ht (ne h𝔞) (fun ς hς => (h 𝔞 h𝔞 ς hς).1) (fun ς hς => (h 𝔞 h𝔞 ς hς).2)
        range.1 range.2).trans ?_
      gcongr
      rwa [rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity), le_inv_mul_iff₀ θ_pos]
    · rw [sum_const, nsmul_eq_mul, inv_pow, thetaQ_pow]
      gcongr
      exact mul_inv_le_one
  have log_large : 1 / 2 ≤ log (2 * q) := by logs
  calc ∑ 𝔞 ∈ D, T 𝔞 ≤ ∑ 𝔞 ∈ D with normRoot 𝔞 ≤ lamq d m q ω / ω / t₀, T 𝔞 +
        ∑ 𝔞 ∈ D with t₀ * lamq d m q ω ≤ normRoot 𝔞, T 𝔞 +
        ∑ 𝔞 ∈ D with lamq d m q ω / ω / t₀ < normRoot 𝔞 ∧ normRoot 𝔞 < t₀ * lamq d m q ω, T 𝔞 := by
        simp only [sum_filter, ← sum_add_distrib, ← not_le, ← not_or]
        refine sum_le_sum fun 𝔞 _ => ?_
        have nonneg : 0 ≤ T 𝔞 := term_nonneg ..
        by_cases normRoot 𝔞 ≤ lamq d m q ω / ω / t₀ <;> by_cases t₀ * lamq d m q ω ≤ normRoot 𝔞 <;> simp [*]
    _ ≤ (3 / 2) ^ (d + m) * (10 * log (2 * q) + 1) := by linarith
    _ ≤ (3 / 2) ^ (d + m) * (12 * log (2 * q)) := by gcongr; linarith
    _ = _ := by ring

end

/-! `Λ_A^ω` is a module lattice with `nd = λ_q` (text after Definition 12.1); `nd(𝔞) = Nm(𝔞)^(1/n)`; Lemma 12.9. -/

section

open Euclid ProbabilityTheory Negacyclic

variable {a q d m : ℕ} {ω : ℝ}

/-- PAPER. After Definition 12.1: `Λ_A` has index `q^(mn)` in `R^k`. -/
public theorem index_qary {n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    (qary A).toAddSubgroup.index = q ^ (m * n) := by
  let f : (Fin d ⊕ Fin m → Negacyclic ℤ n) →+ Fin m → NegacyclicMod n q :=
    .mk' (fun z => reduceVectorHom q (z ∘ Sum.inr) - A.mulVec (reduceVectorHom q (z ∘ Sum.inl))) fun x y => by
      rw [Pi.add_comp, Pi.add_comp, map_add, map_add, Matrix.mulVec_add, add_sub_add_comm]
  have hk : (qary A).toAddSubgroup = f.ker := AddSubgroup.ext fun _ => sub_eq_zero.symm
  have hf : Function.Surjective f := fun u => by
    choose y hy using fun i => reduce_surjective (u i)
    refine ⟨Sum.elim 0 y, ?_⟩
    change reduceVectorHom q y - A.mulVec (reduceVectorHom q 0) = u
    rw [map_zero, Matrix.mulVec_zero, sub_zero]
    exact funext hy
  rw [hk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hf, AddSubgroup.card_top, Nat.card_fun,
    card_mod, Nat.card_fin, ← pow_mul, mul_comm]

/-- PAPER. After Definition 12.1: `Λ_A^ω` is a module lattice. -/
public theorem isModLat_latA (hq : q ≠ 0) (hω : ω ≠ 0) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) :
    IsModLat (2 ^ a) (d + m) (latA ω A) (zetaVec _ (2 ^ a)) := by
  simpa [latA] using isModLat_modLat (w := weight d m ω) (by rintro (i | i) <;> simp [weight, hω])
    (M := qary A) (by rw [index_qary]; positivity)

/-- `Λ_A^ω` has rational inner products, as `ω² ∈ ℚ` in Definition 12.1. -/
public theorem isRational_latA {n : ℕ} [NeZero n] (hω : IsScaling ω) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    IsRational (latA ω A) := by
  obtain ⟨r, hr⟩ := hω.sq_rat
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
  refine ⟨∑ p : (Fin d ⊕ Fin m) × Fin n, Sum.elim (fun _ => r) (fun _ => 1) p.1 *
    ((x p.1).coefficients p.2 * (y p.1).coefficients p.2), ?_⟩
  rw [PiLp.inner_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i | i, j⟩ - <;> simp [weight, ← hr] <;> ring

/-- PAPER. After Definition 12.1: `nd(Λ_A^ω) = λ_q`. -/
public theorem nd_latA (hk : d + m ≠ 0) (hq : q ≠ 0) (hω : 0 < ω)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) :
    normalizedDet (latA ω A) = lamq d m q ω := by
  have h := isModLat_latA hq hω.ne' A
  refine (pow_left_inj₀ h.isLat.nd_pos.le (lamq_pos hq hω).le (mul_ne_zero hk h.pos.ne')).1 ?_
  rw [pow_mul (lamq ..), lamq_pow hk hω.le, ← h.rk_eq, h.isLat.nd_pow, latA,
    covol_modLat (by rintro (i | i) <;> simp [weight, hω.ne']) (by rw [index_qary]; positivity), index_qary]
  simp [weight, abs_of_pos hω, mul_pow, ← pow_mul, mul_comm]

/-- PAPER. Definition 12.5: `Nm(𝔞)^(1/n) = nd(𝔞)`. -/
public theorem nd_idealLat {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔞 ≠ ⊥) :
    normalizedDet (idealLat 𝔞) = normRoot 𝔞 := by
  rw [normalizedDet, covol_idealLat h, (isModLat_idealLat h).rk_eq, one_mul, normRoot, Ideal.absNorm_apply]

/-- PAPER. Lemma 12.9: in a uniform element of `𝔞 / q R` the coefficients with `n/2 ≤ j` (`low = false`) are uniform and
independent, and so are those with `j < n/2` (`low = true`). -/
public theorem hasLaw_half [NeZero q] (_ha : 1 ≤ a) (hq : q.Prime) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))}
    (h𝔞 : Ideal.span {(q : Negacyclic ℤ (2 ^ a))} ≤ 𝔞) (hN : normalizedDet (idealLat 𝔞) ≤ √q) (low : Bool) :
    letI : MeasurableSpace (NegacyclicMod (2 ^ a) q) := ⊤
    HasLaw (fun (w : NegacyclicMod (2 ^ a) q) (j : {j : Fin (2 ^ a) // decide (2 * (j : ℕ) < 2 ^ a) = low}) =>
      w.coefficients j)
      (uniformOn Set.univ) (uniformOn (𝔞.map (Negacyclic.reduceCoefficients q) : Set (NegacyclicMod (2 ^ a) q))) := by
  have hq' := (Ideal.span_singleton_le_iff_mem _).1 h𝔞
  have h0 : 𝔞 ≠ ⊥ := fun e => by simp [e, hq.ne_zero] at hq'
  refine hasLaw_half_of_absNorm hq h𝔞 ?_ low
  rw [nd_idealLat h0] at hN
  have h := pow_le_pow_left₀ (normRoot_pos h0).le hN (2 ^ a * 2)
  rw [pow_mul, normRoot_pow, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact_mod_cast h

end

/-! ## Lemma 12.4, the condition (12.2), Lemma 12.6 (a), Proposition 12.7. -/

open Euclid Real MeasureTheory

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}

open Finset in
/-- Proof of Lemma 12.4: each value of `nd_j` occurs at least `n` times; so a factor that is at least `1` occurs `n`
times in the product of the factors that exceed `1`. -/
theorem pow_le_prod_max {n k j : ℕ} {ζ : F ≃ₗᵢ[ℝ] F} (h : IsModLat n k X ζ) (hj : j ∈ Icc 1 (latticeRank X)) {g : ℝ → ℝ}
    (hg : 1 ≤ g (successiveNormalizedDet X j)) :
    g (successiveNormalizedDet X j) ^ n ≤ ∏ i ∈ Icc 1 (latticeRank X), max 1 (g (successiveNormalizedDet X i)) := by
  have hn := Nat.le_of_dvd (card_pos.2 ⟨j, by simpa using hj⟩) (h.dvd_card_ndj_eq (successiveNormalizedDet X j))
  refine (pow_le_pow_right₀ hg hn).trans (le_trans ?_
    (prod_le_prod_of_subset_of_one_le₀ (filter_subset (successiveNormalizedDet X · = successiveNormalizedDet X j) _)
      (fun _ _ => by positivity)
      fun _ _ _ => le_max_left ..))
  exact (prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2, max_eq_right hg]).ge

/-- PAPER. Lemma 12.4. -/
public theorem le_rhoSet_nd {n k : ℕ} {ζ : F ≃ₗᵢ[ℝ] F} (h : IsModLat n k X ζ) (hk : k ≠ 0) :
    max ((normalizedDet X / successiveNormalizedDet X 1) ^ n)
      ((successiveNormalizedDet X (k * n) / normalizedDet X) ^ n) ≤
      gaussianMass (normalizedDet X) (X : Set F) := by
  have hl := h.isLat.nd_pos
  have hp := ndj_pos X
  have hr : 1 ≤ latticeRank X := h.rk_eq ▸ Nat.mul_pos (Nat.pos_of_ne_zero hk) h.pos
  have h0 : X ≠ ⊥ := h.isLat.rk_eq_zero_iff.not.1 (by omega)
  have first : successiveNormalizedDet X 1 ≤ normalizedDet X :=
    (ENNReal.ofReal_le_ofReal_iff hl.le).1 ((h.isLat.ndj_one h0).trans_le (ndMin_le_nd h0))
  have last : normalizedDet X ≤ successiveNormalizedDet X (latticeRank X) :=
    (h.isLat.nd_le_ndMax h0).trans_eq (h.isLat.ndj_last h0).symm
  refine le_trans (max_le (pow_le_prod_max h (by simpa) (g := (normalizedDet X / ·)) ((one_le_div (hp _)).2 first))
    (h.rk_eq ▸
    (pow_le_prod_max h (by simpa) (g := (· / normalizedDet X)) ((one_le_div hl).2 last)).trans_eq ?_))
    (prod_max_le_rhoSet h.isLat hl)
  have prod_eq_one : ∏ j ∈ Finset.Icc 1 (latticeRank X), normalizedDet X / successiveNormalizedDet X j = 1 := by
    simp [prod_ndj h.isLat, h.isLat.nd_pow, h.isLat.covol_pos.ne']
  rw [← mul_one (∏ j ∈ _, max 1 (_ / normalizedDet X)), ← congrArg (_ * ·) prod_eq_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [max_mul_of_nonneg _ _ (div_pos hl (hp j)).le, div_mul_div_cancel₀ hl.ne', div_self (hp j).ne', one_mul, max_comm]

variable {a q d m : ℕ}

/-- PAPER. After Definition 12.5: `𝔞` and `𝔞*` have rank one; so they are semistable, with normalized determinants `a`
and `1/a`. -/
public theorem ideal_and_dual {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔞 ≠ ⊥) :
    (latticeRank (idealLat 𝔞) = 2 ^ a ∧ Semistable (idealLat 𝔞) ∧ normalizedDet (idealLat 𝔞) = normRoot 𝔞) ∧
      latticeRank (dual (idealLat 𝔞)) = 2 ^ a ∧ Semistable (dual (idealLat 𝔞)) ∧ normalizedDet (dual (idealLat 𝔞)) =
        1 / normRoot 𝔞 :=
  have rank_one := isModLat_idealLat h
  ⟨⟨rank_one.rk_eq.trans (one_mul _), rank_one.semistable, nd_idealLat h⟩, rank_one.dual.rk_eq.trans (one_mul _),
    rank_one.dual.semistable, nd_idealLat h ▸ rank_one.isLat.nd_dual⟩

/-- PAPER. (12.2) holds for `t₀ = 10 (log n + 2)`, by (Reverse Minkowski). -/
public theorem isT0_tZero (hq : q ≠ 0) : IsT0 a q (tZero (2 ^ a)) := by
  have mass {X : Submodule ℤ (EuclideanSpace ℝ (Fin (2 ^ a)))} (h : IsDiscreteLattice X) (rank : latticeRank X = 2 ^ a)
      (semistable : Semistable X) : gaussianMass (normalizedDet X / tZero (2 ^ a)) (SetLike.coe X) ≤ 3 / 2 := by
    simpa only [rank, tZero] using RS24.reverse_minkowski h semistable.1 h.nd_pos semistable.ndMin_eq.ge
  refine ⟨by unfold tZero; linarith [log_natCast_nonneg (2 ^ a)], fun 𝔞 h𝔞 => ?_, fun 𝔞 h𝔞 => ?_⟩ <;>
    obtain ⟨⟨rank, semistable, nd_eq⟩, rank', semistable', nd_eq'⟩ := ideal_and_dual (ne_bot_of_mem_idealDivisors hq h𝔞)
  · exact nd_eq ▸ mass (isLat_idealLat 𝔞) rank semistable
  · rw [← div_div, ← nd_eq']
    exact mass (isLat_idealLat 𝔞).isLat_dual rank' semistable'

/-- If `ρ_s(X) ≤ 3/2`, then `(2/3) ρ_ς(X) ≤ max {1, ς/s}^(rk X)`. -/
theorem gaussianMass_le_max (h : IsDiscreteLattice X) {s ς : ℝ} (hs : 0 < s) (hς : 0 < ς)
    (h3 : gaussianMass s (X : Set F) ≤ 3 / 2) :
    2 / 3 * gaussianMass ς (X : Set F) ≤ max 1 (ς / s) ^ latticeRank X := by
  rcases le_total ς s with hle | hle
  · rw [max_eq_left ((div_le_one hs).2 hle), one_pow]
    linarith [gaussianMass_mono_width h hς hle]
  · have := (rhoSet_mul_le h hs ((one_le_div hs).2 hle)).2
    rw [div_mul_cancel₀ _ hs.ne'] at this
    rw [max_eq_right ((one_le_div hs).2 hle)]
    nlinarith [pow_pos (div_pos hς hs) (latticeRank X)]

/-- PAPER. Lemma 12.6 (a). -/
public theorem IsT0.rhoSet_le {t₀ : ℝ} (h : IsT0 a q t₀) (hq : q ≠ 0) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))}
    (h𝔞 : 𝔞 ∈ idealDivisors (2 ^ a) q) {ς : ℝ} (hς : 0 < ς) :
    2 / 3 * gaussianMass ς (SetLike.coe (idealLat 𝔞)) ≤ max 1 (t₀ * ς / normRoot 𝔞) ^ 2 ^ a ∧
      2 / 3 * gaussianMass ς (SetLike.coe (idealLat 𝔞)) ≤ max (ς / normRoot 𝔞) t₀ ^ 2 ^ a := by
  have h0 := ne_bot_of_mem_idealDivisors hq h𝔞
  have ht := h.one_le.trans_lt' one_pos
  have hL := isLat_idealLat 𝔞
  have hr : latticeRank (idealLat 𝔞) = 2 ^ a := (isModLat_idealLat h0).rk_eq.trans (one_mul _)
  have first := gaussianMass_le_max hL (by positivity) hς (h.ideal 𝔞 h𝔞)
  have dual_le := gaussianMass_le_max hL.isLat_dual (by positivity) (inv_pos.2 hς) (h.dual 𝔞 h𝔞)
  rw [hr, div_div_eq_mul_div, mul_comm ς] at first
  refine ⟨first, ?_⟩
  rw [gaussianMass_eq_dual hL hς, hr, covol_idealLat h0, ← normRoot_pow, ← div_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left dual_le (by positivity)).trans_eq ?_
  rw [hL.rk_dual, hr, ← mul_pow, mul_max_of_nonneg _ _ (by positivity), mul_one]
  congr 2
  field_simp

/-- Proof of Proposition 12.7, first sentence: by Lemma 12.4 the inequalities hold if `ρ_λ(X) < e^(η n)`. -/
private theorem ndj_bounds {n k : ℕ} {ζ : F ≃ₗᵢ[ℝ] F} (h : IsModLat n k X ζ) (hk : k ≠ 0) {η : ℝ}
    (mass : gaussianMass (normalizedDet X) (X : Set F) < exp (η * n)) :
    exp (-η) * normalizedDet X < successiveNormalizedDet X 1 ∧
      successiveNormalizedDet X 1 ≤ successiveNormalizedDet X (k * n) ∧
      successiveNormalizedDet X (k * n) < exp η * normalizedDet X := by
  have powers := (le_rhoSet_nd h hk).trans_lt mass
  rw [mul_comm η, exp_nat_mul, max_lt_iff] at powers
  have first : normalizedDet X / successiveNormalizedDet X 1 < exp η := lt_of_pow_lt_pow_left₀ _ (exp_pos _).le powers.1
  have last : successiveNormalizedDet X (k * n) / normalizedDet X < exp η :=
      lt_of_pow_lt_pow_left₀ _ (exp_pos _).le powers.2
  refine ⟨?_, ndj_mono h.isLat le_rfl (Nat.mul_pos (by omega) h.pos) h.rk_eq.ge, (div_lt_iff₀ h.isLat.nd_pos).1 last⟩
  rw [exp_neg, inv_mul_lt_iff₀ (exp_pos _)]
  exact (div_lt_iff₀ (ndj_pos ..)).1 first

/-- Proof of Proposition 12.7: Markov's inequality. -/
public theorem almost [NeZero q] (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {ω t₀ η : ℝ} (hω : 1 ≤ ω) (ht : IsT0 a q t₀)
    (hl : LargeModulus (2 ^ a) q d m ω t₀) (_hη : 0 < η) :
    (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A | ¬(IsDiscreteLattice (latA ω A) ∧
      exp (-η) * lamq d m q ω < successiveNormalizedDet (latA ω A) 1 ∧
        successiveNormalizedDet (latA ω A) 1 ≤ successiveNormalizedDet (latA ω A) ((d + m) * 2 ^ a) ∧
        successiveNormalizedDet (latA ω A) ((d + m) * 2 ^ a) < exp η * lamq d m q ω)} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-η * (2 ^ a : ℕ)) := by
  have hω0 : 0 < ω := one_pos.trans_le hω
  have hq0 := NeZero.ne q
  have expectation :
      ∫ A, gaussianMass (lamq d m q ω) (SetLike.coe (latA ω A))
        ∂unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) :=
    (integral_gaussianMass_le hω0 (lamq_pos hq0 hω0)).trans
      (sum_term_le hd hm hq hω ht.one_le (fun _ h𝔞 _ => ht.rhoSet_le hq0 h𝔞) hl)
  have markov := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => gaussianMass_nonneg ..) .of_finite
    (exp (η * (2 ^ a : ℕ)))).trans expectation
  rw [neg_mul, exp_neg (η * _), ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun A hA => ?_) (exp_pos _).le) markov
  refine Set.mem_ofPred_eq ▸ le_of_not_gt fun mass => hA ?_
  have module := isModLat_latA hq0 hω0.ne' A
  rw [← nd_latA (by omega) hq0 hω0 A] at mass ⊢
  exact ⟨module.isLat, ndj_bounds module (by omega) mass⟩

end QL.MLWE

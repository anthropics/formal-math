/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Trace.Remarks
public import QL.P01.Main.ThmB
import QL.Quantum.Long.Closings.Given
import QL.P01.Claims.Numbers.Radii
import QL.Lattice.Ideal.Gauss
import QL.Machine.Runs.Halting
import QL.P01.Decode.Lattice.VJ
import QL.P01.Ideal.Vectors
public import QL.P01.Part1.Intro.Programs
public import QLStatement.P01.Side.Ideals
import QL.Num.Logs.Basic
import QL.Algebra.Negacyclic.PowerOfTwo
import QL.Lattice.Filtration.NdMax
import QL.NumberField.Real.Span

/-! # Ideals as Euclidean lattices: Remark 26.4, Section 26.3, the text after Proposition 30.6; repeated samples -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal Euclid Real Alg Filter Topology
open scoped InnerProductSpace Pointwise

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {r C : ℝ}

/-! ## Approximation factors, normalized determinants and widths -/

private theorem sqrt_bigZ_le (hk : conjugationCount K = 1) : √(conjugationTerm K) ≤ 2 * √(log (2 * finrank ℚ K)) := by
  logs [bigZ_le_of_unique hk]

/-- PAPER. Overview (two algorithms for ideals), on Theorem 26.3: the root discriminant of `ℚ[x]/(xⁿ + 1)`, `n = 2^a`,
is `n`. -/
theorem rootDiscr_eq_finrank {K : Type} [Field K] [NumberField K]
    {a : ℕ} {ζ : K} (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) :
    rootDiscr K = finrank ℚ K := by
  obtain ⟨-, -, discr_eq, -⟩ := power_of_two hζ hn
  rw [discr_eq, hn, Nat.cast_pow, Nat.cast_ofNat]

section
variable {y : Fin (finrank ℚ K) → K}

private theorem IsShortSet.approx (h : IsShortSet C I y) (hC : 0 ≤ C) (hI : I ≠ 0) {γ : ℝ}
    (hγ : C * finrank ℚ K * √(conjugationTerm K) * rootDiscr K ≤ γ) : IsApproxSivp γ I y := by
  have min_nonneg : 0 ≤ firstMinimum I := sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; exact sqrt_nonneg _)
  refine ⟨h.indep, h.mem, fun i j h1 hj => ((h.short i).trans h.le).trans ?_⟩
  exact mul_le_mul hγ (firstMinimum_le_lam hI h1 hj) min_nonneg (le_trans (by positivity) hγ)

/-- PAPER. Remark 26.4, part (a). -/
theorem IsShortSet.approximates {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {y : Fin (finrank ℚ K) → K} (h : IsShortSet C I y) (hC : 0 ≤ C) (hI : I ≠ 0) :
    IsApproxSivp (C * finrank ℚ K * √(conjugationTerm K) * rootDiscr K) I y := h.approx hC hI le_rfl

/-- PAPER. The abstract: the factor is `n^O(1)` times the root discriminant, as `k ≤ n`. -/
theorem IsShortSet.approximates_pow {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {y : Fin (finrank ℚ K) → K} [GaloisOverReal K] (h : IsShortSet C I y) (hC : 0 ≤ C) (hI : I ≠ 0) :
    IsApproxSivp (2 * C * (finrank ℚ K : ℝ) ^ 2 * rootDiscr K) I y := by
  have root_le : √(conjugationTerm K) ≤ 2 * finrank ℚ K := by
    logs [finrank_pos (R := ℚ) (M := K), conjCount_le (K := K), conjugationTerm]
  refine h.approx hC hI ?_
  grw [root_le]
  exact le_of_eq (by ring)

/-- PAPER. Remark 26.4 (b), the approximation factor, with `2C` for the printed `C`. -/
theorem IsShortSet.approximates_of_unique {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {y : Fin (finrank ℚ K) → K} (h : IsShortSet C I y) (hC : 0 ≤ C) (hI : I ≠ 0) (hk : conjugationCount K = 1) :
    IsApproxSivp (2 * C * finrank ℚ K * √(log (2 * finrank ℚ K)) * rootDiscr K) I y := by
  refine h.approx hC hI ?_
  grw [sqrt_bigZ_le hk]
  exact le_of_eq (by ring)

/-- PAPER. Remark 26.4 (c), the approximation factor, with `2C` for the printed `C`. -/
theorem IsShortSet.approximates_of_isGalois {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {y : Fin (finrank ℚ K) → K} [IsGalois ℚ K] (h : IsShortSet C I y) (hC : 0 ≤ C) (hI : I ≠ 0)
    (hK : finrank ℚ K ≠ 1) :
    IsApproxSivp (2 * C * (finrank ℚ K : ℝ) ^ (3 / 2 : ℝ) * rootDiscr K) I y := by
  have hn : (0 : ℝ) < finrank ℚ K := degree_pos
  have root_le : √(conjugationTerm K) ≤ 2 * √(finrank ℚ K) := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hn.le]
    linarith [(conj_of_isGalois hK).2.2.1]
  refine h.approx hC hI ?_
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hn, rpow_one, ← sqrt_eq_rpow]
  grw [root_le]
  exact le_of_eq (by ring)

/-- PAPER. Remark 26.4 (d), the approximation factor, with `2C` for the printed `C`. -/
theorem IsShortSet.approximates_of_two {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {y : Fin (finrank ℚ K) → K} (h : IsShortSet C I y) (hC : 0 ≤ C) (hI : I ≠ 0) {a : ℕ} {ζ : K}
    (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) :
    IsApproxSivp (2 * C * (finrank ℚ K : ℝ) ^ 2 * √(log (2 * finrank ℚ K))) I y := by
  obtain ⟨-, hk, -⟩ := power_of_two hζ hn
  convert h.approximates_of_unique hC hI hk using 1
  rw [rootDiscr_eq_finrank hζ hn]
  ring

/-- PAPER. Section 26.3, the Hermite factor of the vectors in Theorem 26.3(b). -/
theorem IsShortSet.hermite {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {y : Fin (finrank ℚ K) → K} (h : IsShortSet C I y) (hI : I ≠ 0) (i) : canonicalNorm (y i) / normalizedDet (lat I) ≤
    C * (finrank ℚ K : ℝ) ^ (3 / 2 : ℝ) * √(conjugationTerm K) * √(rootDiscr K) := by
  have hN : (0 : ℝ) < absNorm I := absNorm_pos hI
  have hd : 0 < rootDiscr K := rootDiscr_pos K
  rw [nd_lat hI, div_le_iff₀ (by positivity)]
  refine (h.short i).trans_eq ?_
  conv_lhs => rw [← mul_self_sqrt hd.le]
  ring

end

/-- The abstract, from Theorem 26.3 (b) or Theorem 38.5: `k ≤ n`. -/
theorem ShortInIdeals.approximates {P} {N : ℕ → ℕ → ℝ} (hC : 0 ≤ C) (hN : ∀ n β, 0 ≤ N n β)
    (h : ShortInIdeals (fun _ _ _ => True) P C (fun n k β => k ^ logb 2 n * N n β) fun n _ β => N n β) :
    ApproximatesInIdeals P C N := fun K _ _ _ k o c x B I gives basis => by
  have count_le : k ≤ finrank ℚ K := ((Nat.card_fin k).symm.trans (Nat.card_congr c)).trans_le conjCount_le
  refine (h K trivial k o c x B I gives basis).mono (fun β _ _ => ?_) (fun _ _ _ => le_rfl)
    fun _ short => short.approximates_pow hC basis.ne
  have steps_nonneg : 0 ≤ N (finrank ℚ K) β := hN ..
  have logb_nonneg : 0 ≤ logb 2 (finrank ℚ K) := logb_nonneg one_lt_two (Nat.one_le_cast.2 finrank_pos)
  beta_reduce
  gcongr

/-- PAPER. Section 26.3, the bound `C n Z^(1/2) rd` is at least `C n rd`; `F` is `K` or a subfield. -/
theorem mul_rootDiscr_le_factor {K : Type} [Field K] [NumberField K] {C : ℝ}
    [GaloisOverReal K] (F : Type) [Field F] [NumberField F] (hC : 0 ≤ C) :
    C * finrank ℚ K * rootDiscr F ≤ C * finrank ℚ K * √(conjugationTerm K) * rootDiscr F := by
  have one_le : 1 ≤ √(conjugationTerm K) := by
    logs [finrank_pos (R := ℚ) (M := K), one_le_conjCount (K := K), conjugationTerm]
  grw [← one_le, mul_one]

/-- PAPER. Section 26.3, and the Overview (limitations): the approximation factor is bounded by a polynomial in `n` only
if the root discriminant is. -/
theorem rootDiscr_le_of_factor_le {K : Type} [Field K] [NumberField K] {C : ℝ}
    [GaloisOverReal K] (F : Type) [Field F] [NumberField F] (hC : 0 < C) {p : ℝ}
    (h : C * finrank ℚ K * √(conjugationTerm K) * rootDiscr F ≤ p) : rootDiscr F ≤ p / C := by
  have degree : (1 : ℝ) ≤ finrank ℚ K := mod_cast finrank_pos
  grw [le_div_iff₀' hC, ← h, ← mul_rootDiscr_le_factor F hC.le, ← degree, mul_one]

/-- PAPER. Section 26.3, the approximation factor is at most `2^(a n log log n / log² n)` only if
`lg rd ≤ a n log log n / log² n`; here `C ≥ 1`. -/
theorem logb_rootDiscr_le {K : Type} [Field K] [NumberField K] {C : ℝ}
    [GaloisOverReal K] (hC : 1 ≤ C) {a : ℝ} : let n : ℝ := finrank ℚ K
    C * n * √(conjugationTerm K) * rootDiscr K ≤ 2 ^ (a * (n * log (log n) / log n ^ 2)) →
      logb 2 (rootDiscr K) ≤ a * (n * log (log n) / log n ^ 2) := fun h =>
  (logb_le_iff_le_rpow one_lt_two (rootDiscr_pos K)).2
    ((rootDiscr_le_of_factor_le K (one_pos.trans_le hC) h).trans (div_le_self (by positivity) hC))

/-! ## The scaled canonical embedding; cyclotomic fields -/

/-- Multiplication by an element all of whose conjugates have absolute value `1`. -/
@[expose] noncomputable def mulIso (ζ : K) (h : ∀ σ : K →+* ℂ, ‖σ ζ‖ = 1) : RealAlgebra K ≃ₗᵢ[ℝ] RealAlgebra K :=
  LinearIsometry.toLinearIsometryEquiv ⟨.mulLeft ℝ (ι₀ ζ), fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), RealAlgebra.norm_sq_eq_sum_ev, RealAlgebra.norm_sq_eq_sum_ev];
      simp [h]⟩ rfl

/-- `r` times the canonical embedding. -/
@[expose] noncomputable def embE (r : ℝ) : K →ₗ[ℤ] RealAlgebra K :=
  (r • LinearMap.id : RealAlgebra K →ₗ[ℝ] RealAlgebra K).restrictScalars ℤ ∘ₗ
    (algebraMap K (RealAlgebra K)).toIntAlgHom.toLinearMap

theorem embE_apply (x : K) : embE r x = r • ι₀ x := rfl

/-- The fractional ideal `I` as a Euclidean lattice, with `r` times the canonical norm. -/
@[expose] noncomputable def canonLat (r : ℝ) (I : FractionalIdealOf K) : Submodule ℤ (RealAlgebra K) :=
  (grp I).map (embE r)

theorem norm_embE (hr : 0 ≤ r) (x : K) : ‖embE r x‖ = r * canonicalNorm x := by
  rw [embE_apply, norm_smul, norm_emb, norm_of_nonneg hr]

/-- The lattice has rank `n`, and `nd` is multiplied by `r`. -/
theorem canonLat_spec (hr : 0 < r) (hI : I ≠ 0) :
    IsDiscreteLattice (canonLat r I) ∧ latticeRank (canonLat r I) = finrank ℚ K ∧
      normalizedDet (canonLat r I) = r * normalizedDet (lat I) := by
  have scaled : canonLat r I = r • lat I := Submodule.map_comp ..
  have ne : lat I ≠ ⊥ := (isLat_lat I).rk_eq_zero_iff.not.1 (rk_lat hI ▸ finrank_pos.ne')
  exact scaled ▸ ⟨(isLat_lat I).smul r, ((isLat_lat I).rk_smul hr.ne').trans (rk_lat hI), (isLat_lat I).nd_smul ne hr⟩

theorem inner_embE_of_unique [GaloisOverReal K] (hk : conjugationCount K = 1) (x y : K) :
    ⟪embE r x, embE r y⟫_ℝ = r ^ 2 * traceForm 1 x y := by
  obtain ⟨_, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 hk
  simp [embE_apply, inner_smul_left, inner_smul_right, inner_emb_of_unique hk c, traceForm,
    Fintype.sum_subsingleton _ c, sq, mul_assoc]

/-- Remark 26.4(d), second sentence, and the text after Proposition 30.6: for `K = ℚ[x]/(xⁿ + 1)`, with `n^(-1/2)` times
the canonical norm, `I` is a semistable module lattice of rank one with `nd_max(I) = nd(I) = Nm(I)^(1/n)`; and
`Z = 1 + log 2n`. -/
theorem canonLat_of_two {a : ℕ} {ζ : K} (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) (hI : I ≠ 0) :
    ∃ h : ∀ σ : K →+* ℂ, ‖σ ζ‖ = 1, let Λ := canonLat (√(finrank ℚ K))⁻¹ I
      (∀ r x, mulIso ζ h (embE r x) = embE r (ζ * x)) ∧ IsModLat (finrank ℚ K) 1 Λ (mulIso ζ h) ∧ IsRational Λ ∧
      Semistable Λ ∧ determinantSmoothing Λ = normalizedDet Λ ∧
        normalizedDet Λ = (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ) ∧ conjugationTerm K = 1 + log (2 * finrank ℚ K) := by
  obtain ⟨hR, hk, -⟩ := power_of_two hζ hn
  have h (σ : K →+* ℂ) : ‖σ ζ‖ = 1 := by
    have power : ‖σ ζ‖ ^ 2 ^ a = 1 := by simpa using congrArg (fun x => ‖σ x‖) hζ
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 power
  have hr : 0 < (√(finrank ℚ K))⁻¹ := by positivity
  have acts (r x) : mulIso ζ h (embE r x) = embE r (ζ * x) := by simp [mulIso, embE_apply]
  have acts_pow (r x) (m : ℕ) : (mulIso ζ h ^ m) (embE r x) = embE r (ζ ^ m * x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [add_comm, pow_add_apply, ih, pow_one, acts, pow_add, pow_one, mul_assoc]
  have integral : IsIntegral ℤ ζ := .of_pow (n := 2 ^ a) (by positivity) (hζ ▸ isIntegral_one.neg)
  obtain ⟨isLat, rank, nd_eq⟩ := canonLat_spec hr hI
  have power : ∀ x ∈ canonLat (√(finrank ℚ K))⁻¹ I, (mulIso ζ h ^ finrank ℚ K) x = -x := by
    rintro _ ⟨x, -, rfl⟩
    rw [acts_pow, hn, hζ, neg_one_mul, map_neg]
  have isModLat : IsModLat (finrank ℚ K) 1 (canonLat (√(finrank ℚ K))⁻¹ I) (mulIso ζ h) := by
    refine ⟨⟨a, hn⟩, isLat, by simp [rank], act_eq_of_pow finrank_pos ?_ power, power⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.smul_mem (I : Submodule (𝓞 K) K) ⟨ζ, integral⟩ hx, (acts _ x).symm⟩
  refine ⟨h, acts, isModLat, ?_, isModLat.semistable, isModLat.semistable.ndMax_eq isLat, ?_,
    by rw [conjugationTerm, hk, Nat.cast_one]⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    exact ⟨(finrank ℚ K : ℚ)⁻¹ * traceForm 1 x y, by simp [inner_embE_of_unique hk]⟩
  · calc normalizedDet (canonLat (√(finrank ℚ K))⁻¹ I)
        = (√(finrank ℚ K))⁻¹ * (√(rootDiscr K) * (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)) := by rw [nd_eq, nd_lat hI]
      _ = _ := by rw [rootDiscr_eq_finrank hζ hn, inv_mul_cancel_left₀ (by positivity)]

/-- PAPER. Section 30.3, the condition on the width in Proposition 30.6 for `K = ℚ[x]/(xⁿ + 1)`. -/
theorem wideEnough_iff_of_two {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {a : ℕ} {ζ : K} (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) (ε sSq : ℚ) :
    WideEnough C I ε sSq ↔ C * (finrank ℚ K : ℝ) ^ 3 * (1 + log (2 * finrank ℚ K)) * (finrank ℚ K + log (1 / ε)) *
      (absNorm I : ℝ) ^ (2 / finrank ℚ K : ℝ) ≤ sSq := by
  obtain ⟨-, hk, -⟩ := power_of_two hζ hn
  rw [WideEnough, conjugationTerm, hk, rootDiscr_eq_finrank hζ hn, Nat.cast_one]
  ring_nf

/-- PAPER. Section 26.3, the root discriminant of `ℚ(ζ_f)`. -/
theorem rootDiscr_cyclotomic {K : Type} [Field K] [NumberField K] (f : ℕ) [NeZero f] [IsCyclotomicExtension {f} ℚ K] :
    rootDiscr K = f * ∏ p ∈ f.primeFactors, (p : ℝ) ^ (-1 / (p - 1) : ℝ) ∧ rootDiscr K ≤ f.totient ∧
      f.totient = finrank ℚ K := by
  have hf := NeZero.pos f
  have hφ := Nat.totient_pos.2 hf
  have degree : finrank ℚ K = f.totient := IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hf)
  have hp {p} (h : p ∈ f.primeFactors) : (2 : ℝ) ≤ p := mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have formula : rootDiscr K = f * ∏ p ∈ f.primeFactors, (p : ℝ) ^ (-1 / (p - 1) : ℝ) := by
    rw [rootDiscr_def, ← Nat.cast_natAbs, IsCyclotomicExtension.Rat.natAbs_discr f K, degree,
      Nat.cast_div_charZero (Nat.prod_primeFactors_pow_totient_ediv_dvd hf), ← pow_rpow_inv_natCast
        (x := f * ∏ p ∈ f.primeFactors, (p : ℝ) ^ (-1 / (p - 1) : ℝ)) (by positivity) hφ.ne']
    congr 1
    push_cast
    rw [mul_pow, ← Finset.prod_pow, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun p h => ?_)
    have hq := Nat.prime_of_mem_primeFactors h
    have hd : p - 1 ∣ f.totient := Nat.totient_prime hq ▸ Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h)
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_neg (by positivity),
      Nat.cast_div_charZero hd, Nat.cast_pred hq.pos]
    congr 1
    ring
  refine ⟨formula, ?_, degree.symm⟩
  have euler : (f.totient : ℝ) = f * ∏ p ∈ f.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors f)
  rw [formula, euler]
  gcongr with p h
  obtain rfl | three := (Nat.prime_of_mem_primeFactors h).two_le.eq_or_lt
  · norm_num
  have large : (2 : ℝ) < p := mod_cast three
  have pred_pos : (0 : ℝ) < p - 1 := by linarith
  have tangent : log (p / (p - 1)) ≤ 1 / (p - 1) :=
    (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
  calc _ ≤ exp (-(1 / (p - 1))) := by logs [1 ≤ log p]
    _ ≤ (p / (p - 1) : ℝ)⁻¹ := by logs [tangent]
    _ = _ := by field_simp

/-! ## Theorem B on the ideals of `ℚ[x]/(xⁿ + 1)` -/

/-- PAPER. `WideEnough` is the condition on the width in Proposition 30.6. -/
theorem wideEnough_iff {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {ε sSq : ℚ} {s : ℝ} (hs : 0 ≤ s) (e : s ^ 2 = sSq) :
    WideEnough C I ε sSq ↔ idealWidth C I ε ≤ s := by
  rw [idealWidth, sqrt_le_left hs, e, WideEnough]

/-- PAPER. Section 30.3, `ς_ε(n)` is of order `(n + log(1/ε))^(1/2)`. -/
theorem minWidth_order {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (n : ℕ) :
    √(n + log (1 / ε)) / 3 ≤ minWidth ε n ∧ minWidth ε n ≤ 5 * √(n + log (1 / ε)) := by
  have hL : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  constructor
  · have log_le : √(log (1 / ε)) ≤ √(14 * log (2 / ε)) := sqrt_le_sqrt (by logs [h0, h1])
    have split : √(n + log (1 / ε)) ≤ √n + √(log (1 / ε)) := Crypto.sqrt_add_le ..
    have root_le : √(2 * π) ≤ 3 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_four]⟩
    unfold minWidth
    gcongr
    linarith
  · refine (Text.minWidth_le h0 h1 n).trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (√n - √(log (1 / ε))), sq_sqrt hn, sq_sqrt hL, sq_sqrt (add_nonneg hn hL)]

/-- PAPER. Section 30.3, for `K = ℚ[x]/(xⁿ + 1)` the lower bound of Proposition 30.6 is of order
`n^(3/2) (log 2n)^(1/2) (n + log(1/ε))^(1/2) Nm(I)^(1/n)`. -/
theorem idealWidth_order {K : Type} [Field K] [NumberField K] {C : ℝ} {a : ℕ} {ζ : K}
    (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) (hC : 0 ≤ C) (I : FractionalIdealOf K) (ε : ℝ) :
    let t := (finrank ℚ K : ℝ) ^ (3 / 2 : ℝ) * √(log (2 * finrank ℚ K)) * √(finrank ℚ K + log (1 / ε)) *
      (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)
    √C * t ≤ idealWidth C I ε ∧ idealWidth C I ε ≤ 2 * √C * t := by
  obtain ⟨-, hk, -⟩ := power_of_two hζ hn
  have h0 : (0 : ℝ) < finrank ℚ K := degree_pos
  have hN : (0 : ℝ) ≤ absNorm I := mod_cast absNorm_nonneg I
  have log_le : log (2 * finrank ℚ K) ≤ conjugationTerm K := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have split :
      idealWidth C I ε = √C * ((finrank ℚ K : ℝ) ^ (3 / 2 : ℝ) * √(conjugationTerm K) * √(finrank ℚ K + log (1 / ε)) *
      (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)) := by
    rw [idealWidth, rootDiscr_eq_finrank hζ hn, sqrt_mul' _ (by positivity), sqrt_mul' _ (by positivity),
      sqrt_mul (mul_nonneg (by positivity) bigZ_nonneg), sqrt_mul (by positivity), sqrt_mul hC, sqrt_sq h0.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add h0, rpow_one, ← sqrt_eq_rpow, sqrt_eq_rpow (_ ^ _),
      ← rpow_mul hN, show (2 / finrank ℚ K * (1 / 2) : ℝ) = 1 / finrank ℚ K by ring]
    ring
  rw [split]
  refine ⟨by gcongr, ?_⟩
  grw [sqrt_bigZ_le hk]
  exact le_of_eq (by ring)

/-- PAPER. Remark 26.4 (d), last sentence, and Section 30.3: the lower bound for the width in Theorem B (d) is smaller
than that in Proposition 30.6 by a factor of order `n (log 2n)^(1/2)`. -/
theorem idealWidth_div_moduleWidth {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {a : ℕ} {ζ : K} (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a) (hC : 0 ≤ C) (hI : I ≠ 0) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    √C / 5 * (finrank ℚ K * √(log (2 * finrank ℚ K))) ≤ idealWidth C I ε / moduleWidth I ε ∧
      idealWidth C I ε / moduleWidth I ε ≤ 6 * √C * (finrank ℚ K * √(log (2 * finrank ℚ K))) := by
  have norm_pos : (0 : ℝ) < absNorm I := absNorm_pos hI
  have log_nonneg : 0 ≤ log (1 / ε) := by logs [h0, h1]
  obtain ⟨ideal_ge, ideal_le⟩ := idealWidth_order hζ hn hC I ε
  obtain ⟨min_ge, min_le⟩ := minWidth_order h0 h1 (finrank ℚ K)
  exact ⟨by logs [moduleWidth, ideal_ge, min_le], by logs [moduleWidth, ideal_le, min_ge]⟩

/-- A module lattice `Λ` of ring degree `n` and rank `k`, given by `q` in the basis `b`. -/
structure _root_.QL.Given.Presents {r : ℕ} (q : Given r) (n k : ℕ) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : Fin r → F) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) : Prop where
  realizes : q.Realizes b Λ ζ
  isModLat : IsModLat n k Λ ζ

/-- The Gram matrix of the basis `e` for `n^(-1/2)` times the canonical norm, and the matrix of multiplication by
`ζ`. -/
@[expose] noncomputable def idealGiven {n : ℕ} (ζ : K) (e : Basis (Fin n) ℚ K) : Given n :=
  ⟨.of fun i j => (n : ℚ)⁻¹ * traceForm 1 (e i) (e j), Algebra.leftMulMatrix e ζ⟩

private theorem embE_ratSmul (r : ℝ) (q : ℚ) (x : K) : embE r (q • x) = (q : ℝ) • embE r x := by
  rw [embE_apply, emb_rat_smul, smul_comm, embE_apply]

theorem pt_embE {n : ℕ} (r : ℝ) (e : Fin n → K) (x : Fin n → ℚ) :
    rationalPoint (fun i => embE r (e i)) x = embE r (∑ i, x i • e i) := by
  simp only [pt_apply, map_sum, embE_ratSmul]

theorem latPoint_embE {n : ℕ} (r : ℝ) (e : Fin n → K) (x : Fin n → ℤ) :
    latticePoint (fun i => embE r (e i)) x = embE r (∑ i, x i • e i) := by
  simp only [latticePoint_apply, map_sum, map_zsmul]

private theorem embE_injective {r : ℝ} (hr : 0 < r) : Function.Injective (embE (K := K) r) :=
  (smul_right_injective _ hr.ne').comp emb_injective

/-- `D_(I,s,u)` is the discrete Gaussian of width `r s` for `r` times the canonical norm. -/
theorem latticeGaussian_canonLat {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hI : I ≠ 0) (u : K) (A : Set K) :
    (latticeGaussian (canonLat r I) (r * s) (embE r u)).prob {y | y.1 ∈ embE r '' A} = (idealAt I s (ι₀ u)).prob A := by
  have inj := embE_injective (K := K) hr
  have := summable_rho (canonLat_spec hr hI).1 (mul_pos hr hs) (-embE r u)
  rw [idealAt, PMF.pr_map]
  refine (pr_gaussianLaw_equiv (Submodule.equivMapOfInjective _ inj _).toEquiv
    (by simpa only [gaussianWeight, ← sub_eq_add_neg] using! this) _).trans ?_
  refine congrArg₂ PMF.prob (congrArg gaussianLaw (funext fun z => ?_)) (Set.ext fun z => inj.mem_set_image)
  change ‖embE r z.1 - embE r u‖ ^ 2 / _ = _
  rw [← map_sub, ← map_sub, norm_embE hr.le, norm_emb]
  field_simp

section
variable {a : ℕ} {ζ : K} (hζ : ζ ^ 2 ^ a = -1) (hn : finrank ℚ K = 2 ^ a)
include hζ hn

variable {e : Basis (Fin (finrank ℚ K)) ℚ K} (he : IsIdealBasis I e)
include he

/-- Remark 26.4(d): `I` is an input of the algorithms of Theorem B, of rank one. -/
theorem presents_idealGiven : ∃ h, (idealGiven ζ e).Presents (finrank ℚ K) 1 (fun i => embE (√(finrank ℚ K))⁻¹ (e i))
    (canonLat (√(finrank ℚ K))⁻¹ I) (mulIso ζ h) := by
  obtain ⟨h, h1, hM, -⟩ := canonLat_of_two hζ hn he.ne
  obtain ⟨hR, hk, -⟩ := power_of_two hζ hn
  refine ⟨h, ⟨⟨?_, ?_⟩, ?_, fun x => ?_⟩, hM⟩
  · ext i j
    simp [inner_embE_of_unique hk, idealGiven]
  · exact (linearIndependent_emb.2 e.linearIndependent).units_smul fun _ => .mk0 (√(finrank ℚ K))⁻¹ (by positivity)
  · ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z, -, rfl⟩
      exact ⟨_, (he.span _).2 ⟨z, rfl⟩, (latPoint_embE ..).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := (he.span x).1 hx
      exact ⟨z, trivial, latPoint_embE ..⟩
  · rw [pt_embE, pt_embE, h1, ← e.equivFun_symm_apply, ← e.equivFun_symm_apply]
    congr 1
    refine e.equivFun.symm_apply_eq.2 ?_
    simpa only [← e.equivFun_apply, LinearEquiv.apply_symm_apply] using! Algebra.leftMulMatrix_mulVec_repr
      e ζ (e.equivFun.symm x)

omit hζ hn in
/-- Independent vectors of canonical norm at most `γ n^(1/2) Nm(I)^(1/n)` solve SVP and SIVP on `I` with the factor
`γ`. -/
private theorem approximates_of_isShortSet {γ : ℝ} {l}
    (hl : QL.IsShortSet (fun i => embE (√(finrank ℚ K))⁻¹ (e i)) (γ * (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)) l)
    (hγ : 0 ≤ γ) :
    ∃ y, List.ofFn y = l.map (fun z => ∑ j, z j • e j) ∧ IsApproxSivp γ I y := by
  obtain ⟨len, li, le⟩ := hl
  simp only [latPoint_embE] at li le
  refine ⟨fun i => ∑ j, l[i.cast len.symm] j • e j, List.ext_getElem (by simp [len]) fun _ _ _ => by simp,
    ?_, fun i => ?_, fun i j h1 hj => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg i => Rat.cast_eq_zero.1
      (Fintype.linearIndependent_iff.1 (li.comp _ (Fin.cast_injective len.symm)) (fun i => g i) ?_ i)
    simpa only [map_sum, embE_ratSmul, map_zero] using! congrArg (embE (√(finrank ℚ K))⁻¹) hg
  · exact (he.span _).2 ⟨_, rfl⟩
  · have short := le _ (List.getElem_mem (i.cast len.symm).2)
    rw [norm_embE (by positivity), inv_mul_le_iff₀ (by positivity), mul_left_comm] at short
    exact short.trans (mul_le_mul_of_nonneg_left ((le_firstMinimum he.ne).trans (firstMinimum_le_lam he.ne h1 hj)) hγ)

open ModuleLattices Crypto

/-- The module lattice with these data; `nd_max(I) = Nm(I)^(1/n)`. -/
theorem exists_moduleLattice : ∃ h : (idealGiven ζ e).Valid (finrank ℚ K) 1,
    determinantSmoothing (spannedLattice (ModuleLattice.ofValid h le_rfl).b) =
      (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ) := by
  obtain ⟨_, presents⟩ := presents_idealGiven hζ hn he
  obtain ⟨-, -, -, -, -, ndMax_eq, nd_eq, -⟩ := canonLat_of_two hζ hn he.ne
  refine ⟨presents.realizes.valid presents.isModLat, ?_⟩
  rw [lat_eq_latOf]
  exact presents.realizes.ndMax_lat.trans (nd_eq ▸ ndMax_eq)

/-- Vectors as in Theorem B (b) solve SVP and SIVP on `I` with the approximation factor `Φ_n`. -/
theorem approximates_of_short (valid : (idealGiven ζ e).Valid (finrank ℚ K) 1) {l}
    (full : (ModuleLattice.ofValid valid le_rfl).IsFull l)
    (short : let Λ := ModuleLattice.ofValid valid le_rfl; ∀ j : Fin l.length,
      ‖latticePoint Λ.b l[j]‖ ≤ Phi Λ.r * successiveNormalizedDet (spannedLattice Λ.b) (j + 1)) :
    ∃ y, List.ofFn y = l.map (fun z => ∑ j, z j • e j) ∧ IsApproxSivp (Phi (finrank ℚ K)) I y := by
  obtain ⟨_, dmax_eq⟩ := exists_moduleLattice hζ hn he
  obtain ⟨_, presents⟩ := presents_idealGiven hζ hn he
  let Λ := ModuleLattice.ofValid valid le_rfl
  have nonneg : 0 ≤ Phi (finrank ℚ K) := by unfold Phi; positivity
  refine approximates_of_isShortSet he (IsShortSet.of_isGram Λ.isGram presents.realizes.toIsGram
    ⟨full.1, full.2, List.forall_mem_iff_get.2 fun j => (short j).trans ?_⟩) nonneg
  have le := ndj_le_ndMax Λ.isLat le_rfl j.1.succ_pos ((j.2.trans_eq full.1).trans_eq Λ.rk_lattice.symm)
  exact mul_le_mul_of_nonneg_left (le.trans_eq dmax_eq) nonneg

variable {P : Prog Empty Empty} {c κ : ℕ} (hκ : 1 ≤ κ)
include hκ

/-- Remark 26.4(d), second sentence: on the fractional ideals of `ℚ[x]/(xⁿ + 1)` the program of Theorem B (b) achieves
the approximation factor `Φ_n = (1 + o(1)) n/(2π)` (`Text.tendsto_Phi`) for SVP and SIVP, with `k_* = 2`. -/
theorem approximates_of_theoremBb (hP : SIVP P c) : let n := finrank ℚ K
    SolvesWithin P κ ((idealGiven ζ e).G, (idealGiven ζ e).Z) (steps c n 2 κ) fun l : List (Fin n → ℤ) =>
      ∃ y, List.ofFn y = l.map (fun z => ∑ j, z j • e j) ∧ IsApproxSivp (Phi n) I y :=
  have ⟨valid, _⟩ := exists_moduleLattice hζ hn he
  (hP (.ofValid valid le_rfl) κ hκ).mono le_rfl fun _ ⟨full, short⟩ =>
    approximates_of_short hζ hn he valid full fun j => (short j).1

/-- The text after Proposition 30.6: the program of Theorem B (d), given the width `s / √n`, samples from `D_(I,s,u)`
for all `s ≥ ς_ε(n) n^(1/2) Nm(I)^(1/n)` with rational `s²`. -/
theorem samples_of_theoremBd (hP : DGS P c) (u : Fin (finrank ℚ K) → ℚ) {ε sq : ℚ} {s : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) (hs : s ^ 2 = sq) (wide : moduleWidth I ε ≤ s) : let n := finrank ℚ K
    SamplesWithin P [κ] κ (((idealGiven ζ e).G, (idealGiven ζ e).Z), u, ε, sq / n) (steps c n 2 κ)
      (fun A => (idealAt I s (ι₀ (∑ j, u j • e j))).prob ((fun z : Fin n → ℤ => ∑ j, z j • e j) '' A)) ε := by
  obtain ⟨valid, dmax_eq⟩ := exists_moduleLattice hζ hn he
  obtain ⟨_, presents⟩ := presents_idealGiven hζ hn he
  let Λ := ModuleLattice.ofValid valid le_rfl
  have hK : (0 : ℝ) < finrank ℚ K := degree_pos
  have hr : 0 < (√(finrank ℚ K))⁻¹ := by positivity
  have narrow : minWidth ε (finrank ℚ K) * determinantSmoothing (spannedLattice Λ.b) ≤ (√(finrank ℚ K))⁻¹ * s :=
    (le_inv_mul_iff₀ (by positivity)).2 (le_of_eq_of_le (by rw [dmax_eq, moduleWidth]; ring) wide)
  have pos := Λ.pos_of_wide narrow
  have square : ((√(finrank ℚ K))⁻¹ * s) ^ 2 = (sq / finrank ℚ K : ℚ) := by
    rw [mul_pow, hs, inv_pow, sq_sqrt hK.le, inv_mul_eq_div]
    simp
  have samples := hP Λ u ε _ _ κ h0 h1 square narrow hκ
  rw [Λ.gauss_eq pos square u ε] at samples
  refine (congrArg (SamplesWithin P [κ] κ _ _ · ε) (funext fun A => ?_)).mpr samples
  rw [← latticeGaussian_canonLat hr (pos_of_mul_pos_right pos hr.le) he.ne, ← pt_embE,
    ← DgsQuery.pr_law presents.realizes pos square (· ∈ embE _ '' _)]
  simp only [Set.image_image, ← latPoint_embE, presents.realizes.latticePoint_injective.mem_set_image,
    Set.ofPred_mem_eq]
  rfl

end

open ModuleLattices in
/-- Remark 26.4(d) and the text after Proposition 30.6, of the programs of Theorem B. -/
theorem servesIdeals {P P' C C'} (sivp : SIVP P C) (dgs : DGS P' C') : ServesIdeals P P' C C' :=
  fun _ _ _ _ _ _ _ hζ hn he => have ⟨valid, dmax_eq⟩ := exists_moduleLattice hζ hn he
    ⟨⟨.ofValid valid le_rfl, rfl, rfl, dmax_eq⟩, fun _ hκ => ⟨approximates_of_theoremBb hζ hn he hκ sivp,
      fun u _ _ _ => samples_of_theoremBd hζ hn he hκ dgs u⟩⟩

/-! ## Repeated samples -/

/-- PAPER. Proposition 30.6 (b), «conditionally», with the last sentence of its proof. `aux` holds of every output of
`𝓘₀`; the past `h` consists of this output `χ h` and the results of the earlier executions of `𝓘₁`. -/
theorem SamplesInIdeals.conditionally {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {C : ℝ}
    {𝒦 e S Q P₀ P₁} (H : SamplesInIdeals 𝒦 C S Q P₀ P₁ e) [GaloisOverReal K]
    (hK : 𝒦 K) {n k : ℕ} {o : Basis (Fin n) ℤ (𝓞 K)} {c} {x : Tables n k} {B : Matrix (Fin n) (Fin n) ℚ} {ε : ℚ}
    (gives : x.Gives o c) (basis : IsIdealBasis I fun i => element o (B i)) (pos : 0 < ε) (le : ε ≤ 1 / 2) :
    ∃ aux : AuxCoords n k → Prop, Program.VegasGiven P₀ (x, B, ε) (S n k) (Q n k) aux ∧
      ∀ σ u, WideEnough C I ε σ → ∀ {X : Type} (past : PMF X) (χ : X → AuxCoords n k), (∀ h, aux (χ h)) →
        Program.NearAfter P₁ past (x, B, ε, σ, u) (fun h => (x, B, ε, σ, u, χ h)) (Q n k)
          (fun r : Fin n → ℤ => ∑ j, r j • element o (B j)) (gaussProb I σ (element o u)) (2 * ε) :=
  ⟨_, H K hK n k o c x B ε I gives basis ⟨pos, le⟩, fun σ u wide _ past _ given =>
    .of_near past fun h => (given h).2 σ u wide⟩

end QL.NumberFields

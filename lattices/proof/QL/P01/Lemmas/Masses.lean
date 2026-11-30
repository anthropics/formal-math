/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.KEM.InRange
import QL.P01.Claims.Numbers.Twelve
import QL.Analysis.Asymp.Tactic.Rules
import QL.Minimal.Compression
public import QLStatement.P01.Side.Range
public import QLStatement.P01.Text.Decoding.Samples
public import Mathlib.Analysis.Matrix.MeasurableSpace
import QL.Algebra.Negacyclic.Embed

/-! The trusted forms of the claims in the running text of Section 12, of Corollary 12.10 and of Table 12.1. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.ModuleLattices

open Crypto MeasureTheory MLWE ProbabilityTheory Real

namespace Numbers

variable {x : Numbers} {σs σe B₀ : ℝ} (h : x.Widths σs σe B₀)

private theorem Widths.σ_eq : x.σ σs σe = h.params.σ x.d x.m := by simp [σ, ErrParams.σ, Widths.params]

private theorem Widths.lowRate_iff : x.LowRate σs σe B₀ ↔ SmallRate x.n x.q x.d x.m h.params x.γ₀ x.η :=
  ⟨fun low => low.smallRate, fun small =>
    ⟨h, by simpa [SmallRate, ErrParams.rate, ErrParams.σ, Widths.params, σ] using small⟩⟩

private theorem Widths.rateBelow_iff {c : ℝ} : x.RateBelow σs σe c ↔
    h.params.σ x.d x.m * √((x.d + x.m) * x.n) ≤ c * (x.q : ℝ) ^ ((x.m : ℝ) / (x.d + x.m)) := by
  rw [RateBelow, h.σ_eq, k, Nat.cast_add]

end Numbers

section Lattice

open Negacyclic Euclid Matrix

variable {n q d m : ℕ}

/-- PAPER. (12.1): `t - x = (-s, e)` for `t = (0, û)`; so the distance is `‖(s, e)‖_ω`. -/
theorem target_sub [NeZero n] (ω : ℝ) (û : Fin m → Negacyclic ℤ n) (s : Fin d → Negacyclic ℤ n)
    (e : Fin m → Negacyclic ℤ n) :
    let point (x : Fin d → Negacyclic ℤ n) (y : Fin m → Negacyclic ℤ n) := embedVec (weight d m ω) (Sum.elim x y)
    point 0 û - point s (û - e) = point (-s) e ∧ ‖point 0 û - point s (û - e)‖ = ‖point s e‖ :=
  ⟨point_sub ω û s e, norm_point_sub ω û s e⟩

/-- PAPER. After (12.1): the solutions with `‖(s, e)‖_ω ≤ ϱ` correspond to the points of `Λ_A^ω` within distance `ϱ` of
`t`. -/
theorem near_bijOn [NeZero n] {ω : ℝ} (hω : IsScaling ω) (ϱ : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (û : Fin m → Negacyclic ℤ n) :
    let point (x : Fin d → Negacyclic ℤ n) (y : Fin m → Negacyclic ℤ n) := embedVec (weight d m ω) (Sum.elim x y)
    Set.BijOn (fun p : (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n) => point p.1 (û - p.2))
      {p | reduceVector q û = A *ᵥ reduceVector q p.1 + reduceVector q p.2 ∧ ‖point p.1 p.2‖ ≤ ϱ}
      {x | x ∈ latA ω A ∧ ‖point 0 û - x‖ ≤ ϱ} := by
  have solutions := bijOn_solutions A û
  have injective := embedVec_injective (n := n) (w := weight d m ω) <| by
    rintro (i | i) <;> simp [weight, (one_pos.trans_le hω.one_le).ne']
  refine ⟨fun p hp => ⟨⟨_, solutions.mapsTo hp.1, rfl⟩, (norm_point_sub ω û p.1 p.2).trans_le hp.2⟩,
    fun p hp p' hp' same => solutions.injOn hp.1 hp'.1 (injective same), ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, near⟩
  obtain ⟨p, hp, rfl⟩ := solutions.surjOn hz
  exact ⟨p, ⟨hp, (norm_point_sub ω û p.1 p.2).ge.trans near⟩, rfl⟩

/-- PAPER. After Definition 12.1: if `Â` represents `A`, the vectors `ζⁱ (f, Â f)` and `ζⁱ (0, q f')` form a `ℤ`-basis
of `Λ_A`. -/
theorem basis_qary [NeZero n] (hq : q ≠ 0) (Â : Matrix (Fin m) (Fin d) (Negacyclic ℤ n)) :
    let b (p : Fin n × (Fin d ⊕ Fin m)) : Fin d ⊕ Fin m → Negacyclic ℤ n := zeta ℤ n ^ (p.1 : ℕ) •
      p.2.elim (fun f => Sum.elim (Pi.single f 1) (Â *ᵥ Pi.single f 1)) fun f' => Sum.elim 0 (q • Pi.single f' 1)
    LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = (qary (Â.map (reduceCoefficients q))).restrictScalars ℤ :=
  basisVec_spec hq Â

/-- PAPER. After Definition 12.1: this is the basis in which the text of Corollary 12.2 writes `Λ_A`, for the
representative with coefficients in `[0, q)`. -/
theorem pointOf_basisQ [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (i : Fin n) (p : Fin d ⊕ Fin m) :
    pointOf (basisQ A) (Pi.single ((ix d m n).symm (p, i)) 1) = zeta ℤ n ^ (i : ℕ) •
      p.elim (fun f => Sum.elim (Pi.single f 1) (A.map liftQ *ᵥ Pi.single f 1)) fun f' =>
        Sum.elim 0 (q • Pi.single f' 1) :=
  (pointOf_single A _).trans (by rw [Equiv.apply_symm_apply]; rfl)

/-- PAPER. After Proposition 12.7: lower bounds for the determinants of all sublattices of `Λ_A^ω` and of its dual. The
probability is the fraction of the matrices `A` for which they fail. -/
theorem covol_sublattices {a : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {ω t₀ η : ℝ} (hω : IsScaling ω)
    (ht : IsT0 a q t₀) (large : LargeModulus (2 ^ a) q d m ω t₀) (hη : 0 < η) :
    (Nat.card {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q) |
      ¬((∀ W ≤ latA ω A, (exp (-η) * lamq d m q ω) ^ latticeRank W ≤ covolume W) ∧
        ∀ W ≤ dual (latA ω A), (exp (-η) / lamq d m q ω) ^ latticeRank W ≤ covolume W)} /
      Nat.card (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) : ℝ) ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-η * (2 ^ a : ℕ)) := by
  have : NeZero q := ⟨by omega⟩
  rw [← unif_real]
  exact Text.almost_covol hd hm hq hω.one_le ht large hη

/-- PAPER. After Theorem C: conditionally on `s`, the coefficients of the `ζ^j` with `j < n/2` (`low = true`) in an
entry of `A s` are independent, and so are those with `j ≥ n/2`. -/
theorem halves_independent {a : ℕ} (ha : 1 ≤ a) (hq : q.Prime) {s : Fin d → Negacyclic ℤ (2 ^ a)} {b : ℝ}
    (hb : ∀ i j, |((s i).coefficients j : ℝ)| ≤ b) (hbq : b ≤ √(q / (2 ^ a : ℕ))) (low : Bool) (i : Fin m) :
    letI : MeasurableSpace (NegacyclicMod (2 ^ a) q) := ⊤
    iIndepFun (fun (j : {j : Fin (2 ^ a) // decide (2 * (j : ℕ) < 2 ^ a) = low})
      (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) => ((A *ᵥ reduceVector q s) i).coefficients j)
      (uniformOn Set.univ) :=
  have := NeZero.mk hq.ne_zero
  Text.iIndepFun_half ha hq hb hbq low i

/-- PAPER. After Theorem C: the coefficients of an entry of `A s` need not be independent. -/
theorem exists_dependent :
    ∃ s : Fin 1 → Negacyclic ℤ (2 ^ 1), (∀ i j, |((s i).coefficients j : ℝ)| ≤ √(2 / (2 ^ 1 : ℕ))) ∧
    letI : MeasurableSpace (NegacyclicMod (2 ^ 1) 2) := ⊤
    ¬iIndepFun (fun j (A : Matrix (Fin 1) (Fin 1) (NegacyclicMod (2 ^ 1) 2)) =>
      ((A *ᵥ reduceVector 2 s) 0).coefficients j) (uniformOn Set.univ) :=
  Text.not_iIndepFun_productCoef

end Lattice

section Rates

variable {x : Numbers} {σ B₀ a : ℝ} {c : ℕ}

/-- PAPER. Corollary 12.10 (a), for `σ_s = σ_e = σ`, where `α_e = σ / q`; `c` is `c'`. -/
theorem errorRates (widths : x.Widths σ σ B₀) (hc : 2 ≤ c) (hm : x.m = (c - 1) * x.d)
    (modulus : thetaQ x.n x.q * tZero x.n ^ c ≤ √x.q) : LargeModulus x.n x.q x.d x.m x.ω (tZero x.n) ∧
      (x.LowRate σ σ B₀ ↔ σ / x.q ≤ (x.q : ℝ) ^ (-1 / (c : ℝ)) / (2 ^ (x.η : ℝ) * x.γ₀ * √(c * x.d * x.n))) := by
  have ω_eq : x.ω = 1 := widths.ratio.symm.trans (div_self widths.pos.ne')
  have rate : x.σ σ σ = σ := by
    have k_pos : (0 : ℝ) < x.d + x.m := by exact_mod_cast x.one_le_d.trans (Nat.le_add_right ..)
    rw [Numbers.σ, Numbers.k, Nat.cast_add, ← rpow_add widths.pos, ← add_div, div_self k_pos.ne', rpow_one]
  refine ⟨ω_eq ▸ hm ▸ largeModulus_of_le x.one_le_d x.two_le hc modulus, ?_⟩
  rw [← smallRate_bound x.one_le_d hc hm, ← Nat.cast_add]
  exact ⟨fun low => rate ▸ low.small, fun le => ⟨widths, rate.symm ▸ le⟩⟩

/-- PAPER. Corollary 12.10 (b). -/
theorem errorRates_largest (modulus : thetaQ x.n x.q * tZero x.n ^ c ≤ √x.q) (ha : 0 < a) (hq : x.q ≤ (x.n : ℝ) ^ a) :
    c ≤ 1 / 6 * a * log x.n :=
  (le_log_of_le x.two_le modulus ha hq).trans_eq (by ring)

/-- PAPER. Corollary 12.10 (c). -/
theorem errorRates_cases (widths : x.Widths σ σ B₀) (hc : 2 ≤ c) (hm : x.m = (c - 1) * x.d)
    (modulus : thetaQ x.n x.q * tZero x.n ^ c ≤ √x.q) (ha : 0 < a) (hq : x.q ≤ (x.n : ℝ) ^ a)
    (cases : (c = 2 ∧ σ / x.q ≤ (√(8 * x.γ₀ ^ 2 * x.d * x.n * x.q))⁻¹) ∨
      (∃ ε > (0 : ℝ), c = ⌈a / ε⌉₊ + 1 ∧ σ / x.q ≤ (x.n : ℝ) ^ (-1 / 2 - ε) ∧
        4 * x.γ₀ ^ 2 * c * x.d ≤ (x.n : ℝ) ^ (2 * ε ^ 2 / (a + ε))) ∨
      ((∀ c', thetaQ x.n x.q * tZero x.n ^ c' ≤ √x.q → c' ≤ c) ∧
        σ / x.q ≤ (√x.n)⁻¹ / (x.γ₀ * thetaQ x.n x.q * tZero x.n ^ 3 * √(a * x.d * log x.n)))) : x.LowRate σ σ B₀ :=
  (errorRates widths hc hm modulus).2.2
    (smallRate_of_cases x.one_le_d x.two_le hc (mod_cast x.one_lt) (mod_cast x.le_one) modulus ha hq cases)

end Rates

/-- PAPER. Remark 12.12, first paragraph: coefficients with the distributions `D_(ℤ,ς)`. -/
theorem gaussianErrors :
    ∀ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (s : Ω → Rows x.d x.n) (e : Ω → Rows x.m x.n), x.Widths σs σe B₀ → Independent μ s e →
      (∀ i t, HasLaw (s · i t) (integerGaussian (√(2 * π) * σs)).toMeasure μ) →
      (∀ i t, HasLaw (e · i t) (integerGaussian (√(2 * π) * σe)).toMeasure μ) →
        Small μ s e σs σe ∧ pZero μ s e σs σe B₀ ≤ x.k * x.n * exp (-(1 / 2) * (B₀ - 1) ^ 2) := by
  intro x σs σe B₀ Ω _ μ _ s e widths independent lawS lawE
  have coefs : GaussCoef μ widths.params (Negacyclic.ofRows <| s ·) (Negacyclic.ofRows <| e ·) := by
    constructor <;> simp only [coef_ofRows_pair]
    exacts [fun | (.inl i, t) => lawS i t | (.inr i, t) => lawE i t, independent.2]
  exact ⟨.of_indepCoef coefs.indepCoef, pZero_eq.ge.trans (coefs.pZero_le.trans_eq (by rw [Nat.cast_add]; rfl))⟩

section Gaussian

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {x : Numbers} {σs σe B₀ : ℝ} {s : Ω → Rows x.d x.n}
  {e u : Ω → Rows x.m x.n} {P V : Crypto.Prog Empty Empty} {C : ℕ} {ϱ} {A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q}

/-- The same `σ_s` and `σ_e`, with `B₀ = log n`. -/
private theorem rate_log (h : x.Rate σs σe B₀) (hn : 4 ≤ x.n) : x.Rate σs σe (log x.n) :=
  { h with
    one_le := (le_log_iff_exp_le (by positivity)).2
      (by linarith [exp_one_lt_d9, show (4 : ℝ) ≤ x.n by exact_mod_cast hn]) }

/-- PAPER. Remark 12.12: Theorem C (a) for Gaussian coefficients, with `B₀ = log n` for `n ≥ 4`; the number `B₀` of the
hypothesis plays no part. -/
theorem ListMLWE.gaussian [IsProbabilityMeasure μ] (hP : ListMLWE P C V ϱ) (h : x.Rate σs σe B₀) (hn : 4 ≤ x.n)
    (hA : HasLaw A (uniformOn Set.univ) μ) (independent : Independent μ s e)
    (lawS : ∀ i t, HasLaw (s · i t) (integerGaussian (√(2 * π) * σs)).toMeasure μ)
    (lawE : ∀ i t, HasLaw (e · i t) (integerGaussian (√(2 * π) * σe)).toMeasure μ)
    (hu : ∀ ω, IsModuleSample x.q (lift (A ω)) (s ω) (e ω) (u ω)) :
    μ.real {ω | ¬Computes P C x (lift (A ω), u ω) fun y : Answer x.d x.m x.n =>
        ∃ l, y = .inl l ∧ IsListWith x.γ₀ (s ω, e ω) l ∧ ∀ p ∈ l, IsModuleSample x.q (lift (A ω)) p.1 p.2 (u ω)} ≤
      x.bad + exp (-x.η ^ 2 * (x.k * x.n) / log x.n ^ 4) + x.k * x.n * exp (-(1 / 2) * (log x.n - 1) ^ 2) :=
  have ⟨small, tail⟩ := gaussianErrors x σs σe _ Ω μ s e (rate_log h hn).toWidths independent lawS lawE
  (hP.contains x _ _ _ Ω μ A s e u (rate_log h hn) hA small hu).trans (add_le_add_right tail _)

/-- PAPER. Remark 12.12: Theorem C (b) for Gaussian coefficients. -/
theorem SecretMLWE.gaussian [IsProbabilityMeasure μ] (hP : SecretMLWE P C V ϱ) (h : x.Rate σs σe B₀) (hn : 4 ≤ x.n)
    (hA : HasLaw A (uniformOn Set.univ) μ) (independent : Independent μ s e)
    (lawS : ∀ i t, HasLaw (s · i t) (integerGaussian (√(2 * π) * σs)).toMeasure μ)
    (lawE : ∀ i t, HasLaw (e · i t) (integerGaussian (√(2 * π) * σe)).toMeasure μ)
    {A₁ : Ω → Fin (x.d * x.d) → Fin x.n → Fin x.q} {s₀ : Ω → Fin x.d → Fin x.n → Fin x.q} {u₁ : Ω → Rows x.d x.n}
    (hA₁ : HasLaw A₁ (uniformOn Set.univ) μ) (hi : IndepFun A₁ (fun ω => (A ω, allCoeffs (s ω) (e ω))) μ)
    (hu₁ : ∀ ω, IsModuleSample x.q (lift (A₁ ω)) (lift (s₀ ω)) (s ω) (u₁ ω))
    (hu : ∀ ω, IsModuleSample x.q (lift (A ω)) (lift (s₀ ω)) (e ω) (u ω)) {B} (hB : IsUnit (matOfRows x.q (lift B))) :
    (μ[|A₁ ⁻¹' {B}]).real {ω | ¬Computes P C x (lift (A₁ ω), u₁ ω, lift (A ω), u ω)
        fun y : SecretAnswer x.d x.m x.n => ∃ l, y = .inl l ∧ IsListWith x.γ₀ ((s ω, e ω), lift (s₀ ω)) l} ≤
      x.bad + exp (-x.η ^ 2 * (x.k * x.n) / log x.n ^ 4) + x.k * x.n * exp (-(1 / 2) * (log x.n - 1) ^ 2) :=
  have ⟨small, tail⟩ := gaussianErrors x σs σe _ Ω μ s e (rate_log h hn).toWidths independent lawS lawE
  (hP.finds x _ _ _ Ω μ A A₁ s₀ s u₁ e u B (rate_log h hn) hA small hA₁ hi hu₁ hu hB).trans (add_le_add_right tail _)

end Gaussian

/-- PAPER. Theorem C, the paragraph «The range of parameters» (P01, after Remark 12.11). -/
theorem rangeOfRates : RangeOfRates where
  square x σs σe B₀ ε widths hm hε := by
    rw [widths.rateBelow_iff, Numbers.k, Nat.cast_add, hm]
    exact Text.range_iff_of_eq x.one_le_d hε
  limit _ _ _ _ low := (Text.rate_lt_of_lowRate low).2

theorem ListMLWE.rangeSolved {P V : Prog Empty Empty} {C ϱ} (H : ListMLWE P C V ϱ) : RangeSolved P := by
  have range (ε : ℝ) (hε : 0 < ε) : ∃ γ₀ η : ℚ, 1 < γ₀ ∧ 0 < η ∧ η ≤ 1 ∧ ∀ (x : Numbers) σs σe B₀,
      (x.γ₀, x.η) = (γ₀, η) → x.Widths σs σe B₀ → x.RateBelow σs σe (1 - ε) → x.LowRate σs σe B₀ := by
    obtain ⟨γ₀, η, one_lt, pos, le_one, small⟩ := Text.exists_smallRate hε
    refine ⟨γ₀, η, one_lt, pos, le_one, fun x _ _ _ numbers widths rate => ?_⟩
    rw [widths.lowRate_iff, (Prod.mk.inj numbers).1, (Prod.mk.inj numbers).2]
    exact small _ _ _ _ _ (by have := x.one_le_d; omega) (NeZero.ne _) (by have := x.two_le; omega)
      (widths.rateBelow_iff.1 rate)
  refine ⟨fun d m ε hε => ?_, fun ε hε => ?_, ?_⟩
  · obtain ⟨γ₀, η, one_lt, pos, le_one, small⟩ := range ε hε
    exact ⟨γ₀, η, one_lt, pos, le_one, Text.solvedIn H pos fun x _ _ _ numbers => small x _ _ _ (by simp_all)⟩
  · obtain ⟨ε', ε'_pos, inside⟩ := Text.exists_range_one hε
    obtain ⟨γ₀, η, one_lt, pos, le_one, small⟩ := range ε' ε'_pos
    refine ⟨γ₀, η, one_lt, pos, le_one, Text.solvedIn H pos fun x _ _ _ numbers widths le => ?_⟩
    simp only [Prod.mk.injEq] at numbers
    obtain ⟨hd, hm, hγ, hη⟩ := numbers
    refine small x _ _ _ (by rw [hγ, hη]) widths ?_
    rw [widths.rateBelow_iff, hd, hm]
    exact inside _ _ _ le
  · obtain ⟨γ₀, two_lt, rank, small⟩ := Text.exists_unique_one
    refine ⟨γ₀, two_lt, rank, Text.solvedIn H one_pos fun x _ _ _ numbers widths le => ?_⟩
    simp only [Prod.mk.injEq] at numbers
    obtain ⟨hd, hm, hγ, hη⟩ := numbers
    rw [widths.lowRate_iff, hd, hm, hγ, hη, Rat.cast_one]
    exact small _ _ _ (NeZero.ne _) le

end QL.ModuleLattices

namespace QL.KEM

open ModuleLattices Real

private theorem Family.Meets.inTable {F : Family} {E c} {ωsq γ₀ η : ℚ} {a₀ k' : ℕ} (h : F.Meets E c ωsq γ₀ η a₀ k') :
    F.InTable F.ratio c := by
  have scaling : (1 : ℝ) ≤ ωsq := h.ω ▸ one_le_pow₀ E.scaling.1
  refine ⟨rfl, h.samples, E.σs, E.σe, E.B₀, ωsq, mod_cast scaling, fun x χ numbers mem => ?_⟩
  obtain ⟨⟩ := F
  simp only [Prod.mk.injEq] at numbers
  obtain ⟨rfl, rfl, rfl⟩ := numbers
  have ω_eq : E.ω = x.ω := by
    rw [Numbers.ω, ← h.ω]
    exact (sqrt_sq (div_pos E.σe_pos E.σs_pos).le).symm
  have widths : x.Widths E.σs E.σe E.B₀ := ⟨E.σs_pos, ω_eq, E.one_le⟩
  refine ⟨widths, h.round mem, widths.rateBelow_iff.2 (h.rate mem),
    fun hn => ω_eq ▸ h.large mem (h.degree_le.trans ((Nat.pow_le_pow_iff_right one_lt_two).1 hn)),
    fun Ω _ μ _ A s e v drawn => ?_⟩
  exact .of_roundedHyp (h.rounded mem
    (draws_rows drawn.uniform drawn.lawS drawn.lawE drawn.independent drawn.independent_A)).1

open MeasureTheory in
/-- The first term of the bound exceeds `1`, as the hypotheses of Theorem C (c) bound the second moments of the laws. -/
private theorem one_lt_bad {k l η₁ : ℕ} (mem : (k, l, η₁) ∈ [(4, 4, 2), (6, 5, 4), (8, 7, 2)]) (x : Numbers)
    (σs σe B₀ : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A) (s : Ω → Rows x.d x.n)
    (e' v : Ω → Rows x.m x.n) (numbers : (x.a, x.d, x.m, x.q) = (8, l, k, 8380417))
    (drawn : (dsaKey k l η₁).Drawn μ A s e' v) (rounded : Rounded μ A s e' (fun y : ZMod x.q => -lowPart y) σs σe B₀)
    (low : x.LowRate σs σe B₀) : 1 < x.bad := by
  have secret := ((centered_flat η₁).integral_sq (drawn.lawS ⟨0, x.one_le_d⟩ 0)).ge.trans (rounded.moment_s _ _).2
  have moment := (rounded.roundedHyp (E := low.params)).moment_e ⟨0, x.one_le_m⟩ 0
  simp only [Negacyclic.coefficients_ofRows] at moment
  have error := (centered_flat η₁).add_le_of_moment (χ := fun y : ZMod x.q => -lowPart y) (w := σe)
    (drawn.lawE ⟨0, x.one_le_m⟩ 0) moment
  have small := low.smallRate
  simp only [Prod.mk.injEq] at numbers
  obtain ⟨ha, hd, hm, hq⟩ := numbers
  have rounding : ∑ y ∈ Finset.range x.q, ((-lowPart (y : ZMod x.q) : ℤ) : ℝ) ^ 2 = (dsaKey k l η₁).moment * x.q := by
    rw [hq]
    simpa using congrArg (Rat.cast (K := ℝ)) (sum_lowPart_sq k l η₁)
  rw [rounding, mul_div_cancel_right₀ _ (by rw [hq]; norm_num)] at error
  rw [x.bad_eq]
  rw [ha, hd, hm, hq] at small ⊢
  exact one_lt_first_term mem (E := low.params) secret (mod_cast error) (mod_cast x.one_lt) small

/-- PAPER. Table 12.1. -/
theorem table : Table where
  kem := by
    simp only [families, List.take, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨meets_key512.inTable, meets_key768.inTable, meets_key1024.inTable, meets_cipher512.inTable,
      meets_cipher768.inTable, meets_cipher1024.inTable⟩
  dsa := by
    simp only [families, List.drop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨meets_dsa44.inTable, meets_dsa65.inTable, meets_dsa87.inTable⟩
  keys := by
    simp only [families, List.take, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨member_standard.1, member_standard.2.1, member_standard.2.2.1⟩
  ciphertexts :=
    have ⟨_, _, _, first, second, third, _⟩ := member_standard
    .cons first (.cons second (.cons third .nil))
  publicKeys := by
    simp only [families, List.drop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨member_dsa .., member_dsa .., member_dsa ..⟩
  fails _ mem square _ _ _ lt := not_rate_three_of_mem mem square lt
  exceeds := by
    simp only [families, List.drop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨one_lt_bad (k := 4) (l := 4) (η₁ := 2) (by simp), one_lt_bad (k := 6) (l := 5) (η₁ := 4) (by simp),
      one_lt_bad (k := 8) (l := 7) (η₁ := 2) (by simp)⟩

open Minimal.MLKEMLike in
/-- PAPER. Section 12.5, «Parameter families», second and third item: the rounding of the compression gives a member for
all `n ≥ 256` and every prime `q ≥ 13 n`, if `2^(d_u) / q` is at least the ratio of the standard. -/
theorem ciphertexts_member : List.Forall₂ (fun F standard => ∀ a q du : ℕ, 8 ≤ a → q.Prime → 13 * 2 ^ a ≤ q →
    2 ^ standard * q ≤ 3329 * 2 ^ du → F.Member a fun y : ZMod q => -roundErr du y) ((families.drop 3).take 3)
    [10, 10, 11] :=
  .cons (fun _ _ _ => member_ten) (.cons (fun _ _ _ => member_ten) (.cons (fun _ _ _ => member_eleven) .nil))

open Filter MeasureTheory in
/-- PAPER. Section 12.5, «Parameter families»: for `q ≤ n^c` and all sufficiently large `n`. -/
theorem Family.Solved.eventually {P C} {F : Family} {γ₀ η ωsq : ℚ} {k' : ℕ} (h : F.Solved P C γ₀ η ωsq k') (c : ℕ) :
    ∀ᶠ a in atTop, ∀ (x : Numbers) (χ : ZMod x.q → ℤ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (A : Ω → Fin (x.m * x.d) → Fin x.n → Fin x.q) (s : Ω → Rows x.d x.n)
      (e' v : Ω → Rows x.m x.n), (x.a, x.d, x.m, x.γ₀, x.η, x.ωsq) = (a, F.d, F.m, γ₀, η, ωsq) → F.Member a χ →
      x.q ≤ x.n ^ c → F.Drawn μ A s e' v → μ.real {ω | ¬F.Singles P C x (lift (A ω)) (v ω + (v ω).map fun c => χ c)
        (s ω, e' ω + (v ω).map fun c => χ c)} ≤ 2 ^ (-(x.n : ℝ) / k') := by
  have bits : ∀ᶠ a : ℕ in atTop, a * c ≤ 2 ^ a := by asymp
  filter_upwards [eventually_ge_atTop 30, bits] with a large bits x χ Ω _ μ _ A s e' v numbers mem modulus drawn
  obtain ⟨rfl, parameters⟩ := Prod.mk.inj numbers
  refine h x χ Ω μ A s e' v parameters mem (Nat.pow_le_pow_right two_pos large) (le_trans ?_ bits) drawn
  rw [Nat.log2_eq_log_two, ← Nat.log_pow one_lt_two (x.a * c), pow_mul]
  exact Nat.log_mono_right modulus

end QL.KEM

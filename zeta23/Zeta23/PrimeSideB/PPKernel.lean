/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of the paper
"More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.PrimeSideA.Basic

/-!
# Kernel lemmas for [prop:PP] (§5.4)

Pure measure-theory / trigonometric-integral / H-MV-application lemmas used by
`Zeta23/PrimeSideB/PP.lean`.

* `sqIntegral_shear`: the substitution `τ = τ' + x` on the square `I×I` (§5.4).
* `intervalIntegral_cos_linear*`: `∫_α^β cos(θt + c) dt` closed forms and the bound `2/|θ|` (§5.4).
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction ComplexConjugate

namespace Zeta23
namespace PrimeSide

/-! ## Elementary facts about the index range `primeRange X = Finset.Ioc 0 ⌊X⌋₊` -/

section Basics

lemma one_le_of_mem_primeRange {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) : 1 ≤ n :=
  (Finset.mem_Ioc.mp hn).1

lemma cast_le_of_mem_primeRange {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ primeRange X) :
    (n : ℝ) ≤ X :=
  (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le hX)

lemma log_nonneg_of_mem_primeRange {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) :
    0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast one_le_of_mem_primeRange hn)

lemma log_le_of_mem_primeRange {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : n ∈ primeRange X) :
    Real.log n ≤ Real.log X :=
  Real.log_le_log (by exact_mod_cast one_le_of_mem_primeRange hn)
    (cast_le_of_mem_primeRange (by linarith) hn)

lemma a2_nonneg (n : ℕ) : 0 ≤ (Λ n : ℝ) ^ 2 / n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma acoef_nonneg (n : ℕ) : 0 ≤ acoef n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- a_n² = Λ(n)²/n (§5.4). -/
lemma acoef_sq (n : ℕ) : acoef n ^ 2 = (Λ n : ℝ) ^ 2 / n := by
  unfold acoef; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- 2n·a_n² = 2Λ(n)² — the MV weight with δ_n = 1/(2n) [eq:deltan]. -/
lemma acoef_sq_mul_two_mul {n : ℕ} (hn : 1 ≤ n) : acoef n ^ 2 * (2 * n) = 2 * (Λ n : ℝ) ^ 2 := by
  rw [acoef_sq]
  have : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

/-- Λ(1) = 0, so a_1 = 0: terms with n = 1 never contribute. -/
lemma acoef_one : acoef 1 = 0 := by simp [acoef, ArithmeticFunction.vonMangoldt_apply_one]

lemma acoef_eq_zero_or_two_le {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) :
    acoef n = 0 ∨ 2 ≤ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · left
    have : n = 1 := by have := one_le_of_mem_primeRange hn; omega
    subst this; exact acoef_one
  · exact Or.inr h

end Basics

/-! ## The shear `(τ,τ') ↦ (x,τ') = (τ−τ',τ')` on `I × I`  (§5.4) -/

section Shear
variable {Φ : ℝ → ℝ} {T : ℝ}

/-- The shear `(x, τ') ↦ (x + τ', τ')` of `ℝ²` as a homeomorphism (its inverse is
`(τ, τ') ↦ (τ − τ', τ')`). -/
def shearHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma measurePreserving_shear :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) volume volume := by
  have := measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
  rwa [← Measure.volume_eq_prod] at this

/-- The `τ'`-window at offset `x`:  `I ∩ (I − x) = [max(T−x, T), min(2T−x, 2T)]`
(§5.4: "= [T + x⁻, 2T − x⁺] for |x| < T", empty for `|x| > T`). -/
def Ix (T x : ℝ) : Set ℝ := Icc (max (T - x) T) (min (2 * T - x) (2 * T))

lemma measurableSet_Ix (T x : ℝ) : MeasurableSet (Ix T x) := by
  unfold Ix; exact measurableSet_Icc

lemma mem_Ix {T x τ' : ℝ} : τ' ∈ Ix T x ↔ x + τ' ∈ Icc T (2 * T) ∧ τ' ∈ Icc T (2 * T) := by
  simp only [Ix, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h2, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, h3⟩, by linarith, h4⟩

private lemma sheared_integrable (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun z : ℝ × ℝ =>
      (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator (fun q => Φ (q.1 - q.2) ^ 2 * G q)
        (z.1 + z.2, z.2)) (volume.prod volume) := by
  have hSm : MeasurableSet (Icc T (2 * T) ×ˢ Icc T (2 * T)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hfint : IntegrableOn (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * G q)
      (Icc T (2 * T) ×ˢ Icc T (2 * T)) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * G q).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hind := (integrable_indicator_iff hSm).mpr hfint
  have h := (measurePreserving_shear.integrable_comp_emb shearHomeo.measurableEmbedding).mpr hind
  rwa [Measure.volume_eq_prod] at h

private lemma sheared_indicator_eq (Φ : ℝ → ℝ) (T : ℝ) (G : ℝ × ℝ → ℝ) (x τ' : ℝ) :
    (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator (fun q => Φ (q.1 - q.2) ^ 2 * G q) (x + τ', τ')
      = (Ix T x).indicator (fun τ' => Φ x ^ 2 * G (x + τ', τ')) τ' := by
  by_cases h : τ' ∈ Ix T x
  · have h' : (x + τ', τ') ∈ Icc T (2 * T) ×ˢ Icc T (2 * T) :=
      Set.mk_mem_prod (mem_Ix.mp h).1 (mem_Ix.mp h).2
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    simp
  · have h' : (x + τ', τ') ∉ Icc T (2 * T) ×ˢ Icc T (2 * T) := fun hh => h (mem_Ix.mpr ⟨hh.1, hh.2⟩)
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

/-- **Shear + Fubini** (§5.4 "Substituting τ = τ'+x and noting that for fixed x the variable
τ' ranges over I∩(I−x)"): for continuous `Φ`, `G`,
  `∬_{I×I} Φ(τ−τ')² G(τ,τ') d(τ,τ') = ∫_ℝ Φ(x)² (∫_{I∩(I−x)} G(x+τ', τ') dτ') dx`.
The map `(x,τ') ↦ (x+τ',τ')` preserves Lebesgue measure on `ℝ²`. -/
lemma sqIntegral_shear (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ q in Icc T (2 * T) ×ˢ Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * G q
      = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
  have hSm : MeasurableSet (Icc T (2 * T) ×ˢ Icc T (2 * T)) :=
    measurableSet_Icc.prod measurableSet_Icc
  calc ∫ q in Icc T (2 * T) ×ˢ Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * G q
      = ∫ q, (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator (fun q => Φ (q.1 - q.2) ^ 2 * G q) q :=
        (integral_indicator hSm).symm
    _ = ∫ z : ℝ × ℝ, (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator
          (fun q => Φ (q.1 - q.2) ^ 2 * G q) (z.1 + z.2, z.2) :=
        (measurePreserving_shear.integral_comp shearHomeo.measurableEmbedding _).symm
    _ = ∫ x, ∫ τ', (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator
          (fun q => Φ (q.1 - q.2) ^ 2 * G q) (x + τ', τ') := by
        rw [Measure.volume_eq_prod, integral_prod _ (sheared_integrable hΦ hG)]
    _ = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp_rw [sheared_indicator_eq]
        rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]

/-- The sheared integrand is integrable in `x` (Fubini), so the outer integral above is a genuine
Lebesgue integral. -/
lemma integrable_sq_mul_inner (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun x => Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ')) := by
  refine (sheared_integrable (T := T) hΦ hG).integral_prod_left.congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only
  simp_rw [sheared_indicator_eq]
  rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]

/-- For `T ≥ 0` the window `I∩(I−x)` is empty unless `|x| ≤ T`; so the `x`-integral may be
restricted to `[−T, T]` (§5.4 "which is empty for |x| ≥ T"). -/
lemma Ix_eq_empty (_hT : 0 ≤ T) {x : ℝ} (hx : T < |x|) : Ix T x = ∅ := by
  unfold Ix
  apply Set.Icc_eq_empty
  intro hle
  have h1 : T - x ≤ 2 * T := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
  have h2 : T ≤ 2 * T - x := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx; linarith
  · rw [abs_of_neg h] at hx; linarith

/-- On `|x| ≤ T` (and `T ≥ 0`) the window is the honest interval `[max(T−x,T), min(2T−x,2T)]`
with left end ≤ right end, of length `T − |x|`. -/
lemma Ix_le (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) :
    max (T - x) T ≤ min (2 * T - x) (2 * T) := by
  rw [abs_le] at hx
  simp only [max_le_iff, le_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma Ix_length {x : ℝ} :
    min (2 * T - x) (2 * T) - max (T - x) T = T - |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_neg h, min_eq_right (by linarith), max_eq_left (by linarith)]; ring

end Shear

/-! ## The inner `τ'`-integrals:  `∫_α^β cos(θt + c) dt`  (§5.4) -/

section CosIntegral

/-- `cos A cos B = (cos(A−B) + cos(A+B))/2` (§5.4, real form of
`P_X(τ)P_X(τ') = (1/2π²) Re Σ a_n a_m [n^{iτ}m^{−iτ'} + n^{iτ}m^{iτ'}]`). -/
lemma cos_mul_cos_eq (A B : ℝ) :
    Real.cos A * Real.cos B = (Real.cos (A - B) + Real.cos (A + B)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Closed form of `J(θ,c;α,β) := ∫_α^β cos(θt + c) dt`:  `(β−α)cos c` if `θ = 0` (§5.4 "the first
inner integral is T−|x|"), else `[sin(θβ+c) − sin(θα+c)]/θ` (§5.4). -/
def Jker (θ c α β : ℝ) : ℝ :=
  if θ = 0 then (β - α) * Real.cos c else (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ

lemma intervalIntegral_cos_linear {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) :
    ∫ t in α..β, Real.cos (θ * t + c) = (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ := by
  rw [intervalIntegral.integral_comp_mul_add (fun t => Real.cos t) hθ c, integral_cos,
    smul_eq_mul, inv_mul_eq_div]

lemma intervalIntegral_cos_linear_eq_Jker (θ c α β : ℝ) :
    ∫ t in α..β, Real.cos (θ * t + c) = Jker θ c α β := by
  unfold Jker
  split_ifs with hθ
  · subst hθ; simp [intervalIntegral.integral_const]
  · exact intervalIntegral_cos_linear hθ c α β

lemma Jker_zero (c α β : ℝ) : Jker 0 c α β = (β - α) * Real.cos c := by simp [Jker]

lemma Jker_of_ne {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) :
    Jker θ c α β = (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ := by simp [Jker, hθ]

/-- `|J| ≤ 2/|θ|` for `θ ≠ 0` (§5.4 "≤ 2/log(nm)"). -/
lemma abs_Jker_le {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) : |Jker θ c α β| ≤ 2 / |θ| := by
  rw [Jker_of_ne hθ, abs_div]
  gcongr
  calc |Real.sin (θ * β + c) - Real.sin (θ * α + c)|
      ≤ |Real.sin (θ * β + c)| + |Real.sin (θ * α + c)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

/-- Continuity of the phased Jker integrand in `x`. -/
lemma continuous_Jker_offset_ph (θ y ψ T : ℝ) :
    Continuous fun x : ℝ => Jker θ (x * y - ψ) (max (T - x) T) (min (2 * T - x) (2 * T)) := by
  by_cases hθ : θ = 0
  · simp only [Jker, hθ, if_true]; fun_prop
  · simp only [Jker, hθ, if_false]; fun_prop

/-- `J` as a function of the offset `x` (through `c = xy`, `α = max(T−x,T)`, `β = min(2T−x,2T)`)
is continuous. -/
lemma continuous_Jker_offset (θ y T : ℝ) :
    Continuous fun x : ℝ => Jker θ (x * y) (max (T - x) T) (min (2 * T - x) (2 * T)) := by
  simpa using continuous_Jker_offset_ph θ y 0 T

variable {T : ℝ}

/-- Product-to-sum with phases on the sheared window. -/
lemma inner_cos_cos_ph (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) (y y' φ φ' : ℝ) :
    ∫ τ' in Ix T x, Real.cos ((x + τ') * y - φ) * Real.cos (τ' * y' - φ')
      = (Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))
          + Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) / 2 := by
  have hle := Ix_le hT hx
  unfold Ix
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral_cos_linear_eq_Jker, ← intervalIntegral_cos_linear_eq_Jker,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [cos_mul_cos_eq]
  congr 2 <;> (congr 1; ring)

/-- The inner integral of [eq:MPP] in closed form: for `|x| ≤ T`,
`∫_{I∩(I−x)} cos((x+τ')y) cos(τ'y') dτ' = ½ J(y−y', xy) + ½ J(y+y', xy)`. -/
lemma inner_cos_cos (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) (y y' : ℝ) :
    ∫ τ' in Ix T x, Real.cos ((x + τ') * y) * Real.cos (τ' * y')
      = (Jker (y - y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))
          + Jker (y + y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))) / 2 := by
  simpa using inner_cos_cos_ph hT hx y y' 0 0

end CosIntegral

/-! ## Per-frequency-pair decomposition of `𝓜[cos(·y), cos(·y')]`  ([eq:MPP], §5.4) -/

section PairDecomp
variable {Φ : ℝ → ℝ} {T : ℝ}

/-- The "−" (difference-frequency) inner integral at offset x:  J(y−y', xy; I∩(I−x)). -/
def JmK (T y y' x : ℝ) : ℝ := Jker (y - y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))
/-- The "+" (sum-frequency) inner integral at offset x:  J(y+y', xy; I∩(I−x)). -/
def JpK (T y y' x : ℝ) : ℝ := Jker (y + y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))

lemma continuous_JmK (T y y' : ℝ) : Continuous (JmK T y y') := by
  unfold JmK; exact continuous_Jker_offset _ _ _
lemma continuous_JpK (T y y' : ℝ) : Continuous (JpK T y y') := by
  unfold JpK; exact continuous_Jker_offset _ _ _

/-- A⁻(y,y') := ∫_{[−T,T]} Φ(x)² J(y−y', xy) dx and A⁺(y,y') := ∫_{[−T,T]} Φ(x)² J(y+y', xy) dx:
the two halves of 𝓜[cos(·y),cos(·y')] ([eq:MPP]: first / second inner integral). -/
def Aminus (Φ : ℝ → ℝ) (T y y' : ℝ) : ℝ := ∫ x in Icc (-T) T, Φ x ^ 2 * JmK T y y' x
def Aplus (Φ : ℝ → ℝ) (T y y' : ℝ) : ℝ := ∫ x in Icc (-T) T, Φ x ^ 2 * JpK T y y' x

/-- A⁻ with phases. -/
def AminusPh (Φ : ℝ → ℝ) (T y y' φ φ' : ℝ) : ℝ :=
  ∫ x in Icc (-T) T,
    Φ x ^ 2 * Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))

/-- A⁺ with phases. -/
def AplusPh (Φ : ℝ → ℝ) (T y y' φ φ' : ℝ) : ℝ :=
  ∫ x in Icc (-T) T,
    Φ x ^ 2 * Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))

/-- Equal phases: `AminusPh = Aminus` (the diagonal case). -/
lemma AminusPh_self (y y' φ : ℝ) : AminusPh Φ T y y' φ φ = Aminus Φ T y y' := by
  unfold AminusPh Aminus JmK
  simp only [sub_self, sub_zero]

lemma AplusPh_zero (y y' : ℝ) : AplusPh Φ T y y' 0 0 = Aplus Φ T y y' := by
  unfold AplusPh Aplus JpK
  simp only [add_zero, sub_zero]

lemma not_mem_Icc_neg {x : ℝ} (hx : x ∉ Icc (-T) T) : T < |x| := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · rcases lt_or_ge x 0 with hx0 | hx0
    · rw [abs_of_neg hx0]; linarith
    · rw [abs_of_nonneg hx0]; linarith
  · exact lt_of_lt_of_le h (le_abs_self x)

/-- [eq:MPP] per pair with phases: for `T ≥ 0`,
`M[cos(·y − φ), cos(·y' − φ')] = ½ A⁻_ph + ½ A⁺_ph`. -/
lemma Mform_cos_cos_ph (hT : 0 ≤ T) (hΦ : Continuous Φ) (y y' φ φ' : ℝ) :
    Mform Φ T (fun τ => Real.cos (τ * y - φ)) (fun τ => Real.cos (τ * y' - φ'))
      = (AminusPh Φ T y y' φ φ' + AplusPh Φ T y y' φ φ') / 2 := by
  unfold Mform AminusPh AplusPh
  have h1 : (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * y - φ) * Real.cos (q.2 * y' - φ'))
      = fun q => Φ (q.1 - q.2) ^ 2 *
          (fun q : ℝ × ℝ => Real.cos (q.1 * y - φ) * Real.cos (q.2 * y' - φ')) q := by
    funext q; ring
  rw [h1, sqIntegral_shear hΦ (by fun_prop)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-T) T) ?zero]
  case zero =>
    intro x hx
    rw [Ix_eq_empty hT (not_mem_Icc_neg hx)]; simp
  have h2 : ∀ x ∈ Icc (-T) T,
      Φ x ^ 2 * ∫ τ' in Ix T x, Real.cos ((x + τ') * y - φ) * Real.cos (τ' * y' - φ')
        = (Φ x ^ 2 * Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))
            + Φ x ^ 2 * Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) / 2 := by
    intro x hx
    rw [inner_cos_cos_ph hT (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc h2, integral_div, integral_add]
  · exact ((hΦ.pow 2).mul (continuous_Jker_offset_ph _ _ _ _)).integrableOn_Icc
  · exact ((hΦ.pow 2).mul (continuous_Jker_offset_ph _ _ _ _)).integrableOn_Icc

/-- **[eq:MPP] per pair** (§5.4): for T ≥ 0,
𝓜[cos(·y), cos(·y')] = ½ A⁻(y,y') + ½ A⁺(y,y'). -/
lemma Mform_cos_cos (hT : 0 ≤ T) (hΦ : Continuous Φ) (y y' : ℝ) :
    Mform Φ T (fun τ => Real.cos (τ * y)) (fun τ => Real.cos (τ * y'))
      = (Aminus Φ T y y' + Aplus Φ T y y') / 2 := by
  simpa [AminusPh_self, AplusPh_zero] using Mform_cos_cos_ph hT hΦ y y' 0 0

/-! ### The diagonal 𝒟 (§5.4) -/

lemma JmK_diag (T y x : ℝ) : JmK T y y x = (T - |x|) * Real.cos (x * y) := by
  unfold JmK; rw [sub_self, Jker_zero, Ix_length]

/-- **𝒟, per frequency** (§5.4): "For n=m the first inner integral is T−|x|, so by
[eq:Phi2FT] … 𝒟 = (T/π)Σ a_n² g(y_n) + O(…)", "using ∫_{|x|>T}Φ² ≤ ∫Φ²|x|/T":
  |A⁻(y,y) − T ∫_ℝ Φ(x)² cos(xy) dx| ≤ ∫_ℝ Φ(x)²|x| dx. -/
lemma abs_Aminus_diag_sub_le (hT : 0 ≤ T) (hΦ : Continuous Φ)
    (hΦ2 : Integrable fun x => Φ x ^ 2) (hΦabs : Integrable fun x => Φ x ^ 2 * |x|) (y : ℝ) :
    |Aminus Φ T y y - T * ∫ x, Φ x ^ 2 * Real.cos (x * y)| ≤ ∫ x, Φ x ^ 2 * |x| := by
  unfold Aminus
  simp_rw [JmK_diag]
  set f : ℝ → ℝ := fun x => Φ x ^ 2 * ((T - |x|) * Real.cos (x * y)) with hf
  have hA : Integrable ((Icc (-T) T).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous f).integrableOn_Icc)
  have hB : Integrable fun x => T * (Φ x ^ 2 * Real.cos (x * y)) := by
    refine (hΦ2.mul_bdd (c := 1) (by fun_prop) ?_).const_mul T
    exact Filter.Eventually.of_forall fun x => by
      simpa using Real.abs_cos_le_one (x * y)
  rw [← integral_indicator measurableSet_Icc, ← integral_const_mul, ← integral_sub hA hB]
  calc |∫ x, ((Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y)))|
      ≤ ∫ x, |(Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, Φ x ^ 2 * |x| := by
        apply integral_mono (hA.sub hB).abs hΦabs
        intro x
        change |(Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y))| ≤ Φ x ^ 2 * |x|
        have hc := Real.abs_cos_le_one (x * y)
        have hΦ0 : 0 ≤ Φ x ^ 2 := sq_nonneg _
        by_cases hx : x ∈ Icc (-T) T
        · rw [Set.indicator_of_mem hx, hf]
          simp only
          have : |x| ≤ T := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
          calc |Φ x ^ 2 * ((T - |x|) * Real.cos (x * y)) - T * (Φ x ^ 2 * Real.cos (x * y))|
              = Φ x ^ 2 * |x| * |Real.cos (x * y)| := by
                rw [show Φ x ^ 2 * ((T - |x|) * Real.cos (x * y)) - T * (Φ x ^ 2 * Real.cos (x * y))
                    = -(Φ x ^ 2 * |x| * Real.cos (x * y)) by ring, abs_neg, abs_mul, abs_mul,
                  abs_of_nonneg hΦ0, abs_abs]
            _ ≤ Φ x ^ 2 * |x| * 1 := by gcongr
            _ = Φ x ^ 2 * |x| := mul_one _
        · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hT,
            abs_of_nonneg hΦ0]
          have : T < |x| := not_mem_Icc_neg hx
          calc T * (Φ x ^ 2 * |Real.cos (x * y)|) ≤ |x| * (Φ x ^ 2 * 1) := by gcongr
            _ = Φ x ^ 2 * |x| := by ring

/-! ### The sum-frequency terms 𝒪₂ (§5.4) -/

/-- O₂-type bound, phase-free: for `0 < y + y'`, `|A⁺_ph(y,y',φ,φ')| ≤ (2/(y+y'))·∫Φ²`. -/
lemma abs_AplusPh_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {y y' : ℝ}
    (hyy : 0 < y + y') (φ φ' : ℝ) :
    |AplusPh Φ T y y' φ φ'| ≤ 2 / (y + y') * ∫ x, Φ x ^ 2 := by
  unfold AplusPh
  have hne : y + y' ≠ 0 := hyy.ne'
  have hint : IntegrableOn (fun x => Φ x ^ 2 *
      Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) (Icc (-T) T) :=
    ((hΦ.pow 2).mul (continuous_Jker_offset_ph _ _ _ _)).integrableOn_Icc
  calc |∫ x in Icc (-T) T, Φ x ^ 2 *
          Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))|
      ≤ ∫ x in Icc (-T) T, |Φ x ^ 2 *
          Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Icc (-T) T, Φ x ^ 2 * (2 / (y + y')) := by
        apply setIntegral_mono_on hint.abs (hΦ2.integrableOn.mul_const _) measurableSet_Icc
        intro x _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h := abs_Jker_le hne (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))
        rwa [abs_of_pos hyy] at h
    _ = 2 / (y + y') * ∫ x in Icc (-T) T, Φ x ^ 2 := by rw [integral_mul_const]; ring
    _ ≤ 2 / (y + y') * ∫ x, Φ x ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral hΦ2 (Filter.Eventually.of_forall fun x => sq_nonneg _)

/-- **𝒪₂, per pair** (§5.4): for `y + y' > 0`, `|A⁺(y,y')| ≤ (2/(y+y')) ∫_ℝ Φ²`. -/
lemma abs_Aplus_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {y y' : ℝ}
    (hyy : 0 < y + y') :
    |Aplus Φ T y y'| ≤ 2 / (y + y') * ∫ x, Φ x ^ 2 := by
  simpa [AplusPh_zero] using abs_AplusPh_le hΦ hΦ2 hyy 0 0

/-! ### The difference-frequency terms 𝒪₁, exact evaluation (§5.4) -/

/-- The four half-line trigonometric moments of Φ² (the paper's α_n^±, §5.4, split into
real and imaginary parts): C⁺(y) = ∫_0^T Φ²cos(xy), S⁺(y) = ∫_0^T Φ²sin(xy),
C⁻(y) = ∫_{−T}^0 Φ²cos(xy), S⁻(y) = ∫_{−T}^0 Φ²sin(xy). -/
def Cp (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (0:ℝ)..T, Φ x ^ 2 * Real.cos (x * y)
def Sp (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (0:ℝ)..T, Φ x ^ 2 * Real.sin (x * y)
def Cm (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (-T)..0, Φ x ^ 2 * Real.cos (x * y)
def Sm (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (-T)..0, Φ x ^ 2 * Real.sin (x * y)

/-- linearity step: ∫_a^b Φ²[sin(c₁+xy) − sin(c₂+xy')] in terms of the cos/sin moments. -/
lemma integral_sq_mul_sin_sub_sin (hΦ : Continuous Φ) (a b c₁ c₂ y y' : ℝ) :
    ∫ x in a..b, Φ x ^ 2 * (Real.sin (c₁ + x * y) - Real.sin (c₂ + x * y'))
      = (Real.sin c₁ * ∫ x in a..b, Φ x ^ 2 * Real.cos (x * y))
        + (Real.cos c₁ * ∫ x in a..b, Φ x ^ 2 * Real.sin (x * y))
        - ((Real.sin c₂ * ∫ x in a..b, Φ x ^ 2 * Real.cos (x * y'))
          + (Real.cos c₂ * ∫ x in a..b, Φ x ^ 2 * Real.sin (x * y'))) := by
  have e : ∀ x, Φ x ^ 2 * (Real.sin (c₁ + x * y) - Real.sin (c₂ + x * y'))
      = (Real.sin c₁ * (Φ x ^ 2 * Real.cos (x * y)) + Real.cos c₁ * (Φ x ^ 2 * Real.sin (x * y)))
        - (Real.sin c₂ * (Φ x ^ 2 * Real.cos (x * y'))
            + Real.cos c₂ * (Φ x ^ 2 * Real.sin (x * y'))) := by
    intro x; rw [Real.sin_add, Real.sin_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- O₁-type exact evaluation with phases: for θ := y − y' ≠ 0, T ≥ 0, ψ := φ − φ'. -/
lemma sub_mul_AminusPh_eq (hT : 0 ≤ T) (hΦ : Continuous Φ) {y y' : ℝ} (hθ : y - y' ≠ 0)
    (φ φ' : ℝ) :
    (y - y') * AminusPh Φ T y y' φ φ'
      = (Real.sin ((y - y') * (2 * T) - (φ - φ')) * Cm Φ T y
          + Real.cos ((y - y') * (2 * T) - (φ - φ')) * Sm Φ T y
          - (Real.sin ((y - y') * T - (φ - φ')) * Cm Φ T y'
            + Real.cos ((y - y') * T - (φ - φ')) * Sm Φ T y'))
        + (Real.sin ((y - y') * (2 * T) - (φ - φ')) * Cp Φ T y'
          + Real.cos ((y - y') * (2 * T) - (φ - φ')) * Sp Φ T y'
          - (Real.sin ((y - y') * T - (φ - φ')) * Cp Φ T y
            + Real.cos ((y - y') * T - (φ - φ')) * Sp Φ T y)) := by
  unfold AminusPh Cm Sm Cp Sp
  have hcont : Continuous fun x => Φ x ^ 2 * ((y - y') *
      Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) := by
    have := continuous_Jker_offset_ph (y - y') y (φ - φ') T; fun_prop
  rw [← integral_const_mul]
  have e1 : ∀ x, (y - y') * (Φ x ^ 2 *
      Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T)))
      = Φ x ^ 2 * ((y - y') *
          Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) := by
    intro x; ring
  simp_rw [e1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hL : ∫ x in (-T)..0, Φ x ^ 2 * ((y - y') *
      Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T)))
      = ∫ x in (-T)..0, Φ x ^ 2 * (Real.sin (((y - y') * (2 * T) - (φ - φ')) + x * y)
          - Real.sin (((y - y') * T - (φ - φ')) + x * y')) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at hx
    simp only
    congr 1
    rw [max_eq_left (by linarith [hx.2]), min_eq_right (by linarith [hx.2]), Jker_of_ne hθ,
      mul_div_cancel₀ _ hθ]
    congr 1
    · rw [show (y - y') * (2 * T) + (x * y - (φ - φ')) =
            ((y - y') * (2 * T) - (φ - φ')) + x * y by ring]
    · rw [show (y - y') * (T - x) + (x * y - (φ - φ')) =
            ((y - y') * T - (φ - φ')) + x * y' by ring]
  have hR : ∫ x in (0:ℝ)..T, Φ x ^ 2 * ((y - y') *
      Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T)))
      = ∫ x in (0:ℝ)..T, Φ x ^ 2 * (Real.sin (((y - y') * (2 * T) - (φ - φ')) + x * y')
          - Real.sin (((y - y') * T - (φ - φ')) + x * y)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    simp only
    congr 1
    rw [max_eq_right (by linarith [hx.1]), min_eq_left (by linarith [hx.1]), Jker_of_ne hθ,
      mul_div_cancel₀ _ hθ]
    congr 1
    · rw [show (y - y') * (2 * T - x) + (x * y - (φ - φ')) =
            ((y - y') * (2 * T) - (φ - φ')) + x * y' by ring]
    · rw [show (y - y') * T + (x * y - (φ - φ')) =
            ((y - y') * T - (φ - φ')) + x * y by ring]
  rw [hL, hR, integral_sq_mul_sin_sub_sin hΦ, integral_sq_mul_sin_sub_sin hΦ]

/-- **𝒪₁, per pair, exact** (§5.4): for θ := y − y' ≠ 0 and T ≥ 0. -/
lemma sub_mul_Aminus_eq (hT : 0 ≤ T) (hΦ : Continuous Φ) {y y' : ℝ} (hθ : y - y' ≠ 0) :
    (y - y') * Aminus Φ T y y'
      = (Real.sin ((y - y') * (2 * T)) * Cm Φ T y + Real.cos ((y - y') * (2 * T)) * Sm Φ T y
          - (Real.sin ((y - y') * T) * Cm Φ T y' + Real.cos ((y - y') * T) * Sm Φ T y'))
        + (Real.sin ((y - y') * (2 * T)) * Cp Φ T y' + Real.cos ((y - y') * (2 * T)) * Sp Φ T y'
          - (Real.sin ((y - y') * T) * Cp Φ T y + Real.cos ((y - y') * T) * Sp Φ T y)) := by
  simpa [AminusPh_self, sub_zero] using sub_mul_AminusPh_eq hT hΦ hθ 0 0

/-- Each half-line moment is bounded by ∫_ℝ Φ² (the paper's |α_n^±| ≤ πbL, §5.4; we use the
cruder ≤ ∫Φ² = 2πbL, constants being immaterial). -/
lemma abs_halfMoment_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {a b : ℝ}
    (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ x in a..b, Φ x ^ 2 * g x| ≤ ∫ x, Φ x ^ 2 := by
  rw [intervalIntegral.integral_of_le hab]
  calc |∫ x in Ioc a b, Φ x ^ 2 * g x|
      ≤ ∫ x in Ioc a b, |Φ x ^ 2 * g x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc a b, Φ x ^ 2 := by
        apply setIntegral_mono_on ?_ hΦ2.integrableOn measurableSet_Ioc
        · intro x _
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          calc Φ x ^ 2 * |g x| ≤ Φ x ^ 2 * 1 := by gcongr; exact hg1 x
            _ = Φ x ^ 2 := mul_one _
        · exact (((by fun_prop : Continuous fun x => Φ x ^ 2 * g x).integrableOn_Icc
            (a := a) (b := b)).mono_set Ioc_subset_Icc_self).abs
    _ ≤ ∫ x, Φ x ^ 2 :=
        setIntegral_le_integral hΦ2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)

lemma abs_Cp_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Cp Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 hT _ (by fun_prop) fun x => Real.abs_cos_le_one _
lemma abs_Sp_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Sp Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 hT _ (by fun_prop) fun x => Real.abs_sin_le_one _
lemma abs_Cm_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Cm Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 (by linarith) _ (by fun_prop) fun x => Real.abs_cos_le_one _
lemma abs_Sm_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Sm Φ T y| ≤ ∫ x, Φ x ^ 2 :=
  abs_halfMoment_le hΦ hΦ2 (by linarith) _ (by fun_prop) fun x => Real.abs_sin_le_one _

end PairDecomp

/-! ## Applying H-MV on the prime-power frequencies  ([lem:MV], [eq:deltan]; §5.1, §5.4) -/

section MVapply
variable {C : ℝ}

/-- **[eq:deltan]** (§5.1): "consecutive prime powers n<n' satisfy
log(n'/n) ≥ log((n+1)/n) ≥ 1/(2n), so δ_n⁻¹ ≤ 2n" — in the admissible-weight form H-MV wants:
1/(2n) ≤ |log n − log m| for all distinct n, m ≥ 1 (no primality needed). -/
lemma inv_two_mul_le_abs_log_sub {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) :
    1 / (2 * (n:ℝ)) ≤ |Real.log n - Real.log m| := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hnm with h | h
  · -- n < m:  log m − log n ≥ 1 − n/m = (m−n)/m ≥ 1/(2n)
    have hm1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have hlog : 1 - ((m:ℝ) / n)⁻¹ ≤ Real.log ((m:ℝ) / n) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [inv_div, Real.log_div hm0.ne' hn0.ne'] at hlog
    have h2 : 1 / (2 * (n:ℝ)) ≤ (m - n) / m := by
      rw [div_le_div_iff₀ (by positivity) hm0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (by linarith : (0:ℝ) ≤ 2 * n - 1)]
    have h3 : ((m:ℝ) - n) / m = 1 - n / m := by field_simp
    rw [abs_sub_comm, abs_of_nonneg (by
      linarith [Real.log_le_log hn0 (by linarith : (n:ℝ) ≤ m)])]
    linarith
  · -- m < n:  log n − log m ≥ 1 − m/n = (n−m)/n ≥ 1/n ≥ 1/(2n)
    have hm1 : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    have hlog : 1 - ((n:ℝ) / m)⁻¹ ≤ Real.log ((n:ℝ) / m) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    rw [inv_div, Real.log_div hn0.ne' hm0.ne'] at hlog
    have h2 : 1 / (2 * (n:ℝ)) ≤ (n - m) / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]
      nlinarith
    have h3 : ((n:ℝ) - m) / n = 1 - m / n := by field_simp
    rw [abs_of_nonneg (by linarith [Real.log_le_log hm0 (by linarith : (m:ℝ) ≤ n)])]
    linarith

/-- **H-MV on the prime-power frequencies** ([lem:MV] with [eq:deltan], §5.1: "We apply this with
{λ_r} = {log n : n ≤ X a prime power}" — we index by all n ∈ primeRange X, harmless since the weights
will carry a factor Λ(n)): for complex weights x, z, frequencies y_n = log n and admissible spacing
δ_n = 1/(2n),  ‖Σ_{n≠m} x_n conj(z_m)/(y_n−y_m)‖ ≤ C (Σ 2n‖x_n‖²)^{1/2} (Σ 2n‖z_n‖²)^{1/2}. -/
lemma MV_primeRange (hMV : Zeta23.MVHilbert C) (X : ℝ) (x z : ℕ → ℂ) :
    ‖∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))‖
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, ‖x n‖ ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, ‖z n‖ ^ 2 * (2 * n)) := by
  set S := primeRange X with hS
  have key := hMV S (fun r : S => Real.log ((r:ℕ):ℝ)) (fun r : S => 1 / (2 * ((r:ℕ):ℝ)))
    (fun r => x r) (fun r => z r) ?_ ?_ ?_
  · have e1 : (∑ r : S, ∑ s : S, if r = s then (0:ℂ) else
        x r * conj (z s) / ((Real.log ((r:ℕ):ℝ) - Real.log ((s:ℕ):ℝ) : ℝ) : ℂ))
        = ∑ n ∈ S, ∑ m ∈ S, (if n = m then (0:ℂ) else
            x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ)) := by
      simp_rw [Subtype.ext_iff]
      rw [Finset.sum_coe_sort S (fun n => ∑ s : S, if n = (s:ℕ) then (0:ℂ) else
            x n * conj (z s) / ((Real.log n - Real.log ((s:ℕ):ℝ) : ℝ) : ℂ))]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact Finset.sum_coe_sort S (fun m => if n = m then (0:ℂ) else
            x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))
    have e2 : ∀ (w : ℕ → ℂ), (∑ r : S, ‖w r‖ ^ 2 / (1 / (2 * ((r:ℕ):ℝ))))
        = ∑ n ∈ S, ‖w n‖ ^ 2 * (2 * n) := by
      intro w
      rw [Finset.sum_coe_sort S (fun n => ‖w n‖ ^ 2 / (1 / (2 * (n:ℝ))))]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_div_eq_mul_div, div_one]
    rw [e1, e2 x, e2 z] at key
    exact key
  · intro r s hrs
    apply Subtype.ext
    have hr : (0:ℝ) < ((r:ℕ):ℝ) := by exact_mod_cast one_le_of_mem_primeRange r.2
    have hs : (0:ℝ) < ((s:ℕ):ℝ) := by exact_mod_cast one_le_of_mem_primeRange s.2
    have : ((r:ℕ):ℝ) = ((s:ℕ):ℝ) := Real.log_injOn_pos (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hs) hrs
    exact_mod_cast this
  · intro r
    have hr : (0:ℝ) < ((r:ℕ):ℝ) := by exact_mod_cast one_le_of_mem_primeRange r.2
    positivity
  · intro r s hrs
    exact inv_two_mul_le_abs_log_sub (one_le_of_mem_primeRange r.2)
      (one_le_of_mem_primeRange s.2) (fun h => hrs (Subtype.ext h))

/-- H-MV with a per-index phase: for real weights u, v and phases φv, both trig sums
Σ_{n≠m} u_n v_m·trig(cc(y_n−y_m) − (φv_n − φv_m))/(y_n−y_m) obey the H-MV bound. -/
lemma MV_real_ph (hMV : Zeta23.MVHilbert C) (X cc : ℝ) (u v φv : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.cos (cc * (Real.log n - Real.log m) - (φv n - φv m))
          / (Real.log n - Real.log m))|
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, u n ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, v n ^ 2 * (2 * n)) ∧
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.sin (cc * (Real.log n - Real.log m) - (φv n - φv m))
          / (Real.log n - Real.log m))|
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, u n ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, v n ^ 2 * (2 * n)) := by
  set x : ℕ → ℂ := fun n => (u n : ℂ)
    * Complex.exp ((cc * Real.log n - φv n : ℝ) * Complex.I) with hx
  set z : ℕ → ℂ := fun n => (v n : ℂ)
    * Complex.exp ((cc * Real.log n - φv n : ℝ) * Complex.I) with hz
  have key := MV_primeRange hMV X x z
  have hnx : ∀ n, ‖x n‖ ^ 2 = u n ^ 2 := by
    intro n
    simp only [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hnz : ∀ n, ‖z n‖ ^ 2 = v n ^ 2 := by
    intro n
    simp only [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [hnx, hnz] at key
  have hprod : ∀ n m, x n * conj (z m)
      = ((u n * v m : ℝ) : ℂ)
        * Complex.exp ((cc * (Real.log n - Real.log m) - (φv n - φv m) : ℝ) * Complex.I) := by
    intro n m
    have harg : ((cc * Real.log n - φv n : ℝ) : ℂ) * Complex.I
        + ((cc * Real.log m - φv m : ℝ) : ℂ) * (starRingEnd ℂ) Complex.I
        = ((cc * (Real.log n - Real.log m) - (φv n - φv m) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.conj_I]; push_cast; ring
    simp only [hx, hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [mul_mul_mul_comm, ← Complex.exp_add, harg]
    push_cast; ring
  have hre : (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))).re
      = ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.cos (cc * (Real.log n - Real.log m) - (φv n - φv m))
          / (Real.log n - Real.log m)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · simp
    · rw [hprod, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))).im
      = ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.sin (cc * (Real.log n - Real.log m) - (φv n - φv m))
          / (Real.log n - Real.log m)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · simp
    · rw [hprod, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  constructor
  · rw [← hre]; exact (Complex.abs_re_le_norm _).trans key
  · rw [← him]; exact (Complex.abs_im_le_norm _).trans key

/-- **Real form used for 𝒪₁** (§5.4): phase-free specialisation of `MV_real_ph`. -/
lemma MV_real (hMV : Zeta23.MVHilbert C) (X c : ℝ) (u v : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.cos (c * (Real.log n - Real.log m)) / (Real.log n - Real.log m))|
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, u n ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, v n ^ 2 * (2 * n)) ∧
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        u n * v m * Real.sin (c * (Real.log n - Real.log m)) / (Real.log n - Real.log m))|
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, u n ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, v n ^ 2 * (2 * n)) := by
  simpa using MV_real_ph hMV X c u v (fun _ => 0)

end MVapply

/-- Diagonal / off-diagonal split of a double sum. -/
lemma sum_sum_eq_diag_add_offdiag (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ S, ∑ m ∈ S, f n m
      = ∑ n ∈ S, f n n + ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else f n m) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have e : ∀ m, f n m = (if n = m then f n m else 0) + (if n = m then 0 else f n m) := by
    intro m; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hn]

/-! ## Weighted / phased O₁ (generic in w, φ) -/

section WeightedO1
variable {Φ : ℝ → ℝ} {T : ℝ}

/-- H-MV size bookkeeping for a general weight (mirror of MV_size_le₂): if |M_n| ≤ W on the range then
  C·√(Σ (w_n M_n)²·2n)·√(Σ w_n²·2n) ≤ 2CW·Σ w_n² n   (both slot orders). -/
lemma MV_size_le_w {C : ℝ} (hC : 0 ≤ C) (X : ℝ) (w : ℕ → ℝ) {M : ℕ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hM : ∀ n ∈ primeRange X, |M n| ≤ W) :
    C * Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n))
        * Real.sqrt (∑ n ∈ primeRange X, w n ^ 2 * (2 * n))
      ≤ 2 * C * W * ∑ n ∈ primeRange X, w n ^ 2 * n ∧
    C * Real.sqrt (∑ n ∈ primeRange X, w n ^ 2 * (2 * n))
        * Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n))
      ≤ 2 * C * W * ∑ n ∈ primeRange X, w n ^ 2 * n := by
  set S := ∑ n ∈ primeRange X, w n ^ 2 * n with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h2S : ∑ n ∈ primeRange X, w n ^ 2 * (2 * n) = 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hMS : ∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n) ≤ W ^ 2 * (2 * S) := by
    rw [← h2S, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hM2 : M n ^ 2 ≤ W ^ 2 := by
      rw [← sq_abs (M n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM n hn) 2
    have hnn : 0 ≤ w n ^ 2 * (2 * n) := mul_nonneg (sq_nonneg _) (by positivity)
    calc (w n * M n) ^ 2 * (2 * n) = M n ^ 2 * (w n ^ 2 * (2 * n)) := by ring
      _ ≤ W ^ 2 * (w n ^ 2 * (2 * n)) := mul_le_mul_of_nonneg_right hM2 hnn
  have hs1 : Real.sqrt (∑ n ∈ primeRange X, w n ^ 2 * (2 * n)) = Real.sqrt (2 * S) := by rw [h2S]
  have hs2 : Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n)) ≤ W * Real.sqrt (2 * S) := by
    calc Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n))
        ≤ Real.sqrt (W ^ 2 * (2 * S)) := Real.sqrt_le_sqrt hMS
      _ = W * Real.sqrt (2 * S) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hW]
  have hsq : Real.sqrt (2 * S) * Real.sqrt (2 * S) = 2 * S := Real.mul_self_sqrt (by positivity)
  have h2Snn : 0 ≤ Real.sqrt (2 * S) := Real.sqrt_nonneg _
  constructor
  · rw [hs1]
    calc C * Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n)) * Real.sqrt (2 * S)
        ≤ C * (W * Real.sqrt (2 * S)) * Real.sqrt (2 * S) := by
          apply mul_le_mul_of_nonneg_right _ h2Snn
          exact mul_le_mul_of_nonneg_left hs2 hC
      _ = C * W * (Real.sqrt (2 * S) * Real.sqrt (2 * S)) := by ring
      _ = 2 * C * W * S := by rw [hsq]; ring
  · rw [hs1]
    calc C * Real.sqrt (2 * S) * Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n))
        ≤ C * Real.sqrt (2 * S) * (W * Real.sqrt (2 * S)) :=
          mul_le_mul_of_nonneg_left hs2 (mul_nonneg hC h2Snn)
      _ = C * W * (Real.sqrt (2 * S) * Real.sqrt (2 * S)) := by ring
      _ = 2 * C * W * S := by rw [hsq]; ring

/-- One H-MV application with a bounded multiplier M (|M_n| ≤ W := ∫Φ²) in either slot and either
trig function: the four shapes of off-diagonal sums met in 𝒪₁ are each ≤ 2CW·Σ w_n² n. -/
lemma MV_four {C : ℝ} (hMV : Zeta23.MVHilbert C) (hC : 0 ≤ C) (X cc : ℝ) (w φ : ℕ → ℝ)
    {M : ℕ → ℝ} {W : ℝ} (hW : 0 ≤ W) (hM : ∀ n ∈ primeRange X, |M n| ≤ W) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        w n * M n * w m * Real.sin (cc * (Real.log n - Real.log m) - (φ n - φ m))
          / (Real.log n - Real.log m))| ≤ 2 * C * W * ∑ n ∈ primeRange X, w n ^ 2 * n ∧
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        w n * M n * w m * Real.cos (cc * (Real.log n - Real.log m) - (φ n - φ m))
          / (Real.log n - Real.log m))| ≤ 2 * C * W * ∑ n ∈ primeRange X, w n ^ 2 * n ∧
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        w n * (w m * M m) * Real.sin (cc * (Real.log n - Real.log m) - (φ n - φ m))
          / (Real.log n - Real.log m))| ≤ 2 * C * W * ∑ n ∈ primeRange X, w n ^ 2 * n ∧
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
        w n * (w m * M m) * Real.cos (cc * (Real.log n - Real.log m) - (φ n - φ m))
          / (Real.log n - Real.log m))| ≤ 2 * C * W * ∑ n ∈ primeRange X, w n ^ 2 * n := by
  have hL := MV_real_ph hMV X cc (fun k => w k * M k) (fun k => w k) φ
  have hR := MV_real_ph hMV X cc (fun k => w k) (fun k => w k * M k) φ
  have hsz := MV_size_le_w hC X w hW hM
  exact ⟨hL.2.trans hsz.1, hL.1.trans hsz.1, hR.2.trans hsz.2, hR.1.trans hsz.2⟩

/-- **𝒪₁ for Q** (mirror of O1_bound): the exact evaluation sub_mul_AminusPh_eq splits
Σ_{n≠m} w_n w_m A⁻_ph into eight off-diagonal trigonometric sums, each an H-MV sum with one bounded
multiplier (C^∓, S^∓, all ≤ ∫Φ² in modulus):  |Σ_{n≠m} w_n w_m A⁻_ph| ≤ 16·C·(∫Φ²)·Σ_n w_n² n. -/
theorem O1_bound_w {C : ℝ} (hMV : Zeta23.MVHilbert C) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (X : ℝ) (w φ : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℝ) else w n * w m
          * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m))|
      ≤ 16 * C * (∫ x, Φ x ^ 2) * ∑ n ∈ primeRange X, w n ^ 2 * n := by
  set W : ℝ := ∫ x, Φ x ^ 2 with hW
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  set S : ℝ := ∑ n ∈ primeRange X, w n ^ 2 * n with hSdef
  set S1 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * Cm Φ T (Real.log n) * w m
      * Real.sin ((2 * T) * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS1
  set S2 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * Sm Φ T (Real.log n) * w m
      * Real.cos ((2 * T) * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS2
  set S3 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * (w m * Cm Φ T (Real.log m))
      * Real.sin (T * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS3
  set S4 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * (w m * Sm Φ T (Real.log m))
      * Real.cos (T * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS4
  set S5 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * (w m * Cp Φ T (Real.log m))
      * Real.sin ((2 * T) * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS5
  set S6 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * (w m * Sp Φ T (Real.log m))
      * Real.cos ((2 * T) * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS6
  set S7 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * Cp Φ T (Real.log n) * w m
      * Real.sin (T * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS7
  set S8 : ℝ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
    w n * Sp Φ T (Real.log n) * w m
      * Real.cos (T * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m)) with hS8
  have hsplit : ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
      (if n = m then (0:ℝ) else w n * w m
        * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m))
      = S1 + S2 - S3 - S4 + S5 + S6 - S7 - S8 := by
    rw [hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [if_neg hnm]
      have hθ : Real.log n - Real.log m ≠ 0 := by
        have hn1 := one_le_of_mem_primeRange hn
        have hm1 := one_le_of_mem_primeRange hm
        have hinj : Real.log n ≠ Real.log m := by
          rcases lt_or_gt_of_ne hnm with hlt | hgt
          · exact ne_of_lt (Real.log_lt_log (by exact_mod_cast hn1) (by exact_mod_cast hlt))
          · exact ne_of_gt (Real.log_lt_log (by exact_mod_cast hm1) (by exact_mod_cast hgt))
        exact sub_ne_zero.mpr hinj
      have hA := sub_mul_AminusPh_eq (Φ := Φ) hT hΦ hθ (φ n) (φ m)
      have hAm : AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)
          = ((Real.sin ((Real.log n - Real.log m) * (2 * T) - (φ n - φ m)) * Cm Φ T (Real.log n)
              + Real.cos ((Real.log n - Real.log m) * (2 * T) - (φ n - φ m)) * Sm Φ T (Real.log n)
              - (Real.sin ((Real.log n - Real.log m) * T - (φ n - φ m)) * Cm Φ T (Real.log m)
                + Real.cos ((Real.log n - Real.log m) * T - (φ n - φ m)) * Sm Φ T (Real.log m)))
            + (Real.sin ((Real.log n - Real.log m) * (2 * T) - (φ n - φ m)) * Cp Φ T (Real.log m)
              + Real.cos ((Real.log n - Real.log m) * (2 * T) - (φ n - φ m)) * Sp Φ T (Real.log m)
              - (Real.sin ((Real.log n - Real.log m) * T - (φ n - φ m)) * Cp Φ T (Real.log n)
                + Real.cos ((Real.log n - Real.log m) * T - (φ n - φ m)) * Sp Φ T (Real.log n))))
            / (Real.log n - Real.log m) := by
        rw [eq_div_iff hθ, mul_comm]
        exact hA
      rw [hAm, mul_comm ((2 : ℝ) * T) (Real.log n - Real.log m),
        mul_comm T (Real.log n - Real.log m)]
      field_simp
      ring
  have hw_Cm : ∀ n ∈ primeRange X, |Cm Φ T (Real.log n)| ≤ W := fun n _ => abs_Cm_le hT hΦ hΦ2 _
  have hw_Sm : ∀ n ∈ primeRange X, |Sm Φ T (Real.log n)| ≤ W := fun n _ => abs_Sm_le hT hΦ hΦ2 _
  have hw_Cp : ∀ n ∈ primeRange X, |Cp Φ T (Real.log n)| ≤ W := fun n _ => abs_Cp_le hT hΦ hΦ2 _
  have hw_Sp : ∀ n ∈ primeRange X, |Sp Φ T (Real.log n)| ≤ W := fun n _ => abs_Sp_le hT hΦ hΦ2 _
  have h2Cm := MV_four hMV hC X (2 * T) w φ hW0 hw_Cm
  have h2Sm := MV_four hMV hC X (2 * T) w φ hW0 hw_Sm
  have h2Cp := MV_four hMV hC X (2 * T) w φ hW0 hw_Cp
  have h2Sp := MV_four hMV hC X (2 * T) w φ hW0 hw_Sp
  have h1Cm := MV_four hMV hC X T w φ hW0 hw_Cm
  have h1Sm := MV_four hMV hC X T w φ hW0 hw_Sm
  have h1Cp := MV_four hMV hC X T w φ hW0 hw_Cp
  have h1Sp := MV_four hMV hC X T w φ hW0 hw_Sp
  have hb1 : |S1| ≤ 2 * C * W * S := h2Cm.1
  have hb2 : |S2| ≤ 2 * C * W * S := h2Sm.2.1
  have hb3 : |S3| ≤ 2 * C * W * S := h1Cm.2.2.1
  have hb4 : |S4| ≤ 2 * C * W * S := h1Sm.2.2.2
  have hb5 : |S5| ≤ 2 * C * W * S := h2Cp.2.2.1
  have hb6 : |S6| ≤ 2 * C * W * S := h2Sp.2.2.2
  have hb7 : |S7| ≤ 2 * C * W * S := h1Cp.1
  have hb8 : |S8| ≤ 2 * C * W * S := h1Sp.2.1
  rw [hsplit]
  have habs : |S1 + S2 - S3 - S4 + S5 + S6 - S7 - S8|
      ≤ |S1| + |S2| + |S3| + |S4| + |S5| + |S6| + |S7| + |S8| := by
    have t1 := abs_add_le S1 S2
    have t2 := abs_sub (S1 + S2) S3
    have t3 := abs_sub (S1 + S2 - S3) S4
    have t4 := abs_add_le (S1 + S2 - S3 - S4) S5
    have t5 := abs_add_le (S1 + S2 - S3 - S4 + S5) S6
    have t6 := abs_sub (S1 + S2 - S3 - S4 + S5 + S6) S7
    have t7 := abs_sub (S1 + S2 - S3 - S4 + S5 + S6 - S7) S8
    linarith
  calc |S1 + S2 - S3 - S4 + S5 + S6 - S7 - S8|
      ≤ |S1| + |S2| + |S3| + |S4| + |S5| + |S6| + |S7| + |S8| := habs
    _ ≤ 8 * (2 * C * W * S) := by linarith
    _ = 16 * C * W * S := by ring


end WeightedO1

/-! ## Weighted cosine polynomials (generic in w, φ) -/

section CosPoly
variable {Φ : ℝ → ℝ} {T : ℝ}

def cosPolyPh (X : ℝ) (w φ : ℕ → ℝ) (τ : ℝ) : ℝ :=
  ∑ n ∈ primeRange X, w n * Real.cos (τ * Real.log n - φ n)

/-- **[eq:MPP] for Q** (mirror of Mform_PXc_PXc): bilinearity, the per-pair phased
decomposition Mform_cos_cos_ph, and the diagonal/off-diagonal split:
  𝓜[Q,Q] = ½ ( Σ_n w_n² A⁻(y_n,y_n) + Σ_{n≠m} w_n w_m A⁻_ph + Σ_{n,m} w_n w_m A⁺_ph ). -/
lemma Mform_cosPolyPh (hT : 0 ≤ T) (hΦ : Continuous Φ) (X : ℝ) (w φ : ℕ → ℝ) :
    Mform Φ T (cosPolyPh X w φ) (cosPolyPh X w φ)
      = (1 / 2) *
        ((∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
          + (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              (if n = m then (0:ℝ) else w n * w m
                * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)))
          + ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              w n * w m * AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)) := by
  have h1 : Mform Φ T (cosPolyPh X w φ) (cosPolyPh X w φ) =
      ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, w n * w m *
        Mform Φ T (fun τ => Real.cos (τ * Real.log n - φ n))
          (fun τ => Real.cos (τ * Real.log m - φ m)) := by
    unfold Mform
    have hpt : ∀ q : ℝ × ℝ, Φ (q.1 - q.2) ^ 2 * cosPolyPh X w φ q.1 * cosPolyPh X w φ q.2
        = ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
            w n * w m *
            (Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * Real.log n - φ n)
              * Real.cos (q.2 * Real.log m - φ m)) := by
      intro q
      unfold cosPolyPh
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [hpt]
    have hint : ∀ n m : ℕ, Integrable (fun q : ℝ × ℝ =>
        w n * w m *
        (Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * Real.log n - φ n)
          * Real.cos (q.2 * Real.log m - φ m)))
        (volume.restrict (Icc T (2 * T) ×ˢ Icc T (2 * T))) := fun n m =>
      (Mform_integrableOn hΦ (u := fun τ => Real.cos (τ * Real.log n - φ n))
        (v := fun τ => Real.cos (τ * Real.log m - φ m)) (by fun_prop) (by fun_prop)).const_mul _
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hint n m))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ (fun m _ => hint n m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
  rw [h1]
  simp_rw [Mform_cos_cos_ph hT hΦ]
  have e : ∀ n m : ℕ, w n * w m *
      ((AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)
        + AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)) / 2)
      = (1 / 2) * (w n * w m * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m))
        + (1 / 2) * (w n * w m * AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)) := by
    intro n m; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA := sum_sum_eq_diag_add_offdiag (primeRange X)
    (fun n m => w n * w m * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m))
  have hdiag : ∑ n ∈ primeRange X, w n * w n * AminusPh Φ T (Real.log n) (Real.log n) (φ n) (φ n)
      = ∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [AminusPh_self]
    ring
  rw [hA, hdiag]
  ring

/-- **𝒟 for Q** (mirror of diag_estimate): with ∫Φ²cos(xy) = 2πg(y) [eq:Phi2FT],
  |½ Σ w_n² A⁻(y_n,y_n) − πT Σ w_n² g(y_n)| ≤ ½ (Σ w_n²) ∫Φ²|x|. -/
lemma diag_estimate_w (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2)
    (hΦabs : Integrable fun x => Φ x ^ 2 * |x|) {g : ℝ → ℝ}
    (hFT : ∀ y, ∫ x, Φ x ^ 2 * Real.cos (x * y) = 2 * π * g y) (X : ℝ) (w : ℕ → ℝ) :
    |(1 / 2) * (∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
        - π * T * ∑ n ∈ primeRange X, w n ^ 2 * g (Real.log n)|
      ≤ (1 / 2) * (∑ n ∈ primeRange X, w n ^ 2) * ∫ x, Φ x ^ 2 * |x| := by
  have e : (1 / 2) * (∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
        - π * T * ∑ n ∈ primeRange X, w n ^ 2 * g (Real.log n)
      = (1 / 2) * ∑ n ∈ primeRange X, w n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n)) := by
    simp_rw [hFT]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |∑ n ∈ primeRange X, w n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n))|
      ≤ ∑ n ∈ primeRange X, |w n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ primeRange X, w n ^ 2 * ∫ x, Φ x ^ 2 * |x| := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_Aminus_diag_sub_le hT hΦ hΦ2 hΦabs _) (sq_nonneg _)
    _ = (∑ n ∈ primeRange X, w n ^ 2) * ∫ x, Φ x ^ 2 * |x| := by rw [Finset.sum_mul]

/-- for n ∈ primeRange X: either n = 1 (where the weight vanishes) or 2 ≤ n. -/
lemma w_eq_zero_or_two_le {w : ℕ → ℝ} (hw1 : w 1 = 0) {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) :
    w n = 0 ∨ 2 ≤ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · left
    have : n = 1 := by have := one_le_of_mem_primeRange hn; omega
    subst this; exact hw1
  · exact Or.inr h

/-- **𝒪₂ for Q** (mirror of O2_estimate; "since y_n + y_m ≥ 2 log 2 the second inner
integral is O(1)"):  |Σ_{n,m} w_n w_m A⁺_ph| ≤ (∫Φ²/log 2)·(Σ w_n)², for w ≥ 0 with w 1 = 0. -/
lemma O2_estimate_w (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (X T : ℝ)
    {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : w 1 = 0) (φ : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        w n * w m * AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)|
      ≤ (∫ x, Φ x ^ 2) / Real.log 2 * (∑ n ∈ primeRange X, w n) ^ 2 := by
  have hW : 0 ≤ ∫ x, Φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hper : ∀ n ∈ primeRange X, ∀ m ∈ primeRange X,
      |w n * w m * AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)|
        ≤ w n * w m * ((∫ x, Φ x ^ 2) / Real.log 2) := by
    intro n hn m hm
    rw [abs_mul, abs_mul, abs_of_nonneg (hw0 n), abs_of_nonneg (hw0 m)]
    rcases w_eq_zero_or_two_le hw1 hn with h0 | hn2
    · simp [h0]
    rcases w_eq_zero_or_two_le hw1 hm with h0 | hm2
    · simp [h0]
    have hyn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hym : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have hpos : 0 < Real.log n + Real.log m := by linarith
    have hA : |AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)|
        ≤ (∫ x, Φ x ^ 2) / Real.log 2 := by
      calc |AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)|
          ≤ 2 / (Real.log n + Real.log m) * ∫ x, Φ x ^ 2 := abs_AplusPh_le hΦ hΦ2 hpos _ _
        _ ≤ 2 / (2 * Real.log 2) * ∫ x, Φ x ^ 2 := by gcongr; linarith
        _ = (∫ x, Φ x ^ 2) / Real.log 2 := by field_simp
    exact mul_le_mul_of_nonneg_left hA (mul_nonneg (hw0 n) (hw0 m))
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hper n hn m hm) ?_
  refine le_of_eq ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring


end CosPoly

/-! ## General complex-weight `[prop:PP]` (`PcDir`, arbitrary `c : ℕ → ℂ` with `c 1 = 0`) -/

section ComplexWeightPP

/-- `Re c · cos θ + Im c · sin θ = ‖c‖ · cos(θ − arg c)`. -/
lemma re_mul_cos_add_im_mul_sin (z : ℂ) (θ : ℝ) :
    z.re * Real.cos θ + z.im * Real.sin θ = ‖z‖ * Real.cos (θ - z.arg) := by
  have h1 : ‖z‖ * Real.cos z.arg = z.re := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  have h2 : ‖z‖ * Real.sin z.arg = z.im := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
  rw [Real.cos_sub, ← h1, ← h2]
  ring

/-- The general weight `w_N := ‖c_N‖/√N`. -/
def wcoef (c : ℕ → ℂ) (n : ℕ) : ℝ := ‖c n‖ / Real.sqrt n

lemma wcoef_nonneg (c : ℕ → ℂ) (n : ℕ) : 0 ≤ wcoef c n :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

lemma wcoef_sq (c : ℕ → ℂ) (n : ℕ) : wcoef c n ^ 2 = ‖c n‖ ^ 2 / n := by
  unfold wcoef
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma wcoef_sq_mul {c : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n) : wcoef c n ^ 2 * n = ‖c n‖ ^ 2 := by
  rw [wcoef_sq]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

lemma wcoef_one {c : ℕ → ℂ} (hc1 : c 1 = 0) : wcoef c 1 = 0 := by
  simp [wcoef, hc1]

/-- Magnitude/phase form: `PcDir X c τ = (1/π) Σ_N w_N · cos(τ·log N − arg c_N)`. -/
lemma PcDir_eq_sum (c : ℕ → ℂ) (X τ : ℝ) :
    PcDir X c τ = (1 / π) * ∑ n ∈ primeRange X, wcoef c n * Real.cos (τ * Real.log n - (c n).arg) := by
  unfold PcDir primeRange wcoef
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [re_mul_cos_add_im_mul_sin]
  ring

/-- `[eq:MPP]` for `PcDir`: `𝓜[P_c, P_c] = (1/2π²)·(𝒟 + 𝒪₁ + 𝒪₂)`. -/
lemma Mform_PcDir_PcDir {Φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hΦ : Continuous Φ) (c : ℕ → ℂ) (X : ℝ) :
    Mform Φ T (PcDir X c) (PcDir X c)
      = (1 / (2 * π ^ 2)) *
        ((∑ n ∈ primeRange X, wcoef c n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
          + (∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              (if n = m then (0 : ℝ) else wcoef c n * wcoef c m
                * AminusPh Φ T (Real.log n) (Real.log m) (c n).arg (c m).arg))
          + ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
              wcoef c n * wcoef c m
                * AplusPh Φ T (Real.log n) (Real.log m) (c n).arg (c m).arg) := by
  have hP : PcDir X c = fun τ => (1 / π) * cosPolyPh X (wcoef c) (fun n => (c n).arg) τ := by
    funext τ; rw [PcDir_eq_sum]; rfl
  rw [hP, Mform_const_mul_left, Mform_const_mul_right, Mform_cosPolyPh hT hΦ]
  ring

/-- Single-constant form for `prop_PP_c'`. -/
def KPP (C cϱ : ℝ) : ℝ := (1 / (2 * π ^ 2)) * ((8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2)

/-- **[prop:PP] for an arbitrary complex-weight Dirichlet polynomial `PcDir` — three-term form.**
Non-asymptotic: holds for any single `(p, F)` satisfying `LocalHypsCore`, `T ≥ 1`, `MVHilbert C`
(`C ≥ 0`), and any `c : ℕ → ℂ` with `c 1 = 0`. -/
theorem prop_PP_c {C cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hMV : Zeta23.MVHilbert C) (hC : 0 ≤ C) (hF : LocalHypsCore cϱ p F)
    (hT : 1 ≤ p.T) (c : ℕ → ℂ) (hc1 : c 1 = 0) :
    |Mform F.Phi p.T (PcDir p.X c) (PcDir p.X c)
        - p.T / π * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n * F.g (Real.log n)|
      ≤ (1 / (2 * π ^ 2)) * (8 + 8 * cϱ) * p.L * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n)
        + (1 / (2 * π ^ 2)) * (32 * π) * C * p.L * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2)
        + (1 / (2 * π ^ 2)) * (2 * π / Real.log 2) * p.L
            * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) ^ 2 := by
  show |Mform F.Phi p.T (PcDir p.X c) (PcDir p.X c)
        - p.T / π * ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n * F.g (Real.log n)|
      ≤ (1 / (2 * π ^ 2)) * (8 + 8 * cϱ) * p.L * (∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n)
        + (1 / (2 * π ^ 2)) * (32 * π) * C * p.L * (∑ n ∈ primeRange p.X, ‖c n‖ ^ 2)
        + (1 / (2 * π ^ 2)) * (2 * π / Real.log 2) * p.L
            * (∑ n ∈ primeRange p.X, ‖c n‖ / Real.sqrt n) ^ 2
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hT0 : 0 ≤ p.T := by linarith
  have hL8 : 8 ≤ p.L := hF.eight_le_L
  have hL1 : 1 ≤ p.L := by linarith
  have hΦc : Continuous F.Phi := hF.Phi_contDiff.continuous
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcϱ : 4 ≤ cϱ := hF.four_le_cϱ
  set W := ∫ x, F.Phi x ^ 2
  have hWle : W ≤ 2 * π * p.L := hF.integral_Phi_sq_le
  set ΛΦ := ∫ x, F.Phi x ^ 2 * |x|
  have hΛΦle : ΛΦ ≤ (8 + 8 * cϱ) * p.L := by
    have h1 := hF.integral_Phi_sq_mul_abs_le
    have hw : 1 ≤ p.w := hF.one_le_w
    have hcL : 0 ≤ cϱ * p.L := mul_nonneg (by linarith) (by linarith)
    have harg : 0 < cϱ * p.L / (4 * p.w) := by positivity
    have hlog : Real.log (cϱ * p.L / (4 * p.w)) ≤ cϱ * p.L / (4 * p.w) := by
      linarith [Real.log_le_sub_one_of_pos harg]
    have hfrac : cϱ * p.L / (4 * p.w) ≤ cϱ * p.L := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hcL (by linarith : (0 : ℝ) ≤ 4 * p.w - 1)]
    calc ΛΦ ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w)) := h1
      _ ≤ 8 + 8 * (cϱ * p.L) := by linarith
      _ ≤ 8 * p.L + 8 * (cϱ * p.L) := by linarith
      _ = (8 + 8 * cϱ) * p.L := by ring
  set A := ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n
  set B := ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2
  set S₁ := ∑ n ∈ primeRange p.X, ‖c n‖ / Real.sqrt n
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hwA : ∑ n ∈ primeRange p.X, wcoef c n ^ 2 = A :=
    Finset.sum_congr rfl fun n _ => wcoef_sq c n
  have hwB : ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * n = B :=
    Finset.sum_congr rfl fun n hn => wcoef_sq_mul (one_le_of_mem_primeRange hn)
  have hwS : ∑ n ∈ primeRange p.X, wcoef c n = S₁ := rfl
  have hwg : ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * F.g (Real.log n)
      = ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n * F.g (Real.log n) :=
    Finset.sum_congr rfl fun n _ => by rw [wcoef_sq]
  have hD := diag_estimate_w hT0 hΦc hF.Phi_sq_integrable hF.Phi_sq_mul_abs_integrable
    hF.Phi_sq_fourier p.X (wcoef c)
  have hO1 := O1_bound_w hMV hC hT0 hΦc hF.Phi_sq_integrable p.X (wcoef c) (fun n => (c n).arg)
  have hO2 := O2_estimate_w hΦc hF.Phi_sq_integrable p.X p.T (wcoef_nonneg c) (wcoef_one hc1)
    (fun n => (c n).arg)
  rw [hwA] at hD; rw [hwB] at hO1; rw [hwS] at hO2
  rw [Mform_PcDir_PcDir hT0 hΦc, ← hwg]
  set D := ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * Aminus F.Phi p.T (Real.log n) (Real.log n)
  set O1 := ∑ n ∈ primeRange p.X, ∑ m ∈ primeRange p.X,
    (if n = m then (0 : ℝ) else wcoef c n * wcoef c m
      * AminusPh F.Phi p.T (Real.log n) (Real.log m) (c n).arg (c m).arg)
  set O2 := ∑ n ∈ primeRange p.X, ∑ m ∈ primeRange p.X,
    wcoef c n * wcoef c m
      * AplusPh F.Phi p.T (Real.log n) (Real.log m) (c n).arg (c m).arg
  set G := ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * F.g (Real.log n)
  have hk : (0 : ℝ) < 1 / (2 * π ^ 2) := by positivity
  have bD : |1 / (2 * π ^ 2) * D - p.T / π * G| ≤ 1 / (2 * π ^ 2) * (8 + 8 * cϱ) * p.L * A := by
    have e : 1 / (2 * π ^ 2) * D - p.T / π * G = (1 / π ^ 2) * ((1 / 2) * D - π * p.T * G) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc 1 / π ^ 2 * |1 / 2 * D - π * p.T * G|
        ≤ 1 / π ^ 2 * ((1 / 2) * A * ΛΦ) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ 1 / π ^ 2 * ((1 / 2) * A * ((8 + 8 * cϱ) * p.L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛΦle (by positivity)) (by positivity)
      _ = 1 / (2 * π ^ 2) * (8 + 8 * cϱ) * p.L * A := by field_simp
  have bO1 : |1 / (2 * π ^ 2) * O1| ≤ 1 / (2 * π ^ 2) * (32 * π) * C * p.L * B := by
    rw [abs_mul, abs_of_pos hk]
    calc 1 / (2 * π ^ 2) * |O1|
        ≤ 1 / (2 * π ^ 2) * (16 * C * W * B) := mul_le_mul_of_nonneg_left hO1 hk.le
      _ ≤ 1 / (2 * π ^ 2) * (16 * C * (2 * π * p.L) * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWle (by positivity)) hB0) hk.le
      _ = 1 / (2 * π ^ 2) * (32 * π) * C * p.L * B := by ring
  have bO2 : |1 / (2 * π ^ 2) * O2| ≤ 1 / (2 * π ^ 2) * (2 * π / Real.log 2) * p.L * S₁ ^ 2 := by
    rw [abs_mul, abs_of_pos hk]
    calc 1 / (2 * π ^ 2) * |O2|
        ≤ 1 / (2 * π ^ 2) * (W / Real.log 2 * S₁ ^ 2) := mul_le_mul_of_nonneg_left hO2 hk.le
      _ ≤ 1 / (2 * π ^ 2) * ((2 * π * p.L) / Real.log 2 * S₁ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWle hlog2.le) (sq_nonneg _))
            hk.le
      _ = 1 / (2 * π ^ 2) * (2 * π / Real.log 2) * p.L * S₁ ^ 2 := by ring
  have split : 1 / (2 * π ^ 2) * (D + O1 + O2) - p.T / π * G
      = (1 / (2 * π ^ 2) * D - p.T / π * G) + 1 / (2 * π ^ 2) * O1 + 1 / (2 * π ^ 2) * O2 := by ring
  rw [split]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add bD bO1) bO2)

/-- Single-constant form of `prop_PP_c`. -/
theorem prop_PP_c' {C cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hMV : Zeta23.MVHilbert C) (hC : 0 ≤ C) (hF : LocalHypsCore cϱ p F)
    (hT : 1 ≤ p.T) (c : ℕ → ℂ) (hc1 : c 1 = 0) :
    |Mform F.Phi p.T (PcDir p.X c) (PcDir p.X c)
        - p.T / π * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n * F.g (Real.log n)|
      ≤ KPP C cϱ * p.L *
        ((∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n)
          + (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2)
          + (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) ^ 2) := by
  refine (prop_PP_c hMV hC hF hT c hc1).trans ?_
  set A := ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n
  set B := ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2
  set S₁ := ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hS0 : 0 ≤ S₁ ^ 2 := sq_nonneg _
  have hL : 0 ≤ p.L := hF.L_pos.le
  have hcϱ : 4 ≤ cϱ := hF.four_le_cϱ
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) ≤ 1 / (2 * π ^ 2) := by positivity
  have h1 : (0 : ℝ) ≤ 8 + 8 * cϱ := by linarith
  have h2 : (0 : ℝ) ≤ 32 * π * C := by positivity
  have h3 : (0 : ℝ) ≤ 2 * π / Real.log 2 := by positivity
  unfold KPP
  have hK1 : 8 + 8 * cϱ ≤ (8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2 := by linarith
  have hK2 : 32 * π * C ≤ (8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2 := by linarith
  have hK3 : 2 * π / Real.log 2 ≤ (8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2 := by linarith
  have eA : 1 / (2 * π ^ 2) * (8 + 8 * cϱ) * p.L * A
      ≤ 1 / (2 * π ^ 2) * ((8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2) * p.L * A := by
    gcongr
  have eB : 1 / (2 * π ^ 2) * (32 * π) * C * p.L * B
      ≤ 1 / (2 * π ^ 2) * ((8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2) * p.L * B := by
    rw [show 1 / (2 * π ^ 2) * (32 * π) * C = 1 / (2 * π ^ 2) * (32 * π * C) by ring]
    gcongr
  have eS : 1 / (2 * π ^ 2) * (2 * π / Real.log 2) * p.L * S₁ ^ 2
      ≤ 1 / (2 * π ^ 2) * ((8 + 8 * cϱ) + 32 * π * C + 2 * π / Real.log 2) * p.L * S₁ ^ 2 := by
    gcongr
  calc _ ≤ _ := add_le_add (add_le_add eA eB) eS
    _ = _ := by ring

end ComplexWeightPP

end PrimeSide
end Zeta23

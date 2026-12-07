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

lemma log_nonneg_of_mem_primeRange {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast one_le_of_mem_primeRange hn)

lemma log_le_of_mem_primeRange {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : n ∈ primeRange X) : Real.log n ≤ Real.log X :=
  Real.log_le_log (by exact_mod_cast one_le_of_mem_primeRange hn) (cast_le_of_mem_primeRange (by linarith) hn)

lemma a2_nonneg (n : ℕ) : 0 ≤ (Λ n : ℝ) ^ 2 / n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- a_n² = Λ(n)²/n (§5.4). -/
lemma acoef_sq (n : ℕ) : acoef n ^ 2 = (Λ n : ℝ) ^ 2 / n := by
  unfold acoef; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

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
  simpa [Measure.volume_eq_prod] using measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- The `τ'`-window at offset `x`:  `I ∩ (I − x) = [max(T−x, T), min(2T−x, 2T)]`
(§5.4: "= [T + x⁻, 2T − x⁺] for |x| < T", empty for `|x| > T`). -/
def Ix (T x : ℝ) : Set ℝ := Icc (max (T - x) T) (min (2 * T - x) (2 * T))

lemma measurableSet_Ix (T x : ℝ) : MeasurableSet (Ix T x) := measurableSet_Icc

lemma mem_Ix {T x τ' : ℝ} : τ' ∈ Ix T x ↔ x + τ' ∈ Icc T (2 * T) ∧ τ' ∈ Icc T (2 * T) := by
  simp only [Ix, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma sheared_integrable (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun z : ℝ × ℝ =>
      (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator (fun q => Φ (q.1 - q.2) ^ 2 * G q)
        (z.1 + z.2, z.2)) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (measurePreserving_shear.integrable_comp_emb shearHomeo.measurableEmbedding).mpr
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr <|
      (by fun_prop : Continuous fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * G q).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))

private lemma sheared_indicator_eq (Φ : ℝ → ℝ) (T : ℝ) (G : ℝ × ℝ → ℝ) (x τ' : ℝ) :
    (Icc T (2 * T) ×ˢ Icc T (2 * T)).indicator (fun q => Φ (q.1 - q.2) ^ 2 * G q) (x + τ', τ')
      = (Ix T x).indicator (fun τ' => Φ x ^ 2 * G (x + τ', τ')) τ' := by
  by_cases h : τ' ∈ Ix T x
  · rw [Set.indicator_of_mem (Set.mk_mem_prod (mem_Ix.mp h).1 (mem_Ix.mp h).2), Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem (fun hh => h (mem_Ix.mpr ⟨hh.1, hh.2⟩)), Set.indicator_of_notMem h]

/-- **Shear + Fubini** (§5.4 "Substituting τ = τ'+x and noting that for fixed x the variable
τ' ranges over I∩(I−x)"): for continuous `Φ`, `G`,
  `∬_{I×I} Φ(τ−τ')² G(τ,τ') d(τ,τ') = ∫_ℝ Φ(x)² (∫_{I∩(I−x)} G(x+τ', τ') dτ') dx`.
The map `(x,τ') ↦ (x+τ',τ')` preserves Lebesgue measure on `ℝ²`. -/
lemma sqIntegral_shear (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ q in Icc T (2 * T) ×ˢ Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * G q
      = ∫ x, Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ') := by
  rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    ← measurePreserving_shear.integral_comp shearHomeo.measurableEmbedding _,
    Measure.volume_eq_prod, integral_prod _ (sheared_integrable hΦ hG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp_rw [sheared_indicator_eq]
  rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]

/-- The sheared integrand is integrable in `x` (Fubini), so the outer integral above is a genuine
Lebesgue integral. -/
lemma integrable_sq_mul_inner (hΦ : Continuous Φ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun x => Φ x ^ 2 * ∫ τ' in Ix T x, G (x + τ', τ')) := by
  refine (sheared_integrable (T := T) hΦ hG).integral_prod_left.congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only; simp_rw [sheared_indicator_eq]
  rw [integral_indicator (measurableSet_Ix T x), integral_const_mul]

/-- For `T ≥ 0` the window `I∩(I−x)` is empty unless `|x| ≤ T`; so the `x`-integral may be
restricted to `[−T, T]` (§5.4 "which is empty for |x| ≥ T"). -/
lemma Ix_eq_empty (_hT : 0 ≤ T) {x : ℝ} (hx : T < |x|) : Ix T x = ∅ :=
  Set.Icc_eq_empty fun hle => by
    simp only [max_le_iff, le_min_iff] at hle
    rcases le_or_gt 0 x with h | h <;> simp only [abs_of_nonneg, abs_of_neg, h] at hx <;> linarith

/-- On `|x| ≤ T` (and `T ≥ 0`) the window is the honest interval `[max(T−x,T), min(2T−x,2T)]`
with left end ≤ right end, of length `T − |x|`. -/
lemma Ix_le (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) :
    max (T - x) T ≤ min (2 * T - x) (2 * T) := by
  rw [abs_le] at hx; simp only [max_le_iff, le_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma Ix_length {x : ℝ} : min (2 * T - x) (2 * T) - max (T - x) T = T - |x| := by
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
  unfold Jker; split_ifs with hθ
  · subst hθ; simp [intervalIntegral.integral_const]
  · exact intervalIntegral_cos_linear hθ c α β

lemma Jker_zero (c α β : ℝ) : Jker 0 c α β = (β - α) * Real.cos c := by simp [Jker]
lemma Jker_of_ne {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) :
    Jker θ c α β = (Real.sin (θ * β + c) - Real.sin (θ * α + c)) / θ := by simp [Jker, hθ]

/-- `|J| ≤ 2/|θ|` for `θ ≠ 0` (§5.4 "≤ 2/log(nm)"). -/
lemma abs_Jker_le {θ : ℝ} (hθ : θ ≠ 0) (c α β : ℝ) : |Jker θ c α β| ≤ 2 / |θ| := by
  rw [Jker_of_ne hθ, abs_div]; gcongr
  exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (θ * β + c), Real.abs_sin_le_one (θ * α + c)])

/-- Continuity of the phased Jker integrand in `x`. -/
lemma continuous_Jker_offset_ph (θ y ψ T : ℝ) :
    Continuous fun x : ℝ => Jker θ (x * y - ψ) (max (T - x) T) (min (2 * T - x) (2 * T)) := by
  by_cases hθ : θ = 0 <;> simp only [Jker, hθ, if_true, if_false] <;> fun_prop

variable {T : ℝ}

/-- Product-to-sum with phases on the sheared window. -/
lemma inner_cos_cos_ph (hT : 0 ≤ T) {x : ℝ} (hx : |x| ≤ T) (y y' φ φ' : ℝ) :
    ∫ τ' in Ix T x, Real.cos ((x + τ') * y - φ) * Real.cos (τ' * y' - φ')
      = (Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))
          + Jker (y + y') (x * y - (φ + φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) / 2 := by
  unfold Ix
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Ix_le hT hx),
    ← intervalIntegral_cos_linear_eq_Jker, ← intervalIntegral_cos_linear_eq_Jker,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [cos_mul_cos_eq]; congr 2 <;> (congr 1; ring)

end CosIntegral

/-! ## Per-frequency-pair decomposition of `𝓜[cos(·y), cos(·y')]`  ([eq:MPP], §5.4) -/

section PairDecomp
variable {Φ : ℝ → ℝ} {T : ℝ}

/-- The "−" (difference-frequency) inner integral at offset x:  J(y−y', xy; I∩(I−x)). -/
def JmK (T y y' x : ℝ) : ℝ := Jker (y - y') (x * y) (max (T - x) T) (min (2 * T - x) (2 * T))

/-- A⁻(y,y') := ∫_{[−T,T]} Φ(x)² J(y−y', xy) dx:
the difference-frequency half of 𝓜[cos(·y),cos(·y')]. -/
def Aminus (Φ : ℝ → ℝ) (T y y' : ℝ) : ℝ := ∫ x in Icc (-T) T, Φ x ^ 2 * JmK T y y' x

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

lemma not_mem_Icc_neg {x : ℝ} (hx : x ∉ Icc (-T) T) : T < |x| := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h <;> linarith [neg_abs_le x, le_abs_self x]

/-- [eq:MPP] per pair with phases: for `T ≥ 0`,
`M[cos(·y − φ), cos(·y' − φ')] = ½ A⁻_ph + ½ A⁺_ph`. -/
lemma Mform_cos_cos_ph (hT : 0 ≤ T) (hΦ : Continuous Φ) (y y' φ φ' : ℝ) :
    Mform Φ T (fun τ => Real.cos (τ * y - φ)) (fun τ => Real.cos (τ * y' - φ'))
      = (AminusPh Φ T y y' φ φ' + AplusPh Φ T y y' φ φ') / 2 := by
  unfold Mform AminusPh AplusPh
  rw [show (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * y - φ) * Real.cos (q.2 * y' - φ'))
      = fun q => Φ (q.1 - q.2) ^ 2 * (Real.cos (q.1 * y - φ) * Real.cos (q.2 * y' - φ')) from
      funext fun _ => by ring,
    sqIntegral_shear hΦ (by fun_prop),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-T) T)
      (fun x hx => by rw [Ix_eq_empty hT (not_mem_Icc_neg hx)]; simp),
    setIntegral_congr_fun measurableSet_Icc (fun x hx => by
      rw [inner_cos_cos_ph hT (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)])]
  simp_rw [← mul_div_assoc, mul_add]
  rw [integral_div, integral_add]
  all_goals exact ((hΦ.pow 2).mul (continuous_Jker_offset_ph _ _ _ _)).integrableOn_Icc

/-! ### The diagonal 𝒟 (§5.4) -/

lemma JmK_diag (T y x : ℝ) : JmK T y y x = (T - |x|) * Real.cos (x * y) := by
  unfold JmK; rw [sub_self, Jker_zero, Ix_length]

/-- **𝒟, per frequency** (§5.4): "For n=m the first inner integral is T−|x|, so by
[eq:Phi2FT] … 𝒟 = (T/π)Σ a_n² g(y_n) + O(…)", "using ∫_{|x|>T}Φ² ≤ ∫Φ²|x|/T":
  |A⁻(y,y) − T ∫_ℝ Φ(x)² cos(xy) dx| ≤ ∫_ℝ Φ(x)²|x| dx. -/
lemma abs_Aminus_diag_sub_le (hT : 0 ≤ T) (hΦ : Continuous Φ)
    (hΦ2 : Integrable fun x => Φ x ^ 2) (hΦabs : Integrable fun x => Φ x ^ 2 * |x|) (y : ℝ) :
    |Aminus Φ T y y - T * ∫ x, Φ x ^ 2 * Real.cos (x * y)| ≤ ∫ x, Φ x ^ 2 * |x| := by
  unfold Aminus; simp_rw [JmK_diag]
  set f : ℝ → ℝ := fun x => Φ x ^ 2 * ((T - |x|) * Real.cos (x * y))
  have hA : Integrable ((Icc (-T) T).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((by fun_prop : Continuous f).integrableOn_Icc)
  have hB : Integrable fun x => T * (Φ x ^ 2 * Real.cos (x * y)) :=
    (hΦ2.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simpa using Real.abs_cos_le_one (x * y))).const_mul T
  rw [← integral_indicator measurableSet_Icc, ← integral_const_mul, ← integral_sub hA hB]
  refine abs_integral_le_integral_abs.trans (integral_mono (hA.sub hB).abs hΦabs fun x => ?_)
  change |(Icc (-T) T).indicator f x - T * (Φ x ^ 2 * Real.cos (x * y))| ≤ Φ x ^ 2 * |x|
  have hc := Real.abs_cos_le_one (x * y); have hΦ0 : 0 ≤ Φ x ^ 2 := sq_nonneg _
  by_cases hx : x ∈ Icc (-T) T
  · rw [Set.indicator_of_mem hx, show f x - T * (Φ x ^ 2 * Real.cos (x * y))
        = -(Φ x ^ 2 * |x| * Real.cos (x * y)) by dsimp [f]; ring,
      abs_neg, abs_mul, abs_mul, abs_of_nonneg hΦ0, abs_abs]
    exact mul_le_of_le_one_right (by positivity) hc
  · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hT,
      abs_of_nonneg hΦ0]
    nlinarith [not_mem_Icc_neg hx, mul_le_of_le_one_right hΦ0 hc]

/-! ### The sum-frequency terms 𝒪₂ (§5.4) -/

/-- O₂-type bound, phase-free: for `0 < y + y'`, `|A⁺_ph(y,y',φ,φ')| ≤ (2/(y+y'))·∫Φ²`. -/
lemma abs_AplusPh_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {y y' : ℝ}
    (hyy : 0 < y + y') (φ φ' : ℝ) :
    |AplusPh Φ T y y' φ φ'| ≤ 2 / (y + y') * ∫ x, Φ x ^ 2 := by
  unfold AplusPh
  refine (abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (((hΦ.pow 2).mul (continuous_Jker_offset_ph _ _ _ _)).integrableOn_Icc).abs
      (hΦ2.integrableOn.mul_const (2 / (y + y'))) measurableSet_Icc fun x _ => by
      rw [Pi.mul_apply, Pi.pow_apply, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [abs_of_pos hyy] using abs_Jker_le hyy.ne' (x * y - (φ + φ'))
              (max (T - x) T) (min (2 * T - x) (2 * T))) (sq_nonneg _))).trans ?_
  rw [integral_mul_const, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hΦ2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)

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
  simp_rw [show ∀ x, Φ x ^ 2 * (Real.sin (c₁ + x * y) - Real.sin (c₂ + x * y'))
      = (Real.sin c₁ * (Φ x ^ 2 * Real.cos (x * y)) + Real.cos c₁ * (Φ x ^ 2 * Real.sin (x * y)))
        - (Real.sin c₂ * (Φ x ^ 2 * Real.cos (x * y')) + Real.cos c₂ * (Φ x ^ 2 * Real.sin (x * y')))
    from fun x => by rw [Real.sin_add, Real.sin_add]; ring]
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
  have hcont : Continuous fun x => (y - y') * (Φ x ^ 2 *
      Jker (y - y') (x * y - (φ - φ')) (max (T - x) T) (min (2 * T - x) (2 * T))) := by
    have := continuous_Jker_offset_ph (y - y') y (φ - φ') T; fun_prop
  rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (a := -T) (b := 0) (g := fun x => Φ x ^ 2 *
      (Real.sin (((y - y') * (2 * T) - (φ - φ')) + x * y)
        - Real.sin (((y - y') * T - (φ - φ')) + x * y'))) fun x hx => by
      rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at hx
      rw [mul_left_comm, max_eq_left (by linarith [hx.2]), min_eq_right (by linarith [hx.2]),
        Jker_of_ne hθ, mul_div_cancel₀ _ hθ]; congr 1; congr 1 <;> congr 1 <;> ring,
    intervalIntegral.integral_congr (a := 0) (b := T) (g := fun x => Φ x ^ 2 *
      (Real.sin (((y - y') * (2 * T) - (φ - φ')) + x * y')
        - Real.sin (((y - y') * T - (φ - φ')) + x * y))) fun x hx => by
      rw [Set.uIcc_of_le hT] at hx
      rw [mul_left_comm, max_eq_right (by linarith [hx.1]), min_eq_left (by linarith [hx.1]),
        Jker_of_ne hθ, mul_div_cancel₀ _ hθ]; congr 1; congr 1 <;> congr 1 <;> ring,
    integral_sq_mul_sin_sub_sin hΦ, integral_sq_mul_sin_sub_sin hΦ]

/-- Each half-line moment is bounded by ∫_ℝ Φ² (the paper's |α_n^±| ≤ πbL, §5.4; we use the
cruder ≤ ∫Φ² = 2πbL, constants being immaterial). -/
lemma abs_halfMoment_le (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) {a b : ℝ}
    (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ x in a..b, Φ x ^ 2 * g x| ≤ ∫ x, Φ x ^ 2 := by
  rw [intervalIntegral.integral_of_le hab]
  refine abs_integral_le_integral_abs.trans <|
    (setIntegral_mono_on (((by fun_prop : Continuous fun x => Φ x ^ 2 * g x).integrableOn_Icc (a := a) (b := b)).mono_set
      Ioc_subset_Icc_self).abs hΦ2.integrableOn measurableSet_Ioc fun x _ => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_right (sq_nonneg _) (hg1 x)).trans
      (setIntegral_le_integral hΦ2 (Filter.Eventually.of_forall fun _ => sq_nonneg _))

lemma abs_Cp_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Cp Φ T y| ≤ ∫ x, Φ x ^ 2 := abs_halfMoment_le hΦ hΦ2 hT _ (by fun_prop) fun _ => Real.abs_cos_le_one _
lemma abs_Sp_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Sp Φ T y| ≤ ∫ x, Φ x ^ 2 := abs_halfMoment_le hΦ hΦ2 hT _ (by fun_prop) fun _ => Real.abs_sin_le_one _
lemma abs_Cm_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Cm Φ T y| ≤ ∫ x, Φ x ^ 2 := abs_halfMoment_le hΦ hΦ2 (by linarith) _ (by fun_prop) fun _ => Real.abs_cos_le_one _
lemma abs_Sm_le (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (y : ℝ) :
    |Sm Φ T y| ≤ ∫ x, Φ x ^ 2 := abs_halfMoment_le hΦ hΦ2 (by linarith) _ (by fun_prop) fun _ => Real.abs_sin_le_one _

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
  have hlog_sub : ∀ {a b : ℝ}, 0 < a → 0 < b → (b - a) / b ≤ Real.log b - Real.log a := fun {a b} ha hb => by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [inv_div, Real.log_div hb.ne' ha.ne'] at h
    rwa [show (b - a) / b = 1 - a / b by rw [sub_div, div_self hb.ne']]
  rcases lt_or_gt_of_ne hnm with h | h
  · have hm1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 1 / (2 * (n:ℝ)) ≤ (m - n) / m := by
      rw [div_le_div_iff₀ (by positivity) hm0]; nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (by linarith : (0:ℝ) ≤ 2 * n - 1)]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.log_le_log hn0 (by linarith : (n:ℝ) ≤ m)])]
    linarith [hlog_sub hn0 hm0]
  · have hm1 : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    have h2 : 1 / (2 * (n:ℝ)) ≤ (n - m) / n := by rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    rw [abs_of_nonneg (by linarith [Real.log_le_log hm0 (by linarith : (m:ℝ) ≤ n)])]
    linarith [hlog_sub hm0 hn0]

/-- **H-MV on the prime-power frequencies** ([lem:MV] with [eq:deltan], §5.1: "We apply this with
{λ_r} = {log n : n ≤ X a prime power}" — we index by all n ∈ primeRange X, harmless since the weights
will carry a factor Λ(n)): for complex weights x, z, frequencies y_n = log n and admissible spacing
δ_n = 1/(2n),  ‖Σ_{n≠m} x_n conj(z_m)/(y_n−y_m)‖ ≤ C (Σ 2n‖x_n‖²)^{1/2} (Σ 2n‖z_n‖²)^{1/2}. -/
lemma MV_primeRange (hMV : Zeta23.MVHilbert C) (X : ℝ) (x z : ℕ → ℂ) :
    ‖∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))‖
      ≤ C * Real.sqrt (∑ n ∈ primeRange X, ‖x n‖ ^ 2 * (2 * n))
          * Real.sqrt (∑ n ∈ primeRange X, ‖z n‖ ^ 2 * (2 * n)) := by
  set S := primeRange X
  have key := hMV S (fun r : S => Real.log ((r:ℕ):ℝ)) (fun r : S => 1 / (2 * ((r:ℕ):ℝ)))
    (fun r => x r) (fun r => z r)
    (fun r s hrs => Subtype.ext <| by
      exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast one_le_of_mem_primeRange r.2))
        (Set.mem_Ioi.mpr (by exact_mod_cast one_le_of_mem_primeRange s.2)) hrs)
    (fun r => by have : (0:ℝ) < ((r:ℕ):ℝ) := (by exact_mod_cast one_le_of_mem_primeRange r.2); positivity)
    (fun r s hrs => inv_two_mul_le_abs_log_sub (one_le_of_mem_primeRange r.2)
      (one_le_of_mem_primeRange s.2) (fun h => hrs (Subtype.ext h)))
  have e1 : (∑ r : S, ∑ s : S, if r = s then (0:ℂ) else
        x r * conj (z s) / ((Real.log ((r:ℕ):ℝ) - Real.log ((s:ℕ):ℝ) : ℝ) : ℂ))
      = ∑ n ∈ S, ∑ m ∈ S, (if n = m then (0:ℂ) else
          x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ)) := by
    simp_rw [Subtype.ext_iff]
    rw [Finset.sum_coe_sort S (fun n => ∑ s : S, if n = (s:ℕ) then (0:ℂ) else
          x n * conj (z s) / ((Real.log n - Real.log ((s:ℕ):ℝ) : ℝ) : ℂ))]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_coe_sort S (fun m => if n = m then (0:ℂ) else
          x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))
  have e2 : ∀ (w : ℕ → ℂ), (∑ r : S, ‖w r‖ ^ 2 / (1 / (2 * ((r:ℕ):ℝ))))
      = ∑ n ∈ S, ‖w n‖ ^ 2 * (2 * n) := fun w => by
    rw [Finset.sum_coe_sort S (fun n => ‖w n‖ ^ 2 / (1 / (2 * (n:ℝ))))]
    exact Finset.sum_congr rfl fun n _ => by rw [div_div_eq_mul_div, div_one]
  rwa [e1, e2 x, e2 z] at key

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
  set x : ℕ → ℂ := fun n => (u n : ℂ) * Complex.exp ((cc * Real.log n - φv n : ℝ) * Complex.I)
  set z : ℕ → ℂ := fun n => (v n : ℂ) * Complex.exp ((cc * Real.log n - φv n : ℝ) * Complex.I)
  have key := MV_primeRange hMV X x z
  have hnorm : ∀ (w : ℕ → ℝ) (n : ℕ),
      ‖(w n : ℂ) * Complex.exp ((cc * Real.log n - φv n : ℝ) * Complex.I)‖ ^ 2 = w n ^ 2 := fun _ _ => by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [show ∀ n, ‖x n‖ ^ 2 = u n ^ 2 from hnorm u, show ∀ n, ‖z n‖ ^ 2 = v n ^ 2 from hnorm v] at key
  have hprod : ∀ n m, x n * conj (z m)
      = ((u n * v m : ℝ) : ℂ)
        * Complex.exp ((cc * (Real.log n - Real.log m) - (φv n - φv m) : ℝ) * Complex.I) := fun n m => by
    simp only [x, z, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [mul_mul_mul_comm, ← Complex.exp_add, show ((cc * Real.log n - φv n : ℝ) : ℂ) * Complex.I
        + ((cc * Real.log m - φv m : ℝ) : ℂ) * (starRingEnd ℂ) Complex.I
        = ((cc * (Real.log n - Real.log m) - (φv n - φv m) : ℝ) : ℂ) * Complex.I by
      rw [Complex.conj_I]; push_cast; ring]
    push_cast; ring
  set Z : ℂ := ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
    (if n = m then (0:ℂ) else x n * conj (z m) / ((Real.log n - Real.log m : ℝ) : ℂ))
  constructor
  · refine (le_of_eq ?_).trans ((Complex.abs_re_le_norm Z).trans key)
    congr 1; simp only [Z, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp only [Complex.zero_re, hprod, Complex.div_ofReal_re, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · refine (le_of_eq ?_).trans ((Complex.abs_im_le_norm Z).trans key)
    congr 1; simp only [Z, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp only [Complex.zero_im, hprod, Complex.div_ofReal_im, ← Complex.ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

end MVapply

/-- Diagonal / off-diagonal split of a double sum. -/
lemma sum_sum_eq_diag_add_offdiag (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ S, ∑ m ∈ S, f n m
      = ∑ n ∈ S, f n n + ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else f n m) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_congr rfl (fun m _ => show f n m = (if n = m then f n m else 0) + (if n = m then 0 else f n m) by
    split_ifs <;> simp), Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hn]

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
  set S := ∑ n ∈ primeRange X, w n ^ 2 * n
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h2S : ∑ n ∈ primeRange X, w n ^ 2 * (2 * n) = 2 * S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hMS : ∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n) ≤ W ^ 2 * (2 * S) := by
    rw [← h2S, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hM2 : M n ^ 2 ≤ W ^ 2 := by rw [← sq_abs (M n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n hn) 2
    rw [show (w n * M n) ^ 2 * (2 * (n:ℝ)) = w n ^ 2 * (2 * n) * M n ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans_eq (by ring)
  have hs2 : Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n)) ≤ W * Real.sqrt (2 * S) :=
    (Real.sqrt_le_sqrt hMS).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hW])
  have hmain : C * Real.sqrt (∑ n ∈ primeRange X, (w n * M n) ^ 2 * (2 * n)) * Real.sqrt (2 * S)
      ≤ 2 * C * W * S :=
    (by gcongr : _ ≤ C * (W * Real.sqrt (2 * S)) * Real.sqrt (2 * S)).trans_eq
      (by rw [show C * (W * Real.sqrt (2 * S)) * Real.sqrt (2 * S)
        = C * W * (Real.sqrt (2 * S) * Real.sqrt (2 * S)) by ring, Real.mul_self_sqrt (by positivity)]; ring)
  rw [h2S]; exact ⟨hmain, by rw [mul_right_comm]; exact hmain⟩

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
  have hL := MV_real_ph hMV X cc (fun k => w k * M k) w φ
  have hR := MV_real_ph hMV X cc w (fun k => w k * M k) φ
  have hsz := MV_size_le_w hC X w hW hM
  exact ⟨hL.2.trans hsz.1, hL.1.trans hsz.1, hR.2.trans hsz.2, hR.1.trans hsz.2⟩

private lemma abs_eight_sum_le {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ B : ℝ}
    (h₁ : |a₁| ≤ B) (h₂ : |a₂| ≤ B) (h₃ : |a₃| ≤ B) (h₄ : |a₄| ≤ B)
    (h₅ : |a₅| ≤ B) (h₆ : |a₆| ≤ B) (h₇ : |a₇| ≤ B) (h₈ : |a₈| ≤ B) :
    |a₁ + a₂ - a₃ - a₄ + a₅ + a₆ - a₇ - a₈| ≤ 8 * B := by
  linarith [abs_add_le a₁ a₂, abs_sub (a₁ + a₂) a₃, abs_sub (a₁ + a₂ - a₃) a₄,
    abs_add_le (a₁ + a₂ - a₃ - a₄) a₅, abs_add_le (a₁ + a₂ - a₃ - a₄ + a₅) a₆,
    abs_sub (a₁ + a₂ - a₃ - a₄ + a₅ + a₆) a₇, abs_sub (a₁ + a₂ - a₃ - a₄ + a₅ + a₆ - a₇) a₈]

/-- **𝒪₁ for Q** (mirror of O1_bound): the exact evaluation sub_mul_AminusPh_eq splits
Σ_{n≠m} w_n w_m A⁻_ph into eight off-diagonal trigonometric sums, each an H-MV sum with one bounded
multiplier (C^∓, S^∓, all ≤ ∫Φ² in modulus):  |Σ_{n≠m} w_n w_m A⁻_ph| ≤ 16·C·(∫Φ²)·Σ_n w_n² n. -/
theorem O1_bound_w {C : ℝ} (hMV : Zeta23.MVHilbert C) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (X : ℝ) (w φ : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        (if n = m then (0:ℝ) else w n * w m
          * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m))|
      ≤ 16 * C * (∫ x, Φ x ^ 2) * ∑ n ∈ primeRange X, w n ^ 2 * n := by
  set W : ℝ := ∫ x, Φ x ^ 2
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  let Ssum (u v : ℕ → ℝ) (cc : ℝ) (trig : ℝ → ℝ) : ℝ :=
    ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, (if n = m then (0:ℝ) else
      u n * v m * trig (cc * (Real.log n - Real.log m) - (φ n - φ m)) / (Real.log n - Real.log m))
  have hsplit : ∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
      (if n = m then (0:ℝ) else w n * w m * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m))
      = Ssum (fun n => w n * Cm Φ T (Real.log n)) w (2 * T) Real.sin
        + Ssum (fun n => w n * Sm Φ T (Real.log n)) w (2 * T) Real.cos
        - Ssum w (fun m => w m * Cm Φ T (Real.log m)) T Real.sin
        - Ssum w (fun m => w m * Sm Φ T (Real.log m)) T Real.cos
        + Ssum w (fun m => w m * Cp Φ T (Real.log m)) (2 * T) Real.sin
        + Ssum w (fun m => w m * Sp Φ T (Real.log m)) (2 * T) Real.cos
        - Ssum (fun n => w n * Cp Φ T (Real.log n)) w T Real.sin
        - Ssum (fun n => w n * Sp Φ T (Real.log n)) w T Real.cos := by
    dsimp only [Ssum]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [if_neg hnm]
      have hθ : Real.log n - Real.log m ≠ 0 := sub_ne_zero.mpr fun h => hnm <| by
        exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (one_le_of_mem_primeRange hn)))
          (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (one_le_of_mem_primeRange hm))) h
      rw [(eq_div_iff hθ).mpr ((mul_comm (AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)) _).trans
            (sub_mul_AminusPh_eq (Φ := Φ) hT hΦ hθ (φ n) (φ m))),
        mul_comm ((2 : ℝ) * T) (Real.log n - Real.log m), mul_comm T (Real.log n - Real.log m)]
      field_simp; ring
  let bnd (cc : ℝ) (M : ℝ → ℝ) (hM : ∀ y, |M y| ≤ W) :=
    MV_four hMV hC X cc w φ hW0 (M := fun n => M (Real.log n)) fun _ _ => hM _
  rw [hsplit]
  exact (abs_eight_sum_le
    (bnd (2 * T) (Cm Φ T) (abs_Cm_le hT hΦ hΦ2)).1 (bnd (2 * T) (Sm Φ T) (abs_Sm_le hT hΦ hΦ2)).2.1
    (bnd T (Cm Φ T) (abs_Cm_le hT hΦ hΦ2)).2.2.1 (bnd T (Sm Φ T) (abs_Sm_le hT hΦ hΦ2)).2.2.2
    (bnd (2 * T) (Cp Φ T) (abs_Cp_le hT hΦ hΦ2)).2.2.1 (bnd (2 * T) (Sp Φ T) (abs_Sp_le hT hΦ hΦ2)).2.2.2
    (bnd T (Cp Φ T) (abs_Cp_le hT hΦ hΦ2)).1 (bnd T (Sp Φ T) (abs_Sp_le hT hΦ hΦ2)).2.1).trans_eq (by ring)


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
    have hint : ∀ n m : ℕ, Integrable (fun q : ℝ × ℝ => w n * w m *
        (Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * Real.log n - φ n) * Real.cos (q.2 * Real.log m - φ m)))
        (volume.restrict (Icc T (2 * T) ×ˢ Icc T (2 * T))) := fun n m =>
      (Mform_integrableOn hΦ (u := fun τ => Real.cos (τ * Real.log n - φ n))
        (v := fun τ => Real.cos (τ * Real.log m - φ m)) (by fun_prop) (by fun_prop)).const_mul _
    simp_rw [show ∀ q : ℝ × ℝ, Φ (q.1 - q.2) ^ 2 * cosPolyPh X w φ q.1 * cosPolyPh X w φ q.2
        = ∑ n ∈ primeRange X, ∑ m ∈ primeRange X, w n * w m *
            (Φ (q.1 - q.2) ^ 2 * Real.cos (q.1 * Real.log n - φ n) * Real.cos (q.2 * Real.log m - φ m)) from
      fun q => by
        unfold cosPolyPh; rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hint n m))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ (fun m _ => hint n m)]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  rw [h1]
  simp_rw [Mform_cos_cos_ph hT hΦ, ← mul_div_assoc, mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [sum_sum_eq_diag_add_offdiag (primeRange X)
      (fun n m => w n * w m * AminusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)),
    show ∑ n ∈ primeRange X, w n * w n * AminusPh Φ T (Real.log n) (Real.log n) (φ n) (φ n)
      = ∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n) from
      Finset.sum_congr rfl fun n _ => by rw [AminusPh_self]; ring]
  ring

/-- **𝒟 for Q** (mirror of diag_estimate): with ∫Φ²cos(xy) = 2πg(y) [eq:Phi2FT],
  |½ Σ w_n² A⁻(y_n,y_n) − πT Σ w_n² g(y_n)| ≤ ½ (Σ w_n²) ∫Φ²|x|. -/
lemma diag_estimate_w (hT : 0 ≤ T) (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2)
    (hΦabs : Integrable fun x => Φ x ^ 2 * |x|) {g : ℝ → ℝ}
    (hFT : ∀ y, ∫ x, Φ x ^ 2 * Real.cos (x * y) = 2 * π * g y) (X : ℝ) (w : ℕ → ℝ) :
    |(1 / 2) * (∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
        - π * T * ∑ n ∈ primeRange X, w n ^ 2 * g (Real.log n)|
      ≤ (1 / 2) * (∑ n ∈ primeRange X, w n ^ 2) * ∫ x, Φ x ^ 2 * |x| := by
  rw [show (1 / 2) * (∑ n ∈ primeRange X, w n ^ 2 * Aminus Φ T (Real.log n) (Real.log n))
        - π * T * ∑ n ∈ primeRange X, w n ^ 2 * g (Real.log n)
      = (1 / 2) * ∑ n ∈ primeRange X, w n ^ 2 *
          (Aminus Φ T (Real.log n) (Real.log n) - T * ∫ x, Φ x ^ 2 * Real.cos (x * Real.log n)) by
        simp_rw [hFT]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_Aminus_diag_sub_le hT hΦ hΦ2 hΦabs _) (sq_nonneg _)

/-- for n ∈ primeRange X: either n = 1 (where the weight vanishes) or 2 ≤ n. -/
lemma w_eq_zero_or_two_le {w : ℕ → ℝ} (hw1 : w 1 = 0) {X : ℝ} {n : ℕ} (hn : n ∈ primeRange X) :
    w n = 0 ∨ 2 ≤ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · left; rwa [show n = 1 by have := one_le_of_mem_primeRange hn; omega]
  · exact Or.inr h

/-- **𝒪₂ for Q** (mirror of O2_estimate; "since y_n + y_m ≥ 2 log 2 the second inner
integral is O(1)"):  |Σ_{n,m} w_n w_m A⁺_ph| ≤ (∫Φ²/log 2)·(Σ w_n)², for w ≥ 0 with w 1 = 0. -/
lemma O2_estimate_w (hΦ : Continuous Φ) (hΦ2 : Integrable fun x => Φ x ^ 2) (X T : ℝ)
    {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : w 1 = 0) (φ : ℕ → ℝ) :
    |∑ n ∈ primeRange X, ∑ m ∈ primeRange X,
        w n * w m * AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)|
      ≤ (∫ x, Φ x ^ 2) / Real.log 2 * (∑ n ∈ primeRange X, w n) ^ 2 := by
  have hW : 0 ≤ ∫ x, Φ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => show
          |w n * w m * AplusPh Φ T (Real.log n) (Real.log m) (φ n) (φ m)|
            ≤ w n * w m * ((∫ x, Φ x ^ 2) / Real.log 2) by
        rw [abs_mul, abs_mul, abs_of_nonneg (hw0 n), abs_of_nonneg (hw0 m)]
        rcases w_eq_zero_or_two_le hw1 hn with h0 | hn2; · simp [h0]
        rcases w_eq_zero_or_two_le hw1 hm with h0 | hm2; · simp [h0]
        have hyn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
        have hym : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
        refine mul_le_mul_of_nonneg_left ((abs_AplusPh_le hΦ hΦ2 (by linarith) _ _).trans ?_)
          (mul_nonneg (hw0 n) (hw0 m))
        calc 2 / (Real.log n + Real.log m) * ∫ x, Φ x ^ 2
            ≤ 2 / (2 * Real.log 2) * ∫ x, Φ x ^ 2 := by gcongr; linarith
          _ = (∫ x, Φ x ^ 2) / Real.log 2 := by field_simp).trans (le_of_eq ?_)))
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring


end CosPoly

/-! ## General complex-weight `[prop:PP]` (`PcDir`, arbitrary `c : ℕ → ℂ` with `c 1 = 0`) -/

section ComplexWeightPP

/-- `Re c · cos θ + Im c · sin θ = ‖c‖ · cos(θ − arg c)`. -/
lemma re_mul_cos_add_im_mul_sin (z : ℂ) (θ : ℝ) :
    z.re * Real.cos θ + z.im * Real.sin θ = ‖z‖ * Real.cos (θ - z.arg) := by
  have h1 : ‖z‖ * Real.cos z.arg = z.re := by
    simpa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] using
      congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
  have h2 : ‖z‖ * Real.sin z.arg = z.im := by
    simpa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] using
      congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
  rw [Real.cos_sub, ← h1, ← h2]; ring

/-- The general weight `w_N := ‖c_N‖/√N`. -/
def wcoef (c : ℕ → ℂ) (n : ℕ) : ℝ := ‖c n‖ / Real.sqrt n

lemma wcoef_nonneg (c : ℕ → ℂ) (n : ℕ) : 0 ≤ wcoef c n :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

lemma wcoef_sq (c : ℕ → ℂ) (n : ℕ) : wcoef c n ^ 2 = ‖c n‖ ^ 2 / n := by
  unfold wcoef; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma wcoef_sq_mul {c : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n) : wcoef c n ^ 2 * n = ‖c n‖ ^ 2 := by
  rw [wcoef_sq]; have : (0 : ℝ) < n := (by exact_mod_cast hn); field_simp

lemma wcoef_one {c : ℕ → ℂ} (hc1 : c 1 = 0) : wcoef c 1 = 0 := by simp [wcoef, hc1]

/-- Magnitude/phase form: `PcDir X c τ = (1/π) Σ_N w_N · cos(τ·log N − arg c_N)`. -/
lemma PcDir_eq_sum (c : ℕ → ℂ) (X τ : ℝ) :
    PcDir X c τ = (1 / π) * ∑ n ∈ primeRange X, wcoef c n * Real.cos (τ * Real.log n - (c n).arg) := by
  unfold PcDir primeRange wcoef; congr 1
  exact Finset.sum_congr rfl fun n _ => by rw [re_mul_cos_add_im_mul_sin]; ring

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
  rw [show PcDir X c = fun τ => (1 / π) * cosPolyPh X (wcoef c) (fun n => (c n).arg) τ from
      funext fun τ => PcDir_eq_sum c X τ,
    Mform_const_mul_left, Mform_const_mul_right, Mform_cosPolyPh hT hΦ]; ring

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
  have hT0 : 0 ≤ p.T := by linarith
  have hL := hF.L_pos; have hΦc := hF.Phi_contDiff.continuous
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcϱ := hF.four_le_cϱ; have hw := hF.one_le_w; have hWle := hF.integral_Phi_sq_le
  have hΛΦle : ∫ x, F.Phi x ^ 2 * |x| ≤ (8 + 8 * cϱ) * p.L := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < cϱ * p.L / (4 * p.w) by positivity)
    have hfrac : cϱ * p.L / (4 * p.w) ≤ cϱ * p.L := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (show 0 ≤ cϱ * p.L by positivity) (by linarith : (0 : ℝ) ≤ 4 * p.w - 1)]
    linarith [hF.integral_Phi_sq_mul_abs_le, hF.eight_le_L]
  set A := ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n; set B := ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2
  set S₁ := ∑ n ∈ primeRange p.X, ‖c n‖ / Real.sqrt n
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD := diag_estimate_w hT0 hΦc hF.Phi_sq_integrable hF.Phi_sq_mul_abs_integrable hF.Phi_sq_fourier p.X (wcoef c)
  have hO1 := O1_bound_w hMV hC hT0 hΦc hF.Phi_sq_integrable p.X (wcoef c) (fun n => (c n).arg)
  have hO2 := O2_estimate_w hΦc hF.Phi_sq_integrable p.X p.T (wcoef_nonneg c) (wcoef_one hc1) (fun n => (c n).arg)
  rw [show ∑ n ∈ primeRange p.X, wcoef c n ^ 2 = A from Finset.sum_congr rfl fun n _ => wcoef_sq c n] at hD
  rw [show ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * n = B from
    Finset.sum_congr rfl fun n hn => wcoef_sq_mul (one_le_of_mem_primeRange hn)] at hO1
  change |Mform F.Phi p.T (PcDir p.X c) (PcDir p.X c)
      - p.T / π * ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n * F.g (Real.log n)|
    ≤ (1 / (2 * π ^ 2)) * (8 + 8 * cϱ) * p.L * A + (1 / (2 * π ^ 2)) * (32 * π) * C * p.L * B
      + (1 / (2 * π ^ 2)) * (2 * π / Real.log 2) * p.L * S₁ ^ 2
  rw [Mform_PcDir_PcDir hT0 hΦc, ← show ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * F.g (Real.log n)
      = ∑ n ∈ primeRange p.X, ‖c n‖ ^ 2 / n * F.g (Real.log n) from Finset.sum_congr rfl fun n _ => by rw [wcoef_sq]]
  set D := ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * Aminus F.Phi p.T (Real.log n) (Real.log n)
  set O1 := ∑ n ∈ primeRange p.X, ∑ m ∈ primeRange p.X, (if n = m then (0 : ℝ) else
    wcoef c n * wcoef c m * AminusPh F.Phi p.T (Real.log n) (Real.log m) (c n).arg (c m).arg)
  set O2 := ∑ n ∈ primeRange p.X, ∑ m ∈ primeRange p.X,
    wcoef c n * wcoef c m * AplusPh F.Phi p.T (Real.log n) (Real.log m) (c n).arg (c m).arg
  set G := ∑ n ∈ primeRange p.X, wcoef c n ^ 2 * F.g (Real.log n)
  rw [show 1 / (2 * π ^ 2) * (D + O1 + O2) - p.T / π * G
      = (1 / (2 * π ^ 2) * D - p.T / π * G) + 1 / (2 * π ^ 2) * O1 + 1 / (2 * π ^ 2) * O2 by ring]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [show 1 / (2 * π ^ 2) * D - p.T / π * G = (1 / π ^ 2) * ((1 / 2) * D - π * p.T * G) by field_simp,
      abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hD.trans (by gcongr : _ ≤ (1 / 2) * A * ((8 + 8 * cϱ) * p.L)))
      (by positivity)).trans_eq (by field_simp)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hO1.trans (by gcongr : _ ≤ 16 * C * (2 * π * p.L) * B))
      (by positivity)).trans_eq (by ring)
  · rw [abs_mul, abs_of_pos (by positivity)]
    change |O2| ≤ (∫ x, F.Phi x ^ 2) / Real.log 2 * S₁ ^ 2 at hO2
    exact (mul_le_mul_of_nonneg_left (hO2.trans (by gcongr : _ ≤ (2 * π * p.L) / Real.log 2 * S₁ ^ 2))
      (by positivity)).trans_eq (by ring)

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
  have hA0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / (n : ℝ) := by positivity
  have hB0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 := by positivity
  have hL := hF.L_pos.le; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (0 : ℝ) ≤ 8 + 8 * cϱ := by linarith [hF.four_le_cϱ]
  have hK : 0 ≤ (1 / (2 * π ^ 2)) * p.L := by positivity
  unfold KPP
  nlinarith [mul_nonneg hK hA0, mul_nonneg hK hB0,
    mul_nonneg hK (sq_nonneg (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n)),
    show (0 : ℝ) ≤ 32 * π * C by positivity, show (0 : ℝ) ≤ 2 * π / Real.log 2 by positivity]

end ComplexWeightPP

end PrimeSide
end Zeta23

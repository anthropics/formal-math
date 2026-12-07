/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.PrimeSideA.Defs


-- Contains: LocalHyps, EventuallyAt, the 𝓜-bilinearity/sup-bound lemmas, the large-T regime
-- lemmas, and all per-grid-point lemmas for [prop:trace].

/-!
# Prime side, part A — paper §5 [sec:prime]:  [prop:trace], [lem:ends], [eq:Msplit], [prop:mumu], [prop:cross]

Seam with `PrimeSideB.lean` ([prop:PP], [thm:traces]): see the header of
`Zeta23/PrimeSideA/Defs.lean`.  Everything here is ζ-free: the zeros never
appear in §5 ("In this section the zeros play no role", §5); `N(T,2T)` enters [prop:trace]
only through [eq:muints] + [eq:RvM], which we take as hypotheses on an abstract real `N`.

## Shape of the results
All error terms are explicit inequalities, uniform in `T`:
  `∃ C, EventuallyAt cϱ lam (fun p F => |lhs p F − main p F| ≤ C * err p)`
where `EventuallyAt cϱ lam P` means: there is `T₀` such that `P p F` holds for every parameter set
`p` with `p.lam = lam`, `T₀ ≤ p.T` and every taper datum `F` satisfying `LocalHyps cϱ p F`.
So `C` and `T₀` may depend on `c_ϱ`, on the constants inside H-Γ/H-cheb, and on `λ` — the paper
has `C` depending on ϱ only and `T₀ = T₀(λ)` (§5.5); ours is the (weaker, sufficient at fixed λ)
reading.  This is a deviation from the paper.

## Hypotheses consumed (all proved elsewhere in the repository; none is a Lean axiom)
* `Zeta23.GammaFacts` (H-Γ [eq:mufacts]+[eq:muints]) and `Zeta23.ChebyshevMertens` (H-cheb
  [lem:cheb]) — Zeta23/Hypotheses.lean, verbatim (fields of `PaperInputs`).
* `LocalHyps cϱ p F` — taper/test-family facts [eq:psidef], [eq:abdef], [eq:gbounds], [eq:Phi2FT],
                      `∫φ̂² = 2πaL`, `Φ(0) = aL`, `∫Φ² = 2πbL`;
                      [lem:poisson] (★); [eq:PiPfacts] for Π_X;
                      parameter regime [eq:wrange], `0<λ≤1`.
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

/-! ## Hypothesis packages

H-Γ and H-cheb are Zeta23/Hypotheses.lean's `Zeta23.GammaFacts` and `Zeta23.ChebyshevMertens` (about the
concrete `Zeta23.mu` and Λ-sums), taken verbatim.  The taper/test-family facts are packaged here: -/

/-- ψ(r) := min(L, 2/|r|, c_ϱ/(w r²)) [eq:psidef], with the r = 0 guard
(= `Zeta23.Params.psi` / `Taper.psi'` by `rfl` under the bridge).  Majorant for both `φ̂` and `Φ`. -/
def psiA (cϱ : ℝ) (p : Setting) (r : ℝ) : ℝ :=
  if r = 0 then p.L else min p.L (min (2 / |r|) (cϱ / (p.w * r ^ 2)))

/-- Window-generic taper facts without the bandwidth cap `λ ≤ 1` (shared base of
`LocalHypsCore` and `LocalHyps`). -/
structure LocalHypsCoreW (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  /-- [eq:phinorms] `c_ϱ ≥ 4`. -/
  four_le_cϱ : 4 ≤ cϱ
  /-- `0 < λ` [Notation] (no upper cap here). -/
  lam_pos : 0 < p.lam
  /-- [eq:wrange] `1 ≤ w ≤ L/8` (forces `L ≥ 8`). -/
  one_le_w : 1 ≤ p.w
  w_le : p.w ≤ p.L / 8
  /-- "T is large": `l ≥ 1`, i.e. `T ≥ 2πe`. -/
  one_le_l : 1 ≤ p.l
  /-- φ̂ real-analytic facts: continuity; evenness (φ even) [§2.2 "φ̂ and Φ are real, even, entire"]. -/
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r, F.phiHat (-r) = F.phiHat r
  /-- [eq:psidef] `|φ̂(r)| ≤ ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))`, split into three division-free bounds. -/
  phiHat_le_L : ∀ r, |F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r, |F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r, |F.phiHat r| * r ^ 2 ≤ cϱ / p.w
  /-- Integrability consequences of [eq:psidef] (`φ̂² ≤ ψ² ≤ min(L², c_ϱ²/(w²r⁴))`), and
  [eq:psiints] in the packaged form `∫ φ̂(r)²|r| dr ≤ ∫ ψ²|r| = 8 + 8 log(c_ϱL/4w)`. -/
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2 * |r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r, F.phiHat r ^ 2 * |r| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  /-- second moment of `φ̂²`. -/
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2 * r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r, F.phiHat r ^ 2 * r ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  /-- `∫ φ̂(r)² dr = 2π ∫ φ² = 2π a L`. -/
  phiHat_sq_integral : ∫ r, F.phiHat r ^ 2 = 2 * π * F.a * p.L
  /-- `∫ φ̂(r)² cos(ry) dr = 2π A_φ(y)`. -/
  phiHat_sq_fourier : ∀ y, ∫ r, F.phiHat r ^ 2 * Real.cos (r * y) = 2 * π * F.Aphi y
  /-- window-generic remnant of [eq:gbounds]: `g ≥ 0` and `g ≤ A_φ ≤ (L−|y|)₊`. -/
  g_nonneg : ∀ y, 0 ≤ F.g y
  g_le_Aphi : ∀ y, F.g y ≤ F.Aphi y
  Aphi_le : ∀ y, F.Aphi y ≤ max (p.L - |y|) 0
  /-- Φ facts: `Φ` is C¹, even [§2.2]. -/
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r, F.Phi (-r) = F.Phi r
  /-- [eq:psidef] `|Φ(r)| ≤ ψ(r)`, three division-free bounds. -/
  Phi_le_L : ∀ r, |F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r, |F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r, |F.Phi r| * r ^ 2 ≤ cϱ / p.w
  /-- Integrability consequences of [eq:psidef] for Φ. -/
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2 * |x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x, F.Phi x ^ 2 * |x| ≤ 8 + 8 * Real.log (cϱ * p.L / (4 * p.w))
  /-- second moment of `Φ²`. -/
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2 * x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x, F.Phi x ^ 2 * x ^ 2 ≤ 8 + 2 * (cϱ / p.w) ^ 2
  /-- `Φ(0) = aL` [§2.2]. -/
  Phi_zero : F.Phi 0 = F.a * p.L
  /-- `∫_ℝ Φ² = 2π g(0) = 2π b L` [§2.2]. -/
  Phi_sq_integral : ∫ x, F.Phi x ^ 2 = 2 * π * F.b * p.L
  /-- [eq:Phi2FT] `∫_ℝ Φ(x)² cos(xy) dx = 2π g(y)`. -/
  Phi_sq_fourier : ∀ y, ∫ x, F.Phi x ^ 2 * Real.cos (x * y) = 2 * π * F.g y
  /-- [lem:poisson] (★) `Σ_{k∈ℤ} φ̂(τ−τ_k) φ̂(τ'−τ_k) = L Φ(τ−τ')`. -/
  poisson : ∀ τ τ', HasSum (fun k : ℤ => F.phiHat (τ - p.tau k) * F.phiHat (τ' - p.tau k))
    (p.L * F.Phi (τ - τ'))
  /-- window-generic remnant of [eq:abdef]: `1/2 ≤ b ≤ a ≤ 1`. -/
  b_ge_half : 1 / 2 ≤ F.b
  b_le_a : F.b ≤ F.a
  a_le_one : F.a ≤ 1
  /-- [eq:psidef] in majorant form, with the [eq:psiints] integrals. -/
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0, psiA cϱ p r ≤ 4 + 2 * Real.log (cϱ * p.L / (4 * p.w))
  integral_psi_sq_le : ∫ r, psiA cϱ p r ^ 2 ≤ 8 * p.L
  /-- `|φ̂| ≤ ψ` and `|Φ| ≤ ψ` [eq:psidef]. -/
  phiHat_le_psi : ∀ r, |F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r, |F.Phi r| ≤ psiA cϱ p r
  /-- Π_X is continuous and [eq:PiPfacts] `|Π_X(τ)| ≤ 3√X/(1+|τ|)`. -/
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ, |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / (1 + |τ|)

/-- Window-generic core of the taper hypotheses (adds `λ ≤ 1` to `LocalHypsCoreW`). -/
structure LocalHypsCore (cϱ : ℝ) (p : Setting) (F : LocalFun)
    extends LocalHypsCoreW cϱ p F : Prop where
  /-- `λ ≤ 1` [Notation]. -/
  lam_le_one : p.lam ≤ 1

/-- Flat-top taper hypotheses (adds `[eq:gbounds]` plateau lower bound and `[eq:abdef]`
`1 - 2w/L ≤ b` to `LocalHypsCore`). -/
structure LocalHyps (cϱ : ℝ) (p : Setting) (F : LocalFun)
    extends LocalHypsCore cϱ p F : Prop where
  /-- [eq:gbounds] `(L−2w−|y|)₊ ≤ g(y)`. -/
  g_lower : ∀ y, max (p.L - 2 * p.w - |y|) 0 ≤ F.g y
  /-- [eq:abdef] `1 − 2w/L ≤ b`. -/
  b_lower : 1 - 2 * p.w / p.L ≤ F.b

/-- Projection `LocalHypsCore → LocalHypsCoreW`. -/
lemma LocalHypsCore.toCoreW {cϱ : ℝ} {p : Setting} {F : LocalFun} (hF : LocalHypsCore cϱ p F) :
    LocalHypsCoreW cϱ p F := hF.toLocalHypsCoreW

/-- Projection `LocalHyps → LocalHypsCore`. -/
theorem LocalHyps.toCore {cϱ : ℝ} {p : Setting} {F : LocalFun} (hF : LocalHyps cϱ p F) :
    LocalHypsCore cϱ p F := hF.toLocalHypsCore

/-- "For `T ≥ T₀`, uniformly": `P p F` holds for every parameter set `p` at bandwidth ratio `lam`
with `T₀ ≤ p.T` and every functional datum `F` satisfying the local hypotheses. -/
def EventuallyAt (cϱ lam : ℝ) (P : Setting → LocalFun → Prop) : Prop :=
  ∃ T₀ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T → LocalHyps cϱ p F → P p F

/-- "uniformly for T ≥ T₀", Core-quantified: stronger than `EventuallyAt`. -/
def EventuallyAtCore (cϱ lam : ℝ) (P : Setting → LocalFun → Prop) : Prop :=
  ∃ T₀ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T → LocalHypsCore cϱ p F → P p F

/-! ### Bilinearity and symmetry of 𝓜[·,·] (§5.4: "a symmetric bilinear form (Φ² is even)") -/

section MformLemmas
variable {Φ : ℝ → ℝ} {T : ℝ}

lemma Mform_integrableOn (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    IntegrableOn (fun q : ℝ × ℝ => (Φ (q.1 - q.2)) ^ 2 * u q.1 * v q.2)
      ((Set.Icc T (2 * T)) ×ˢ (Set.Icc T (2 * T))) :=
  ((by fun_prop : Continuous fun q : ℝ × ℝ => (Φ (q.1 - q.2)) ^ 2 * u q.1 * v q.2).continuousOn).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

private lemma Mform_add_of_eq {u₁ v₁ u₂ v₂ u₃ v₃ : ℝ → ℝ}
    (h1 : IntegrableOn (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * u₁ q.1 * v₁ q.2)
      (Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T)))
    (h2 : IntegrableOn (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * u₂ q.1 * v₂ q.2)
      (Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T)))
    (h : ∀ q : ℝ × ℝ, Φ (q.1 - q.2) ^ 2 * u₃ q.1 * v₃ q.2 =
      Φ (q.1 - q.2) ^ 2 * u₁ q.1 * v₁ q.2 + Φ (q.1 - q.2) ^ 2 * u₂ q.1 * v₂ q.2) :
    Mform Φ T u₃ v₃ = Mform Φ T u₁ v₁ + Mform Φ T u₂ v₂ := by
  unfold Mform; rw [← integral_add h1 h2]; exact congrArg _ (funext h)

lemma Mform_add_left (hΦ : Continuous Φ) {u v w : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) :
    Mform Φ T (u + v) w = Mform Φ T u w + Mform Φ T v w :=
  Mform_add_of_eq (Mform_integrableOn hΦ hu hw) (Mform_integrableOn hΦ hv hw) fun q => by
    simp only [Pi.add_apply]; ring

lemma Mform_add_right (hΦ : Continuous Φ) {u v w : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) :
    Mform Φ T w (u + v) = Mform Φ T w u + Mform Φ T w v :=
  Mform_add_of_eq (Mform_integrableOn hΦ hw hu) (Mform_integrableOn hΦ hw hv) fun q => by
    simp only [Pi.add_apply]; ring

lemma Mform_const_mul_left (c : ℝ) (u w : ℝ → ℝ) :
    Mform Φ T (fun x => c * u x) w = c * Mform Φ T u w := by
  unfold Mform; rw [← integral_const_mul]; congr 1; funext q; ring

lemma Mform_const_mul_right (c : ℝ) (u w : ℝ → ℝ) :
    Mform Φ T w (fun x => c * u x) = c * Mform Φ T w u := by
  unfold Mform; rw [← integral_const_mul]; congr 1; funext q; ring

/-- Symmetry `𝓜[u,v] = 𝓜[v,u]`: swap `(τ,τ') ↦ (τ',τ)` on the square and use that `Φ` is even. -/
lemma Mform_comm (hΦe : ∀ r, Φ (-r) = Φ r) (u v : ℝ → ℝ) :
    Mform Φ T u v = Mform Φ T v u := by
  unfold Mform
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  conv_rhs => rw [← integral_prod_swap]
  congr 1; funext q; simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show q.2 - q.1 = -(q.1 - q.2) by ring, hΦe]; ring

/-- The trinomial expansion behind [eq:Msplit]. -/
lemma Mform_trinomial (hΦ : Continuous Φ) (hΦe : ∀ r, Φ (-r) = Φ r) {u v w : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Mform Φ T (u + v + w) (u + v + w) =
      Mform Φ T u u + Mform Φ T w w + 2 * Mform Φ T u w + 2 * Mform Φ T u v
        + 2 * Mform Φ T w v + Mform Φ T v v := by
  have huv := hu.add hv; have huvw := huv.add hw
  rw [Mform_add_left hΦ huv hw huvw, Mform_add_left hΦ hu hv huvw,
    Mform_add_right hΦ huv hw hu, Mform_add_right hΦ hu hv hu,
    Mform_add_right hΦ huv hw hv, Mform_add_right hΦ hu hv hv,
    Mform_add_right hΦ huv hw hw, Mform_add_right hΦ hu hv hw,
    Mform_comm hΦe v u, Mform_comm hΦe w u, Mform_comm hΦe v w]
  ring

end MformLemmas


/-! ### The "insert sup bounds" estimate for 𝓜[·,·]  (§5.4) -/

section SupBound
variable {Φ : ℝ → ℝ} {T : ℝ}

/-- `∫_S Φ(x−y)² dy ≤ ∫_ℝ Φ²` (translation invariance and `Φ² ≥ 0`); this is
`sup_τ ∫_I Φ(τ−τ')² dτ' ≤ 2πbL` of §5.4. -/
lemma setIntegral_sq_shift_le (hΦint : Integrable (fun x => Φ x ^ 2)) (S : Set ℝ) (x : ℝ) :
    ∫ y in S, Φ (x - y) ^ 2 ≤ ∫ y, Φ y ^ 2 :=
  (setIntegral_le_integral (hΦint.comp_sub_left x) (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
    (integral_sub_left_eq_self (fun y => Φ y ^ 2) volume x)

/-- **Sup-bound for 𝓜** [prop:cross proof, §5.4: "the remaining three bounds follow by inserting
these sup bounds into the definition of 𝓜[·,·] (an integral over a region of τ'-length T)"]:
if `|u| ≤ B_u` and `|v| ≤ B_v` on `I = [T,2T]` then `|𝓜[u,v]| ≤ B_u B_v · T · ∫_ℝ Φ²`. -/
lemma abs_Mform_le (hT : 0 ≤ T) (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hΦint : Integrable (fun x => Φ x ^ 2)) {Bu Bv : ℝ}
    (hBu : ∀ τ ∈ Set.Icc T (2 * T), |u τ| ≤ Bu) (hBv : ∀ τ ∈ Set.Icc T (2 * T), |v τ| ≤ Bv) :
    |Mform Φ T u v| ≤ Bu * Bv * (T * ∫ x, Φ x ^ 2) := by
  unfold Mform
  set S := Set.Icc T (2 * T) with hS
  have hTS : T ∈ S := ⟨le_rfl, by linarith⟩
  have hBu0 : 0 ≤ Bu := (abs_nonneg _).trans (hBu T hTS); have hBv0 : 0 ≤ Bv := (abs_nonneg _).trans (hBv T hTS)
  have hint3 : IntegrableOn (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2) (S ×ˢ S) := by
    simpa only [mul_one] using Mform_integrableOn (T := T) hΦ (continuous_const (y := (1:ℝ))) (continuous_const (y := (1:ℝ)))
  have h1 : ∫ q in S ×ˢ S, |Φ (q.1 - q.2) ^ 2 * u q.1 * v q.2| ≤ (∫ q in S ×ˢ S, Φ (q.1 - q.2) ^ 2) * (Bu * Bv) :=
    (setIntegral_mono_on (Mform_integrableOn (T := T) hΦ hu hv).abs (hint3.mul_const _)
      (measurableSet_Icc.prod measurableSet_Icc) fun ⟨x, y⟩ ⟨hx, hy⟩ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hBu x hx) (hBv y hy) (abs_nonneg _) hBu0) (sq_nonneg _)).trans_eq
      (integral_mul_const _ _)
  have h2 : ∫ q in S ×ˢ S, Φ (q.1 - q.2) ^ 2 ≤ T * ∫ x, Φ x ^ 2 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint3]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (by rw [hS]; exact integrable_const _)
      (Filter.Eventually.of_forall fun x => setIntegral_sq_shift_le hΦint S x)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, hS, Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  exact (abs_integral_le_integral_abs.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hBu0 hBv0)))).trans_eq
    (by ring)

end SupBound

lemma PX_continuous (X : ℝ) : Continuous (Zeta23.PX X) := by unfold Zeta23.PX; fun_prop

/-! ### The large-T regime: elementary consequences of the hypotheses -/

private lemma div_sq_le_abs {C τ : ℝ} (hτ : 1 ≤ |τ|) : C / τ ^ 2 ≤ |C| :=
  (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
    ((div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by nlinarith [sq_abs τ])).trans_eq (div_one _))

private lemma abs_u_le_of_stirling {u x C B τ : ℝ} (hτ : 1 ≤ |τ|)
    (hst : |u - 1 / (2 * π) * Real.log x| ≤ C / τ ^ 2) (hlog : |Real.log x| ≤ B) :
    |u| ≤ |C| + B := by
  have hterm : |1 / (2 * π) * Real.log x| ≤ B := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three]))
      (abs_nonneg _)).trans (by linarith)
  linarith [abs_sub_abs_le_abs_sub u (1 / (2 * π) * Real.log x), hst.trans (div_sq_le_abs hτ)]

section Regime
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}

lemma Setting.X_pos (p : Setting) : 0 < p.X := Real.exp_pos _

/-- `l ≥ l₀` once `T ≥ 2π e^{l₀}`. -/
lemma Setting.le_l_of_T {l₀ : ℝ} (hT : 2 * π * Real.exp l₀ ≤ p.T) : l₀ ≤ p.l := by
  have h : Real.exp l₀ ≤ p.T / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  simpa [Setting.l, Zeta23.l] using Real.log_le_log (Real.exp_pos _) h

/-- `T ≥ 2π` (in particular `T ≥ 1`, `T > 0`) once `T ≥ 2π e^{l₀}` with `l₀ ≥ 0`. -/
lemma Setting.twopi_le_T {l₀ : ℝ} (hl₀ : 0 ≤ l₀) (hT : 2 * π * Real.exp l₀ ≤ p.T) : 2 * π ≤ p.T := by
  nlinarith [Real.pi_pos, Real.one_le_exp hl₀]

lemma Setting.one_le_T {l₀ : ℝ} (hl₀ : 0 ≤ l₀) (hT : 2 * π * Real.exp l₀ ≤ p.T) : 1 ≤ p.T := by
  linarith [Setting.twopi_le_T hl₀ hT, Real.pi_gt_three]

/-- `X ≥ x₀` once `T ≥ 2π exp(|x₀|/λ)` (`X = (T/2π)^λ → ∞`; this is the "T ≥ T₀(λ)" of §5). -/
lemma Setting.le_X_of_T (hlam : 0 < p.lam) {x₀ : ℝ}
    (hT : 2 * π * Real.exp (|x₀| / p.lam) ≤ p.T) : x₀ ≤ p.X := by
  have h1 : |x₀| ≤ p.lam * p.l := (div_le_iff₀' hlam).1 (Setting.le_l_of_T hT)
  show x₀ ≤ Real.exp (p.lam * p.l)
  linarith [le_abs_self x₀, Real.add_one_le_exp (p.lam * p.l)]

lemma LocalHypsCoreW.eight_le_L (hF : LocalHypsCoreW cϱ p F) : 8 ≤ p.L := by linarith [hF.one_le_w, hF.w_le]
lemma LocalHypsCoreW.L_pos (hF : LocalHypsCoreW cϱ p F) : 0 < p.L := by linarith [hF.eight_le_L]
lemma LocalHypsCoreW.b_pos (hF : LocalHypsCoreW cϱ p F) : 0 < F.b := by linarith [hF.b_ge_half]
lemma LocalHypsCoreW.a_pos (hF : LocalHypsCoreW cϱ p F) : 0 < F.a := hF.b_pos.trans_le hF.b_le_a

lemma LocalHypsCoreW.integral_Phi_sq_le (hF : LocalHypsCoreW cϱ p F) :
    ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := by
  rw [hF.Phi_sq_integral]
  nlinarith [hF.b_le_a.trans hF.a_le_one, hF.L_pos, Real.pi_pos, mul_pos Real.pi_pos hF.L_pos]

lemma LocalHypsCoreW.PiX_le_on_I (hF : LocalHypsCoreW cϱ p F) (hT : 0 < p.T) :
    ∀ τ ∈ Set.Icc p.T (2 * p.T), |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / p.T := fun τ hτ =>
  (hF.PiX_bound τ).trans (div_le_div_of_nonneg_left (by positivity) hT
    (by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1]))

lemma LocalHypsCoreW.Aphi_nonneg (hF : LocalHypsCoreW cϱ p F) (y : ℝ) : 0 ≤ F.Aphi y :=
  (hF.g_nonneg y).trans (hF.g_le_Aphi y)

lemma LocalHypsCoreW.phiHat_sq_mul_integrable_of_bdd (hF : LocalHypsCoreW cϱ p F) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Integrable (fun r => F.phiHat r ^ 2 * g r) := by
  have := hF.phiHat_sq_integrable.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hc x))
  simpa only [mul_comm] using this

lemma LocalHypsCore.eight_le_L (hF : LocalHypsCore cϱ p F) : 8 ≤ p.L := hF.toCoreW.eight_le_L
lemma LocalHypsCore.L_pos (hF : LocalHypsCore cϱ p F) : 0 < p.L := hF.toCoreW.L_pos
lemma LocalHypsCore.b_pos (hF : LocalHypsCore cϱ p F) : 0 < F.b := hF.toCoreW.b_pos
lemma LocalHypsCore.a_pos (hF : LocalHypsCore cϱ p F) : 0 < F.a := hF.toCoreW.a_pos
lemma LocalHypsCore.integral_Phi_sq_le (hF : LocalHypsCore cϱ p F) :
    ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := hF.toCoreW.integral_Phi_sq_le
lemma LocalHypsCore.PiX_le_on_I (hF : LocalHypsCore cϱ p F) (hT : 0 < p.T) :
    ∀ τ ∈ Set.Icc p.T (2 * p.T), |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / p.T :=
  hF.toCoreW.PiX_le_on_I hT
lemma LocalHypsCore.Aphi_nonneg (hF : LocalHypsCore cϱ p F) (y : ℝ) : 0 ≤ F.Aphi y :=
  hF.toCoreW.Aphi_nonneg y
lemma LocalHypsCore.phiHat_sq_mul_integrable_of_bdd (hF : LocalHypsCore cϱ p F) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Integrable (fun r => F.phiHat r ^ 2 * g r) :=
  hF.toCoreW.phiHat_sq_mul_integrable_of_bdd hg hc

lemma LocalHyps.eight_le_L (hF : LocalHyps cϱ p F) : 8 ≤ p.L := hF.toCore.eight_le_L
lemma LocalHyps.L_pos (hF : LocalHyps cϱ p F) : 0 < p.L := hF.toCore.L_pos
lemma LocalHyps.b_pos (hF : LocalHyps cϱ p F) : 0 < F.b := hF.toCore.b_pos
lemma LocalHyps.a_pos (hF : LocalHyps cϱ p F) : 0 < F.a := hF.toCore.a_pos
lemma LocalHyps.integral_Phi_sq_le (hF : LocalHyps cϱ p F) :
    ∫ x, F.Phi x ^ 2 ≤ 2 * π * p.L := hF.toCore.integral_Phi_sq_le
lemma LocalHyps.PiX_le_on_I (hF : LocalHyps cϱ p F) (hT : 0 < p.T) :
    ∀ τ ∈ Set.Icc p.T (2 * p.T), |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X / p.T :=
  hF.toCore.PiX_le_on_I hT

/-- H-cheb [eq:cheb1] ⇒ `|P_X(τ)| ≤ (1/π) Σ_{n≤X} Λ(n)/√n ≤ (3/π)√X ≤ √X` for `X ≥ x₀`
([eq:PiPfacts] second half, §2.1; used as `|P_X| ≤ √X` at §5.4). -/
lemma PX_abs_le (hcheb : Zeta23.ChebyshevMertens) :
    ∃ x₀ : ℝ, ∀ X, x₀ ≤ X → ∀ τ, |Zeta23.PX X τ| ≤ Real.sqrt X := by
  obtain ⟨x₀, hx⟩ := hcheb.cheb1b
  refine ⟨x₀, fun X hX τ => ?_⟩
  unfold Zeta23.PX
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
  have hsum : |∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n : ℝ) / Real.sqrt n * Real.cos (τ * Real.log n)| ≤ 3 * Real.sqrt X :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
      have hn : 0 ≤ (Λ n : ℝ) / Real.sqrt n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg hn]; exact mul_le_of_le_one_right hn (Real.abs_cos_le_one _))).trans (hx X hX)
  exact ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by ring : 1 / Real.pi * (3 * Real.sqrt X) = 3 / Real.pi * Real.sqrt X)).trans <|
    mul_le_of_le_one_left (Real.sqrt_nonneg _) ((div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three]))

/-- Convert `Zeta23.GammaFacts` to `GammaFactsFor` with `q = 1`. -/
lemma gammaFacts_toFor (hΓ : Zeta23.GammaFacts) :
    GammaFactsFor Zeta23.mu (fun τ => (1 : ℝ) * |τ| / (2 * π)) Zeta23.ell1 := by
  simpa only [one_mul] using hΓ

/-- From `GammaFactsFor` with `q ≥ 1`: `|u τ| ≤ C · l` on `[T, 2T]` for `T ≥ T₀`. -/
lemma gamma_abs_le {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ p : Setting, T₀ ≤ p.T →
      ∀ τ ∈ Set.Icc p.T (2 * p.T), |u τ| ≤ C * p.l := by
  obtain ⟨Cs, hCs⟩ := hΓ.stirling
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  refine ⟨Real.log q + Real.log 2 + 1 + |Cs|, 2 * π * Real.exp 1, by positivity, fun p hT τ hτ => ?_⟩
  have hT0 := Setting.twopi_le_T zero_le_one hT; have hl1 := Setting.le_l_of_T hT
  have hτpos : 0 < τ := by linarith [hτ.1, Real.pi_gt_three]
  have hτ1 : 1 ≤ |τ| := by rw [abs_of_pos hτpos]; linarith [hτ.1, Real.pi_gt_three]
  have hlog0 : 0 ≤ Real.log (q * |τ| / (2 * π)) := Real.log_nonneg <| by
    rw [le_div_iff₀ (by positivity), abs_of_pos hτpos]; nlinarith [hτ.1]
  have hlogup : Real.log (q * |τ| / (2 * π)) ≤ Real.log q + Real.log 2 + p.l :=
    (Real.log_le_log (by positivity) (by rw [abs_of_pos hτpos]; gcongr; exact hτ.2 :
      q * |τ| / (2 * π) ≤ q * (2 * p.T) / (2 * π))).trans_eq <| by
      have hTpos : 0 < p.T := by linarith [Real.pi_gt_three]
      rw [show q * (2 * p.T) / (2 * π) = q * (2 * (p.T / (2 * π))) by ring,
        Real.log_mul hq0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]
      simp [Setting.l, Zeta23.l]; ring
  nlinarith [abs_u_le_of_stirling hτ1 (hCs τ hτ1) (abs_of_nonneg hlog0 ▸ hlogup), abs_nonneg Cs, Real.log_pos one_lt_two]

/-- H-Γ [eq:mufacts] ⇒ for `T ≥ T₀`: `|μ(τ)| ≤ l` on `I = [T,2T]` (the paper's `0 < μ ≤ l on I`,
§5.4; only the two-sided bound is needed). -/
lemma mu_abs_le_l (hΓ : Zeta23.GammaFacts) : ∃ T₀ : ℝ, ∀ p : Setting, T₀ ≤ p.T →
    ∀ τ ∈ Set.Icc p.T (2 * p.T), |Zeta23.mu τ| ≤ p.l := by
  obtain ⟨C, hC⟩ := hΓ.stirling
  refine ⟨2 * π * Real.exp (2 * |C| + 1), fun p hT τ hτ => ?_⟩
  have hl := Setting.le_l_of_T hT; have h2π := Setting.twopi_le_T (by positivity) hT
  have hτpos : 0 < τ := by linarith [hτ.1, Real.pi_gt_three]
  have hτ1 : 1 ≤ |τ| := by rw [abs_of_pos hτpos]; linarith [hτ.1, Real.pi_gt_three]
  have hst := abs_of_pos hτpos ▸ hC τ hτ1
  have hlog : Real.log (τ / (2 * π)) ≤ p.l + Real.log 2 :=
    (Real.log_le_log (by positivity) (by gcongr; exact hτ.2 : τ / (2 * π) ≤ 2 * p.T / (2 * π))).trans_eq <| by
      rw [show 2 * p.T / (2 * π) = 2 * (p.T / (2 * π)) by ring, Real.log_mul (by norm_num) (div_ne_zero (by linarith [Real.pi_pos] : 0 < p.T).ne' (by positivity))]
      simp [Setting.l, Zeta23.l, add_comm]
  have hinv : 1 / (2 * π) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos (by linarith [Real.pi_gt_three])
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hmul : 1 / (2 * π) * Real.log (τ / (2 * π)) ≤ 1 / 2 * (p.l + Real.log 2) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right hinv (by linarith [abs_nonneg C, Real.log_nonneg (one_le_two : (1:ℝ) ≤ 2)]))
  exact abs_le.2 ⟨by linarith [hΓ.mu_zero_le τ, hΓ.neg_one_lt_mu_zero, abs_nonneg C],
    by linarith [(abs_le.1 hst).2, div_sq_le_abs (C := C) hτ1]⟩

end Regime

/-! ### Elementary lemmas for [prop:trace] -/

section TraceLemmas

/-- Jordan's inequality on `[0, π]`: for `0 ≤ y ≤ L`, `sin(πy/L) ≥ 2 min(y, L−y)/L` (§5.2:
`|sin(πy/L)|⁻¹ ≤ L/(2 min(y, L−y))`). -/
lemma two_min_div_le_sin {y L : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    2 * min y (L - y) / L ≤ Real.sin (π * y / L) := by
  have hhalf : ∀ z : ℝ, 0 ≤ z → 2 * z ≤ L → 2 * z / L ≤ Real.sin (π * z / L) := fun z hz0 hzL => by
    have hx : π * z / L ≤ π / 2 := by rw [div_le_div_iff₀ hL two_pos]; nlinarith [Real.pi_pos]
    calc 2 * z / L = 2 / π * (π * z / L) := by field_simp
      _ ≤ Real.sin (π * z / L) := Real.mul_le_sin (by positivity) hx
  rcases le_total y (L - y) with h | h
  · rw [min_eq_left h]; exact hhalf y hy0 (by linarith)
  · rw [min_eq_right h, show Real.sin (π * y / L) = Real.sin (π * (L - y) / L) by
      rw [← Real.sin_pi_sub]; congr 1; field_simp]
    exact hhalf (L - y) (by linarith) (by linarith)

variable {cϱ : ℝ} {p : Setting} {F : LocalFun}

lemma LocalHyps.Aphi_nonneg (hF : LocalHyps cϱ p F) (y : ℝ) : 0 ≤ F.Aphi y :=
  ((le_max_right _ _).trans (hF.g_lower y)).trans (hF.g_le_Aphi y)

/-- Unit-step Riemann sums of a monotone function (Mathlib) rescaled to step `h` and combined:
for `μ` monotone and `≥ 0` on `[T−h, ∞)`, `0 < h ≤ T`, `d = ⌊T/h⌋` (§5.2:
`h Σ_{k=0}^{d−1} μ(τ_k) = ∫_T^{2T} μ + O(h μ(2T))`, `recall T < T + dh ≤ 2T < T + (d+1)h`). -/
lemma riemann_sum_monotone {μ : ℝ → ℝ} {T h : ℝ} (hh : 0 < h) (hhT : h ≤ T)
    (hmono : MonotoneOn μ (Set.Ici (T - h))) (hnonneg : ∀ x, T - h ≤ x → 0 ≤ μ x) :
    |h * ∑ k ∈ Finset.range ⌊T / h⌋₊, μ (T + k * h) - ∫ x in T..(2 * T), μ x|
      ≤ 2 * h * μ (2 * T) := by
  have hT : 0 < T := hh.trans_le hhT
  set d : ℕ := ⌊T / h⌋₊ with hd
  have hdh : (d : ℝ) * h ≤ T := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hT.le hh.le))
  have hdh' : T < (d + 1 : ℝ) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (T / h))
  have hd1 : 1 ≤ d := (Nat.one_le_floor_iff _).2 (by rw [le_div_iff₀ hh]; linarith)
  set f : ℝ → ℝ := fun s => μ (T + h * s) with hf
  have hfmono : MonotoneOn f (Set.Ici 0) := fun x hx y hy hxy =>
    hmono (by simp only [Set.mem_Ici] at hx ⊢; nlinarith)
      (by simp only [Set.mem_Ici] at hy ⊢; nlinarith) (by nlinarith)
  have hμint : ∀ a b : ℝ, T - h ≤ a → T - h ≤ b → IntervalIntegrable μ volume a b := fun a b ha hb =>
    (hmono.mono fun x hx => by
      simp only [Set.mem_Ici]; rcases Set.mem_uIcc.1 hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith).intervalIntegrable
  have hcov : ∀ a : ℝ, ∫ s in (0:ℝ)..a, f s = h⁻¹ * ∫ x in T..(T + h * a), μ x := fun a => by
    have e := intervalIntegral.integral_comp_mul_add (a := 0) (b := a) μ hh.ne' T
    rw [mul_zero, zero_add, smul_eq_mul, show h * a + T = T + h * a by ring] at e
    exact (intervalIntegral.integral_congr fun s _ => by simp only [hf]; ring_nf).trans e
  have hup : h * ∑ k ∈ Finset.range d, μ (T + k * h) ≤ ∫ x in T..(2 * T), μ x := by
    have h1 := (hfmono.mono (show Set.Icc (0:ℝ) (0 + d) ⊆ Set.Ici 0 from fun x hx => hx.1)).sum_le_integral
    simp only [zero_add, hcov] at h1
    have h3 : h * ∑ k ∈ Finset.range d, μ (T + k * h) ≤ ∫ x in T..(T + h * d), μ x := by
      rw [Finset.sum_congr rfl fun (k : ℕ) _ => show μ (T + (k : ℝ) * h) = f (k : ℝ) by simp [hf, mul_comm]]
      have := mul_le_mul_of_nonneg_left h1 hh.le; rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
    linarith [intervalIntegral.integral_add_adjacent_intervals (hμint T (T + h * d) (by linarith) (by nlinarith))
      (hμint (T + h * d) (2 * T) (by nlinarith) (by linarith)),
      (intervalIntegral.integral_nonneg (by nlinarith) (fun x hx => hnonneg x (by nlinarith [hx.1])) :
        0 ≤ ∫ x in (T + h * d)..(2 * T), μ x)]
  have hlo : (∫ x in T..(2 * T), μ x) - 2 * h * μ (2 * T) ≤ h * ∑ k ∈ Finset.range d, μ (T + k * h) := by
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd1).symm⟩
    rw [hd'] at hdh hdh' ⊢
    have h1 := (hfmono.mono (show Set.Icc (0:ℝ) (0 + d') ⊆ Set.Ici 0 from fun x hx => hx.1)).integral_le_sum
    simp only [zero_add, hcov] at h1
    have h2 : ∑ i ∈ Finset.range d', f ((i + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (d' + 1), μ (T + k * h) := by
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k _ => show μ (T + ((k + 1 : ℕ) : ℝ) * h) = f ((k + 1 : ℕ) : ℝ) by simp [hf, mul_comm]]
      linarith [hnonneg (T + ((0:ℕ):ℝ) * h) (by simp; linarith)]
    have h3 : (∫ x in T..(T + h * d'), μ x) ≤ h * ∑ k ∈ Finset.range (d' + 1), μ (T + k * h) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) hh.le; rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
    push_cast at hdh hdh'
    have hμ2T : 0 ≤ μ (2 * T) := hnonneg _ (by linarith)
    have htail : ∫ x in (T + h * d')..(2 * T), μ x ≤ 2 * h * μ (2 * T) :=
      (intervalIntegral.integral_mono_on (by nlinarith) (hμint _ _ (by nlinarith) (by linarith))
        intervalIntegrable_const fun x hx =>
        hmono (by simp only [Set.mem_Ici]; nlinarith [hx.1]) (by simp only [Set.mem_Ici]; linarith) hx.2).trans <| by
        rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith
    linarith [intervalIntegral.integral_add_adjacent_intervals (hμint T (T + h * d') (by linarith) (by nlinarith))
      (hμint (T + h * d') (2 * T) (by nlinarith) (by linarith))]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end TraceLemmas

/-! ### Analytic lemmas for [prop:trace]: growth and increments of μ, decay of Π_X -/

private lemma neg_two_pi_le_log_div {x : ℝ} (hx : 1 ≤ x) : -(2 * π) ≤ Real.log (x / (2 * π)) := by
  have hpos : 0 < x / (2 * π) := by positivity
  have h := Real.log_inv (x / (2 * π)) ▸ Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  have hinv : (x / (2 * π))⁻¹ ≤ 2 * π := by rw [inv_div, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  linarith

section TraceAnalytic
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}

/-- From `GammaFactsFor` with `q ≥ 1`: crude global bound `|u τ| ≤ M + |τ|`. -/
lemma gamma_linear_bound {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ, |u τ| ≤ M + |τ| := by
  obtain ⟨C, hC⟩ := hΓ.stirling
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΓ.smooth.continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  refine ⟨max M₁ (1 + Real.log q + |C|), le_max_of_le_right (by positivity), fun τ => ?_⟩
  rcases le_or_gt 1 |τ| with h1 | h1
  · have hx : 0 < |τ| / (2 * π) := by positivity
    have hlog1 : |Real.log (|τ| / (2 * π))| ≤ |τ| / (2 * π) + 2 * π :=
      abs_le.mpr ⟨by linarith [neg_two_pi_le_log_div h1, Real.pi_pos],
        by linarith [Real.log_le_sub_one_of_pos hx, Real.pi_pos]⟩
    have hlog : |Real.log (q * |τ| / (2 * π))| ≤ Real.log q + |τ| / (2 * π) + 2 * π := by
      rw [show q * |τ| / (2 * π) = q * (|τ| / (2 * π)) by ring, Real.log_mul hq0.ne' hx.ne']
      linarith [abs_add_le (Real.log q) (Real.log (|τ| / (2 * π))), abs_of_nonneg hlq]
    have h2 : |1 / (2 * π) * Real.log (q * |τ| / (2 * π))| ≤ 1 + Real.log q + |τ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]
      refine ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
        (by field_simp : 1 / (2 * π) * (Real.log q + |τ| / (2 * π) + 2 * π) = Real.log q / (2 * π) + |τ| / (2 * π) ^ 2 + 1)).trans ?_
      have : Real.log q / (2 * π) + |τ| / (2 * π) ^ 2 + 1 ≤ Real.log q / 1 + |τ| / 1 + 1 := by
        gcongr <;> nlinarith [Real.pi_gt_three]
      linarith
    have hu := (abs_sub_abs_le_abs_sub (u τ) (1 / (2 * π) * Real.log (q * |τ| / (2 * π)))).trans
      ((hC τ h1).trans (div_sq_le_abs h1))
    linarith [le_max_right M₁ (1 + Real.log q + |C|)]
  · have := hM₁ τ ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
    simp only [Real.norm_eq_abs] at this
    linarith [le_max_left M₁ (1 + Real.log q + |C|), abs_nonneg τ]

/-- From `GammaFactsFor` with `q ≥ 1`: increment bound `|u(t+r) - u(t)| ≤ (K|r| + 10 r²)/t`
for `t ≥ 2` and all `r`. -/
lemma gamma_increment_bound {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |u (t + r) - u t| ≤ (K * |r| + 10 * r ^ 2) / t := by
  obtain ⟨C₁, hC₁⟩ := hΓ.deriv_bound
  obtain ⟨M, hM0, hM⟩ := gamma_linear_bound hΓ hq
  refine ⟨max (2 * |C₁|) (4 * M), le_max_of_le_right (by positivity), fun t ht r => ?_⟩
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ ht0]
  rcases le_or_gt |r| (t / 2) with hr | hr
  · have hmvt : ‖u (t + r) - u t‖ ≤ (2 * |C₁| / t) * ‖(t + r) - t‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (t / 2) (3 * t / 2))
        (fun x _ => hΓ.smooth.contDiffAt.differentiableAt (by simp)) (fun x hx => ?_)
        (convex_Icc _ _) ⟨by linarith, by linarith⟩
        ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
      have hx1 : 1 ≤ |x| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
      calc ‖deriv u x‖ = |deriv u x| := Real.norm_eq_abs _
        _ ≤ |C₁| / |x| := (hC₁ x hx1).trans (by gcongr; exact le_abs_self _)
        _ ≤ |C₁| / (t / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith)
            (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1)
        _ = 2 * |C₁| / t := by field_simp
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
    have hmul : |u (t + r) - u t| * t ≤ 2 * |C₁| * |r| := (mul_le_mul_of_nonneg_right hmvt ht0.le).trans_eq (by field_simp)
    nlinarith [le_max_left (2 * |C₁|) (4 * M), abs_nonneg r, sq_nonneg r]
  · have h1 : |u (t + r) - u t| ≤ 2 * M + 5 * |r| := by
      linarith [abs_sub (u (t + r)) (u t), hM (t + r), hM t, abs_add_le t r, abs_of_pos ht0]
    have h2 : |u (t + r) - u t| * t ≤ 4 * M * |r| + 10 * r ^ 2 :=
      (mul_le_mul h1 (show t ≤ 2 * |r| by linarith) ht0.le (by positivity)).trans_eq (by rw [← sq_abs r]; ring)
    nlinarith [le_max_right (2 * |C₁|) (4 * M), abs_nonneg r]

/-- From H-Γ [eq:mufacts] `μ' ≪ |τ|⁻¹` + the crude bound: for `t ≥ 2` and all `r`,
`|μ(t+r) − μ(t)| ≤ (K|r| + 10r²)/t`. -/
lemma mu_increment_bound (hΓ : Zeta23.GammaFacts) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |Zeta23.mu (t + r) - Zeta23.mu t| ≤ (K * |r| + 10 * r ^ 2) / t :=
  gamma_increment_bound (gammaFacts_toFor hΓ) le_rfl

/-- [eq:PiPfacts] shifted (§5.2: `|Π_X(τ)| ≤ 6√X/T for |τ−τ_k| ≤ T/2`, and the tail absorbed via
`(2|r|/t)² > 1`): for `t ≥ 2` and all `r`, `|Π_X(t+r)| ≤ 6√X/t + 12√X r²/t²`. -/
lemma PiX_shift_bound (hF : LocalHypsCore cϱ p F) {t : ℝ} (ht : 2 ≤ t) (r : ℝ) :
    |Zeta23.PiX p.X (t + r)| ≤ 6 * Real.sqrt p.X / t + 12 * Real.sqrt p.X * r ^ 2 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  rcases le_or_gt |r| (t / 2) with hr | hr
  · refine (hF.PiX_bound (t + r)).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    have htr : t / 2 ≤ 1 + |t + r| := by
      have := abs_sub_abs_le_abs_sub t (-r); rw [abs_neg, sub_neg_eq_add, abs_of_pos ht0] at this; linarith
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith) htr).trans_eq (by field_simp; ring)
  · refine (hF.PiX_bound (t + r)).trans (le_trans (div_le_self (by positivity) (by linarith [abs_nonneg (t + r)]))
      (le_trans ?_ (le_add_of_nonneg_left (by positivity))))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 2 < 4 * r ^ 2 by nlinarith [abs_nonneg r, sq_abs r], Real.sqrt_nonneg p.X]

lemma LocalHyps.phiHat_sq_mul_integrable_of_bdd (hF : LocalHyps cϱ p F) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Integrable (fun r => F.phiHat r ^ 2 * g r) := hF.toCore.phiHat_sq_mul_integrable_of_bdd hg hc

/-- `∫ φ̂(r)² sin(ry) dr = 0` (odd integrand; `φ̂` even). -/
lemma integral_phiHat_sq_mul_sin_core (hF : LocalHypsCoreW cϱ p F) (y : ℝ) :
    ∫ r, F.phiHat r ^ 2 * Real.sin (r * y) = 0 := by
  have h := integral_neg_eq_self (fun r => F.phiHat r ^ 2 * Real.sin (r * y)) volume
  simp only [hF.phiHat_even, neg_mul, Real.sin_neg, mul_neg, integral_neg] at h; linarith

private lemma integral_phiHat_sq_mul_trig_lin_core (hF : LocalHypsCoreW cϱ p F) (a b y : ℝ) :
    ∫ r, F.phiHat r ^ 2 * (a * Real.cos (r * y) + b * Real.sin (r * y)) = 2 * π * F.Aphi y * a := by
  rw [show (fun r => F.phiHat r ^ 2 * (a * Real.cos (r * y) + b * Real.sin (r * y)))
      = fun r => a * (F.phiHat r ^ 2 * Real.cos (r * y)) + b * (F.phiHat r ^ 2 * Real.sin (r * y)) by funext _; ring,
    integral_add ((hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun _ => Real.abs_cos_le_one _)).const_mul _)
      ((hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun _ => Real.abs_sin_le_one _)).const_mul _),
    integral_const_mul, integral_const_mul, hF.phiHat_sq_fourier, integral_phiHat_sq_mul_sin_core hF]; ring

lemma integral_phiHat_sq_mul_cos_shift_core (hF : LocalHypsCoreW cϱ p F) (t y : ℝ) :
    ∫ r, F.phiHat r ^ 2 * Real.cos ((t + r) * y) = 2 * π * F.Aphi y * Real.cos (t * y) := by
  simpa only [add_mul, Real.cos_add, neg_mul, ← sub_eq_add_neg] using
    integral_phiHat_sq_mul_trig_lin_core hF (Real.cos (t * y)) (-Real.sin (t * y)) y

lemma integral_phiHat_sq_mul_sin_shift_core (hF : LocalHypsCoreW cϱ p F) (t y : ℝ) :
    ∫ r, F.phiHat r ^ 2 * Real.sin ((t + r) * y) = 2 * π * F.Aphi y * Real.sin (t * y) :=
  (integral_congr_ae (Filter.Eventually.of_forall fun _ => by rw [add_mul, Real.sin_add])).trans
    (integral_phiHat_sq_mul_trig_lin_core hF _ _ y)

/-- `|sin(θ/2)|·‖Σ_{k<d} e^{ikθ}‖ ≤ 1` (complex geometric sum). -/
lemma abs_sin_mul_norm_geom_le (θ : ℝ) (d : ℕ) :
    |Real.sin (θ / 2)| * ‖∑ k ∈ Finset.range d, Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)‖ ≤ 1 := by
  rcases eq_or_ne (Real.sin (θ / 2)) 0 with hs | hs
  · rw [hs, abs_zero, zero_mul]; norm_num
  set w : ℂ := Complex.exp ((θ : ℝ) * Complex.I) with hw
  have hsum : ∑ k ∈ Finset.range d, Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) = ∑ k ∈ Finset.range d, w ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw1 : w ≠ 1 := fun hww => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hw ▸ hww)
    have hθ : θ = n * (2 * π) := by simpa [Complex.mul_im, Complex.I_re, Complex.I_im] using congrArg Complex.im hn
    exact hs (by rw [hθ, show (n : ℝ) * (2 * π) / 2 = n * π by ring]; exact Real.sin_int_mul_pi n)
  have hnormw : ‖w - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [hw, Complex.exp_mul_I, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I - 1).re = Real.cos θ - 1 := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I - 1).im = Real.sin θ := by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him, show (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 by
      have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), Real.sin_sq_add_cos_sq θ], Real.sqrt_sq_eq_abs, abs_mul, abs_two]
  have hwd : ‖w ^ d - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_pow, norm_one, hw, Complex.norm_exp_ofReal_mul_I, one_pow]; norm_num)
  rw [hsum, geom_sum_eq hw1, norm_div, hnormw, mul_div_assoc', div_le_one (by have := abs_pos.2 hs; positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hwd (abs_nonneg (Real.sin (θ / 2)))]

/-- Complex Dirichlet kernel bound for any cutoff `K : ℕ`:
`A_φ(y) · ‖Σ_{k<K} e^{−iτ_k y}‖ ≤ L² / (2 log 2)`. -/
lemma Aphi_mul_norm_tauKernel_le_of (hF : LocalHypsCoreW cϱ p F) {y : ℝ} (hy : Real.log 2 ≤ y)
    (K : ℕ) :
    F.Aphi y * ‖∑ k ∈ Finset.range K, Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I)‖
      ≤ p.L ^ 2 / (2 * Real.log 2) := by
  have hL := hF.L_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA0 := hF.Aphi_nonneg y
  have hyabs : |y| = y := abs_of_nonneg (hlog2.le.trans hy)
  rcases le_or_gt p.L y with hyL | hyL
  · have hz : F.Aphi y = 0 := le_antisymm ((hF.Aphi_le y).trans (by simp [hyabs, hyL])) hA0
    simp [hz, show 0 ≤ p.L ^ 2 / (2 * Real.log 2) by positivity]
  · set m := min y (p.L - y) with hm
    have hnorm : ‖∑ k ∈ Finset.range K, Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I)‖
        = ‖∑ k ∈ Finset.range K, Complex.exp (((k : ℝ) * (-(p.h * y)) : ℝ) * Complex.I)‖ := by
      rw [show ∑ k ∈ Finset.range K, Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I)
            = Complex.exp ((-(p.T * y) : ℝ) * Complex.I)
              * ∑ k ∈ Finset.range K, Complex.exp (((k : ℝ) * (-(p.h * y)) : ℝ) * Complex.I) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
              rw [← Complex.exp_add]; congr 1; simp only [Setting.tau]; push_cast; ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin_eq : |Real.sin (-(p.h * y) / 2)| = Real.sin (π * y / p.L) := by
      rw [show -(p.h * y) / 2 = -(π * y / p.L) by simp only [Setting.h]; field_simp,
        Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by have : 0 < y := hlog2.trans_le hy; positivity)
        (by rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos])
    rw [hnorm]
    set S := ‖∑ k ∈ Finset.range K, Complex.exp (((k : ℝ) * (-(p.h * y)) : ℝ) * Complex.I)‖
    have hS1 : 2 * m / p.L * S ≤ 1 :=
      (mul_le_mul_of_nonneg_right (two_min_div_le_sin hL (hlog2.trans_le hy).le hyL.le) (norm_nonneg _)).trans
        (hsin_eq ▸ abs_sin_mul_norm_geom_le (-(p.h * y)) K)
    have hS2 : 2 * m * S ≤ p.L := by
      have h4 := mul_le_mul_of_nonneg_left hS1 hL.le
      rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hL.ne'] at h4; linarith
    have hA1 : F.Aphi y ≤ p.L - y := (hF.Aphi_le y).trans (by simp [hyabs, hyL.le])
    have key : (p.L - y) * Real.log 2 ≤ p.L * m := by
      rcases le_total y (p.L - y) with h | h
      · rw [hm, min_eq_left h]; nlinarith
      · rw [hm, min_eq_right h]; nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc F.Aphi y * S * (2 * Real.log 2) ≤ (p.L - y) * S * (2 * Real.log 2) := by gcongr
      _ = ((p.L - y) * Real.log 2) * (2 * S) := by ring
      _ ≤ (p.L * m) * (2 * S) := by gcongr
      _ = p.L * (2 * m * S) := by ring
      _ ≤ p.L ^ 2 := by rw [sq]; gcongr

/-- Complex Dirichlet kernel bound: `A_φ(y) · ‖Σ_{k<d} e^{−iτ_k y}‖ ≤ L² / (2 log 2)`. -/
lemma Aphi_mul_norm_tauKernel_le (hF : LocalHypsCoreW cϱ p F) {y : ℝ} (hy : Real.log 2 ≤ y) :
    F.Aphi y * ‖∑ k ∈ Finset.range p.d, Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I)‖
      ≤ p.L ^ 2 / (2 * Real.log 2) :=
  Aphi_mul_norm_tauKernel_le_of hF hy p.d

lemma PcDir_continuous (X : ℝ) (c : ℕ → ℂ) : Continuous (PcDir X c) := by unfold PcDir; fun_prop

private lemma re_mul_exp_neg_I (z : ℂ) (θ : ℝ) :
    z.re * Real.cos θ + z.im * Real.sin θ = (z * Complex.exp ((-θ : ℝ) * Complex.I)).re := by
  rw [Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Real.cos_neg, Real.sin_neg,
    Complex.I_re, Complex.I_im]; ring

lemma PcDir_abs_le (X : ℝ) (c : ℕ → ℂ) (τ : ℝ) :
    |PcDir X c τ| ≤ (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖c n‖ / Real.sqrt n := by
  unfold PcDir
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), re_mul_exp_neg_I]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])) (Real.sqrt_nonneg _)

lemma PcDir_part_integrable (hF : LocalHypsCoreW cϱ p F) (c : ℕ → ℂ) (t : ℝ) :
    Integrable (fun r => F.phiHat r ^ 2 * PcDir p.X c (t + r)) :=
  hF.phiHat_sq_mul_integrable_of_bdd ((PcDir_continuous p.X c).comp (continuous_const_add t))
    (fun x => PcDir_abs_le p.X c (t + x))

/-- Complex-weight `P_c`-part of `[prop:trace]` at one grid point. -/
lemma PcDir_part_eq (hF : LocalHypsCoreW cϱ p F) (c : ℕ → ℂ) (t : ℝ) :
    ∫ r, F.phiHat r ^ 2 * PcDir p.X c (t + r)
      = 2 * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Real.sqrt n)⁻¹ * F.Aphi (Real.log n)
          * ((c n).re * Real.cos (t * Real.log n) + (c n).im * Real.sin (t * Real.log n)) := by
  have h1 : (fun r => F.phiHat r ^ 2 * PcDir p.X c (t + r))
      = fun r => ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ((1 / Real.pi) * (Real.sqrt n)⁻¹)
          * ((c n).re * (F.phiHat r ^ 2 * Real.cos ((t + r) * Real.log n))
            + (c n).im * (F.phiHat r ^ 2 * Real.sin ((t + r) * Real.log n))) := by
    funext r; unfold PcDir; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv]; ring
  have hci (n : ℕ) : Integrable (fun r => (c n).re * (F.phiHat r ^ 2 * Real.cos ((t + r) * Real.log n))) :=
    (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun _ => Real.abs_cos_le_one _)).const_mul _
  have hsi (n : ℕ) : Integrable (fun r => (c n).im * (F.phiHat r ^ 2 * Real.sin ((t + r) * Real.log n))) :=
    (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun _ => Real.abs_sin_le_one _)).const_mul _
  rw [h1, MeasureTheory.integral_finsetSum _ (fun (n : ℕ) _ => show Integrable (fun r => ((1 / Real.pi) * (Real.sqrt n)⁻¹)
      * ((c n).re * (F.phiHat r ^ 2 * Real.cos ((t + r) * Real.log n))
        + (c n).im * (F.phiHat r ^ 2 * Real.sin ((t + r) * Real.log n)))) from ((hci n).add (hsi n)).const_mul _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (hci n) (hsi n),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_phiHat_sq_mul_cos_shift_core hF, integral_phiHat_sq_mul_sin_shift_core hF]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Sum of the `PcDir`-parts over the grid:
`|Σ_{k<d} ∫ φ̂(r)² PcDir(τ_k + r) dr| ≤ (L² / log 2) · Σ_{n≤X} ‖c n‖ / √n` (for `c 1 = 0`). -/
lemma sum_PcDir_part_bound (hF : LocalHypsCoreW cϱ p F) {c : ℕ → ℂ} (hc1 : c 1 = 0) :
    |∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * PcDir p.X c (p.tau k + r)|
      ≤ p.L ^ 2 / Real.log 2 * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp_rw [PcDir_part_eq hF c]
  rw [← Finset.mul_sum, Finset.sum_comm, abs_mul, abs_two]
  have hterm : ∀ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
      |∑ k ∈ Finset.range p.d, (Real.sqrt n)⁻¹ * F.Aphi (Real.log n)
          * ((c n).re * Real.cos (p.tau k * Real.log n)
            + (c n).im * Real.sin (p.tau k * Real.log n))|
        ≤ ‖c n‖ / Real.sqrt n * (p.L ^ 2 / (2 * Real.log 2)) := fun n hn => by
    have hs0 : (0 : ℝ) ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by have := (Finset.mem_Ioc.1 hn).1; omega
      subst hn1; simp [hc1]
    · have hsum_eq : ∑ k ∈ Finset.range p.d, (Real.sqrt n)⁻¹ * F.Aphi (Real.log n)
            * ((c n).re * Real.cos (p.tau k * Real.log n)
              + (c n).im * Real.sin (p.tau k * Real.log n))
          = (Real.sqrt n)⁻¹ * (F.Aphi (Real.log n)
              * (c n * ∑ k ∈ Finset.range p.d,
                  Complex.exp ((-(p.tau k * Real.log n) : ℝ) * Complex.I)).re) := by
        rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [re_mul_exp_neg_I (c n) (p.tau k * Real.log n)]; ring
      rw [hsum_eq, abs_mul, abs_of_nonneg hs0, div_eq_mul_inv, mul_comm (‖c n‖), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      have hy : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn2)
      rw [abs_mul, abs_of_nonneg (hF.Aphi_nonneg _)]
      exact ((mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_mul_le _ _))
        (hF.Aphi_nonneg _)).trans_eq (by ring : _ = ‖c n‖ * (F.Aphi (Real.log n) * ‖∑ k ∈ Finset.range p.d,
          Complex.exp ((-(p.tau k * Real.log n) : ℝ) * Complex.I)‖))).trans
        (mul_le_mul_of_nonneg_left (Aphi_mul_norm_tauKernel_le hF hy) (norm_nonneg _))
  exact ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
    zero_le_two).trans_eq (by rw [← Finset.sum_mul]; field_simp))

/-- Integrability of `φ̂(r)² u(t+r)` for `t > 0` under `GammaFactsFor`. -/
lemma gamma_part_integrable {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q)
    (hF : LocalHypsCoreW cϱ p F) {t : ℝ} (ht0 : 0 < t) :
    Integrable (fun r => F.phiHat r ^ 2 * u (t + r)) := by
  obtain ⟨M, _, hM⟩ := gamma_linear_bound hΓ hq
  exact Integrable.mono' ((hF.phiHat_sq_integrable.const_mul (M + t)).add hF.phiHat_sq_mul_abs_integrable)
    ((hF.phiHat_cont.pow 2).mul (hΓ.smooth.continuous.comp (continuous_const_add t))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => by
      simp only [Real.norm_eq_abs, Pi.add_apply]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hM (t + r), (abs_add_le t r).trans_eq (by rw [abs_of_pos ht0] : |t| + |r| = t + |r|), sq_nonneg (F.phiHat r)])

/-- Generic `u`-part of `[prop:trace]` at one grid point `t ≥ 2`. -/
lemma gamma_part_bound {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q)
    (hF : LocalHypsCoreW cϱ p F) {K : ℝ}
    (hK : ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ, |u (t + r) - u t| ≤ (K * |r| + 10 * r ^ 2) / t)
    {t : ℝ} (ht : 2 ≤ t) :
    |(∫ r, F.phiHat r ^ 2 * u (t + r)) - 2 * π * F.a * p.L * u t|
      ≤ (K * (∫ r, F.phiHat r ^ 2 * |r|) + 10 * (∫ r, F.phiHat r ^ 2 * r ^ 2)) / t := by
  have hint := gamma_part_integrable hΓ hq hF (by linarith : 0 < t)
  rw [show 2 * π * F.a * p.L * u t = ∫ r, F.phiHat r ^ 2 * u t by rw [integral_mul_const, hF.phiHat_sq_integral],
    ← integral_sub hint (hF.phiHat_sq_integrable.mul_const _), ← Real.norm_eq_abs]
  have hgi : Integrable (fun r => (K * (F.phiHat r ^ 2 * |r|) + 10 * (F.phiHat r ^ 2 * r ^ 2)) / t) :=
    ((hF.phiHat_sq_mul_abs_integrable.const_mul K).add (hF.phiHat_sq_mul_sq_integrable.const_mul 10)).div_const t
  refine (norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall fun r => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hK t ht r) (sq_nonneg _)).trans_eq (by ring)
  · rw [integral_div, integral_add (hF.phiHat_sq_mul_abs_integrable.const_mul K)
      (hF.phiHat_sq_mul_sq_integrable.const_mul 10), integral_const_mul, integral_const_mul]

/-- **Π-part of [prop:trace] at one grid point** (§5.2). -/
lemma Pi_part_bound (hF : LocalHypsCore cϱ p F) {t : ℝ} (ht : 2 ≤ t) :
    |∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (t + r)|
      ≤ (6 * Real.sqrt p.X / t) * (2 * π * F.a * p.L)
        + (12 * Real.sqrt p.X / t ^ 2) * ∫ r, F.phiHat r ^ 2 * r ^ 2 := by
  have hgi : Integrable (fun r => (6 * Real.sqrt p.X / t) * F.phiHat r ^ 2
      + (12 * Real.sqrt p.X / t ^ 2) * (F.phiHat r ^ 2 * r ^ 2)) :=
    (hF.phiHat_sq_integrable.const_mul _).add (hF.phiHat_sq_mul_sq_integrable.const_mul _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall fun r => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (PiX_shift_bound hF ht r) (sq_nonneg _)).trans_eq (by ring)
  · rw [integral_add (hF.phiHat_sq_integrable.const_mul _)
      (hF.phiHat_sq_mul_sq_integrable.const_mul _), integral_const_mul, integral_const_mul,
      hF.phiHat_sq_integral]

/-- Integrability of `φ̂(r)² Π_X(t+r)` (bounded × integrable). -/
lemma Pi_part_integrable (hF : LocalHypsCore cϱ p F) (t : ℝ) :
    Integrable (fun r => F.phiHat r ^ 2 * Zeta23.PiX p.X (t + r)) :=
  hF.phiHat_sq_mul_integrable_of_bdd (hF.PiX_cont.comp (continuous_const_add t)) (c := 3 * Real.sqrt p.X)
    fun x => (hF.PiX_bound _).trans (div_le_self (by positivity) (by linarith [abs_nonneg (t + x)]))

/-- Integrability of `φ̂(r)² μ(t+r)` for `t > 0`. -/
lemma mu_part_integrable (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p F) {t : ℝ} (ht0 : 0 < t) :
    Integrable (fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r)) :=
  gamma_part_integrable (gammaFacts_toFor hΓ) le_rfl hF.toCoreW ht0

/-- `GammaFactsFor` ⇒ `u ≥ 0` far out (Stirling). -/
lemma gamma_nonneg_eventually {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ x, τ₀ ≤ x → 0 ≤ u x := by
  obtain ⟨C, hC⟩ := hΓ.stirling
  refine ⟨2 * π * Real.exp (2 * π * |C|), by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * π * |C| by positivity)]
  have hx0 : 0 < x := by linarith
  have hst := abs_of_pos hx0 ▸ hC x (by rwa [abs_of_pos hx0])
  have hlog : 2 * π * |C| ≤ Real.log (q * x / (2 * π)) :=
    Real.log_exp (2 * π * |C|) ▸ Real.log_le_log (Real.exp_pos _) (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  have h2 : |C| ≤ 1 / (2 * π) * Real.log (q * x / (2 * π)) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  linarith [(abs_le.1 hst).1, div_sq_le_abs (C := C) (by rwa [abs_of_pos hx0] : 1 ≤ |x|)]

/-- `GammaFactsFor` ⇒ `NuBound`-style bound `|u τ| ≤ C₀ · l + log⁺(|τ|/(4T))`. -/
lemma gamma_nuBound {u : ℝ → ℝ} {q : ℝ} {e1 : ℝ → ℝ}
    (hΓ : GammaFactsFor u (fun τ => q * |τ| / (2 * π)) e1) (hq : 1 ≤ q) :
    ∃ C₀ T₀ : ℝ, 1 ≤ C₀ ∧ ∀ p : Setting, T₀ ≤ p.T → ∀ τ : ℝ,
      |u τ| ≤ C₀ * p.l + max (Real.log (|τ| / (4 * p.T))) 0 := by
  obtain ⟨M, hM0, hM⟩ := gamma_linear_bound hΓ hq
  obtain ⟨Cs, hCs⟩ := hΓ.stirling
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  set C₀ := max 1 (M + Real.log q + |Cs| + 11)
  refine ⟨C₀, 2 * π * Real.exp 1, le_max_left _ _, fun p hT τ => ?_⟩
  have hl1 := Setting.le_l_of_T hT; have hC₀M : M + Real.log q + |Cs| + 11 ≤ C₀ := le_max_right _ _
  have hT0 : 0 < p.T := by linarith [Setting.twopi_le_T zero_le_one hT, Real.pi_gt_three]
  have hmax0 : 0 ≤ max (Real.log (|τ| / (4 * p.T))) 0 := le_max_right _ _
  rcases le_or_gt |τ| 1 with hτ1 | hτ1
  · nlinarith [hM τ, abs_nonneg Cs]
  · have hτ0 : 0 < |τ| := by linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
    have hlog_eq : Real.log (q * |τ| / (2 * π)) = Real.log q + Real.log 4 + p.l + Real.log (|τ| / (4 * p.T)) := by
      rw [show q * |τ| / (2 * π) = (q * (4 * (p.T / (2 * π)))) * (|τ| / (4 * p.T)) by field_simp,
        Real.log_mul (by positivity) (by positivity), Real.log_mul hq0.ne' (by positivity),
        Real.log_mul (by norm_num) (by positivity)]; simp [Setting.l, Zeta23.l]; ring
    have hlog_abs : |Real.log (q * |τ| / (2 * π))| ≤ Real.log q + 2 * π + 2 + p.l + max (Real.log (|τ| / (4 * p.T))) 0 :=
      abs_le.mpr ⟨by linarith [neg_two_pi_le_log_div (by nlinarith : 1 ≤ q * |τ|), Real.pi_pos],
        by linarith [hlog_eq, hlog4, le_max_left (Real.log (|τ| / (4 * p.T))) 0, Real.pi_pos]⟩
    nlinarith [abs_u_le_of_stirling hτ1.le (hCs τ hτ1.le) hlog_abs, Real.pi_lt_four, abs_nonneg Cs]

/-- The grid: `τ_k ∈ [T, 2T]` for `0 ≤ k < d` (§2.2 "τ_0,…,τ_{d−1} ∈ [T,2T)"), and `d ≤ LT/2π`. -/
lemma Setting.d_le (p : Setting) (h : 0 ≤ p.L * p.T) : (p.d : ℝ) ≤ p.L * p.T / (2 * π) := Nat.floor_le (by positivity)

lemma Setting.d_eq_floor (p : Setting) (hL : 0 < p.L) : p.d = ⌊p.T / p.h⌋₊ := by
  simp only [Setting.d, Setting.h]; congr 1; field_simp

lemma Setting.tau_natCast (p : Setting) (k : ℕ) : p.tau k = p.T + k * p.h := by simp [Setting.tau]

lemma Setting.tau_mem (p : Setting) (hL : 0 < p.L) (hT : 0 ≤ p.T) {k : ℕ} (hk : k ∈ Finset.range p.d) :
    p.T ≤ p.tau k ∧ p.tau k ≤ 2 * p.T := by
  rw [Setting.tau_natCast]
  have hh : 0 < p.h := by simp only [Setting.h]; positivity
  have hk' : (k : ℝ) + 1 ≤ p.d := by exact_mod_cast Finset.mem_range.1 hk
  have hd : (p.d : ℝ) * p.h ≤ p.T := by
    have := (le_div_iff₀ (by positivity)).1 (p.d_le (by positivity : 0 ≤ p.L * p.T))
    simp only [Setting.h]; rw [mul_div_assoc', div_le_iff₀ hL]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

end TraceAnalytic

end PrimeSide
end Zeta23

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Side.Limits
public import QL.P03.Quotient.Accept
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import QL.Prob.Measure.Density
import QL.Prob.Measure.Unfold
import QL.Prob.Measure.JointDensity
import QL.Lattice.Torus.Character

/-! # Paper 3, Section 13.3: entropy regularization -/

public section

namespace QL.P03

open InformationTheory Euclid Real MeasureTheory ProbabilityTheory
open Limits (dens ent kl noiseOn smoothed gain)

/-! ## Continuous densities on a compact group -/

/-- The measure with the density `u`. -/
private noncomputable def ofDens {G : Type} [MeasurableSpace G] (m : Measure G) (u : G → ℝ) : Measure G :=
  m.withDensity fun z => .ofReal (u z)

section
variable {G : Type} [TopologicalSpace G] {u v : C(G, ℝ)} {t : ℝ}

private theorem mix_pos (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : G) :
    0 < (1 - t) * u z + t * v z :=
  convex_Ioi (𝕜 := ℝ) (0 : ℝ) (hu z) (hv z) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

variable [MeasurableSpace G] [BorelSpace G] {m : Measure G}

private theorem integral_ofDens (hu : ∀ z, 0 < u z) (f : G → ℝ) : ∫ z, f z ∂ofDens m u = ∫ z, u z * f z ∂m :=
  integral_withDensity_ofReal u.continuous.measurable (fun z => (hu z).le) f

private theorem integral_eq_one (hu : ∀ z, 0 < u z) [IsProbabilityMeasure (ofDens m u)] : ∫ z, u z ∂m = 1 := by
  simpa using (integral_ofDens (m := m) hu fun _ => 1).symm

private theorem ofDens_mix (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ofDens m (fun z => (1 - t) * u z + t * v z) =
      ENNReal.ofReal (1 - t) • ofDens m u + ENNReal.ofReal t • ofDens m v := by
  have rest : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  rw [ofDens, ofDens, ofDens, smul_withDensity_ofReal rest, smul_withDensity_ofReal ht.1,
    ← withDensity_add_left (by fun_prop)]
  congr with z
  exact ENNReal.ofReal_add (mul_nonneg rest (hu z).le) (mul_nonneg ht.1 (hv z).le)

variable [IsProbabilityMeasure m]

private theorem rnDeriv_ofDens (hu : ∀ z, 0 < u z) : ∀ᵐ z ∂m, ((ofDens m u).rnDeriv m z).toReal = u z := by
  filter_upwards [Measure.rnDeriv_withDensity m (f := fun z => .ofReal (u z)) (by fun_prop)] with z hz
  rw [ofDens, hz, ENNReal.toReal_ofReal (hu z).le]

variable [CompactSpace G]

private theorem integrable {f : G → ℝ} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

private theorem integrable_mul {b : G → ℝ} (hb : Measurable b) (h1 : ∀ z, |b z| ≤ 1) (u : C(G, ℝ)) :
    Integrable (fun z => u z * b z) m :=
  (integrable u.continuous).mul_bdd hb.aestronglyMeasurable (.of_forall h1)

private theorem lipschitz {b : G → ℝ} (hb : Measurable b) (h1 : ∀ z, |b z| ≤ 1) :
    LipschitzWith 1 fun u : C(G, ℝ) => ∫ z, u z * b z ∂m := by
  refine .mk_one fun u v => ?_
  rw [dist_eq_norm, ← integral_sub (integrable_mul hb h1 u) (integrable_mul hb h1 v)]
  refine (norm_integral_le_of_norm_le_const (C := dist u v) (.of_forall fun z => ?_)).trans (by simp)
  rw [← sub_mul, norm_mul, ← dist_eq_norm]
  exact (mul_le_of_le_one_right dist_nonneg (h1 z)).trans (ContinuousMap.dist_apply_le_dist z)

private theorem lipschitz_one : LipschitzWith 1 fun u : C(G, ℝ) => ∫ z, u z ∂m := by
  simpa using lipschitz (m := m) (b := fun _ => 1) measurable_const (by simp)

private theorem sub_lt_mul_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) : x - y < x * log (x / y) := by
  have lt := self_sub_one_lt_mul_log (div_pos hx hy).le fun e => ne (eq_of_div_eq_one e)
  rwa [div_sub_one hy.ne', div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hy] at lt

/-- Gibbs' inequality with its case of equality. -/
private theorem gibbs (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (mass : ∫ z, u z ∂m = ∫ z, v z ∂m) :
    0 ≤ ∫ z, u z * log (u z / v z) ∂m ∧ (∫ z, u z * log (u z / v z) ∂m = 0 → ofDens m u = ofDens m v) := by
  have cont : Continuous fun z => u z * log (u z / v z) :=
    u.continuous.mul (.log (u.continuous.div v.continuous fun z => (hv z).ne') fun z => (div_pos (hu z) (hv z)).ne')
  have nonneg (z) : 0 ≤ u z * log (u z / v z) - (u z - v z) := by
    rcases eq_or_ne (u z) (v z) with eq | ne
    · simp [eq, (hv z).ne']
    · exact sub_nonneg.2 (sub_lt_mul_log (hu z) (hv z) ne).le
  have shift : ∫ z, u z * log (u z / v z) - (u z - v z) ∂m = ∫ z, u z * log (u z / v z) ∂m := by
    rw [integral_sub (integrable cont) (integrable (by fun_prop)),
      integral_sub (integrable u.continuous) (integrable v.continuous), mass, sub_self, sub_zero]
  refine ⟨shift ▸ integral_nonneg nonneg, fun zero => withDensity_congr_ae ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg nonneg (integrable (by fun_prop))).1 (shift.trans zero)] with z hz
  rw [not_not.1 fun ne => (sub_pos.2 (sub_lt_mul_log (hu z) (hv z) ne)).ne' hz]

/-- `Ent(μ) + KL(μ ‖ μ') = -∫ ϖ ln ϖ'` -/
private theorem ent_add_kl (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    -∫ z, u z * log (u z) ∂m + ∫ z, u z * log (u z / v z) ∂m = -∫ z, u z * log (v z) ∂m := by
  have cont : Continuous fun z => u z * log (v z) := u.continuous.fun_mul (v.continuous.log fun z => (hv z).ne')
  simp only [log_div (hu _).ne' (hv _).ne', mul_sub]
  rw [integral_sub (integrable (by fun_prop)) (integrable cont)]
  ring

/-- The identity for `Ent(μ_t)`, and the inequality that follows from it. -/
private theorem ent_mix (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (mass : ∫ z, u z ∂m = ∫ z, v z ∂m)
    (le : -∫ z, u z * log (u z) ∂m ≤ -∫ z, v z * log (v z) ∂m) (ht : t ∈ Set.Icc (0 : ℝ) 1) {c : C(G, ℝ)}
    (hc : ∀ z, c z = (1 - t) * u z + t * v z) :
    -∫ z, u z * log (u z) ∂m + t * ∫ z, v z * log (v z / c z) ∂m ≤ -∫ z, c z * log (c z) ∂m := by
  have pos (z) : 0 < c z := hc z ▸ mix_pos hu hv ht z
  have linear {b : G → ℝ} (hb : Continuous b) :
      ∫ z, c z * b z ∂m = (1 - t) * ∫ z, u z * b z ∂m + t * ∫ z, v z * b z ∂m := by
    simp only [hc, add_mul, mul_assoc]
    rw [integral_add (integrable (by fun_prop)) (integrable (by fun_prop)), integral_const_mul, integral_const_mul]
  have identity : -∫ z, c z * log (c z) ∂m =
      (1 - t) * (-∫ z, u z * log (u z) ∂m + ∫ z, u z * log (u z / c z) ∂m) +
        t * (-∫ z, v z * log (v z) ∂m + ∫ z, v z * log (v z / c z) ∂m) := by
    rw [ent_add_kl hu pos, ent_add_kl hv pos, linear (c.continuous.log fun z => (pos z).ne')]
    ring
  have mass' : ∫ z, u z ∂m = ∫ z, c z ∂m := by
    simpa [← mass, ← add_mul] using (linear (b := fun _ => 1) continuous_const).symm
  have kl_nonneg : 0 ≤ ∫ z, u z * log (u z / c z) ∂m := (gibbs hu pos mass').1
  have rest : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have share : 0 ≤ t := ht.1
  calc _ = (1 - t) * (-∫ z, u z * log (u z) ∂m + 0) +
        t * (-∫ z, u z * log (u z) ∂m + ∫ z, v z * log (v z / c z) ∂m) := by ring
    _ ≤ _ := by rw [identity]; gcongr

/-- `KL(μ ‖ μ_t)` is continuous in `t`. -/
private theorem continuousOn_kl (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    ContinuousOn (fun t : ℝ => ∫ z, v z * log (v z / ((1 - t) * u z + t * v z)) ∂m) (Set.Icc 0 1) := by
  have pos (p : Set.Icc (0 : ℝ) 1 × G) : 0 < (1 - p.1) * u p.2 + p.1 * v p.2 := mix_pos hu hv p.1.2 _
  have quot : Continuous fun p : Set.Icc (0 : ℝ) 1 × G => v p.2 / ((1 - p.1) * u p.2 + p.1 * v p.2) :=
    .div (by fun_prop) (by fun_prop) fun p => (pos p).ne'
  let T : C(Set.Icc (0 : ℝ) 1 × G, ℝ) := ⟨fun p => v p.2 * log (v p.2 / ((1 - p.1) * u p.2 + p.1 * v p.2)),
    .mul (by fun_prop) (quot.log fun p => (div_pos (hv _) (pos p)).ne')⟩
  exact continuousOn_iff_continuous_domRestrict.2 (lipschitz_one.continuous.comp T.curry.continuous)

variable [AddCommGroup G] [IsTopologicalAddGroup G]

private theorem continuous_integral_sub (u : C(G, ℝ)) :
    Continuous fun p : ProbabilityMeasure G × G => ∫ y, u (p.2 - y) ∂p.1 := by
  have pairing : Continuous fun p : ProbabilityMeasure G × C(G, ℝ) => ∫ y, p.2 y ∂p.1 :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun P => lipschitz_one (m := (P : Measure G)))
      ProbabilityMeasure.continuous_integral_continuousMap
  let T : C(G × G, ℝ) := ⟨fun p => u (p.1 - p.2), by fun_prop⟩
  exact pairing.comp (continuous_id.prodMap T.curry.continuous)

/-- The density `u * P`. -/
private noncomputable def convDens (u : C(G, ℝ)) (P : ProbabilityMeasure G) : C(G, ℝ) :=
  ⟨fun z => ∫ y, u (z - y) ∂(P : Measure G), (continuous_integral_sub u).comp (.prodMk_right P)⟩

/-- `u * P` depends continuously on `P`, for the weak topology and the uniform norm. -/
private theorem continuous_convDens (u : C(G, ℝ)) : Continuous (convDens u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_integral_sub u)

/-- `u * P` lies between `min u` and `max u`. -/
private theorem convDens_mem_Icc {a b : ℝ} (h : ∀ z, u z ∈ Set.Icc a b) (P : ProbabilityMeasure G) (z : G) :
    convDens u P z ∈ Set.Icc a b := by
  have lower : ∫ _, a ∂(P : Measure G) ≤ ∫ y, u (z - y) ∂(P : Measure G) :=
    integral_mono (integrable_const _) (integrable (by fun_prop)) fun y => (h _).1
  have upper : ∫ y, u (z - y) ∂(P : Measure G) ≤ ∫ _, b ∂(P : Measure G) :=
    integral_mono (integrable (by fun_prop)) (integrable_const _) fun y => (h _).2
  exact ⟨by simpa [convDens] using lower, by simpa [convDens] using upper⟩

private theorem convDens_pos (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) (z : G) : 0 < convDens u P z := by
  obtain ⟨x, -, least⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty u.continuous.continuousOn
  obtain ⟨y, -, greatest⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty u.continuous.continuousOn
  exact (hu x).trans_le (convDens_mem_Icc (fun _ => ⟨least trivial, greatest trivial⟩) P z).1

variable [SecondCountableTopology G] [m.IsAddLeftInvariant]

private theorem ofDens_conv (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) :
    ofDens m u ∗ P = ofDens m (convDens u P) := by
  rw [ofDens, Measure.conv_comm, Measure.conv_withDensity _ (by fun_prop), ofDens]
  exact congrArg _ (funext fun z =>
    (ofReal_integral_eq_lintegral_ofReal (integrable (by fun_prop)) (.of_forall fun y => (hu _).le)).symm)

omit [IsProbabilityMeasure m] [CompactSpace G] [SecondCountableTopology G] in
/-- Translations preserve the entropy. -/
private theorem ent_sub (y : G) : ∫ z, u (z - y) * log (u (z - y)) ∂m = ∫ z, u z * log (u z) ∂m :=
  integral_sub_right_eq_self (fun z => u z * log (u z)) y

omit [m.IsAddLeftInvariant] in
/-- The entropy is concave: the entropy of the mixture of the translates is at least the mean of their entropies. -/
private theorem ent_concave (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) :
    ∫ z, convDens u P z * log (convDens u P z) ∂m ≤ ∫ y, ∫ z, u (z - y) * log (u (z - y)) ∂m ∂P := by
  let φ : C(G, ℝ) := ⟨fun z => u z * log (u z), continuous_mul_log.comp u.continuous⟩
  have jensen (z) : convDens u P z * log (convDens u P z) ≤ convDens φ P z :=
    convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici (.of_forall fun y => (hu _).le)
      (integrable (by fun_prop)) (integrable (f := fun y => φ (z - y)) (by fun_prop))
  calc _ ≤ ∫ z, ∫ y, φ (z - y) ∂P ∂m :=
        integral_mono (integrable (by fun_prop)) (integrable (convDens φ P).continuous) jensen
    _ = _ := integral_integral_swap (integrable (by fun_prop))

private theorem ent_convDens (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) :
    ∫ z, convDens u P z * log (convDens u P z) ∂m ≤ ∫ z, u z * log (u z) ∂m :=
  (ent_concave hu P).trans_eq (by simp [ent_sub])

end

/-! ## Entropy on the torus -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {L : Submodule ℤ V} {τ δ θ : ℝ} {a : Torus L → ℝ}

instance : IsProbabilityMeasure (noiseOn L τ) := instIsProbabilityMeasureMap

theorem map_add_map_add [DiscreteTopology L] (μ : Measure (Torus L)) (y y' : Torus L) :
    (μ.map (· + y)).map (· + y') = μ.map (· + (y + y')) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_assoc]

/-- The translations that fix `μ`. -/
private def stabilizer [DiscreteTopology L] (μ : Measure (Torus L)) : AddSubgroup (Torus L) where
  carrier := {y | μ.map (· + y) = μ}
  zero_mem' := by simp
  add_mem' {y y'} h h' := by rw [Set.mem_ofPred, ← map_add_map_add, h, h']
  neg_mem' {y} h := by
    have back : (μ.map (· + y)).map (· + -y) = μ := by simp [map_add_map_add]
    rwa [h] at back

private theorem mem_stabilizer [DiscreteTopology L] {μ : Measure (Torus L)} {y} :
    y ∈ stabilizer μ ↔ μ.map (· + y) = μ := .rfl

section
variable [DiscreteTopology L] {u v w : C(Torus L, ℝ)} {μ μ' : Measure (Torus L)}

private theorem noiseOn_mem : noiseOn L τ ∈ smoothed L τ := ⟨.dirac 0, inferInstance, (Measure.conv_dirac_zero _).symm⟩

/-- `𝒦` is convex. -/
private theorem mix_mem (hμ : μ ∈ smoothed L τ) (hμ' : μ' ∈ smoothed L τ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • μ' ∈ smoothed L τ := by
  obtain ⟨P, _, rfl⟩ := hμ
  obtain ⟨Q, _, rfl⟩ := hμ'
  refine ⟨ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q, ⟨?_⟩, ?_⟩
  · simp [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1]
  · rw [Measure.conv_add, Measure.conv_smul_right, Measure.conv_smul_right]

variable [IsZLattice ℝ L]

/-- PAPER. P03 Section 13.3: `Ent(μ) ≤ 0` for every probability measure with a density `ϖ`. The entropy is
`-KL(μ ‖ dz)`, which is `-∞` if and only if `ϖ ln ϖ` is not integrable. -/
theorem ent_eq_neg_klDiv {L : Submodule ℤ V} [DiscreteTopology L] {μ : Measure (Torus L)} [IsZLattice ℝ L]
    [IsProbabilityMeasure μ] (hμ : μ ≪ haar L) :
    (klDiv μ (haar L) ≠ ⊤ ↔ Integrable (fun z => dens μ z * log (dens μ z)) (haar L)) ∧
      ent μ = -(klDiv μ (haar L)).toReal :=
  ⟨klDiv_ne_top_iff.trans ((and_iff_right hμ).trans (integrable_rnDeriv_mul_log_iff hμ).symm),
    congrArg _ ((integral_rnDeriv_mul_log hμ).trans (toReal_klDiv_of_measure_eq hμ (by simp)).symm)⟩

private theorem ent_ofDens (hu : ∀ z, 0 < u z) : ent (ofDens (haar L) u) = -∫ z, u z * log (u z) ∂haar L :=
  congrArg _ (integral_congr_ae ((rnDeriv_ofDens hu).mono fun z hz => by simp only [dens, hz]))

private theorem kl_ofDens (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    kl (ofDens (haar L) u) (ofDens (haar L) v) = ∫ z, u z * log (u z / v z) ∂haar L :=
  integral_congr_ae (((rnDeriv_ofDens hu).and (rnDeriv_ofDens hv)).mono fun z hz => by simp only [dens, hz])

private theorem gain_ofDens (hu : ∀ z, 0 < u z) :
    gain a θ (ofDens (haar L) u) = ∫ z, u z * a z ∂haar L - θ * ∫ z, u z * log (u z) ∂haar L := by
  rw [gain, integral_ofDens hu, ent_ofDens hu, mul_neg, sub_eq_add_neg]

private theorem mem_smoothed (hw : ∀ z, 0 < w z) (e : noiseOn L τ = ofDens (haar L) w) :
    μ ∈ smoothed L τ ↔ ∃ P, μ = ofDens (haar L) (convDens w P) := by
  simp only [smoothed, e, ← ofDens_conv hw]
  exact ⟨fun ⟨P, prob, eq⟩ => ⟨⟨P, prob⟩, eq⟩, fun ⟨P, eq⟩ => ⟨P, P.2, eq⟩⟩

variable (hτ : 0 < τ)
include hτ

/-- By Poisson summation, `μ₀` has the density `ϖ₀(z) = ∑_d e^(-π τ² ‖d‖²) e^(2πi ⟪d, z⟫)`, which is continuous,
positive and at most `ϖ₀(0) = ρ_(1/τ)(L*)`. -/
private theorem exists_series : ∃ w : C(Torus L, ℝ), noiseOn L τ = ofDens (haar L) w ∧
    (∀ z, (w z : ℂ) = ∑' d : dual L, exp (-π * τ ^ 2 * ‖(d : V)‖ ^ 2) * character d z) ∧ (∀ z, 0 < w z) ∧
    (∀ z, w z ≤ w 0) ∧ w 0 = gaussianMass (1 / τ) (dual L : Set V) := by
  have hL : IsFullRankLattice L := ⟨inferInstance, linearSpan_full L⟩
  have series (z : Torus L) :
      (wrapped L τ z.out : ℂ) = ∑' d : dual L, exp (-π * τ ^ 2 * ‖(d : V)‖ ^ 2) * character d z := by
    rw [hL.wrapped_eq hτ, ← (Equiv.neg _).tsum_eq]
    refine tsum_congr fun d => ?_
    simp [chr_eq_cexp, character_apply, gaussianWeight]
    ring_nf
  have zero : wrapped L τ (0 : Torus L).out = gaussianMass (1 / τ) (dual L : Set V) := by
    rw [← Complex.ofReal_inj, show (0 : Torus L) = pr L 0 from rfl, periodic_wrapped.out, hL.wrapped_eq hτ,
      gaussianMass, Complex.ofReal_tsum]
    simp [chr]
  refine ⟨⟨fun z => wrapped L τ z.out, periodic_wrapped.continuous_out (hL.continuous_wrapped hτ)⟩,
    hL.map_pr_gaussianMeasure hτ, series, fun _ => hL.wrapped_pos hτ _, fun z => ?_, zero⟩
  exact (one_div τ ▸ hL.wrapped_le hτ _ :).trans_eq zero.symm

private theorem exists_dens : ∃ w : C(Torus L, ℝ), (∀ z, 0 < w z) ∧
    (∀ z, w z ≤ gaussianMass (1 / τ) (dual L : Set V)) ∧ noiseOn L τ = ofDens (haar L) w :=
  have ⟨w, density, _, pos, le, zero⟩ := exists_series (L := L) hτ
  ⟨w, pos, fun z => (le z).trans_eq zero, density⟩

private theorem exists_ofDens (hμ : μ ∈ smoothed L τ) :
    ∃ u : C(Torus L, ℝ), (∀ z, 0 < u z) ∧ ∫ z, u z ∂haar L = 1 ∧ μ = ofDens (haar L) u := by
  obtain ⟨w, hw, -, e⟩ := exists_dens (L := L) hτ
  obtain ⟨P, rfl⟩ := (mem_smoothed hw e).1 hμ
  have : IsProbabilityMeasure (ofDens (haar L) (convDens w P)) := by
    rw [← ofDens_conv hw, ← e]
    infer_instance
  exact ⟨_, convDens_pos hw P, integral_eq_one (convDens_pos hw P), rfl⟩

private theorem ent_nonpos_of_mem (hμ : μ ∈ smoothed L τ) : ent μ ≤ 0 := by
  obtain ⟨u, -, -, e⟩ := exists_ofDens hτ hμ
  obtain ⟨P, _, rfl⟩ := hμ
  exact (ent_eq_neg_klDiv (e ▸ withDensity_absolutelyContinuous ..)).2.trans_le (neg_nonpos.2 ENNReal.toReal_nonneg)

/-- The maximum is attained, as `𝒦` is the continuous image of a compact space. -/
private theorem exists_isMaxOn (ha : IsAcceptanceFunction a) : ∃ μ ∈ smoothed L τ,
    IsMaxOn (gain a θ) (smoothed L τ) μ := by
  obtain ⟨w, hw, -, e⟩ := exists_dens (L := L) hτ
  let φ : C(ℝ, ℝ) := ⟨_, continuous_mul_log⟩
  have accept : Continuous fun P => ∫ z, convDens w P z * a z ∂haar L :=
    (lipschitz ha.measurable ha.abs_le).continuous.comp (continuous_convDens w)
  have entropy : Continuous fun P => ∫ z, convDens w P z * log (convDens w P z) ∂haar L :=
    lipschitz_one.continuous.comp (φ.continuous_postcomp.comp (continuous_convDens w))
  have cont : Continuous fun P => gain a θ (ofDens (haar L) (convDens w P)) := by
    simp only [gain_ofDens (convDens_pos hw _)]
    exact accept.sub (entropy.const_mul θ)
  obtain ⟨P, -, hP⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  refine ⟨_, (mem_smoothed hw e).2 ⟨P, rfl⟩, fun μ hμ => ?_⟩
  obtain ⟨Q, rfl⟩ := (mem_smoothed hw e).1 hμ
  exact hP trivial

private theorem ent_le_conv (hμ : μ ∈ smoothed L τ) (P : Measure (Torus L)) (hP : IsProbabilityMeasure P) :
    μ ∗ P ∈ smoothed L τ ∧ ent μ ≤ ent (μ ∗ P) := by
  constructor
  · obtain ⟨Q, _, rfl⟩ := hμ
    exact ⟨Q ∗ P, inferInstance, Measure.conv_assoc ..⟩
  · obtain ⟨u, hu, -, rfl⟩ := exists_ofDens hτ hμ
    have conv : ofDens (haar L) u ∗ P = ofDens (haar L) (convDens u ⟨P, hP⟩) := ofDens_conv hu ⟨P, hP⟩
    rw [conv, ent_ofDens hu]
    exact (neg_le_neg (ent_convDens hu _)).trans_eq (ent_ofDens (convDens_pos hu _)).symm

/-- Translations preserve `Ent`. -/
private theorem ent_map_add (hμ : μ ∈ smoothed L τ) (y : Torus L) : ent (μ.map (· + y)) = ent μ := by
  obtain ⟨u, hu, -, rfl⟩ := exists_ofDens hτ hμ
  let P : ProbabilityMeasure (Torus L) := ⟨.dirac y, inferInstance⟩
  have : SFinite (ofDens (haar L) u) := inferInstanceAs (SFinite ((haar L).withDensity _))
  have translate : (ofDens (haar L) u).map (· + y) = ofDens (haar L) (convDens u P) :=
    (Measure.conv_dirac ..).symm.trans (ofDens_conv hu P)
  have value (z) : convDens u P z = u (z - y) := integral_dirac ..
  rw [translate, ent_ofDens (convDens_pos hu P), ent_ofDens hu]
  simp only [value, ent_sub]

/-- `Ent(μ₀) ≥ -ln max ϖ₀` -/
private theorem le_ent_noiseOn : -log (gaussianMass (1 / τ) (dual L : Set V)) ≤ ent (noiseOn L τ) := by
  obtain ⟨w, hw, hρ, e⟩ := exists_dens (L := L) hτ
  have : IsProbabilityMeasure (ofDens (haar L) w) := e ▸ inferInstance
  rw [e, ent_ofDens hw, neg_le_neg_iff]
  calc ∫ z, w z * log (w z) ∂haar L ≤ ∫ z, w z * log (gaussianMass (1 / τ) (dual L : Set V)) ∂haar L :=
        integral_mono (integrable (by fun_prop)) (integrable (by fun_prop)) fun z =>
          mul_le_mul_of_nonneg_left (log_le_log (hw z) (hρ z)) (hw z).le
    _ = _ := by rw [integral_mul_const, integral_eq_one hw, one_mul]

/-- The comparison of the maximizer with the mixtures `μ_t`, and the limit `t → 0`. -/
private theorem mul_kl_le (ha : IsAcceptanceFunction a) (hθ : 0 < θ) (hμ : μ ∈ smoothed L τ)
    (max : IsMaxOn (gain a θ) (smoothed L τ) μ) (hμ' : μ' ∈ smoothed L τ) (le : ent μ ≤ ent μ') :
    θ * kl μ' μ ≤ ∫ z, a z ∂μ - ∫ z, a z ∂μ' := by
  obtain ⟨u, hu, mass, rfl⟩ := exists_ofDens hτ hμ
  obtain ⟨v, hv, mass', rfl⟩ := exists_ofDens hτ hμ'
  rw [ent_ofDens hu, ent_ofDens hv] at le
  rw [kl_ofDens hv hu, integral_ofDens hu, integral_ofDens hv]
  have step (t) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : θ * ∫ z, v z * log (v z / ((1 - t) * u z + t * v z)) ∂haar L ≤
      ∫ z, u z * a z ∂haar L - ∫ z, v z * a z ∂haar L := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    let c : C(Torus L, ℝ) := ⟨fun z => (1 - t) * u z + t * v z, by fun_prop⟩
    have gain_le : gain a θ (ofDens (haar L) c) ≤ gain a θ (ofDens (haar L) u) :=
      max ((ofDens_mix hu hv ht').symm ▸ mix_mem hμ hμ' ht' :)
    have accept : ∫ z, c z * a z ∂haar L = (1 - t) * ∫ z, u z * a z ∂haar L + t * ∫ z, v z * a z ∂haar L := by
      simp only [c, ContinuousMap.coe_mk, add_mul, mul_assoc]
      rw [integral_add ((integrable_mul ha.measurable ha.abs_le u).const_mul _)
        ((integrable_mul ha.measurable ha.abs_le v).const_mul _), integral_const_mul, integral_const_mul]
    have entropy := ent_mix hu hv (mass.trans mass'.symm) le ht' (c := c) fun _ => rfl
    rw [gain_ofDens hu, gain_ofDens (u := c) (mix_pos hu hv ht'), accept] at gain_le
    have compared : t * (∫ z, v z * a z ∂haar L - ∫ z, u z * a z ∂haar L) +
        θ * (t * ∫ z, v z * log (v z / c z) ∂haar L) ≤ 0 := by linarith [mul_le_mul_of_nonneg_left entropy hθ.le]
    refine le_of_mul_le_mul_left ?_ ht.1
    change t * (θ * ∫ z, v z * log (v z / c z) ∂haar L) ≤ _
    linarith
  have cont : ContinuousWithinAt (fun t : ℝ => θ * ∫ z, v z * log (v z / ((1 - t) * u z + t * v z)) ∂haar L)
      (Set.Ioc 0 1) 0 := (continuousOn_const.mul (continuousOn_kl hu hv) 0 (by simp)).mono Set.Ioc_subset_Icc_self
  simpa using cont.closure_le (by simp) continuousWithinAt_const step

variable (ha : IsAcceptanceFunction a) (hadv : δ ≤ ∫ z, a z ∂noiseOn L τ - ∫ z, a z ∂haar L)
include ha hadv

/-- Proposition 13.3; the trusted statement is `Limits.EntropyMax`. -/
theorem entropy_max (hθ : 0 < θ) : (∃ μ ∈ smoothed L τ, IsMaxOn (gain a θ) (smoothed L τ) μ) ∧
    ∀ μ ∈ smoothed L τ, IsMaxOn (gain a θ) (smoothed L τ) μ →
      δ - θ * log (gaussianMass (1 / τ) (dual L : Set V)) ≤ ∫ z, a z ∂μ - ∫ z, a z ∂haar L ∧
      (∀ μ' ∈ smoothed L τ, ent μ ≤ ent μ' → θ * kl μ' μ ≤ ∫ z, a z ∂μ - ∫ z, a z ∂μ') ∧
      (∀ y, μ.map (· + y) ∈ smoothed L τ ∧ ent μ ≤ ent (μ.map (· + y))) ∧
      ∀ P : Measure (Torus L), IsProbabilityMeasure P → μ ∗ P ∈ smoothed L τ ∧ ent μ ≤ ent (μ ∗ P) := by
  refine ⟨exists_isMaxOn hτ ha, fun μ hμ max => ⟨?_, fun μ' => mul_kl_le hτ ha hθ hμ max, ?_, ent_le_conv hτ hμ⟩⟩
  · have start : gain a θ (noiseOn L τ) ≤ gain a θ μ := max noiseOn_mem
    have upper : θ * ent μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (ent_nonpos_of_mem hτ hμ)
    have lower : θ * -log (gaussianMass (1 / τ) (dual L : Set V)) ≤ θ * ent (noiseOn L τ) :=
      mul_le_mul_of_nonneg_left (le_ent_noiseOn hτ) hθ.le
    unfold gain at start
    linarith
  · refine fun y => ⟨?_, (ent_map_add hτ hμ y).ge⟩
    have conv : μ ∗ .dirac y ∈ smoothed L τ := (ent_le_conv hτ hμ _ inferInstance).1
    obtain ⟨Q, _, rfl⟩ := hμ
    rwa [Measure.conv_dirac] at conv

/-- A positive advantage needs a density that exceeds one somewhere. -/
private theorem one_lt_gaussianMass (hδ : 0 < δ) : 1 < gaussianMass (1 / τ) (dual L : Set V) := by
  by_contra! le
  obtain ⟨w, hw, hρ, e⟩ := exists_dens (L := L) hτ
  have no_gain : ∫ z, w z * a z ∂haar L ≤ ∫ z, a z ∂haar L :=
    integral_mono (integrable_mul ha.measurable ha.abs_le w) ha.integrable fun z =>
      mul_le_of_le_one_left (ha.nonneg z) ((hρ z).trans le)
  rw [e, integral_ofDens hw] at hadv
  linarith

omit hτ ha hadv in
/-- PAPER. P03 Section 13.3: the advantage under `μ⋆`, and the means under its other translates. -/
theorem entropy_strict {L : Submodule ℤ V} {a : Torus L → ℝ} [DiscreteTopology L] {μ : Measure (Torus L)}
    [IsZLattice ℝ L] (hτ : 0 < τ) (ha : IsAcceptanceFunction a) (hadv : δ ≤ ∫ z, a z ∂noiseOn L τ - ∫ z, a z ∂haar L)
      (hδ : 0 < δ)
    (hθ : θ = δ / (2 * log (gaussianMass (1 / τ) (dual L : Set V)))) (hμ : μ ∈ smoothed L τ)
    (max : IsMaxOn (gain a θ) (smoothed L τ) μ) :
    δ / 2 ≤ ∫ z, a z ∂μ - ∫ z, a z ∂haar L ∧ ∀ y, μ.map (· + y) ≠ μ → ∫ z, a z ∂μ.map (· + y) < ∫ z, a z ∂μ := by
  have hρ : 0 < log (gaussianMass (1 / τ) (dual L : Set V)) := log_pos (one_lt_gaussianMass hτ ha hadv hδ)
  have pos : 0 < θ := hθ ▸ by positivity
  have half : δ / 2 = δ - θ * log (gaussianMass (1 / τ) (dual L : Set V)) := by rw [hθ]; field
  obtain ⟨keep, well, shift, -⟩ := (entropy_max hτ ha hadv pos).2 μ hμ max
  refine ⟨half ▸ keep, fun y ne => ?_⟩
  obtain ⟨mem, le⟩ := shift y
  have kl_pos : 0 < kl (μ.map (· + y)) μ := by
    obtain ⟨u, hu, mass, eu⟩ := exists_ofDens hτ hμ
    obtain ⟨v, hv, mass', ev⟩ := exists_ofDens hτ mem
    obtain ⟨nonneg, strict⟩ := gibbs hv hu (mass'.trans mass.symm)
    rw [← kl_ofDens hv hu, ← eu, ← ev] at nonneg strict
    exact nonneg.lt_of_ne' fun zero => ne (strict zero)
  linarith [well _ mem le, mul_pos pos kl_pos]

omit hτ ha hadv in
/-- PAPER. P03 Section 13.3: on the quotient of the torus by the stabilizer `H` of `μ⋆`, the mean of `a` under the
translate of `μ⋆` by `y` has a unique maximum, at `y = 0`. -/
theorem entropy_unique_max {L : Submodule ℤ V} {a : Torus L → ℝ} [DiscreteTopology L] {μ : Measure (Torus L)}
    [IsZLattice ℝ L] (hτ : 0 < τ) (ha : IsAcceptanceFunction a) (hadv : δ ≤ ∫ z, a z ∂noiseOn L τ - ∫ z, a z ∂haar L)
      (hδ : 0 < δ)
    (hθ : θ = δ / (2 * log (gaussianMass (1 / τ) (dual L : Set V)))) (hμ : μ ∈ smoothed L τ)
    (max : IsMaxOn (gain a θ) (smoothed L τ) μ) :
    ∃ H : AddSubgroup (Torus L), (∀ y, y ∈ H ↔ μ.map (· + y) = μ) ∧
      ∃ m : Torus L ⧸ H → ℝ, (∀ y : Torus L, m y = ∫ z, a z ∂μ.map (· + y)) ∧ ∀ c ≠ 0, m c < m 0 := by
  have same (y y' : Torus L) (h : -y + y' ∈ stabilizer μ) : μ.map (· + y) = μ.map (· + y') := by
    rw [← add_neg_cancel_left y y', add_comm y, ← map_add_map_add, mem_stabilizer.1 h]
  refine ⟨stabilizer μ, fun _ => mem_stabilizer, Quotient.lift (fun y => ∫ z, a z ∂μ.map (· + y))
    fun y y' h => by rw [same y y' (QuotientAddGroup.leftRel_apply.1 h)], fun _ => rfl, fun c ne => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  have lt := (entropy_strict hτ ha hadv hδ hθ hμ max).2 y fun fixed => ne ((QuotientAddGroup.eq_zero_iff y).2 fixed)
  exact lt.trans_eq (congrArg (∫ z, a z ∂·) (mem_stabilizer.1 (stabilizer μ).zero_mem).symm)

private theorem exists_strict (hδ : 0 < δ) : ∃ μ ∈ smoothed L τ, δ / 2 ≤ ∫ z, a z ∂μ - ∫ z, a z ∂haar L ∧
    ∀ y, μ.map (· + y) ≠ μ → ∫ z, a z ∂μ.map (· + y) < ∫ z, a z ∂μ := by
  obtain ⟨μ, hμ, max⟩ := exists_isMaxOn (θ := δ / (2 * log (gaussianMass (1 / τ) (dual L : Set V)))) hτ ha
  exact ⟨μ, hμ, entropy_strict hτ ha hadv hδ rfl hμ max⟩

omit hadv

omit hτ ha in
/-- PAPER. P03 Section 5.2: if the advantage at width `τ` is at least `δ`, there is a convolution `μ⋆` with advantage at
least `δ/2` under whose other translates `a` has another mean. -/
theorem exists_convolution {L : Submodule ℤ V} {a : Torus L → ℝ} [DiscreteTopology L] [IsZLattice ℝ L] (hτ : 0 < τ)
    (ha : IsAcceptanceFunction a) (hδ : 0 < δ) (hadv : δ ≤ |∫ z, a z ∂noiseOn L τ - ∫ z, a z ∂haar L|) :
    ∃ μ ∈ smoothed L τ, δ / 2 ≤ |∫ z, a z ∂μ - ∫ z, a z ∂haar L| ∧
      ∀ y, μ.map (· + y) ≠ μ → ∫ z, a z ∂μ.map (· + y) ≠ ∫ z, a z ∂μ := by
  rcases le_abs'.1 hadv with below | above
  · have mean := ha.integral_one_sub
    obtain ⟨μ, ⟨P, _, rfl⟩, keep, strict⟩ := exists_strict (δ := δ) hτ ha.one_sub (by rw [mean, mean]; linarith) hδ
    simp only [mean] at keep strict
    exact ⟨_, ⟨P, ‹_›, rfl⟩, le_abs'.2 (.inl (by linarith)), fun y ne => by linarith [strict y ne] |> ne_of_gt⟩
  · obtain ⟨μ, hμ, keep, strict⟩ := exists_strict hτ ha above hδ
    exact ⟨μ, hμ, keep.trans (le_abs_self _), fun y ne => (strict y ne).ne⟩

omit ha

/-! ## A maximizer that is not Gaussian -/

omit hτ [IsZLattice ℝ L] in
/-- The Fourier coefficients of the image of a Gaussian measure do not vanish. -/
private theorem integral_character_ne_zero (γ : Measure V) [IsGaussian γ] (d : dual L) :
    ∫ z, character d z ∂γ.map (pr L) ≠ 0 := by
  have coef : ∫ z, character d z ∂γ.map (pr L) = charFun γ ((2 * π) • (d : V)) := by
    rw [integral_map measurable_pr.aemeasurable (character d).continuous.aestronglyMeasurable, charFun_apply]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [character_pr, inner_smul_right, real_inner_comm x]
    congr 1
    push_cast
    ring
  rw [coef, IsGaussian.charFun_eq]
  exact Complex.exp_ne_zero _

omit hτ [IsZLattice ℝ L] in
/-- A measure that is invariant under a translation at which a character is `-1` has the Fourier coefficient `0`. -/
private theorem integral_character_eq_zero {d : dual L} {y : Torus L} (half : character d y = -1)
    (fixed : μ.map (· + y) = μ) : ∫ z, character d z ∂μ = 0 := by
  have shifted : ∫ z, character d z ∂μ.map (· + y) = -∫ z, character d z ∂μ := by
    rw [integral_map (by fun_prop) (character d).continuous.aestronglyMeasurable]
    simp only [character_apply_add, half, mul_neg, mul_one, integral_neg]
  rwa [fixed, eq_neg_iff_add_eq_zero, add_self_eq_zero] at shifted

omit hτ in
/-- The advantage of `(1 + cos 2π ⟪w, z⟫) / 2`. -/
private theorem integral_cos_sub {w : dual L} (h0 : w ≠ 0) :
    ∫ z, (1 + (character w z).re) / 2 ∂noiseOn L τ - ∫ z, (1 + (character w z).re) / 2 ∂haar L =
      exp (-π * τ ^ 2 * ‖(w : V)‖ ^ 2) / 2 := by
  have mean (ν : Measure (Torus L)) [IsProbabilityMeasure ν] :
      ∫ z, (1 + (character w z).re) / 2 ∂ν = (1 + (∫ z, character w z ∂ν).re) / 2 := by
    have int : Integrable (character w) ν := (character w).integrable ν
    have real : Integrable (fun z => (character w z).re) ν := int.re
    rw [integral_div, integral_add (integrable_const _) real, integral_const, probReal_univ, one_smul]
    exact congrArg (fun r => (1 + r) / 2) (integral_re int)
  have noise : ∫ z, character w z ∂noiseOn L τ = exp (-π * τ ^ 2 * ‖(w : V)‖ ^ 2) := by
    rw [noiseOn, integral_map measurable_pr.aemeasurable (character w).continuous.aestronglyMeasurable, ← norm_neg,
      ← integral_chr_gaussianMeasure]
    simp only [character_pr, chr_eq_cexp, neg_neg]
  rw [mean, mean, noise, integral_character h0, Complex.ofReal_re, Complex.zero_re]
  ring

omit hτ in
/-- PAPER. P03 Section 13.3: `μ⋆` need not be Gaussian. For `a = (1 + cos 4π ⟪d, z⟫) / 2` it is invariant under a
translation `y` with `⟪d, y⟫ = 1/2`, so that its Fourier coefficient at `d` vanishes. -/
theorem exists_max_not_gaussian {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] (hτ : 0 < τ) [Nontrivial V] :
    ∃ (a : Torus L → ℝ) (δ : ℝ), IsAcceptanceFunction a ∧ 0 < δ ∧
    δ ≤ ∫ z, a z ∂noiseOn L τ - ∫ z, a z ∂haar L ∧
    let θ := δ / (2 * log (gaussianMass (1 / τ) (dual L : Set V)))
    (∃ μ ∈ smoothed L τ, IsMaxOn (gain a θ) (smoothed L τ) μ) ∧
      ∀ μ ∈ smoothed L τ, IsMaxOn (gain a θ) (smoothed L τ) μ →
        ∀ γ : Measure V, IsGaussian γ → μ ≠ γ.map (pr L) := by
  obtain ⟨d, ne⟩ : ∃ d : dual L, d ≠ 0 := by
    by_contra! zero
    have bot : dual L = ⊥ := eq_bot_iff.2 fun x hx => congrArg Subtype.val (zero ⟨x, hx⟩)
    simpa [bot, linearSpan] using linearSpan_full (dual L)
  have norm_ne : (‖(d : V)‖ : ℂ) ≠ 0 := by simpa using ne
  have accept : IsAcceptanceFunction fun z => (1 + (character (d + d) z).re) / 2 := by
    have bound (z) := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (norm_character (d + d) z))
    exact ⟨by fun_prop, fun z => by linarith [(bound z).1], fun z => by linarith [(bound z).2]⟩
  have double_ne : d + d ≠ 0 := by simpa [← two_zsmul] using ne
  have adv := (integral_cos_sub (τ := τ) double_ne).ge
  refine ⟨_, _, accept, by positivity, adv, exists_isMaxOn hτ accept, fun μ hμ max γ _ e => ?_⟩
  let y := pr L ((2 * ‖(d : V)‖ ^ 2)⁻¹ • (d : V))
  have half : character d y = -1 := by
    rw [character_pr, inner_smul_right, real_inner_self_eq_norm_sq, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have same : ∫ z, (1 + (character (d + d) z).re) / 2 ∂μ.map (· + y) = ∫ z, (1 + (character (d + d) z).re) / 2 ∂μ := by
    rw [integral_map (by fun_prop) accept.measurable.aestronglyMeasurable]
    simp [character_apply_add, character_add, half]
  have fixed : μ.map (· + y) = μ :=
    by_contra fun moved => ((entropy_strict hτ accept adv (by positivity) rfl hμ max).2 y moved).ne same
  exact integral_character_ne_zero γ d (e ▸ integral_character_eq_zero half fixed)

end

/-- Nothing is assumed. P03 Proposition 13.3 (a), (b). -/
theorem entropyMax : Limits.EntropyMax := fun n b τ δ θ a => by
  obtain ⟨_, _⟩ := (spans_lat b).isZLattice
  exact fun hτ ha h _ hadv => entropy_max hτ ⟨ha, fun z => (h z).1, fun z => (h z).2⟩ hadv

end QL.P03

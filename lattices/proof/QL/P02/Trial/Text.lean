/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Hidden
public import QL.P02.Cut.Filtration
import QL.P02.Trial.Swap
import QL.Gauss.Family.Tilted
public import QL.Run.Texts.Draw
import QL.Close.Words.Shapes
import QL.P02.Lwe.GaussPoint
import QL.Gauss.Family.Haar
public import QLStatement.Base.Model.Oracle
import QL.Lattice.Smoothing.Smooth
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 2: Lemmas 5.2, 5.5 to 5.7 and 8.1 as printed; the last claim of Corollary 5.4; claims in the text of
Section 5 and Remark 8.6 -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Topology
open scoped ENNReal

/-- PAPER. P02 Corollary 5.4 (b), second claim. -/
theorem succMin_lt_smMin {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Λ : Submodule ℤ V} {ε : ℝ} (hε : 0 < ε) (h : IsDiscreteLattice Λ) (le : (1 + ε) ^ latticeRank Λ ≤ 1.009)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ latticeRank Λ) :
    successiveMinimum Λ i < √(2 * latticeRank Λ) * smMin ε Λ i := by
  have hε' : ε < 1 := by linarith [le_self_pow₀ (show 1 ≤ 1 + ε by linarith) (show latticeRank Λ ≠ 0 by omega)]
  obtain ⟨hs, hr⟩ := (isLeast_smMin hε hε' h hi hi').1
  obtain ⟨sub, sm⟩ := (isGreatest_smoothTerm hε h hs).1
  set N := smoothTerm ε Λ (smMin ε Λ i)
  have hr' := h.rk_mono sub
  have rk_pos : 0 < latticeRank N := hi.trans hr
  have spans := sm.span_short hε hs (h.mono sub) rk_pos
    (by linarith [pow_le_pow_right₀ (show 1 ≤ 1 + ε by linarith) hr'])
  obtain ⟨x, hx, longest⟩ := Set.exists_max_image {y | y ∈ N ∧ ‖y‖ < √(2 * latticeRank N) * smMin ε Λ i} norm
    ((h.finite_norm_le _).subset fun y hy => ⟨sub hy.1, hy.2.le⟩) ⟨0, N.zero_mem, norm_zero.trans_lt (by positivity)⟩
  rw [(h.mono sub).rk_eq_finrank_linearSpan, ← spans] at hr
  refine (lam_le_of_le_finrank hi (hr.trans (finrank_mono (span_mono fun y hy => ⟨sub hy.1, longest y hy⟩)))).trans_lt
    (hx.2.trans_le ?_)
  gcongr

/-- PAPER. P02 Lemma 5.7: `μ t` is the distribution of `y`, and `M'` is `Ṁ`. -/
theorem contDiff_mean {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {𝒢 : AddSubgroup V} (closed : IsClosed (𝒢 : Set V)) (m : Measure 𝒢) [m.IsAddHaarMeasure] {Φ : 𝒢 → ℝ}
    (hΦ : Measurable Φ) (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) (c : V') {M : ℝ → V ≃L[ℝ] V'}
    (hM : ContDiff ℝ 1 fun t => (M t : V →L[ℝ] V')) :
    let M' := deriv fun t => (M t : V →L[ℝ] V')
    let x (t : ℝ) (y : 𝒢) : V' := M t y - c
    let τ (t : ℝ) (y : 𝒢) : ℝ := 2 * π * ⟪x t y, M' t ((M t).symm (x t y + c))⟫_ℝ
    let μ (t : ℝ) : Measure 𝒢 :=
      (∫⁻ y, .ofReal (gaussianWeight 1 (x t y)) ∂m)⁻¹ • m.withDensity fun y => .ofReal (gaussianWeight 1 (x t y))
    let F (t : ℝ) : ℝ := ∫ y, Φ y ∂μ t
    ContDiff ℝ 1 F ∧ ∀ t, IsProbabilityMeasure (μ t) ∧ Integrable (τ t) (μ t) ∧
      deriv F t = F t * ∫ y, τ t y ∂μ t - ∫ y, Φ y * τ t y ∂μ t := by
  intro M' x τ μ F
  have score : τ = fun t (y : 𝒢) => 2 * π * ⟪M t y - c, M' t y⟫_ℝ := by
    simp only [τ, x, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]
  have law : μ = fun t => m.tilted fun y => -π * ‖M t y - c‖ ^ 2 := funext fun t => by
    simp only [μ, x, gaussianWeight_one, tilted_eq_smul m (f := fun y : 𝒢 => -π * ‖M t y - c‖ ^ 2)
      (Continuous.measurable (by fun_prop))]
  obtain ⟨each, continuous⟩ := hasDerivAt_tilted_haar (φ := 𝒢.subtype) (M := fun t => (M t : V →L[ℝ] V')) (M' := M')
    closed.isClosedEmbedding_subtypeVal m hΦ h01 c isOpen_univ
    (fun t _ => (hM.differentiable one_ne_zero t).hasDerivAt) (hM.continuous_deriv le_rfl).continuousOn
    fun t _ => (M t).bijective
  simp only [F, law, score]
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun t => (each t trivial).2.2.differentiableAt, ?_⟩, fun t => ?_⟩
  · exact (continuousOn_univ.1 continuous).congr fun t => (each t trivial).2.2.deriv.symm
  · exact ⟨(each t trivial).1, (each t trivial).2.1, (each t trivial).2.2.deriv⟩

/-- PAPER. P02, after Lemma 5.7: `-τ` is the logarithmic derivative of `ρ(M_t y - c) / Z(t)`, up to `-Z'(t) / Z(t)`. -/
theorem hasDerivAt_log_density {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {V' : Type}
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] (c : V') {M : ℝ → V →L[ℝ] V'} {M' : V →L[ℝ] V'} {Z : ℝ → ℝ}
    {Z' t : ℝ} (hM : HasDerivAt M M' t) (hZ : HasDerivAt Z Z' t) (h0 : Z t ≠ 0) (y : V) :
    HasDerivAt (fun t => log (gaussianWeight 1 (M t y - c) / Z t)) (-(2 * π * ⟪M t y - c, M' y⟫_ℝ) - Z' / Z t) t := by
  have point : HasDerivAt (fun t => M t y - c) (M' y) t := by
    simpa using (hM.clm_apply (hasDerivAt_const t y)).sub_const c
  have eq : (fun t => log (gaussianWeight 1 (M t y - c) / Z t)) =ᶠ[𝓝 t] fun t => -π * ‖M t y - c‖ ^ 2 - log (Z t) := by
    filter_upwards [hZ.continuousAt.eventually_ne h0] with t ht
    simp [log_div (exp_pos _).ne' ht, gaussianWeight]
  exact (((point.norm_sq.const_mul (-π)).sub (hZ.log h0)).congr_of_eventuallyEq eq).congr_deriv (by ring)

variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {A : Set Ω} {g : Ω → V} {N : Submodule ℤ V}

/-- PAPER. After P02 Definition 5.1, third claim; `Φ x` is `Pr[𝒜 | g = x]`. -/
theorem IsGaussPoint.condGaussOn (hg : Measurable g) {G : AddSubgroup V} (hG : IsClosed (G : Set V))
    (h : IsGaussPoint G (P.map g)) (le : N.toAddSubgroup ≤ G) {Φ : V → ℝ≥0∞} (hΦ : Measurable Φ)
    (cond : ∀ X, MeasurableSet X → P (A ∩ g ⁻¹' X) = ∫⁻ ω in g ⁻¹' X, Φ (g ω) ∂P)
    (inv : ∀ y ∈ N, ∀ x ∈ G, Φ (x + y) = Φ x) : CondGaussOn P g A N := by
  have law : (P.restrict A).map g = (P.map g).withDensity Φ := by
    ext X hX
    rw [Measure.map_apply hg hX, Measure.restrict_apply (hg hX), withDensity_apply _ hX, setLIntegral_map hX hΦ hg,
      Set.inter_comm, cond X hX]
  rw [CondGaussOn, law]
  exact (h.condGauss le).withDensity_on hG.measurableSet (h.ae_mem hG)
    (fun y hy _ => G.add_mem_cancel_right (le hy)) hΦ inv

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- PAPER. P02 Lemma 5.2. -/
theorem CondGaussOn.lintegral_eq (hg : Measurable g) (hN : IsDiscreteLattice N) (h : CondGaussOn P g A N)
    {φ ψ : V → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) (inv : ∀ y ∈ N, ∀ x, ψ (x + y) = ψ x) :
    ∫⁻ ω in A, φ (g ω) * ψ (g ω) ∂P = ∫⁻ ω in A, (∫⁻ z, φ z ∂(cosetLaw N 1 (g ω)).toMeasure) * ψ (g ω) ∂P :=
  calc _ = ∫⁻ x, φ x * ψ x ∂(P.restrict A).map g := (lintegral_map (hφ.mul hψ) hg).symm
    _ = _ := CondGauss.lintegral_eq hN h hφ hψ inv
    _ = _ := lintegral_map ((measurable_lintegral_cosetLaw hN hφ).mul hψ) hg

/-- PAPER. P02 Lemma 5.5. -/
theorem CondGaussOn.stein [IsProbabilityMeasure P] (hg : Measurable g) (mom : Integrable (fun ω => ‖g ω‖ ^ 2) P)
    (hN : IsDiscreteLattice N) (h : CondGaussOn P g A N) {e : ℝ} (he : e = gaussianMass √2 ((dual N : Set V) \ {0}))
    (he' : e ≤ 1 / 2) {p p' : V} (hp : p ∈ linearSpan N) (h₁ : ‖p‖ = 1) (h₂ : ‖p'‖ = 1) (c : V) :
    |∫ ω in A, ⟪p, g ω⟫_ℝ * ⟪p', g ω + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π) ∂P| ≤
      e * ∫ ω in A, 1 + |⟪p', (linearSpan N)ᗮ.starProjection (g ω) + c⟫_ℝ| ∂P := by
  have mom_law : Integrable (fun x => ‖x‖ ^ 2) ((P.restrict A).map g) :=
    (integrable_map_measure (by fun_prop) hg.aemeasurable).2 mom.restrict
  have law := CondGauss.stein hN h mom_law he.ge he' hp h₁ h₂ c
  rwa [integral_map hg.aemeasurable (by fun_prop), integral_map hg.aemeasurable (by fun_prop)] at law

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [NormedAddCommGroup V] in
private theorem real_law (hg : Measurable g) {X : Set V} (hX : MeasurableSet X) :
    ((P.restrict A).map g).real X = P.real (A ∩ {ω | g ω ∈ X}) := by
  rw [map_measureReal_apply hg hX, measureReal_restrict_apply (hg hX), Set.inter_comm]
  rfl

section
variable {E V' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V']

/-- PAPER. P02 Lemma 5.6. The space `V' ⊗ E` of the linear maps from `E` to `V'` is `V`, by `φ`; the lemma holds for
every inner product on it, such as `tr (Yᵀ Y')` (`exists_tensMap`). -/
theorem CondGaussOn.avoid [IsProbabilityMeasure P] (φ : V ≃ₗ[ℝ] E →ₗ[ℝ] V') (hg : Measurable g) {W : Submodule ℝ V'}
    (c : V) {ζ : E} (hζ : ζ ≠ 0) (hN : IsDiscreteLattice N) (hW : ∀ Y, Y ∈ linearSpan N ↔ ∀ x, φ Y x ∈ W)
    (he : gaussianMass √2 ((dual N : Set V) \ {0}) ≤ 0.009) (h : CondGaussOn P g A N) {S : Submodule ℝ V'}
    (hS : ¬W ≤ S) :
    P.real (A ∩ {ω | φ (g ω + c) ζ ∈ S}) ≤ 0.72 * P.real A := by
  have cont : Continuous fun Y => φ (Y + c) ζ :=
    (φ.toLinearMap.flip ζ).continuous_of_finiteDimensional.comp (continuous_add_const c)
  have event : MeasurableSet {Y | φ (Y + c) ζ ∈ S} := (S.closed_of_finiteDimensional.preimage cont).measurableSet
  have law := CondGauss.avoid_hom φ hN h hW he c hζ hS
  rw [real_law hg event, real_law hg .univ] at law
  simpa using law

omit [FiniteDimensional ℝ V'] in
/-- PAPER. P02 Lemma 8.1, with `V' ⊗ E` as in `CondGaussOn.avoid`. -/
theorem CondGaussOn.swap [IsProbabilityMeasure P] [MeasurableSpace V'] [BorelSpace V'] (φ : V ≃ₗ[ℝ] E →ₗ[ℝ] V')
    (hg : Measurable g) {ζ : E} {N₀ : Submodule ℤ V} (h₀ : IsDiscreteLattice N₀) {ε₀ : ℝ}
    (e : ε₀ = gaussianMass 1 ((dual N₀ : Set V) \ {0})) (lt : ε₀ < 1) (ker : ∀ Y ∈ N₀, φ Y ζ = 0) {Z : V} {v : V'}
    (hv : v = φ Z ζ) (ne : v ≠ 0) (h : CondGaussOn P g A (N₀ ⊔ span ℤ {Z})) {X : Set V'} (hX : MeasurableSet X)
    (free : ∀ x ∈ X, x + v ∉ X) :
    let θ := (1 - ε₀) / (1 + ε₀) * exp (-π * ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2)
    P.real (A ∩ {ω | φ (g ω) ζ ∈ X}) ≤ P.real A / (1 + θ) := by
  subst hv
  have event : MeasurableSet {Y | φ Y ζ ∈ X} := (φ.toLinearMap.flip ζ).continuous_of_finiteDimensional.measurable hX
  have law := CondGauss.swap_hom φ h₀ e.symm lt ker ne h hX free
  rw [real_law hg event, real_law hg .univ] at law
  simpa using law

end

omit [MeasurableSpace V] [BorelSpace V] in
/-- Lattices of full rank with arbitrarily small dual mass. -/
private theorem exists_fine_lattice [Nontrivial V] {e : ℝ} (he : 0 < e) :
    ∃ N : Submodule ℤ V, IsDiscreteLattice N ∧ linearSpan N = ⊤ ∧ gaussianMass √2 ((dual N : Set V) \ {0}) ≤ e := by
  let b := stdOrthonormalBasis ℝ V
  have hb : IsBasis b (spannedLattice b) := ⟨b.toBasis.linearIndependent, rfl⟩
  have top : linearSpan (spannedLattice b) = ⊤ := hb.linearSpan_eq.trans b.toBasis.span_eq
  have ne : spannedLattice b ≠ ⊥ := fun e => by simp [e, linearSpan] at top
  obtain ⟨pos, mass⟩ := (isLeast_smoothing hb.isLat ne he).1
  have ne' : (√2 * smoothingParameter e (spannedLattice b))⁻¹ ≠ 0 := by positivity
  refine ⟨_, (hb.isLat.smul _), (linearSpan_smul ne' _).trans top, ?_⟩
  rwa [gaussianMass_dual_inv_smul (by positivity), div_mul_cancel_left₀ (by positivity), ← one_div]

/-- PAPER. P02, before Lemma 5.5: Stein's identity for a sample from `D_V`. -/
theorem IsGaussPoint.stein {ν : Measure V} (h : IsGaussPoint ⊤ ν) {p p' : V} (h₁ : ‖p‖ = 1) (h₂ : ‖p'‖ = 1) (c : V) :
    ∫ g, ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π) ∂ν = 0 := by
  have := h.1
  have : Nontrivial V := ⟨p, 0, norm_ne_zero_iff.1 (h₁ ▸ one_ne_zero)⟩
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  have pos : 0 < 1 + |⟪p', c⟫_ℝ| := by positivity
  obtain ⟨N, hN, top, mass⟩ := exists_fine_lattice (V := V) (e := min (1 / 2) (η / (1 + |⟪p', c⟫_ℝ|))) (by positivity)
  have bound := (h.condGauss (N := N) le_top).stein hN (h.integrable_norm_sq (by simp)) mass (min_le_left ..)
    (top ▸ trivial) h₁ h₂ c
  simp only [top, top_orthogonal_eq_bot, starProjection_bot, zero_apply, zero_add, integral_const, probReal_univ,
    one_smul] at bound
  rw [zero_add]
  exact bound.trans ((le_div_iff₀ pos).1 (min_le_right ..))

open Common in
/-- PAPER. A witness for P02 Remark 8.6: a member of `𝒮` gives an oracle that obeys `𝒮`, so `RunsIn` and `RunsLog` are
not vacuous. -/
theorem exists_obeysIn {I : Type} {O : I → Type} [Enc I] [Enc.Injective I] [∀ x, Enc (O x)]
    [∀ x, Enc.Injective (O x)] {𝒮 : Set (RandomFunction I O)} (h : 𝒮.Nonempty) (W : ℕ) :
    ∃ K : AnswerLaw W, ObeysIn K 𝒮 ∧ ∀ t t', K t = K t' := by
  obtain ⟨𝒪, mem⟩ := h
  obtain ⟨K, hK⟩ := 𝒪.exists_obeys W
  refine ⟨fun _ => K [], fun _ => ⟨𝒪, mem, fun _ _ q x hq => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨_, rfl, obeys⟩ := hK [] q x hq
  exact obeys

end QL.P02

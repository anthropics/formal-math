/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Haar.Stabilizer

/-! # The sum over the primitive vectors

Unfolding along `G / P_ℤ = (ℝ^(n+1) ∖ 0) × P / P_ℤ`. The integral over a fundamental domain of `SL_(n+1)(ℤ)` of
`∑_(u primitive) f(u)` is `n/(n+1) V_n ∫ f`, where `V_n` is the measure of a fundamental domain of `SL_n(ℤ)`. -/

public section

namespace QL.Haar

open MeasureTheory Matrix QuotientGroup
open scoped ENNReal

variable {n : ℕ}

section
variable {sec : EuclideanSpace ℝ (Fin (n + 1)) → SL (n + 1)}

/-- A fundamental domain of `P_ℤ` in `G`. -/
private def dom (sec : EuclideanSpace ℝ (Fin (n + 1)) → SL (n + 1)) (F : Set (SL n)) : Set (SL (n + 1)) :=
  coord sec '' (Set.univ ×ˢ (Set.univ.pi fun _ => Set.Ico 0 1) ×ˢ F ∩ {0}ᶜ ×ˢ Set.univ)

variable {F : Set (SL n)}

private theorem measurableSet_dom (hm : Measurable sec) (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) (hF : IsDomain F) :
    MeasurableSet (dom sec F) :=
  measurableSet_image hm hs (.prod .univ (.prod (.univ_pi fun _ => measurableSet_Ico) hF.1))

private theorem exists_mem_dom (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) (hF : IsDomain F) (g : SL (n + 1)) :
    ∃ γ : integerSubgroup (n + 1), g * γ ∈ dom sec F ∧ vecs (g * γ.1) 0 = vecs g 0 := by
  obtain ⟨w, h, e⟩ := exists_coord hs g
  have hδ : h⁻¹ * hF.sec h ∈ integerSubgroup n := QuotientGroup.eq.1 (hF.mk_sec h).symm
  refine ⟨⟨par (fun j => (-⌊(w ᵥ* (h⁻¹ * hF.sec h).1) j⌋ : ℤ)) _, par_mem.2 ⟨fun j => ⟨_, rfl⟩, hδ⟩⟩,
    ⟨(vecs g 0, fun j => Int.fract ((w ᵥ* (h⁻¹ * hF.sec h).1) j), hF.sec h),
      ⟨⟨trivial, fun j _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hF.sec_mem _⟩, vecs_ne_zero g, trivial⟩, ?_⟩,
    vecs_mul_par_zero _ _ _⟩
  generalize vecs g 0 = u at e
  subst e
  simp only [coord, mul_assoc, par_mul, mul_inv_cancel_left]
  congr 2
  ext j
  rw [Pi.add_apply, Int.cast_neg, neg_add_eq_sub, Int.fract]

private theorem eq_of_mem_dom (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) (hF : IsDomain F) {g g' : SL (n + 1)}
    (hg : g ∈ dom sec F) (hg' : g' ∈ dom sec F) (e : g⁻¹ * g' ∈ integerSubgroup (n + 1)) (e' : vecs g 0 = vecs g' 0) :
    g = g' := by
  obtain ⟨z, δ, rfl⟩ := exists_eq_mul_par e'
  obtain ⟨hz, hδ⟩ := par_mem.1 (inv_mul_cancel_left g _ ▸ e)
  obtain ⟨⟨u, w, h⟩, ⟨⟨-, hw, hh⟩, hu⟩, rfl⟩ := hg
  obtain ⟨⟨u', w', h'⟩, ⟨⟨-, hw', hh'⟩, hu'⟩, e⟩ := hg'
  have same := injOn_coord hs hu' (x₂ := (u, z + w ᵥ* δ.1, h * δ)) ⟨hu.1, trivial⟩
    (e.trans (by simp only [coord, mul_assoc, par_mul]))
  obtain ⟨rfl, rfl, rfl⟩ := same
  obtain rfl : δ = 1 := mul_eq_left.1 ((hF.2 h).unique ⟨hh', mk_mul_of_mem _ hδ⟩ ⟨hh, rfl⟩)
  obtain rfl : z = 0 := funext fun j => by
    obtain ⟨k, hk⟩ := hz j
    obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (hw j trivial) (hw' j trivial)
    simp only [SpecialLinearGroup.coe_one, vecMul_one, Pi.add_apply, hk] at c d
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (abs_lt.2 ⟨by linarith, by linarith⟩ : |(k : ℝ)| < 1))
    simp [hk, this]
  rw [coord, mul_assoc, par_mul]
  simp

/-- The sum over `G_ℤ / P_ℤ`. -/
private theorem tsum_dom (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) (hF : IsDomain F)
    (φ : LatticeSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) (x : LatticeSpace (n + 1)) :
    ∑' γ : integerSubgroup (n + 1), (dom sec F).indicator (fun g => φ (mk g) (vecs g 0)) (x.out * γ) =
      ∑' u : {u // ∃ g, mk g = x ∧ vecs g 0 = u}, φ x u := by
  have hi : Set.InjOn (fun γ : integerSubgroup (n + 1) => vecs (x.out * γ.1) 0) {γ | x.out * γ ∈ dom sec F} :=
    fun γ h δ h' e =>
    Subtype.ext (mul_left_cancel (eq_of_mem_dom hs hF h h' (by
      rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact (γ⁻¹ * δ).2) e))
  refine Eq.trans ?_
    ((tsum_image (φ x) hi).symm.trans (tsum_congr_set_coe (φ x) (t := {u | ∃ g, mk g = x ∧ vecs g 0 = u}) ?_))
  · rw [tsum_subtype _ fun γ : integerSubgroup (n + 1) => φ x (vecs (x.out * γ.1) 0)]
    refine tsum_congr fun γ => ?_
    simp only [Set.indicator, mk_mul_of_mem _ γ.2, QuotientGroup.out_eq']
    rfl
  · ext u
    refine ⟨fun ⟨γ, _, e⟩ => ⟨_, (mk_mul_of_mem _ γ.2).trans x.out_eq, e⟩, fun ⟨g, e, e'⟩ => ?_⟩
    obtain ⟨γ, h, h'⟩ := exists_mem_dom hs hF g
    have moved : x.out * (⟨x.out⁻¹ * g, QuotientGroup.eq.1 (x.out_eq.trans e.symm)⟩ * γ : integerSubgroup (n + 1)) =
        g * γ := by
      simp [mul_assoc]
    rw [← moved] at h
    exact ⟨_, h, (congrArg (vecs · 0) moved).trans (h'.trans e')⟩

end

/-- The integral over `G / G_ℤ` of the sum over `G_ℤ / P_ℤ` of `f(g) = φ(g G_ℤ, g e_1)`, where `f` is invariant under
the unipotent part of `P`. -/
theorem exists_unfold_stab (hn : 1 ≤ n) {μ : Measure (LatticeSpace (n + 1))} {μ' : Measure (LatticeSpace n)}
    (hμ : IsHaarRandom μ) (hμ' : IsHaarRandom μ') :
    ∃ (c : ℝ≥0∞) (sec : EuclideanSpace ℝ (Fin (n + 1)) → SL (n + 1)),
      Measurable sec ∧ (∀ u ≠ 0, vecs (sec u) 0 = u) ∧
      ∀ (φ : LatticeSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) (f : SL (n + 1) → ℝ≥0∞), Measurable f →
      (∀ g, f g = φ (mk g) (vecs g 0)) → (∀ g w, f (g * par w 1) = f g) →
      ∫⁻ x, ∑' u : {u // ∃ g, mk g = x ∧ vecs g 0 = u}, φ x u ∂μ = c * ∫⁻ u, ∫⁻ y, f (sec u * par 0 y.out) ∂μ' := by
  obtain ⟨sec, hm, hs⟩ := exists_sec hn
  obtain ⟨c, hc⟩ := coneMeasure_eq_smul hm hs
  obtain ⟨F, hF⟩ := exists_isDomain (n + 1)
  obtain ⟨F', hF'⟩ := exists_isDomain n
  refine ⟨(coneMeasure _ F)⁻¹ * (c * coneMeasure _ F'), sec, hm, hs, fun φ f hf e hw => ?_⟩
  have hD := measurableSet_dom hm hs hF'
  have unfolded := hμ.unfold hF (hf.indicator hD)
  obtain rfl : f = _ := funext e
  simp only [tsum_dom hs hF'] at unfolded
  rw [mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.eq_div_iff hF.coneMeasure_ne_zero (hμ.coneMeasure_ne_top hF),
    unfolded, lintegral_indicator hD, hc, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, mul_assoc,
    setLIntegral_map hD hf (measurable_coord hm), dom, Measure.restrict_congr_set (preimage_image hs _),
    ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (hf.fun_comp (measurable_coord hm)).aemeasurable,
    ← lintegral_const_mul' _ _ (hμ'.coneMeasure_ne_top hF')]
  refine congrArg _ (lintegral_congr fun u => ?_)
  have invariant (w h) : φ (coord sec (u, w, h)) (vecs (coord sec (u, w, h)) 0) =
      φ (sec u * par 0 (mk h : LatticeSpace n).out : SL _) (vecs (sec u * par 0 (mk h : LatticeSpace n).out) 0) := by
    obtain ⟨γ, e⟩ := mk_out_eq_mul (integerSubgroup n) h
    have integral : sec u * par 0 (h * γ.1) = sec u * par 0 h * par 0 γ := by simp [mul_assoc, par_mul]
    have unipotent : coord sec (u, w, h) = sec u * par 0 h * par w 1 := by simp [coord, mul_assoc, par_mul]
    rw [e, integral, unipotent, mk_mul_of_mem _ (par_mem.2 ⟨fun _ => ⟨0, by simp⟩, γ.2⟩), vecs_mul_par_zero _ _ γ.1]
    exact hw _ _
  rw [lintegral_prod _ (hf.fun_comp ((measurable_coord hm).fun_comp measurable_prodMk_left)).aemeasurable,
    ← hμ'.setLIntegral hF' (measurable_iff_mk.2 ?_)]
  · simp [invariant, Real.volume_pi_Ico]
  · simp only [← invariant 0]
    exact hf.fun_comp ((measurable_coord hm).fun_comp (measurable_prodMk_left.fun_comp measurable_prodMk_left))

theorem measurable_tsum_prim (hn : n ≠ 0) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x : LatticeSpace (n + 1) => ∑' u : {u // ∃ g, mk g = x ∧ vecs g 0 = u}, f u := by
  obtain ⟨sec, hm, hs⟩ := exists_sec (Nat.one_le_iff_ne_zero.2 hn)
  obtain ⟨F, hF⟩ := exists_isDomain n
  simp only [← tsum_dom hs hF fun _ => f]
  exact measurable_tsum_out ((hf.fun_comp measurable_vecs.eval).indicator (measurableSet_dom hm hs hF))

/-- The integral over a fundamental domain of the sum over the primitive vectors (the first vectors of the bases). -/
theorem lintegral_prim (hn : n ≠ 0) {F : Set (SL (n + 1))} {F' : Set (SL n)} (hF : IsDomain F) (hF' : IsDomain F')
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ B in F, ∑' u : {u // ∃ g, (mk g : LatticeSpace (n + 1)) = mk B ∧ vecs g 0 = u}, f u ∂coneMeasure (n + 1) =
      .ofReal (n / (n + 1)) * coneMeasure n F' * ∫⁻ u, f u := by
  obtain ⟨sec, hm, hs⟩ := exists_sec (Nat.one_le_iff_ne_zero.2 hn)
  have hD := measurableSet_dom hm hs hF'
  have hg : Measurable fun g : SL (n + 1) => f (vecs g 0) := hf.comp measurable_vecs.eval
  simp only [← tsum_dom hs hF' fun _ => f]
  rw [hF.unfold (hg.indicator hD), lintegral_indicator hD, coneMeasure_eq_map (by omega) hm hs, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, mul_assoc, setLIntegral_map hD hg (measurable_coord hm), dom,
    Measure.restrict_congr_set (preimage_image hs _), ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (hg.fun_comp (measurable_coord hm)).aemeasurable, ← lintegral_const_mul _ hf]
  refine congrArg _ (lintegral_congr_ae ((Measure.ae_ne _ 0).mono fun u hu => ?_))
  simp [coord, vecs_mul_par_zero, hs u hu, Real.volume_pi_Ico, mul_comm]

end QL.Haar

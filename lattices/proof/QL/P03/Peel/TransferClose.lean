/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Peeling
import QL.P02.Background.Basic
import QL.Lattice.Gauss.Law.Basic
import QL.LinAlg.Saturated.Image
import QL.Num.Special.Exp
import QL.Num.Logs.Basic
public import QL.Lattice.Euclid.Image
import QL.Lattice.Euclid.Short.Minima

/-! # Paper 3, Appendix B.1: bi-Lipschitz isomorphisms -/

public section

namespace QL.P03

open Euclid Real Submodule
open scoped InnerProductSpace

private theorem exp_half_sq (c : ℝ) : exp (c / 2) ^ 2 = exp c := by rw [sq, ← exp_add, add_halves]

variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E'] {X X₁ : Submodule ℤ E} {Y : Submodule ℤ E'}
  {ε : ℝ} {f : X ≃+ Y}

theorem biLip_iff : BiLip ε f ↔ ∀ x : X, exp (-ε / 2) * ‖x.1‖ ≤ ‖(f x).1‖ ∧ ‖(f x).1‖ ≤ exp (ε / 2) * ‖x.1‖ := by
  refine forall_congr' fun x => ?_
  rw [← exp_half_sq (-ε), ← exp_half_sq ε, ← mul_pow, ← mul_pow, sq_le_sq₀ (by positivity) (norm_nonneg _),
    sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rfl

theorem BiLip.symm (hf : BiLip ε f) : BiLip ε f.symm := fun y => by
  obtain ⟨lower, upper⟩ := hf (f.symm y)
  rw [f.apply_symm_apply] at lower upper
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos ε)] at lower ⊢
  exact ⟨upper, lower⟩

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ E'] {A : E →ₗ[ℝ] E'}

/-- A linear map that satisfies the inequalities induces a bi-Lipschitz isomorphism onto the image. -/
theorem exists_biLip_img (e : linearImage A X = Y) (h : Distorts (exp (-ε / 2)) (exp (ε / 2)) A (linearSpan X)) :
    ∃ g : X ≃+ Y, BiLip ε g ∧ ∀ x, (g x).1 = A x := by
  subst e
  have inj : Function.Injective ((A.restrictScalars ℤ).submoduleMap X) := fun x y same => Subtype.ext <|
    LinearMap.injOn_of_disjoint_ker subset_span h.disjoint_ker x.2 y.2 (congrArg Subtype.val same)
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj, LinearMap.submoduleMap_surjective _ _⟩).toAddEquiv,
    biLip_iff.2 fun x => ⟨h.lower x (subset_span x.2), h.upper x (subset_span x.2)⟩, fun _ => rfl⟩

private theorem img_eq (h : ∀ x : X, A x = f x) : linearImage A X = Y := by
  refine le_antisymm ?_ fun y hy => ⟨f.symm ⟨y, hy⟩, (f.symm _).2, (h _).trans (by simp)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h ⟨x, hx⟩).symm ▸ (f ⟨x, hx⟩).2

private theorem image_eq (h : ∀ x : X, A x = f x) (le : X₁ ≤ X) : image f X₁ = linearImage A X₁ := by
  rw [image, ← span_eq (linearImage A X₁)]
  congr 1
  ext y
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, (h x).trans e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, le hx⟩, hx, (h _).symm.trans e⟩⟩

variable [FiniteDimensional ℝ E]

/-- PAPER. P03, after Definition B.2: the inequalities hold for the linear extension. -/
theorem BiLip.extension (hf : BiLip ε f) (hX : IsDiscreteLattice X) : ∃ A : E →ₗ[ℝ] E', (∀ x : X, A x = f x) ∧
    ∀ x ∈ linearSpan X, exp (-ε) * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ exp ε * ‖x‖ ^ 2 := by
  obtain ⟨A, hA⟩ := hX.exists_extend (Y.subtype ∘ₗ f.toIntLinearEquiv.toLinearMap)
  have bounds := Distorts.of_lattice (f := A) hX (exp_pos (-ε / 2)) (exp_pos (ε / 2)) fun x hx =>
    hA ⟨x, hx⟩ ▸ biLip_iff.1 hf ⟨x, hx⟩
  refine ⟨A, hA, fun x hx => ?_⟩
  constructor <;> logs [bounds.lower x hx, bounds.upper x hx]

theorem BiLip.exists_linear (hf : BiLip ε f) (hX : IsDiscreteLattice X) :
    ∃ A : E →ₗ[ℝ] E', (∀ x : X, A x = f x) ∧ Distorts (exp (-ε / 2)) (exp (ε / 2)) A (linearSpan X) := by
  obtain ⟨A, hA, bounds⟩ := hf.extension hX
  refine ⟨A, hA, (NormRatio.iff_sq (exp_pos _) (exp_pos _)).2 fun x hx => ?_⟩
  simpa [← exp_nat_mul, mul_div_cancel₀] using bounds x hx

/-- Lemma B.3 (a): sublattices. -/
private theorem BiLip.sub (hf : BiLip ε f) (hX : IsDiscreteLattice X) (hs : IsSaturated X₁ X) :
    IsSaturated (image f X₁) Y ∧ ∃ g : X₁ ≃+ image f X₁, BiLip ε g ∧ ∀ x : X₁, (g x).1 = f ⟨x, hs.le x.2⟩ := by
  obtain ⟨A, hA, h⟩ := hf.exists_linear hX
  obtain ⟨g, hg, e⟩ := exists_biLip_img (image_eq hA hs.le).symm (h.mono (span_mono hs.le))
  exact ⟨image_eq hA hs.le ▸ img_eq hA ▸ hs.linearImage_of_disjoint h.disjoint_ker, g, hg, fun x => (e x).trans
    (hA ⟨x, _⟩)⟩

variable [FiniteDimensional ℝ E']

/-- Lemma B.3 (a): quotients. -/
private theorem BiLip.quot (hf : BiLip ε f) (hX : IsDiscreteLattice X) (hs : IsSaturated X₁ X) :
    ∃ g : quotientLattice X₁ X ≃+ quotientLattice (image f X₁) Y,
      BiLip ε g ∧ ∀ (x : X) (h : (linearSpan X₁)ᗮ.starProjection x.1 ∈ quotientLattice X₁ X),
      (g ⟨_, h⟩).1 = (linearSpan (image f X₁))ᗮ.starProjection (f x).1 := by
  obtain ⟨A, hA, h⟩ := hf.exists_linear hX
  rw [image_eq hA hs.le]
  obtain ⟨g, hg, e⟩ := exists_biLip_img ((linearImage_along A X₁ X).trans (congrArg _ (img_eq hA))) (h.along hs.le)
  exact ⟨g, hg, fun x _ => (e _).trans ((projAlong_linearImage_projAlong A X₁ x).trans (congrArg _ (hA x)))⟩

/-- Lemma B.3 (a): duals. -/
private theorem BiLip.dual (hf : BiLip ε f) (hX : IsDiscreteLattice X) :
    ∃ g : dual X ≃+ dual Y, BiLip ε g ∧ ∀ (w : dual X) (x : X), ⟪(g w).1, (f x).1⟫_ℝ = ⟪w.1, x.1⟫_ℝ := by
  obtain ⟨A, hA, h⟩ := hf.exists_linear hX
  obtain ⟨G, hG, onto, pairing⟩ := h.exists_dual
  rw [← exp_neg, ← exp_neg, ← neg_div, ← neg_div, neg_neg, ← hX.linearSpan_dual] at hG
  obtain ⟨g, hg, e⟩ := exists_biLip_img (onto.trans (congrArg _ (img_eq hA))) hG
  exact ⟨g, hg, fun w x => by rw [e, ← hA, pairing _ _ (subset_span x.2)]⟩

/-- PAPER. P03 Lemma B.3 (a). -/
theorem BiLip.inherit (hf : BiLip ε f) (hX : IsDiscreteLattice X) :
    (∀ X₁ (hs : IsSaturated X₁ X), IsSaturated (image f X₁) Y ∧
      (∃ g : X₁ ≃+ image f X₁, BiLip ε g ∧ ∀ x : X₁, (g x).1 = f ⟨x, hs.le x.2⟩) ∧
      ∃ g : quotientLattice X₁ X ≃+ quotientLattice (image f X₁) Y,
        BiLip ε g ∧ ∀ (x : X) (h : (linearSpan X₁)ᗮ.starProjection x.1 ∈ quotientLattice X₁ X),
        (g ⟨_, h⟩).1 = (linearSpan (image f X₁))ᗮ.starProjection (f x).1) ∧
    ∃ g : Euclid.dual X ≃+ Euclid.dual Y, BiLip ε g ∧
      ∀ (w : Euclid.dual X) (x : X), ⟪(g w).1, (f x).1⟫_ℝ = ⟪w.1, x.1⟫_ℝ :=
  ⟨fun _ hs => ⟨(hf.sub hX hs).1, (hf.sub hX hs).2, hf.quot hX hs⟩, hf.dual hX⟩

private theorem peelOff_true (hX : IsDiscreteLattice X) (hf : BiLip ε f) (x : X) (hx : IsPrim X x.1) :
    IsPrim Y (f x).1 ∧ ∃ g : peelOff X true x.1 ≃+ peelOff Y true (f x).1, BiLip ε g := by
  obtain ⟨A, hA, -⟩ := hf.exists_linear hX
  have line : image f (span ℤ {x.1}) = span ℤ {(f x).1} := by
    rw [image_eq hA hx.2.le, linearImage, map_span, Set.image_singleton, ← hA]
    rfl
  have quot : ∃ g : quotientLattice (span ℤ {x.1}) X ≃+ quotientLattice (image f (span ℤ {x.1})) Y, BiLip ε g :=
    ((hf.inherit hX).1 _ hx.2).2.2.imp fun _ => And.left
  rw [line] at quot
  exact ⟨⟨by simpa using hx.1, line ▸ ((hf.inherit hX).1 _ hx.2).1⟩, quot⟩

/-- PAPER. P03 Lemma B.3 (b). -/
theorem BiLip.norms (hf : BiLip ε f) (hX : IsDiscreteLattice X) (hε : 0 ≤ ε) :
    latticeRank Y = latticeRank X ∧ (∀ i, 1 ≤ i → i ≤ latticeRank X →
    successiveMinimum Y i ∈ Set.Icc (exp (-ε / 2) * successiveMinimum X i) (exp (ε / 2) * successiveMinimum X i)) ∧
    normalizedDet Y ∈ Set.Icc (exp (-ε / 2) * normalizedDet X) (exp (ε / 2) * normalizedDet X) := by
  obtain ⟨A, hA, h⟩ := hf.exists_linear hX
  have close := img_eq hA ▸ h.biLipschitz hX
  refine ⟨close.rk_eq, fun i _ _ => ⟨close.le_lam i, close.lam_le i⟩, ?_⟩
  obtain zero | ne := eq_or_ne (latticeRank X) 0
  · simpa [normalizedDet, close.rk_eq, zero, neg_div] using div_nonneg hε two_pos.le
  · exact ⟨close.le_nd (hX.rk_eq_zero_iff.not.1 ne), close.nd_le (hX.rk_eq_zero_iff.not.1 ne)⟩

variable (hX : IsDiscreteLattice X) (hY : IsDiscreteLattice Y) (hf : BiLip ε f)
include hX

/-- The sums for the widths `a s` and `s / a` differ by at most `(a^(2r) - 1) ρ_s(X)`. -/
private theorem gaussianMass_sub_le {s a : ℝ} (hs : 0 < s) (ha : 1 ≤ a) :
    gaussianMass (a * s) (X : Set E) - gaussianMass (s / a) (X : Set E) ≤
      ((a ^ 2) ^ latticeRank X - 1) * gaussianMass s (X : Set E) := by
  have narrow : 0 < s / a := by positivity
  have wide := (rhoSet_mul_le hX narrow (one_le_pow₀ (n := 2) ha)).2
  rw [show a ^ 2 * (s / a) = a * s by field_simp] at wide
  have factor := sub_nonneg.2 (one_le_pow₀ (n := latticeRank X) (one_le_pow₀ (n := 2) ha))
  linarith [mul_le_mul_of_nonneg_left (gaussianMass_mono_width hX narrow (div_le_self hs.le ha)) factor]

omit hX in
/-- PAPER. P03 Lemma B.3 (c). -/
theorem BiLip.tv_le (hX : IsDiscreteLattice X) (hY : IsDiscreteLattice Y) (hf : BiLip ε f) (hε : 0 ≤ ε) {s s' : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (le : latticeRank X * (ε + 2 * |log (s' / s)|) ≤ 1) :
    ((latticeGaussian X s 0).map f).totalVariation (latticeGaussian Y s' 0) ≤
      2 * latticeRank X * (ε + 2 * |log (s' / s)|) := by
  set l := log (s' / s)
  set δ := ε + 2 * |l| with hδ
  have one_le : 1 ≤ exp (δ / 2) := one_le_exp (by positivity)
  have between {c q : ℝ} (x : X) (hc : |c| ≤ δ - ε) (lower : exp (-ε) * ‖x.1‖ ^ 2 ≤ q) (upper : q ≤ exp ε * ‖x.1‖ ^ 2) :
      q / (exp c * s ^ 2) ∈ Set.Icc (‖x.1‖ ^ 2 / (exp (δ / 2) * s) ^ 2) (‖x.1‖ ^ 2 / (s / exp (δ / 2)) ^ 2) := by
    obtain ⟨c_ge, c_le⟩ := abs_le.1 hc
    constructor <;> logs
  have width : s' ^ 2 = exp (2 * l) * s ^ 2 := by logs [show l = log (s' / s) from rfl]
  have old (x : X) := between (c := 0) x (by simp [hδ]) (mul_le_of_le_one_left (sq_nonneg _) (by simpa))
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp hε))
  have new (x : X) := between (c := 2 * l) x (by simp [hδ, abs_mul]) (hf x).1 (hf x).2
  simp only [exp_zero, one_mul, ← width] at old new
  have pos := gaussianMass_pos hX hs
  have mono := gaussianMass_mono_width hX hs (le_mul_of_one_le_left hs.le one_le)
  simp only [latticeGaussian, sub_zero]
  rw [← gaussianLaw_map_equiv f.toEquiv (summable_gaussianWeight_subset hY hs' subset_rfl)]
  calc _ ≤ _ := PMF.tv_map_le ..
    _ ≤ 1 - gaussianMass (s / exp (δ / 2)) (X : Set E) / gaussianMass (exp (δ / 2) * s) (X : Set E) :=
        tv_gaussianLaw_le_of_between (summable_gaussianWeight_subset hX (by positivity) subset_rfl) old new
    _ ≤ ((exp (δ / 2) ^ 2) ^ latticeRank X - 1) * gaussianMass s (X : Set E) / gaussianMass s (X : Set E) := by
        rw [one_sub_div (pos.trans_le mono).ne']
        gcongr
        exacts [mul_nonneg (sub_nonneg.2 (one_le_pow₀ (one_le_pow₀ one_le))) pos.le, gaussianMass_sub_le hX hs one_le]
    _ = exp (latticeRank X * δ) - 1 := by rw [mul_div_cancel_right₀ _ pos.ne', exp_half_sq, exp_nat_mul]
    _ ≤ _ := by linarith [exp_le_one_add_two_mul (x := latticeRank X * δ) (by positivity) le]

include hY hf in
theorem BiLip.isPrim_iff (x : X) : IsPrim X x.1 ↔ IsPrim Y (f x).1 :=
  ⟨fun h => (peelOff_true hX hf x h).1, fun h => by simpa using (peelOff_true hY hf.symm _ h).1⟩

include hY hf in
/-- Corresponding primitive vectors give corresponding blocks (proof of Proposition B.4). -/
theorem BiLip.peelOff (ς : Bool) : ∃ g : side X ς ≃+ side Y ς, BiLip ε g ∧ ∀ x : side X ς,
    (IsPrim (side X ς) x.1 ↔ IsPrim (side Y ς) (g x).1) ∧
      (IsPrim (side X ς) x.1 → ∃ g' : peelOff X ς x.1 ≃+ peelOff Y ς (g x).1, BiLip ε g') := by
  cases ς
  · obtain ⟨g, hg, -⟩ := (hf.inherit hX).2
    refine ⟨g, hg, fun x => ⟨hg.isPrim_iff hX.isLat_dual hY.isLat_dual x, fun prim => ?_⟩⟩
    obtain ⟨prim', g', hg'⟩ := peelOff_true hX.isLat_dual hg x prim
    have duals {M : Submodule ℤ E} {N : Submodule ℤ E'} (e : M = Euclid.dual (P03.peelOff (Euclid.dual X) true x.1))
        (e' : N = Euclid.dual (P03.peelOff (Euclid.dual Y) true (g x).1)) : ∃ g' : M ≃+ N, BiLip ε g' := by
      subst e e'
      exact (hg'.inherit (prim.2.isLat_along hX.isLat_dual)).2.imp fun _ => And.left
    exact duals (peelOff_false hX prim) (peelOff_false hY prim')
  · exact ⟨f, hf, fun x => ⟨hf.isPrim_iff hX hY x, fun prim => (peelOff_true hX hf x prim).2⟩⟩

end QL.P03

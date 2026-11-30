/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Hidden
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Closure
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 2, Lemma 8.1: sets without a given difference -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix
open scoped Pointwise

/-- A set `I` without two consecutive integers: `2 θ p(I) ≤ p(I + 1) + p(I - 1) ≤ 2 p(Iᶜ)`. -/
private theorem tsum_indicator_le {p : ℤ → ℝ} (hp : Summable p) (h0 : ∀ j, 0 ≤ p j) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ j, 2 * θ * p j ≤ p (j + 1) + p (j - 1)) {I : Set ℤ} (hI : ∀ j ∈ I, j + 1 ∉ I) :
    ∑' j, I.indicator p j ≤ (∑' j, p j) / (1 + θ) := by
  set q := Iᶜ.indicator p
  have inside : Summable (I.indicator p) := hp.indicator I
  have outside : Summable q := hp.indicator Iᶜ
  have succ : HasSum (fun j => q (j + 1)) (∑' j, q j) := ((Equiv.addRight (1 : ℤ)).hasSum_iff (f := q)).2 outside.hasSum
  have pred : HasSum (fun j => q (j - 1)) (∑' j, q j) := ((Equiv.subRight (1 : ℤ)).hasSum_iff (f := q)).2 outside.hasSum
  have pointwise (j) : 2 * θ * I.indicator p j ≤ q (j + 1) + q (j - 1) := by
    by_cases hj : j ∈ I
    · have pred_mem : j - 1 ∈ Iᶜ := fun h' => hI _ h' (by simpa using hj)
      simpa only [q, Set.indicator_of_mem hj, Set.indicator_of_mem pred_mem, Set.indicator_of_mem
        (Set.mem_compl (hI j hj))]
        using h j
    · rw [Set.indicator_of_notMem hj, mul_zero]
      exact add_nonneg (Set.indicator_nonneg (fun j _ => h0 j) _) (Set.indicator_nonneg (fun j _ => h0 j) _)
  have sum_le : 2 * θ * ∑' j, I.indicator p j ≤ ∑' j, q j + ∑' j, q j :=
    hasSum_le pointwise (inside.hasSum.mul_left _) (succ.add pred)
  have split : ∑' j, p j = ∑' j, I.indicator p j + ∑' j, q j := by
    rw [← inside.tsum_add outside]
    exact tsum_congr fun j => (congrFun (Set.indicator_self_add_compl I p) j).symm
  rw [le_div_iff₀ (by positivity), split]
  linarith

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {N₀ : Submodule ℤ F}

omit [FiniteDimensional ℝ F] in
/-- `g_(j+1) g_(j-1) = e^(-2π ‖w‖²) g_j²`, hence `g_(j+1) + g_(j-1) ≥ 2 e^(-π ‖w‖²) g_j`. -/
private theorem gaussianWeight_add_sub (u w : F) :
    2 * exp (-π * ‖w‖ ^ 2) * gaussianWeight 1 u ≤ gaussianWeight 1 (u + w) + gaussianWeight 1 (u - w) := by
  have prod : gaussianWeight 1 (u + w) * gaussianWeight 1 (u - w) = (exp (-π * ‖w‖ ^ 2) * gaussianWeight 1 u) ^ 2 := by
    rw [gaussianWeight, gaussianWeight, gaussianWeight, ← exp_add, ← exp_add, sq (exp _), ← exp_add, norm_add_sq_real,
      norm_sub_sq_real]
    congr 1
    ring
  refine le_of_sq_le_sq ?_ (add_pos (gaussianWeight_pos ..) (gaussianWeight_pos ..)).le
  nlinarith [sq_nonneg (gaussianWeight 1 (u + w) - gaussianWeight 1 (u - w))]

/-- `p_(j+1) + p_(j-1) ≥ 2 θ p_j`, from `p_j = a_j g_j` with `a_j det 𝒩₀ ∈ [1 - ε₀, 1 + ε₀]`. -/
private theorem rhoCoset_three (h₀ : IsDiscreteLattice N₀) {ε₀ : ℝ} (e : gaussianMass 1 ((dual N₀ : Set F) \ {0}) = ε₀)
    (lt : ε₀ < 1) (c Z : F) :
    2 * ((1 - ε₀) / (1 + ε₀) * exp (-π * ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2)) * rhoCoset 1 N₀ c ≤
      rhoCoset 1 N₀ (c + Z) + rhoCoset 1 N₀ (c - Z) := by
  have nonneg : 0 ≤ ε₀ := e ▸ gaussianMass_nonneg _ _
  have gap : 0 < 1 - ε₀ := sub_pos.2 lt
  set D := (1 : ℝ) ^ latticeRank N₀ / covolume N₀
  have flat (x : F) : rhoCoset 1 N₀ ((linearSpan N₀).starProjection x) ∈ Set.Icc (D * (1 - ε₀)) (D * (1 + ε₀)) :=
    rhoCoset_mem h₀ one_pos ((linearSpan N₀).starProjection_apply_mem x) (by rw [inv_one, e])
  have split (x : F) := (rhoCoset_eq_mul_proj (L := N₀) 1 x).trans (mul_comm ..)
  rw [split c, split (c + Z), split (c - Z), map_add (linearSpan N₀)ᗮ.starProjection,
    map_sub (linearSpan N₀)ᗮ.starProjection]
  generalize (linearSpan N₀)ᗮ.starProjection c = u, (linearSpan N₀)ᗮ.starProjection Z = w
  calc _ ≤ 2 * ((1 - ε₀) / (1 + ε₀) * exp (-π * ‖w‖ ^ 2)) * (D * (1 + ε₀) * gaussianWeight 1 u) := by
        gcongr
        exact (flat c).2
    _ = D * (1 - ε₀) * (2 * exp (-π * ‖w‖ ^ 2) * gaussianWeight 1 u) := by field_simp
    _ ≤ D * (1 - ε₀) * gaussianWeight 1 (u + w) + D * (1 - ε₀) * gaussianWeight 1 (u - w) := by
      grw [gaussianWeight_add_sub, mul_add]
    _ ≤ _ := by
        gcongr
        exacts [(flat _).1, (flat _).1]

private theorem isLat_sup (h₀ : IsDiscreteLattice N₀) {Z : F} (hZ : Z ∉ linearSpan N₀) :
    IsDiscreteLattice (N₀ ⊔ span ℤ {Z}) :=
  h₀.sup (isLat_span_singleton fun e => hZ (e ▸ zero_mem _))
    (linearSpan_span_singleton (K := ℝ) Z ▸ disjoint_span_singleton_of_notMem hZ)

omit [FiniteDimensional ℝ F] in
private theorem bijective_pairs {Z : F} (hZ : Z ∉ linearSpan N₀) : Function.Bijective fun p : ℤ × N₀ =>
    (⟨p.2 + p.1 • Z, add_mem_sup p.2.2 (smul_mem _ _ (mem_span_singleton_self Z))⟩ : ↥(N₀ ⊔ span ℤ {Z})) := by
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨j, x⟩ ⟨j', x'⟩ e
    replace e : (x : F) + j • Z = x' + j' • Z := congrArg Subtype.val e
    have diff : ((j - j' : ℤ) : ℝ) • Z = x' - x := by
      rw [Int.cast_smul_eq_zsmul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, e]
    obtain rfl : j = j' := by
      by_contra ne
      have mem : ((j - j' : ℤ) : ℝ) • Z ∈ linearSpan N₀ := diff ▸ subset_span (N₀.sub_mem x'.2 x.2)
      exact hZ ((smul_mem_iff _ (Int.cast_ne_zero.2 (sub_ne_zero.2 ne))).1 mem)
    exact Prod.ext rfl (Subtype.ext (add_right_cancel e))
  · obtain ⟨x, hx, z, hz, e⟩ := mem_sup.1 y.2
    obtain ⟨j, rfl⟩ := mem_span_singleton.1 hz
    exact ⟨(j, ⟨x, hx⟩), Subtype.ext e⟩

/-- A sum over `N₀ + ℤ Z + c`, taken along the cosets of `N₀`. -/
private theorem hasSum_cosets (h₀ : IsDiscreteLattice N₀) {Z : F} (hZ : Z ∉ linearSpan N₀) (c : F) (A : Set F) :
    HasSum (fun j : ℤ => ∑' y : N₀, A.indicator (gaussianWeight 1) (y + (c + j • Z)))
      (∑' y : ↥(N₀ ⊔ span ℤ {Z}), A.indicator (gaussianWeight 1) (y + c)) := by
  have summable := summable_indicator_gaussianWeight (isLat_sup h₀ hZ) one_pos c A
  have pairs : HasSum (fun p : ℤ × N₀ => A.indicator (gaussianWeight 1) (p.2 + (c + p.1 • Z)))
      (∑' y : ↥(N₀ ⊔ span ℤ {Z}), A.indicator (gaussianWeight 1) (y + c)) := by
    convert (Equiv.ofBijective _ (bijective_pairs hZ)).hasSum_iff.2 summable.hasSum using 2 with p
    exact congrArg _ (by simp [add_comm, add_left_comm])
  exact pairs.prod_fiberwise fun j => (pairs.summable.prod_factor j).hasSum

/-- Lemma 8.1 on one coset: the event occurs if and only if `j` lies in a set `I` without consecutive integers. -/
private theorem pr_le {V : Type} [AddCommGroup V] [Module ℝ V] (T : F →ₗ[ℝ] V) (h₀ : IsDiscreteLattice N₀) {ε₀ : ℝ}
    (e : gaussianMass 1 ((dual N₀ : Set F) \ {0}) = ε₀) (lt : ε₀ < 1) (ker : ∀ Y ∈ N₀, T Y = 0) {Z : F}
    (hZ : Z ∉ linearSpan N₀) {X : Set V} (free : ∀ x ∈ X, x + T Z ∉ X) (c : F) :
    (cosetLaw (N₀ ⊔ span ℤ {Z}) 1 c).prob {Y | T Y ∈ X} ≤
      1 / (1 + (1 - ε₀) / (1 + ε₀) * exp (-π * ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2)) := by
  have nonneg : 0 ≤ ε₀ := e ▸ gaussianMass_nonneg _ _
  have h : IsDiscreteLattice (N₀ ⊔ span ℤ {Z}) := isLat_sup h₀ hZ
  let p (j : ℤ) : ℝ := rhoCoset 1 N₀ (c + j • Z)
  let I : Set ℤ := {j | T (c + j • Z) ∈ X}
  have total : HasSum p (rhoCoset 1 (N₀ ⊔ span ℤ {Z}) c) :=
    by simpa only [Set.indicator_univ] using! hasSum_cosets h₀ hZ c Set.univ
  have part : HasSum (I.indicator p)
      (∑' y : ↥(N₀ ⊔ span ℤ {Z}), {Y | T Y ∈ X}.indicator (gaussianWeight 1) (y + c)) := by
    convert hasSum_cosets h₀ hZ c {Y | T Y ∈ X} using 2 with j
    have mem_iff (y : N₀) : (y : F) + (c + j • Z) ∈ {Y | T Y ∈ X} ↔ j ∈ I := by
      rw [Set.mem_ofPred_eq, map_add, ker y y.2, zero_add]
      rfl
    by_cases hj : j ∈ I <;> simp only [Set.indicator, mem_iff, hj, ite_true, ite_false, tsum_zero]
    rfl
  have three (j) : 2 * ((1 - ε₀) / (1 + ε₀) * exp (-π * ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2)) * p j ≤
      p (j + 1) + p (j - 1) := by
    simpa only [p, add_smul, sub_smul, one_smul, add_assoc, add_sub_assoc] using rhoCoset_three h₀ e lt (c + j • Z) Z
  have apart : ∀ j ∈ I, j + 1 ∉ I := fun j hj hj' => by
    refine free _ hj ?_
    rwa [Set.mem_ofPred_eq, add_smul, one_smul, ← add_assoc, map_add] at hj'
  rw [pr_cosetLaw h one_pos, ← part.tsum_eq, div_le_iff₀ (rhoCoset_pos h one_pos c), ← total.tsum_eq, one_div,
    ← div_eq_inv_mul]
  exact tsum_indicator_le total.summable (fun j => (rhoCoset_pos h₀ one_pos _).le) (by positivity) three apart

end

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

omit [FiniteDimensional ℝ V] in
/-- PAPER. P02 Lemma 8.1 for the law `ν` of `X` on the event; `φ` identifies `F` with the space `V ⊗ E` of the linear
maps from `E` to `V`. As printed: `CondGaussOn.swap`. -/
theorem CondGauss.swap_hom {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [AddCommGroup E] [Module ℝ E] (φ : F ≃ₗ[ℝ] E →ₗ[ℝ] V) {N₀ : Submodule ℤ F}
    (h₀ : IsDiscreteLattice N₀) {ε₀ : ℝ} (e : gaussianMass 1 ((dual N₀ : Set F) \ {0}) = ε₀) (lt : ε₀ < 1) {ζ : E}
    (ker : ∀ Y ∈ N₀, φ Y ζ = 0) {Z : F} (ne : φ Z ζ ≠ 0) {ν : Measure F} [IsFiniteMeasure ν]
    (h : CondGauss (N₀ ⊔ span ℤ {Z}) ν) {X : Set V} (hX : MeasurableSet X) (free : ∀ x ∈ X, x + φ Z ζ ∉ X) :
    ν.real {Y | φ Y ζ ∈ X} ≤
      ν.real Set.univ / (1 + (1 - ε₀) / (1 + ε₀) * exp (-π * ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2)) := by
  let T : F →ₗ[ℝ] V := φ.toLinearMap.flip ζ
  have hZ : Z ∉ linearSpan N₀ := fun hZ => ne ((span_le (p := LinearMap.ker T)).2 ker hZ)
  have hA : MeasurableSet {Y | T Y ∈ X} := T.continuous_of_finiteDimensional.measurable hX
  rw [← one_div_mul_eq_div]
  exact h.measure_le (isLat_sup h₀ hZ) hA (pr_le T h₀ e lt ker hZ free)

/-- Lemma 8.1 for `E = ℝ^ι`. -/
theorem CondGauss.swap {ι : Type} [Fintype ι] {N₀ : Submodule ℤ (Tens V ι)} (h₀ : IsDiscreteLattice N₀) {ε₀ : ℝ}
    (e : gaussianMass 1 ((dual N₀ : Set (Tens V ι)) \ {0}) = ε₀) (lt : ε₀ < 1) {ζ : Vec ι}
    (ker : ∀ Y ∈ N₀, evalAt Y ζ = 0) {Z : Tens V ι} (ne : evalAt Z ζ ≠ 0) {ν : Measure (Tens V ι)} [IsFiniteMeasure ν]
    (h : CondGauss (N₀ ⊔ span ℤ {Z}) ν) {X : Set V} (hX : MeasurableSet X) (free : ∀ x ∈ X, x + evalAt Z ζ ∉ X) :
    ν.real {Y | evalAt Y ζ ∈ X} ≤
      ν.real Set.univ / (1 + (1 - ε₀) / (1 + ε₀) * exp (-π * ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2)) := by
  simpa only [tensMap_apply] using! h.swap_hom (tensMap (EuclideanSpace.basisFun _ ℝ)) h₀ e lt
    (by simpa only [tensMap_apply] using! ker) (by simpa only [tensMap_apply] using! ne) hX
    (by simpa only [tensMap_apply] using! free)

/-! ## Proof of Proposition 11.5: Lemma 8.1 for `𝒩₀ = s⁻¹ ℤ v ⊗ Π₀` and `Z = s⁻¹ v ⊗ x₀` -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

/-- The map `x ↦ c v ⊗ x`. -/
private noncomputable def tm (c : ℝ) (v : V) : Vec (Fin m) →ₗ[ℝ] Tens V (Fin m) where
  toFun x := c • tmul v x
  map_add' _ _ := by ext; simp
  map_smul' a _ := by ext; simp [smul_smul, mul_left_comm, mul_assoc]

private theorem tm_mem {c : ℝ} {v : V} {M : Submodule ℤ V} {P : Submodule ℤ (Vec (Fin m))} {x} (hv : v ∈ M)
    (hx : x ∈ P) :
    tm c v x ∈ c • latTensor M P := ⟨_, subset_span ⟨v, hv, x, hx, rfl⟩, rfl⟩

private theorem exists_first {p : Fin m → Vec (Fin m)} (hp : LinearIndependent ℝ p) {ζ : Vec (Fin m)} (hζ : ζ ≠ 0) :
    ∃ i, ⟪p i, ζ⟫_ℝ ≠ 0 ∧ ∀ j < i, ⟪p j, ζ⟫_ℝ = 0 := by
  have ne : {i | ⟪p i, ζ⟫_ℝ ≠ 0}.Nonempty := by
    by_contra h
    have top : span ℝ (Set.range p) = ⊤ := hp.span_eq_top_of_card_eq_finrank' (by simp)
    have orth : span ℝ (Set.range p) ≤ (ℝ ∙ ζ)ᗮ := by
      rw [span_le, Set.range_subset_iff]
      exact fun i => mem_orthogonal_singleton_iff_inner_left.2 (not_not.1 fun e => h ⟨i, e⟩)
    rw [top, top_le_iff, orthogonal_eq_top_iff, span_singleton_eq_bot] at orth
    exact hζ orth
  obtain ⟨i, hi, min⟩ := wellFounded_lt.has_min _ ne
  exact ⟨i, hi, fun j hj => not_not.1 fun e => min j e hj⟩

private theorem evalAt_eq_zero {M : Submodule ℤ V} {P : Submodule ℤ (Vec (Fin m))} {ζ : Vec (Fin m)}
    (orth : ∀ x ∈ P, ⟪x, ζ⟫_ℝ = 0) (c : ℝ) : ∀ Y ∈ c • latTensor M P, evalAt Y ζ = 0 := by
  have ker : latTensor M P ≤ (LinearMap.ker (evalAt.flip ζ)).restrictScalars ℤ := by
    refine span_le.2 ?_
    rintro _ ⟨w, -, x, hx, rfl⟩
    exact (evalAt_tmul w x ζ).trans (smul_eq_zero_of_left (orth x hx) w)
  rintro _ ⟨Y, hY, rfl⟩
  exact (evalAt.map_smul₂ c Y ζ).trans (smul_eq_zero_of_right c (ker hY))

/-- The bound of Lemma 8.1 for `ε₀ ≤ 0.01` and `‖Z_⊥‖² ≤ 1/6`. -/
private theorem div_le_mul {ε₀ z x : ℝ} (nonneg : 0 ≤ ε₀) (small : ε₀ ≤ 0.01) (hz : z ≤ 1 / 6) (hx : 0 ≤ x) :
    x / (1 + (1 - ε₀) / (1 + ε₀) * exp (-π * z)) ≤ 0.72 * x := by
  have ratio : 0.98 ≤ (1 - ε₀) / (1 + ε₀) := by logs
  have factor : exp (-π / 6) ≤ exp (-π * z) := by logs
  have number : 1 / (1 + 0.98 * exp (-π / 6)) ≤ 0.72 := by logs [0.475 ≤ exp (-π / 6)]
  calc _ ≤ x / (1 + 0.98 * exp (-π / 6)) := by gcongr
    _ ≤ 0.72 * x := by rw [← one_div_mul_eq_div]; gcongr

variable [FiniteDimensional ℝ V]

/-- `‖Z_⊥‖ = ‖v‖ ‖x̃₀‖ / s` -/
private theorem norm_perp {p : Fin m → Vec (Fin m)} (i : Fin m) {v : V} {a : ℝ} (ha : 0 ≤ a) (c : ℤ) :
    ‖(linearSpan (a • latTensor (span ℤ {v}) (spannedLattice (p ∘ Fin.castLE i.2.le))))ᗮ.starProjection
      (tm a v (c • p i))‖ =
      |(c : ℝ)| * (a * (‖v‖ * ‖gramSchmidt ℝ p i‖)) := by
  set W := linearSpan (a • latTensor (span ℤ {v}) (spannedLattice (p ∘ Fin.castLE i.2.le)))
  have mem : tm a v (p i - gramSchmidt ℝ p i) ∈ W := by
    refine mem_comap.1 (span_le.2 ?_ (isGramSchmidt_innerₗ p i).sub_mem)
    rintro _ ⟨j, hj, rfl⟩
    exact subset_span (tm_mem (mem_span_singleton_self v) (subset_span ⟨⟨j, hj⟩, rfl⟩))
  have earlier : ∀ x ∈ spannedLattice (p ∘ Fin.castLE i.2.le), ⟪x, gramSchmidt ℝ p i⟫_ℝ = 0 := fun x hx => by
    refine mem_orthogonal_singleton_iff_inner_left.1
      ((span_le (p := ((ℝ ∙ gramSchmidt ℝ p i)ᗮ).restrictScalars ℤ)).2 ?_ hx)
    rintro _ ⟨j, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.2 (inner_gramSchmidtVector_eq_zero (subset_span ⟨_, j.2, rfl⟩))
  have orth : tm a v (gramSchmidt ℝ p i) ∈ Wᗮ := by
    refine mem_orthogonal_span.2 fun Y hY => ?_
    change ⟪Y, a • tmul v _⟫_ℝ = 0
    rw [real_inner_smul_right, inner_tmul_right, evalAt_eq_zero earlier a Y hY, inner_zero_left, mul_zero]
  have proj : Wᗮ.starProjection (tm a v (p i)) = tm a v (gramSchmidt ℝ p i) :=
    eq_starProjection_of_mem_orthogonal orth (le_orthogonal_orthogonal _ (map_sub (tm a v) .. ▸ mem))
  have norm_eq : ‖tm a v (gramSchmidt ℝ p i)‖ = a * (‖v‖ * ‖gramSchmidt ℝ p i‖) := by
    change ‖a • tmul v _‖ = _
    rw [norm_smul, norm_tmul, norm_of_nonneg ha]
  rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, map_smul, proj, norm_smul, norm_eq_abs, norm_eq]

/-- `ℤ v ⊗ Π₀` is smooth at `s`, which bounds `ε₀`. -/
private theorem mass_le {v : V} (v0 : v ≠ 0) {k : ℕ} {p : Fin k → Vec (Fin m)} {P} (hb : IsBasis p P)
    (hp : maxGramSchmidtNorm p ≤ 1) {ε s : ℝ} (hε : 0 < ε) (hε' : ε < 1) (s0 : 0 < s)
    (hs : integerSmoothing ε * ‖v‖ ≤ s) :
    IsDiscreteLattice (s⁻¹ • latTensor (span ℤ {v}) P) ∧
      gaussianMass 1 ((dual (s⁻¹ • latTensor (span ℤ {v}) P) : Set (Tens V (Fin m))) \ {0}) ≤ (1 + ε) ^ k - 1 := by
  have hv : IsBasis ![v] (span ℤ {v}) := isBasis_single v0
  obtain ⟨hΛ, rank, -⟩ := isLat_latTensor hv.isLat hb.isLat
  have smooth : IsSmooth ε s (latTensor (span ℤ {v}) P) := by
    simpa using ((isSmooth_line hε hε' s0 v0).2 hs).tensor hε s0 one_pos hv.isLat hb hp
  refine ⟨hΛ.smul _, ?_⟩
  rw [gaussianMass_dual_inv_smul s0, one_div]
  refine (smooth.gaussianMass_dual_le s0 hΛ).trans_eq ?_
  rw [rank, hv.latticeRank_eq, hb.latticeRank_eq, Nat.succ_eq_add_one, zero_add, one_mul]

/-- `‖v‖ / s ≤ 1 / (√2 η_ε)`, where `η_ε² ≥ 3`. -/
theorem div_sq_le_sixth {E : Type} [SeminormedAddCommGroup E] {v : E} {ε s : ℝ} (hε : 0 < ε)
    (three : 3 ≤ integerSmoothing ε ^ 2) (hs : 0 < s) (short : √2 * integerSmoothing ε * ‖v‖ ≤ s) :
    (‖v‖ / s) ^ 2 ≤ 1 / 6 := by
  have hη := etaZ_pos hε
  have ratio : ‖v‖ / s ≤ 1 / (√2 * integerSmoothing ε) := by rwa [div_le_div_iff₀ hs (by positivity), one_mul, mul_comm]
  calc _ ≤ (1 / (√2 * integerSmoothing ε)) ^ 2 := by gcongr
    _ = 1 / (2 * integerSmoothing ε ^ 2) := by rw [div_pow, mul_pow, sq_sqrt two_pos.le, one_pow]
    _ ≤ 1 / (2 * 3) := by gcongr
    _ = 1 / 6 := by norm_num

/-- (Differences) on one event: `Pr[𝒜 and s X ζ ∈ 𝒳] ≤ 0.72 Pr[𝒜]`. -/
theorem CondGauss.swap_tensor [MeasurableSpace V] [BorelSpace V] {M : Submodule ℤ V} {v : V} (hv : v ∈ M) (v0 : v ≠ 0)
    {p : Fin m → Vec (Fin m)} (hp : LinearIndependent ℝ p) (hp' : maxGramSchmidtNorm p ≤ 1) {ζ : Vec (Fin m)}
    (hζ : ζ ≠ 0) (unit : ∀ i, ⟪p i, ζ⟫_ℝ ≠ 0 → (∀ j < i, ⟪p j, ζ⟫_ℝ = 0) → |⟪p i, ζ⟫_ℝ| = 1) {ε s : ℝ} (hε : 0 < ε)
    (hε' : ε < 1) (small : (1 + ε) ^ m - 1 ≤ 0.01) (three : 3 ≤ integerSmoothing ε ^ 2)
    (hs : √2 * integerSmoothing ε * ‖v‖ ≤ s) {ν : Measure (Tens V (Fin m))} [IsFiniteMeasure ν]
    (h : CondGauss (s⁻¹ • latTensor M (spannedLattice p)) ν) {X : Set V} (hX : MeasurableSet X)
    (free : ∀ x ∈ X, x + v ∉ X) : ν.real {Y | s • evalAt Y ζ ∈ X} ≤ 0.72 * ν.real Set.univ := by
  obtain ⟨i, hi, first⟩ := exists_first hp hζ
  have hη : 0 < integerSmoothing ε := etaZ_pos hε
  have norm_pos : 0 < ‖v‖ := norm_pos_iff.2 v0
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨c, hc, abs_c⟩ : ∃ c : ℤ, (c : ℝ) = ⟪p i, ζ⟫_ℝ ∧ |(c : ℝ)| = 1 := by
    rcases (abs_eq zero_le_one).1 (unit i hi first) with e | e
    exacts [⟨1, by simp [e], by simp⟩, ⟨-1, by simp [e], by simp⟩]
  obtain ⟨init, sat, gs_eq⟩ := (IsBasis.mk hp rfl).isSat_take i.2.le
  have gs_le (j) : ‖gramSchmidt ℝ p j‖ ≤ 1 := (norm_gramSchmidtVector_le_maxGramSchmidtNorm p j).trans hp'
  have wide : integerSmoothing ε * ‖v‖ ≤ s := by logs
  obtain ⟨h₀, mass⟩ := mass_le v0 init
    (maxGramSchmidtNorm_le zero_le_one fun j => (gs_eq j).symm ▸ gs_le _) hε hε' s0 wide
  set N₀ := s⁻¹ • latTensor (span ℤ {v}) (spannedLattice (p ∘ Fin.castLE i.2.le))
  set Z := tm s⁻¹ v (c • p i)
  replace mass : gaussianMass 1 ((dual N₀ : Set (Tens V (Fin m))) \ {0}) ≤ 0.01 :=
    mass.trans ((sub_le_sub_right (pow_le_pow_right₀ (by linarith) i.2.le) 1).trans small)
  have orth : spannedLattice (p ∘ Fin.castLE i.2.le) ≤ ((ℝ ∙ ζ)ᗮ).restrictScalars ℤ := by
    refine span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.2 (first _ j.2)
  have app_Z : evalAt Z ζ = s⁻¹ • v := by
    change evalAt (s⁻¹ • tmul v _) ζ = _
    rw [LinearMap.map_smul₂, evalAt_tmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ← hc, ← abs_mul_abs_self,
      abs_c, mul_one, one_smul]
  have le : N₀ ⊔ span ℤ {Z} ≤ s⁻¹ • latTensor M (spannedLattice p) := by
    refine sup_le (map_mono (span_mono ?_)) ?_
    · rintro _ ⟨w, hw, x, hx, rfl⟩
      exact ⟨w, (span_singleton_le_iff_mem ..).2 hv hw, x, sat.le hx, rfl⟩
    · exact (span_singleton_le_iff_mem ..).2 (tm_mem hv (smul_mem _ _ (subset_span ⟨i, rfl⟩)))
  have perp : ‖(linearSpan N₀)ᗮ.starProjection Z‖ ^ 2 ≤ 1 / 6 := by
    grw [norm_perp i (inv_pos.2 s0).le c, abs_c, gs_le, one_mul, mul_one, ← div_eq_inv_mul]
    exact div_sq_le_sixth hε three s0 hs
  have free' : ∀ x ∈ {x : V | s • x ∈ X}, x + evalAt Z ζ ∉ {x : V | s • x ∈ X} := fun x hx hx' => by
    refine free _ hx ?_
    rwa [app_Z, Set.mem_ofPred_eq, smul_add, smul_inv_smul₀ s0.ne'] at hx'
  refine le_trans ?_ (div_le_mul (gaussianMass_nonneg _ _) mass perp measureReal_nonneg)
  exact (h.mono le).swap h₀ rfl (mass.trans_lt (by norm_num))
    (evalAt_eq_zero (fun x hx => mem_orthogonal_singleton_iff_inner_left.1 (orth hx)) _)
    (app_Z ▸ smul_ne_zero (inv_pos.2 s0).ne' v0) (measurable_const_smul s hX) free'

end QL.P02

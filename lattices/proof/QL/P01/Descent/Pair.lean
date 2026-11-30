/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Pair
import QL.P01.DescentSetup.Forms
import QL.P01.RankTwoOracle.Basic
import QL.P01.Form.Integral
import QL.P01.Major.Basic
import QL.Num.Logs.Basic
import QL.NumberField.Place.Span
import QL.NumberField.RealSubfield.Places
import QL.LinAlg.Positive.Sup

/-! # Rounding of `t` (Lemma 22.1); metrics pulled back from `𝓞²` (Definition 22.7, Proposition 22.8) -/

public section

namespace QL.Descent

open Matrix RankTwo
open scoped MatrixOrder

variable {k : ℕ} {ι : Type}

/-! ## Rounding of the parameter `t` -/

/-- Proof of Lemma 22.1: `±(𝔤̃_v - 𝔤_v) ≤ (|x| + x²) 𝔤_v` for `𝔤_v = y₁² + y₂²` and `𝔤̃_v = (y₁ + x y₂)² + y₂²`. -/
private theorem abs_sub_le_mul (x y₁ y₂ : ℝ) :
    |(y₁ + x * y₂) ^ 2 + y₂ ^ 2 - (y₁ ^ 2 + y₂ ^ 2)| ≤ (|x| + x ^ 2) * (y₁ ^ 2 + y₂ ^ 2) :=
  calc _ = |x * (2 * y₁ * y₂) + x ^ 2 * y₂ ^ 2| := by congr 1; ring
    _ ≤ |x| * (2 * |y₁| * |y₂|) + x ^ 2 * y₂ ^ 2 := (abs_add_le ..).trans_eq (by simp [abs_mul])
    _ ≤ |x| * (y₁ ^ 2 + y₂ ^ 2) + x ^ 2 * (y₁ ^ 2 + y₂ ^ 2) := by
        gcongr
        · simpa using two_mul_le_add_sq |y₁| |y₂|
        · linarith [sq_nonneg y₁]
    _ = _ := by ring

private theorem coord_roundParam_eq {r : ℚ} (t : EN k) (j : Fin (2 ^ k)) :
    coord (roundParam r t) j = round ((mesh k r)⁻¹ * coord t j) * mesh k r := by
  rw [mul_comm, ← div_eq_inv_mul]
  exact congrFun ((thetaBasis k).equivFun.apply_symm_apply _) j

/-- Proof of Lemma 22.1: each coordinate changes by at most `2⁻⁵/(N r)`. -/
private theorem abs_coord_sub_le {r : ℚ} (hr : 0 < r) (t : EN k) (j : Fin (2 ^ k)) :
    |coord t j - coord (roundParam r t) j| ≤ 1 / (2 ^ 5 * (2 ^ k * r)) := by
  have mesh_pos : 0 < mesh k r := by unfold mesh; positivity
  calc _ = |(mesh k r)⁻¹ * coord t j - round ((mesh k r)⁻¹ * coord t j)| * mesh k r := by
        rw [← abs_of_pos mesh_pos, ← abs_mul, abs_of_pos mesh_pos, coord_roundParam_eq, sub_mul, mul_right_comm,
          inv_mul_cancel₀ mesh_pos.ne', one_mul]
    _ ≤ 1 / 2 * mesh k r := by gcongr; exact abs_sub_round _
    _ = _ := by rw [mesh]; ring

/-- Proof of Lemma 22.1: `x = r (t_v - t̃_v)` has `|x| ≤ 2⁻⁴`, as there are `N` coordinates and `|θ_(j,v)| ≤ 2`. -/
private theorem abs_mul_sub_roundParam_le {r : ℚ} (hr : 0 < r) (t : EN k) (v : Place (EN k)) :
    |r * (v t - v (roundParam r t))| ≤ 1 / 2 ^ 4 := by
  have h0 : (0 : ℝ) < r := Rat.cast_pos.2 hr
  have changes (j) : |(coord (t - roundParam r t) j : ℝ)| ≤ 1 / (2 ^ 5 * (2 ^ k * r)) := by
    rw [show coord (t - roundParam r t) j = coord t j - coord (roundParam r t) j by simp [coord]]
    exact_mod_cast abs_coord_sub_le hr t j
  rw [abs_mul, abs_of_pos h0, ← map_sub]
  calc _ ≤ r * (2 * 2 ^ k * (1 / (2 ^ 5 * (2 ^ k * r))) : ℝ) := by
        gcongr
        exact (abs_le_of_coord changes v).trans (by gcongr; linarith)
    _ = _ := by field_simp

/-- Proof of Lemma 22.1: `2/3 𝔤_v ≤ 𝔤̃_v ≤ 3/2 𝔤_v`, as `±(𝔤̃_v - 𝔤_v) ≤ (|x| + x²) 𝔤_v ≤ 𝔤_v/8`. -/
private theorem dot_gram_roundParam {r : ℚ} (hr : 0 < r) (t : EN k) (v : Place (EN k)) (z : Fin 2 → ℝ) :
    2 / 3 * z ⬝ᵥ (gram r t).map v *ᵥ z ≤ z ⬝ᵥ (gram r (roundParam r t)).map v *ᵥ z ∧
      z ⬝ᵥ (gram r (roundParam r t)).map v *ᵥ z ≤ 3 / 2 * z ⬝ᵥ (gram r t).map v *ᵥ z := by
  have h0 : (0 : ℝ) < r := Rat.cast_pos.2 hr
  have x_le := abs_mul_sub_roundParam_le hr t v
  set x := r * (v t - v (roundParam r t)) with hx
  set y₁ := √r * (z 0 - v t * z 1) with hy₁
  set y₂ := z 1 / √r with hy₂
  have squares (a : ℝ) : r * (a * a) + z 1 * z 1 / r = (√r * a) ^ 2 + y₂ ^ 2 := by
    rw [hy₂, mul_pow, div_pow, Real.sq_sqrt h0.le, sq, sq]
  have shift : √r * (z 0 - v (roundParam r t) * z 1) = y₁ + x * y₂ := by
    rw [hy₁, hy₂, hx, mul_assoc, ← mul_div_assoc, ← mul_div_assoc, mul_div_right_comm, Real.div_sqrt]
    ring
  have eighth : |x| + x ^ 2 ≤ 1 / 8 := by nlinarith [abs_nonneg x, sq_abs x]
  obtain ⟨lower, upper⟩ :=
    abs_le.1 ((abs_sub_le_mul x y₁ y₂).trans (mul_le_mul_of_nonneg_right eighth (by positivity)))
  rw [dot_gram_map, dot_gram_map, squares, squares, shift, ← hy₁]
  constructor <;> linarith [sq_nonneg y₁, sq_nonneg y₂]

/-- Proof of Lemma 22.1, the inequalities `2/3 𝔤 ≤ 𝔤̃ ≤ 3/2 𝔤`. They hold for all `r > 0` and all `t`; the lemma as
printed is `roundParam_spec`. -/
theorem gram_roundParam {r : ℚ} (hr : 0 < r) (t : EN k) :
    TotLe (((2 / 3 : ℚ) : EN k) • gram r t) (gram r (roundParam r t)) ∧
      TotLe (gram r (roundParam r t)) (((3 / 2 : ℚ) : EN k) • gram r t) := by
  have symm (t : EN k) (v : Place (EN k)) := (isSymm_gram r t).map v
  constructor
  · refine smul_totLe_iff.2 fun v => (le_iff_quad ((symm _ v).smul _) (symm _ v)).2 fun z => ?_
    simpa [quad_apply, smul_mulVec] using (dot_gram_roundParam hr t v z).1
  · refine totLe_smul_iff.2 fun v => (le_iff_quad (symm _ v) ((symm _ v).smul _)).2 fun z => ?_
    simpa [quad_apply, smul_mulVec] using (dot_gram_roundParam hr t v z).2

/-- Proof of Lemma 22.1, for the bit length: the coordinates of `t̃` lie in `[-1, 1]` and are multiples of `2⁻⁴/(N
r)`. -/
theorem coord_roundParam {r : ℚ} (hr : 1 ≤ r) {t : EN k} (ht : ∀ j, |coord t j| ≤ 1 / 2) (j : Fin (2 ^ k)) :
    |coord (roundParam r t) j| ≤ 1 ∧ ∃ z : ℤ, coord (roundParam r t) j = z * mesh k r := by
  have close : |coord (roundParam r t) j - coord t j| ≤ 1 / 2 :=
    (abs_sub_comm ..).trans_le ((abs_coord_sub_le (one_pos.trans_le hr) t j).trans (by logs))
  refine ⟨?_, _, coord_roundParam_eq t j⟩
  linarith [abs_sub_abs_le_abs_sub (coord (roundParam r t) j) (coord t j), ht j]

theorem isIntegral_nearestInt (t : EN k) : IsIntegral ℤ (nearestInt t) := (isIntegral_roundInt _).neg

theorem coord_sub_nearestInt (t : EN k) (j : Fin (2 ^ k)) :
    -(1 / 2) < coord (t - nearestInt t) j ∧ coord (t - nearestInt t) j ≤ 1 / 2 := by
  have e : coord (t - nearestInt t) j = coord t j + round (-coord t j) := by
    rw [nearestInt, sub_neg_eq_add, coord_add, roundInt, coord_ofCoord, ← neg_one_smul ℚ t, coord_smul]
    simp
  have h := Int.floor_le (-coord t j + 1 / 2)
  have h' := Int.lt_floor_add_one (-coord t j + 1 / 2)
  rw [e, round_eq]
  exact ⟨by linarith, by linarith⟩

/-! ## The objects of Definition 22.7 -/

private theorem shear_mulVec (y : EN k) (x : Fin 2 → EN k) : !![1, y; 0, 1] *ᵥ x = ![x 0 + y * x 1, x 1] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct]

private theorem shear_shear (y : EN k) (x : Fin 2 → EN k) : !![1, -y; 0, 1] *ᵥ !![1, y; 0, 1] *ᵥ x = x := by
  rw [shear_mulVec, shear_mulVec]
  ext i; fin_cases i <;> simp

namespace Pair

variable (d : Pair k ι)

theorem map_K (v : Place (EN k)) : d.K.map v = d.q.map v + (1 / (d.kk : ℝ) ^ 2) • sqf (atPlace v d.χ) := by
  ext; simp [K, vecMulVec_apply]

theorem q_le_K [Fintype ι] (v : Place (EN k)) : d.q.map v ≤ d.K.map v :=
  d.map_K v ▸ le_add_of_nonneg_right ((posSemidef_sqf _).smul (by positivity)).nonneg

theorem K_le [Fintype ι] {c : ℝ} (hc : 1 / (d.kk : ℝ) ^ 2 ≤ c) (v : Place (EN k)) :
    d.K.map v ≤ d.q.map v + c • sqf (atPlace v d.χ) :=
  d.map_K v ▸ add_le_add_right (smul_le_smul_of_nonneg_right hc (posSemidef_sqf (atPlace v d.χ)).nonneg) _

/-- A map that does not take the line `Y` into `ℓ` is injective on `Y`. -/
private theorem eq_zero_of_not_le [Fintype ι] {f : Matrix (Fin 2) ι (EN k)} {Y : Submodule (ON k) (ι → EN k)}
    (hY : moduleRank Y = 1) {ℓ : Submodule (ON k) (Fin 2 → EN k)} (hn : ¬imageUnder f Y ≤ ℓ) :
    ∀ x ∈ Y, f *ᵥ x = 0 → x = 0 := by
  intro x hx hf
  by_contra x_ne
  refine hn ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
    ((eq_span_singleton_of_mem_of_finrank_eq_one hY (Submodule.subset_span hx) x_ne).le (Submodule.subset_span hz))
  change f *ᵥ _ ∈ _
  rw [mulVec_smul, hf, smul_zero]
  exact zero_mem _

variable [Fintype ι] [DecidableEq ι]

/-- PAPER. (22.2): `𝔤_ξ ∘ f = r (ξ°)² + χ²/r`. -/
theorem pull_g (ξ : ι → EN k) :
    d.pull ξ (d.g ξ) = (d.r : EN k) • sqf (d.circ ξ) + ((1 / d.r : ℚ) : EN k) • sqf d.χ := by
  ext i j
  simp [pull, f, g, RankTwo.gram, t, u, circ, Descent.circ, mul_apply, vecMulVec_apply]
  ring

theorem map_Φ (v : Place (EN k)) : d.Φ.map v = stretch (d.Φ'.map v) (atPlace v d.χ) (2 ^ 8 * 2 ^ k) := by
  rw [Φ, map_stretch, map_mul, map_pow, map_pow, map_ofNat]
  rfl

namespace Valid

variable {d} {M : HermitianLattice (EN k) ι} (h : d.Valid M)
include h

theorem χ_place_ne (v : Place (EN k)) : atPlace v d.χ ≠ 0 := mt (atPlace_eq_zero v).1 h.χ_ne

theorem Φ_pos : TotPos d.Φ := fun v => d.map_Φ v ▸ stretch_posDef (h.Φ'_pos v) (h.χ_place_ne v) (by positivity)

/-- Proof of Lemma 22.12 (b): `Φ ≥ Φ'`. -/
theorem Φ'_le_Φ : TotLe d.Φ' d.Φ := fun v =>
  d.map_Φ v ▸ le_stretch ((map_axisVal v d.Φ' d.χ).ge.trans ((h.uu_le v).trans (by gcongr <;> norm_num)))

/-- The numbers `Tr(Φ'⁻¹ K) + c/N` add up to at most `2⁻⁷ + c`. -/
theorem sum_le_of_trace_le {x : Place (EN k) → ℝ} {c : ℝ}
    (hx : ∀ v, x v ≤ ((d.Φ'.map v)⁻¹ * d.K.map v).trace + c / 2 ^ k) : ∑ v, x v ≤ 1 / 2 ^ 7 + c := by
  refine (Finset.sum_le_sum fun v _ => hx v).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_place, finrank_EN, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  exact add_le_add_left h.trace_le c

/-- The discrete Gaussian `𝖣 = D_{Σ^∨, √Φ, 0}`. -/
@[expose] noncomputable def law : PMF (dualModule M.carrierModule) := dualModLaw M.carrierModule (.ofE d.Φ h.Φ_pos) 0

/-- `f = (ξ, χ)` maps `Σ` into `𝓞²`. -/
theorem f_mem {ξ x : ι → EN k} (hξ : ξ ∈ dualModule M.carrierModule) (hx : x ∈ M.carrierModule) (t : EN k) :
    d.f ξ *ᵥ x ∈ (RankTwo.plane h.r_pos t).carrierModule :=
  (mem_plane _ _).2 (Fin.forall_fin_two.2 ⟨hξ x hx, h.χ_mem x hx⟩)

theorem dot_u : d.χ ⬝ᵥ d.u = 1 := by
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  refine v.injective ?_
  rw [map_one, map_dotProduct, ← dot_axis (h.Φ'_pos v) (h.χ_place_ne v)]
  exact congrArg _ (comp_axis v d.Φ' d.χ)

omit h in
/-- PAPER. Definition 22.7: `u` is the vector with `χ(u) = 1` that is `Φ'`-orthogonal to (the span of) `Γ`. The proofs
read this at a place: `u` is `axis` there (`comp_axis`). -/
theorem eq_u_iff (h : d.Valid M) {u : ι → EN k} : u = d.u ↔ d.χ ⬝ᵥ u = 1 ∧ ∀ x, d.χ ⬝ᵥ x = 0 → x ⬝ᵥ d.Φ' *ᵥ u = 0 := by
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  have orthogonal (x) (hx : d.χ ⬝ᵥ x = 0) : x ⬝ᵥ d.Φ' *ᵥ d.u = 0 := v.injective <| by
    rw [map_form, show atPlace v d.u = _ from comp_axis v d.Φ' d.χ, map_zero]
    exact (dot_mulVec_axis (h.Φ'_pos v) (h.χ_place_ne v) _).trans (by rw [← map_dotProduct, hx, map_zero, mul_zero])
  refine ⟨fun e => e ▸ ⟨h.dot_u, orthogonal⟩, fun ⟨one, orth⟩ => by_contra fun ne => ?_⟩
  have in_kernel : d.χ ⬝ᵥ (u - d.u) = 0 := by rw [dotProduct_sub, one, h.dot_u, sub_self]
  have pos := (h.Φ'_pos v).dotProduct_mulVec_pos (mt (atPlace_eq_zero v).1 (sub_ne_zero.2 ne))
  rw [star_trivial, ← map_form, mulVec_sub, dotProduct_sub, orth _ in_kernel, orthogonal _ in_kernel] at pos
  simp at pos

omit h in
/-- PAPER. The text after Definition 22.7: the metric `Φ` agrees with `Φ'` on `Γ`, `u` is `Φ`-orthogonal to `Γ`, and
`Φ(u, u) = 2⁸ N`; all this holds on the span of `Γ`. The proofs read this at a place (`stretch`, DescentSetup/Forms). -/
theorem Φ_spec (h : d.Valid M) : TotPos d.Φ ∧ (∀ x y, d.χ ⬝ᵥ x = 0 → d.χ ⬝ᵥ y = 0 → x ⬝ᵥ d.Φ *ᵥ y = x ⬝ᵥ d.Φ' *ᵥ y) ∧
    (∀ x, d.χ ⬝ᵥ x = 0 → x ⬝ᵥ d.Φ *ᵥ d.u = 0) ∧ d.u ⬝ᵥ d.Φ *ᵥ d.u = 2 ^ 8 * 2 ^ k := by
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  have at_u : d.Φ *ᵥ d.u = (2 ^ 8 * 2 ^ k : EN k) • d.χ := funext fun i => v.injective <| by
    have := congrFun (stretch_mulVec_axis (h.Φ'_pos v) (h.χ_place_ne v) (2 ^ 8 * 2 ^ k)) i
    rw [← map_Φ, show axis (d.Φ'.map v) (atPlace v d.χ) = atPlace v d.u from (comp_axis ..).symm] at this
    simpa [mulVec, dotProduct, map_ofNat] using! this
  refine ⟨h.Φ_pos, fun x y hx _ => ?_, fun x hx => ?_, ?_⟩
  · rw [Φ, stretch, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, bil_sqf, hx, zero_mul, smul_zero,
      add_zero]
  · rw [at_u, dotProduct_smul, dotProduct_comm, hx, smul_zero]
  · rw [at_u, dotProduct_smul, dotProduct_comm, h.dot_u, smul_eq_mul, mul_one]

theorem t_add_smul (ξ : ι → EN k) (y : EN k) : d.t (ξ + y • d.χ) = d.t ξ + y := by
  simp [t, h.dot_u]

/-- Proof of Lemma 22.12 (d): `(ξ + y χ)° = ξ°`. -/
theorem circ_add_smul (ξ : ι → EN k) (y : EN k) : d.circ (ξ + y • d.χ) = d.circ ξ := by
  change _ - d.t _ • d.χ = _ - d.t _ • d.χ
  rw [h.t_add_smul, add_smul, add_sub_add_right_eq_sub]

section Shear

variable {ξ ξ' : ι → EN k} {y : EN k} (hy : IsIntegral ℤ y) (ht : d.t ξ' = d.t ξ + y)
include hy ht

omit ht in
private theorem shear_mem {x} (hx : x ∈ (h.plane ξ).carrierModule) :
    !![1, y; 0, 1] *ᵥ x ∈ (h.plane ξ').carrierModule := by
  rw [mem_plane] at hx
  rw [shear_mulVec]
  exact (mem_plane _ _).2 (Fin.forall_fin_two.2 ⟨(hx 0).add (hy.mul (hx 1)), hx 1⟩)

/-- Proof of Lemma 22.12 (d): `(z₁, z₂) ↦ (z₁ + y z₂, z₂)` is an isometry of `(𝓞², 𝔤_ξ)` onto `(𝓞², 𝔤_ξ')` if
`t(ξ') = t(ξ) + y`. -/
theorem isIsometryOnto_shear : (h.plane ξ).IsIsometryOnto !![1, y; 0, 1] (h.plane ξ') where
  imageUnder_eq := le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h.shear_mem hy hx) fun x hx =>
    ⟨_, h.shear_mem hy.neg hx, by simpa only [neg_neg] using! shear_shear (-y) x⟩
  squaredNormAt_eq v x _ := by
    rw [(plane_over _ _).squaredNormAt_eq, (plane_over _ _).squaredNormAt_eq, dot_gram, dot_gram, shear_mulVec, ht]
    congr 1
    simp only [cons_val_zero, cons_val_one]
    ring

/-- The image of a line under the isometry. -/
private noncomputable def shearLine (ℓ : h.Line ξ) : h.Line ξ' :=
  ⟨⟨imageUnder !![1, y; 0, 1] ℓ.1.1, (imageUnder_mono _ ℓ.1.2.le).trans_eq (h.isIsometryOnto_shear hy ht).imageUnder_eq,
    fun x hx span => by
      obtain ⟨z, hz, rfl⟩ := (span_imageUnder ..).le span
      exact ⟨z, ℓ.1.2.mem z (shear_shear y z ▸ h.shear_mem hy.neg hx) hz, rfl⟩⟩,
    (rk_imageUnder fun x _ hx => by rw [← shear_shear y x, hx, mulVec_zero]).trans ℓ.2⟩

private theorem shearLine_shearLine (ht' : d.t ξ = d.t ξ' + -y) (ℓ : h.Line ξ) :
    h.shearLine hy.neg ht' (h.shearLine hy ht ℓ) = ℓ := by
  refine Subtype.ext (Subtype.ext ((imageUnder_imageUnder ..).trans ?_))
  rw [show !![1, -y; 0, 1] * !![1, y; 0, 1] = 1 by simp [one_fin_two], imageUnder_one]

private theorem sameDegrees_of_t : h.SameDegrees ξ ξ' := by
  have ht' : d.t ξ = d.t ξ' + -y := by rw [ht, add_neg_cancel_right]
  refine ⟨⟨h.shearLine hy ht, h.shearLine hy.neg ht', h.shearLine_shearLine hy ht ht', fun ℓ => ?_⟩, fun ℓ => ?_⟩
  · simpa only [neg_neg] using h.shearLine_shearLine hy.neg ht' (by rwa [neg_neg]) ℓ
  · exact (h.plane ξ).metric.deg_imageUnder_of_isometry (HermitianLattice.fg_of_le _ ℓ.1.2.le) _ fun v x hx =>
      (h.isIsometryOnto_shear hy ht).squaredNormAt_eq v x (ℓ.1.2.le hx)

end Shear

/-- Proof of Lemma 22.12 (d): what determines the events does not change if `y χ`, `y ∈ 𝓞`, is added to `ξ`. -/
theorem alike_add_smul (ξ : ι → EN k) {y : EN k} (hy : IsIntegral ℤ y) : h.Alike ξ (ξ + y • d.χ) where
  circ := (h.circ_add_smul ξ y).symm
  degrees := h.sameDegrees_of_t hy (h.t_add_smul ξ y)
  kernel x _ hx := by simp [hx]

omit h in
/-- That there is a line of degree at least `ϰ` is determined by the degrees of the lines. -/
theorem SameDegrees.hasLine {h : d.Valid M} {ξ ξ' : ι → EN k} (same : h.SameDegrees ξ ξ') (ϰ : ℝ) :
    h.HasLine ϰ ξ ↔ h.HasLine ϰ ξ' := by
  obtain ⟨e, he⟩ := same
  refine ⟨fun ⟨ℓ, line, le⟩ => ⟨_, (e ⟨ℓ, line⟩).2, le.trans_eq (he ⟨ℓ, line⟩).symm⟩, fun ⟨ℓ, line, le⟩ => ?_⟩
  obtain ⟨ℓ₀, e₀⟩ := e.surjective ⟨ℓ, line⟩
  exact ⟨_, ℓ₀.2, le.trans_eq (by rw [← he, e₀])⟩

/-- Proof of Lemma 22.12 (b): `q + χ²` is an integral form, and the hypothesis of Lemma 19.2 holds. -/
theorem sampler : M.HasIntegralValues (d.q + sqf d.χ) ∧ TotPos (d.q + sqf d.χ) ∧
    ∑ v : Place (EN k), ((d.Φ.map v)⁻¹ * (d.q + sqf d.χ).map v).trace ≤ 1 / 2 ^ 6 := by
  have e (v : Place (EN k)) : (d.q + sqf d.χ).map v = d.q.map v + sqf (atPlace v d.χ) := by
    rw [Matrix.map_add _ (map_add v), map_sqf]
  have K_le : TotLe d.K (d.q + sqf d.χ) := fun v => by simpa [e] using d.K_le (c := 1) (by logs [h.one_le_kk]) v
  have sum_lt : (1 / 2 ^ 7 + 1 / 2 ^ 8 : ℝ) < 1 / 2 ^ 6 := by norm_num
  refine ⟨fun x hx y hy => ?_, K_le.totPos h.K_pos, ?_⟩
  · rw [add_mulVec, dotProduct_add, bil_sqf]
    exact (h.q_val x hx y hy).add ((h.χ_mem x hx).mul (h.χ_mem y hy))
  · refine (h.sum_le_of_trace_le (c := 1 / 2 ^ 8) fun v => ?_).trans sum_lt.le
    have le_K : (d.q + sqf d.χ).map v ≤ d.K.map v + (1 : ℝ) • sqf (atPlace v d.χ) := by
      rw [e, one_smul]
      exact add_le_add_left (d.q_le_K v) _
    rw [map_Φ, div_div]
    exact trace_stretch_inv_mul_le (h.Φ'_pos v) (h.χ_place_ne v) (by positivity) (d.map_Φ v ▸ h.Φ'_le_Φ v)
      (h.K_pos v).posSemidef le_K

end Valid

/-- The degrees of two different lines of `(𝓞², 𝔤_{r,t})` add up to at most zero. -/
private theorem deg_add_deg_le {r : ℚ} {hr : 0 < r} {t : EN k} {L ℓ : (plane hr t).Saturated} (hL : moduleRank L.1 = 1)
    (hℓ : moduleRank ℓ.1 = 1) (hn : ¬L ≤ ℓ) : (plane hr t).metric.degree L.1 + (plane hr t).metric.degree ℓ.1 ≤ 0 := by
  have mono := (plane hr t).degree.rk_strictMono
  have inf : L ⊓ ℓ = ⊥ :=
    Sat.ext (moduleRank_eq_zero_iff.1 (Nat.lt_one_iff.1 ((mono (inf_lt_left.2 hn)).trans_eq hL)))
  have sup : L ⊔ ℓ = ⊤ := by
    by_contra ne
    have one_lt := hℓ.symm.trans_lt (mono (right_lt_sup.2 hn))
    have lt_two := (mono (lt_top_iff_ne_top.2 ne)).trans_eq (rk_plane hr t)
    omega
  have := (plane hr t).deg_add_deg_le L ℓ
  rw [inf, sup, Sat.coe_bot, Metric.deg_bot, Sat.coe_top,
    zero_add] at this
  exact this.trans_eq (deg_plane hr t)

omit [DecidableEq ι] in
/-- Proof of Lemma 22.15 (2): `f(x)` lies on the line of `(z, 1)` if and only if `(ξ - z χ)(x) = 0`. -/
theorem f_mem_span_iff {ξ x : ι → EN k} {z : EN k} :
    d.f ξ *ᵥ x ∈ Submodule.span (EN k) {![z, 1]} ↔ (ξ - z • d.χ) ⬝ᵥ x = 0 := by
  rw [Submodule.mem_span_singleton, sub_dotProduct, smul_dotProduct, sub_eq_zero]
  refine ⟨fun ⟨b, hb⟩ => ?_, fun e => ⟨d.χ ⬝ᵥ x, funext (Fin.forall_fin_two.2 ⟨(mul_comm ..).trans e.symm, mul_one _⟩)⟩⟩
  rw [← show b * z = ξ ⬝ᵥ x from congrFun hb 0, ← show b * 1 = d.χ ⬝ᵥ x from congrFun hb 1, mul_one, smul_eq_mul,
    mul_comm]

namespace Valid

variable {d} {S : NLat (EN k) ι} (h : d.Valid S.toHermitianLattice) {ξ : ι → EN k} {y' y y'' : ℚ}
  (h' : ∀ v, supFun (S.P v) (atPlace v (d.circ ξ)) ≤ y') (hχ : ∀ v, supFun (S.P v) (atPlace v d.χ) ≤ y)
  (h'' : d.r * y' ^ 2 + y ^ 2 / d.r ≤ y'')

include h h' hχ h'' in
/-- Proof of Proposition 22.8 (b): `𝔤_ξ ∘ f ≤ Υ'' T` on `Y`. -/
private theorem sqAt_le {Y : Submodule (ON k) (ι → EN k)} (hr : S.SpannedByReal Y) (v : Place (EN k)) (x) (hx : x ∈ Y) :
    (h.plane ξ).metric.squaredNormAt v (d.f ξ *ᵥ x) ≤ y'' * S.metric.squaredNormAt v x := by
  have r_pos : (0 : ℝ) < d.r := Rat.cast_pos.2 h.r_pos
  rw [(plane_over _ _).squaredNormAt_eq, S.over.squaredNormAt_eq, ← Pair.g, ← form_pull, ← pull, pull_g, map_form,
    map_form]
  refine hr.le (fun p hp => le_trans ?_ (Rat.cast_le.2 h'')) (atPlace_mem_spanAt (Submodule.subset_span hx) v)
  rw [Matrix.map_add _ (map_add v), map_ratCast_smul, map_ratCast_smul, map_sqf, map_sqf, map_add, Pi.add_apply,
    hermitianProduct_smul, hermitianProduct_smul, hermitianProduct_vecMulVec, hermitianProduct_vecMulVec]
  push_cast
  rw [one_div, inv_mul_eq_div]
  gcongr
  exacts [(le_supFun (S.compact v) _ hp).trans (h' v), (le_supFun (S.compact v) _ hp).trans (hχ v)]

/-- PAPER. Proposition 22.8 (a). -/
theorem pullback_form (h : d.Valid S.toHermitianLattice) (hy' : 0 < y') (hy : 0 < y)
    (h' : ∀ v, supFun (S.P v) (atPlace v (d.circ ξ)) ≤ y') (hχ : ∀ v, supFun (S.P v) (atPlace v d.χ) ≤ y)
    (h'' : d.r * y' ^ 2 + y ^ 2 / d.r ≤ y'') {G F : Matrix ι ι (EN k)} {s a : ℚ}
    (hG : S.TraceCond (fun v => d.K.map v) G s) (ha : 1 ≤ a) (hF : S.HasIntegralValues F) (_hs : F.IsSymm)
    (lo : TotLe (((1 / d.kk ^ 2 : ℚ) : EN k) • sqf d.χ) F) (hi : TotLe F ((a : EN k) • d.pull ξ (d.g ξ))) :
    S.IsMajorized (d.pullback (d.circ ξ) F G s a y'') := by
  have a_pos := one_pos.trans_le ha
  have r_pos := h.r_pos
  have sq_le {c z : ℚ} (hc : 0 < c) {w : ι → EN k} (hw : ∀ v, supFun (S.P v) (atPlace v w) ≤ z) (v) :
      c * supFun (S.P v) (atPlace v w) ^ 2 ≤ (c * z ^ 2 : ℚ) := by
    push_cast
    gcongr
    exact hw v
  have K_le : TotLe d.K (d.q + F) := (TotLe.refl _).add lo
  have le_sum (v : Place (EN k)) : (d.q + F).map v ≤ d.K.map v +
      (∑ i, ((![a * d.r, a / d.r] i : ℚ) : EN k) • sqf (![d.circ ξ, d.χ] i)).map v := by
    rw [Matrix.map_add _ (map_add v)]
    refine add_le_add (d.q_le_K v) ((hi v).trans_eq ?_)
    rw [pull_g, smul_add, smul_smul, smul_smul]
    simp [div_eq_mul_inv]
  have trace := hG.sum (K := fun v => (d.q + F).map v) (fun v => (h.K_pos v).posSemidef) (Finset.univ : Finset (Fin 2))
    (y := ![d.circ ξ, d.χ]) (c := ![a * d.r, a / d.r]) (s := ![a * d.r * y' ^ 2, a / d.r * y ^ 2])
    (fun i _ => by fin_cases i <;> (dsimp; positivity)) (fun i _ => by fin_cases i <;> (dsimp; positivity))
    (fun i _ => by fin_cases i; exacts [sq_le (mul_pos a_pos r_pos) h', sq_le (div_pos a_pos r_pos) hχ]) le_sum
  refine ⟨?_, HermitianLattice.isIntegralForm_iff.2 ⟨K_le.totPos h.K_pos, fun x hx z hz => ?_⟩⟩
  · simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, cons_val_zero, cons_val_one, Nat.cast_ofNat,
      two_add_one_eq_three] at trace
    have := trace.mono (fun _ => le_rfl) (s' := 3 * s + 3 * a * y'') (by linear_combination 3 * a * h'')
    simpa [pullback, smul_smul, add_assoc, mul_assoc, mul_div_assoc] using this
  · rw [pullback, add_mulVec, dotProduct_add]
    exact (h.q_val x hx z hz).add (hF x hx z hz)

/-- PAPER. Proposition 22.8 (b). -/
theorem pullback_line (h : d.Valid S.toHermitianLattice) (hξ : ξ ∈ dualModule S.carrierModule) (hy' : 0 < y')
    (hy : 0 < y) (h' : ∀ v, supFun (S.P v) (atPlace v (d.circ ξ)) ≤ y') (hχ : ∀ v, supFun (S.P v) (atPlace v d.χ) ≤ y)
    (h'' : d.r * y' ^ 2 + y ^ 2 / d.r ≤ y'') {Y : S.Saturated} (hY : moduleRank Y.1 = 1) (hr : S.SpannedByReal Y.1)
    {ℓ : (h.plane ξ).Saturated} (hℓ : moduleRank ℓ.1 = 1) (hn : ¬imageUnder (d.f ξ) Y.1 ≤ ℓ.1) :
    S.metric.degree Y.1 + (h.plane ξ).metric.degree ℓ.1 ≤ Real.log y'' / 2 := by
  have bound_pos : (0 : ℝ) < y'' := mod_cast lt_of_lt_of_le (by have := h.r_pos; positivity) h''
  have map_le : imageUnder (d.f ξ) Y.1 ≤ (h.plane ξ).carrierModule := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.f_mem hξ (Y.2.le hx) _
  have inj := eq_zero_of_not_le hY hn
  have contraction :=
    S.metric.deg_le_deg_imageUnder (HermitianLattice.fg_of_le _ Y.2.le) inj (h.plane ξ).metric (u := fun _ => y'')
    (fun _ => bound_pos) (h.sqAt_le h' hχ h'' hr)
  rw [hY, mean_const, Nat.cast_one, one_mul] at contraction
  let ℓY := (h.plane ξ).saturationOf (imageUnder (d.f ξ) Y.1)
  have line : moduleRank ℓY.1 = 1 := by rw [HermitianLattice.rk_satOf _ map_le, rk_imageUnder inj, hY]
  have deg_le : S.metric.degree Y.1 - Real.log y'' / 2 ≤ (h.plane ξ).metric.degree ℓY.1 :=
    (sub_le_iff_le_add.2 contraction).trans (HermitianLattice.deg_le_satOf _ map_le)
  have add_le : (h.plane ξ).metric.degree ℓY.1 + (h.plane ξ).metric.degree ℓ.1 ≤ 0 :=
    deg_add_deg_le line hℓ fun e => hn ((le_satOf map_le).trans e)
  linarith

end Valid

end Pair

end QL.Descent

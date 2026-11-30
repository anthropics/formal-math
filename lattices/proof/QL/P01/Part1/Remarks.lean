/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Sampler.Dual
import QL.P01.Part1.Numbers
public import QL.P01.Decoder.Lattices
import QL.Num.Logs.Basic
public import QL.P01.Sampler.Gather
public import QLStatement.P01.Data.Scaling
import QL.P01.Pair.Integral
import QL.Lattice.Euclid.Sub.Primitive

/-! # Definition 1.3, condition (Width), Remark 1.6 and the outline of Section 1.2, in coordinates

`Λ = ℤ^ι` with the Gram matrix `G`, as in `QL/P01/Pair/Integral` and `QL/P01/Sampler/Width`. -/

public section

namespace QL.Part1

open Matrix Real Filter Topology Asymptotics QL.Sampler QL.Decoder

variable {ι : Type} [Fintype ι]

/-! ## Discrete Gaussians -/

section Gauss

variable [DecidableEq ι] {G Sg : Matrix ι ι ℝ} {s ε : ℝ}

/-- PAPER. Definition 1.3: the set `sharp` on which the discrete Gaussians live is the dual lattice `Λ♯ ⊆ Λ_ℚ ⊆ Λ_ℝ`. -/
theorem mem_sharp_iff {G : Matrix ι ι ℤ} (hG : Matrix.PosDef G) {y : ι → ℝ} :
    y ∈ sharp (realM G) ↔ ∃ y' ∈ Pair.dualLat G, y = fun i => (y' i : ℝ) := by
  have unit : IsUnit (realM G).det := (posDef_realM hG).isUnit_det
  have cast_inv (n : ι → ℤ) : (fun i => (((ratM G)⁻¹ *ᵥ ratV n) i : ℝ)) = (realM G)⁻¹ *ᵥ fun i => (n i : ℝ) := by
    rw [show realM G = (ratM G).map (Rat.castHom ℝ) from (map_intCast_map ..).symm, inv_map_ringHom]
    ext i
    simp [mulVec, dotProduct]
  simp only [Pair.mem_dualLat hG, ← exists_and_right, exists_comm (α := ι → ℚ), exists_eq_left, cast_inv]
  refine exists_congr fun n => ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [← hn, inv_mulVec_cancel _ unit]
  · rw [hn, mulVec_inv_cancel _ unit]

/-- PAPER. Definition 1.3: `D_{Λ♯,√Σ,c}` has the probabilities proportional to `exp(-π b(y - c, Σ⁻¹ (y - c)))`, and for
`Σ = s²` it is the discrete Gaussian of width `s`. -/
theorem sharpLaw_spec (hG : G.PosDef) (c : ι → ℝ) :
    (∀ Sg, (G * Sg).PosDef → ∃ Z, 0 < Z ∧ ∀ y : sharp G,
      (sharpLaw G Sg c).real y = exp (-π * G.bilin (y.1 - c) (Sg⁻¹ *ᵥ (y.1 - c))) / Z) ∧
    ∀ s : ℝ, 0 < s → sharpLaw G (s ^ 2 • 1) c = widthLaw G s c := by
  refine ⟨fun Sg hS => ?_, fun s hs => ?_⟩
  · exact ⟨_, gaussianSum_pos (summable_sharp hG hS c), gaussianLaw_real (summable_sharp hG hS c)⟩
  · rw [sharpLaw, widthLaw, Matrix.inv_smul_of_ne (by positivity), inv_one]
    simp only [smul_mulVec, one_mulVec, map_smul, bilin_self, smul_eq_mul, div_eq_inv_mul]

/-! ## Condition (Width) -/

/-- PAPER. (Width) in Theorem 1.4 (c): `Σ⁻¹` has a largest eigenvalue, the number `‖Σ⁻¹‖` in `WidthCond`. -/
theorem isGreatest_spectrum [Nonempty ι] (hG : G.PosDef) (hS : (G * Sg).PosDef) :
    IsGreatest (spectrum ℝ Sg⁻¹) (sSup (spectrum ℝ Sg⁻¹)) := by
  obtain ⟨_, _, d⟩ := exists_simDiag hS hG.isHermitian
  rw [← inv_mul_mul (Sg := Sg) hG, d.spectrum_inv_mul]
  exact (Set.range_nonempty _).isGreatest_csSup (Set.finite_range _)

/-- PAPER. Remark 1.6 (b): condition (Width) for `Σ = s²`. -/
theorem width_scalar_iff [Nonempty ι] (hs : 0 < s) :
    WidthCond (s ^ 2 • (1 : Matrix ι ι ℝ)) ε ↔ leastWidth (Fintype.card ι) ε ≤ s :=
  scalar_le_iff hs (by positivity)

/-- Bounds of this form are `(1/w + o(1)) √m` if `log(1/ε) = o(m)`. -/
theorem tendsto_width_div_sqrt {ε : ℕ → ℝ} (h0 : ∀ m, 0 < ε m)
    (h : (fun m => log (1 / ε m)) =o[atTop] fun m => (m : ℝ)) (a : ℝ) {b : ℝ} (hb : 0 < b) (w : ℝ) :
    Tendsto (fun m : ℕ => (√m + √(a * log (b / ε m))) / w / √m) atTop (𝓝 w⁻¹) := by
  have small : Tendsto (fun m : ℕ => log b / m + log (1 / ε m) / m) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (log b)).add h.tendsto_div_nhds_zero
  have limit : Tendsto (fun m : ℕ => (1 + √(a * (log b / m + log (1 / ε m) / m))) / w) atTop (𝓝 w⁻¹) := by
    simpa only [add_zero, mul_zero, sqrt_zero, one_div w] using ((small.const_mul a).sqrt.const_add 1).div_const w
  refine limit.congr' ((eventually_gt_atTop 0).mono fun m hm => ?_)
  have m_pos : (0 : ℝ) < m := by positivity
  have log_eq : log b + log (1 / ε m) = log (b / ε m) := by
    rw [← log_mul hb.ne' (one_div_pos.2 (h0 m)).ne', mul_one_div]
  simp only
  rw [← add_div, log_eq, ← mul_div_assoc, sqrt_div' _ m_pos.le, div_right_comm _ w, add_div √m,
    div_self (sqrt_pos.2 m_pos).ne']

/-- PAPER. Remark 1.6 (b): this bound is `((2π)^(-1/2) + o(1)) √m` if `log(1/ε) = o(m)`. -/
theorem tendsto_leastWidth {ε : ℕ → ℝ} (h0 : ∀ m, 0 < ε m) (h : (fun m => log (1 / ε m)) =o[atTop] fun m => (m : ℝ)) :
    Tendsto (fun m => leastWidth m (ε m) / √m) atTop (𝓝 (√(2 * π))⁻¹) :=
  tendsto_width_div_sqrt h0 h 4 (by norm_num) _

/-- PAPER. Remark 1.6 (c): every width that (Width) allows is at least `(log(2m + 4)/π)^(1/2)`. -/
theorem sqrt_log_le_leastWidth (m : ℕ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : √(log (2 * m + 4) / π) ≤ leastWidth m ε := by
  have log_eps : log 16 ≤ log (8 / ε) := by logs
  have tangent := log_le_log_add (x := 2 * m + 4) (by positivity) four_pos
  calc √(log (2 * m + 4) / π) ≤ √(√m ^ 2 + √(4 * log (8 / ε)) ^ 2) / √(2 * π) := by logs
    _ ≤ leastWidth m ε := by
      unfold leastWidth
      gcongr
      exact sqrt_le_iff.2 ⟨by positivity, pow_add_pow_le (sqrt_nonneg _) (sqrt_nonneg _) two_ne_zero⟩

/-- PAPER. Remark 1.6 (c), the sampler for `a b` in terms of `b`: multiplication by `a` maps the dual with respect to
`a b` onto `Λ♯`, and the discrete Gaussian for `Σ`, `c` to that for `a Σ`, `a c`; for `a Σ = s²` condition (Width) for
`a b` asks for a width that is larger by the factor `√a`. -/
theorem scale_gaussian [Nonempty ι] (hG : G.PosDef) {a : ℕ} (ha : 0 < a) :
    (∃ e : sharp ((a : ℝ) • G) ≃ sharp G, (∀ y, (e y).1 = (a : ℝ) • y.1) ∧ ∀ Sg c, (G * Sg).PosDef →
      (sharpLaw ((a : ℝ) • G) Sg c).map e = sharpLaw G ((a : ℝ) • Sg) ((a : ℝ) • c)) ∧
    ∀ s ε : ℝ, 0 < s →
      (WidthCond ((s ^ 2 / a) • (1 : Matrix ι ι ℝ)) ε ↔ √a * leastWidth (Fintype.card ι) ε ≤ s) := by
  have a_pos : (0 : ℝ) < a := by positivity
  refine ⟨⟨(shrink a_pos.ne').symm, fun _ => rfl, fun Sg c hS => map_shrink_symm hG hS a_pos c⟩,
    fun s ε hs => ?_⟩
  have square : s ^ 2 / a = (s / √a) ^ 2 := by rw [div_pow, sq_sqrt a_pos.le]
  rw [square, width_scalar_iff (by positivity), le_div_iff₀' (by positivity)]

end Gauss

/-! ## Multiples of a form -/

section Scale

variable {G : Matrix ι ι ℤ}

/-- PAPER. Remark 1.6 (c): the form `a b` is integral, the dual with respect to it is `Λ♯/a`, and a full-rank set of
norm at most `12 m` in it is, multiplied by `a` (the same integers represent it), a full-rank set of norm at most
`12 m √a` in `Λ♯`. -/
theorem scale_dual [DecidableEq ι] (hG : Matrix.PosDef G) {a : ℕ} (ha : 0 < a) :
    Matrix.PosDef ((a : ℤ) • G) ∧ (∀ y, y ∈ Pair.dualLat ((a : ℤ) • G) ↔ (a : ℚ) • y ∈ Pair.dualLat G) ∧
    (∀ n : ι → ℤ, (a : ℚ) • (ratM ((a : ℤ) • G))⁻¹ *ᵥ ratV n = (ratM G)⁻¹ *ᵥ ratV n) ∧
    ∀ X, IsShortDual ((a : ℤ) • G) X ((12 * Fintype.card ι) ^ 2) ↔
      X.det ≠ 0 ∧ ∀ i, √(dualSq G (X i)) ≤ 12 * Fintype.card ι * √a := by
  have a_pos : (0 : ℚ) < a := by positivity
  refine ⟨isForm_smul hG ha, fun y => ?_, fun n => ?_, fun X => ?_⟩
  · simp only [Pair.mem_sharp_std, map_smul_ringHom, bilin_apply, smul_mulVec, dotProduct_smul, smul_dotProduct,
      map_natCast]
  · rw [ratM, map_smul_ringHom, map_natCast, Matrix.inv_smul_of_ne a_pos.ne', smul_mulVec, smul_inv_smul₀ a_pos.ne']
  · have short_iff (y) :
        dualSq ((a : ℤ) • G) y ≤ (12 * Fintype.card ι) ^ 2 ↔ √(dualSq G y) ≤ 12 * Fintype.card ι * √a := by
      rw [dualSq_smul ha, div_le_iff₀ a_pos, sqrt_le_left (by positivity), mul_pow _ √a, sq_sqrt a.cast_nonneg]
      norm_cast
    exact ⟨fun h => ⟨h.det_ne, fun i => (short_iff _).1 (h.short i)⟩, fun h => ⟨h.1, fun i => (short_iff _).2 (h.2 i)⟩⟩

/-- PAPER. Remark 1.6 (c): the decoder for `a b` has, in terms of `b`, the radius `1/(2 √a)`. -/
theorem scale_radius {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {a : ℕ} (ha : 0 < a) (t z : Fin m → ℚ) :
    IsError ((a : ℤ) • G) t z ↔ (∃ y : Fin m → ℤ, z = t + ratV y) ∧ √(quad (ratM G) z : ℚ) < 1 / (2 * √a) := by
  refine and_congr_right' ?_
  rw [ratM, map_smul_ringHom, map_natCast, map_smul, Pi.smul_apply, smul_eq_mul, sqrt_lt' (by positivity),
    ← Rat.cast_lt (K := ℝ)]
  constructor <;> intro <;> logs

private theorem IsPrimitiveForm.eq_one {n : ℕ} (h : IsPrimitiveForm G) (dvd : ∀ i j, (n : ℤ) ∣ G i j) : n = 1 := by
  have dvd_one : (n : ℤ) ∣ 1 := h ▸ Finset.dvd_gcd fun p _ => dvd p.1 p.2
  exact Nat.dvd_one.1 (by exact_mod_cast dvd_one)

/-- The numbers `t` for which `t S` has integer entries form a cyclic group. -/
private theorem exists_generator [Nonempty ι] {S : Matrix ι ι ℚ} (hS : S.PosDef) :
    ∃ t₀ : ℚ, 0 < t₀ ∧ ∀ t, (∃ G, ratM G = t • S) ↔ ∃ a : ℤ, a * t₀ = t := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have diag_pos : 0 < S i i := hS.diag_pos
  let I : AddSubgroup ℚ := (Int.castAddHom ℚ).mapMatrix.range.comap ((smulAddHom ℚ _).flip S)
  have le : I ≤ .zmultiples (S i i)⁻¹ := fun t ⟨G, hG⟩ =>
    ⟨G i i, by simpa [mul_inv_eq_iff_eq_mul₀ diag_pos.ne'] using congrFun₂ hG i i⟩
  obtain ⟨n, hn⟩ := (AddSubgroup.le_zmultiples_iff ..).1 le
  have den_mem : (S.den : ℚ) ∈ I := ⟨S.num, (inv_smul_eq_iff₀ (mod_cast S.den_ne_zero)).1 S.inv_denom_smul_num⟩
  refine ⟨n • (S i i)⁻¹, lt_of_le_of_ne (by positivity) fun zero => ?_, fun t => ?_⟩
  · simp [hn, ← zero, S.den_ne_zero] at den_mem
  · simpa only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] using! SetLike.ext_iff.1 hn t

/-- PAPER. Remark 1.6 (c): among the integral forms that are multiples of a given form `S` there is exactly one
primitive form `b₀`, and the others are the `a b₀` with an integer `a > 1`; so `b₀` has the best bounds. -/
theorem exists_primitive [Nonempty ι] {S : Matrix ι ι ℚ} (hS : S.PosDef) :
    ∃ G₀, Matrix.PosDef G₀ ∧ IsPrimitiveForm G₀ ∧ (∃ t : ℚ, 0 < t ∧ ratM G₀ = t • S) ∧
      ∀ G (t : ℚ), 0 < t → ratM G = t • S → ∃ a : ℕ, 1 ≤ a ∧ G = (a : ℤ) • G₀ ∧ (IsPrimitiveForm G ↔ a = 1) ∧
        (12 * Fintype.card ι : ℝ) ≤ 12 * Fintype.card ι * √a ∧ 1 / (2 * √a) ≤ (1 / 2 : ℝ) ∧ 1 ≤ √a := by
  classical
  obtain ⟨t₀, pos, generates⟩ := exists_generator hS
  obtain ⟨G₀, e₀⟩ := (generates t₀).2 ⟨1, by simp⟩
  have form : Matrix.PosDef G₀ := .of_map (f := Int.castRingHom ℚ) Int.cast_strictMono (e₀ ▸ hS.smul pos :)
  have prim : IsPrimitiveForm G₀ := by
    set g := Finset.univ.gcd fun p : ι × ι => G₀ p.1 p.2
    choose G₁ hG₁ using fun i j => (Finset.gcd_dvd (Finset.mem_univ (i, j)) : g ∣ G₀ i j)
    have multiple : t₀ • S = (g : ℚ) • ratM (of G₁) :=
      e₀.symm.trans ((congrArg ratM (Matrix.ext hG₁)).trans (map_smul_ringHom ..))
    have g_ne : (g : ℚ) ≠ 0 := left_ne_zero_of_smul (multiple ▸ (hS.smul pos).isUnit.ne_zero)
    obtain ⟨a, ha⟩ := (generates (t₀ / g)).1 ⟨of G₁, by rw [div_eq_inv_mul, mul_smul, multiple, inv_smul_smul₀ g_ne]⟩
    have unit : g * a = 1 := by
      field_simp at ha
      exact_mod_cast (mul_comm ..).trans ha
    exact Finset.normalize_gcd.symm.trans (normalize_eq_one.2 (.of_mul_eq_one _ unit))
  refine ⟨G₀, form, prim, ⟨t₀, pos, e₀⟩, fun G t ht hG => ?_⟩
  obtain ⟨a, rfl⟩ := (generates t).1 ⟨G, hG⟩
  have a_pos : 0 < a := Int.cast_pos.1 (pos_of_mul_pos_left ht pos.le)
  lift a to ℕ using a_pos.le
  obtain rfl : G = (a : ℤ) • G₀ :=
    Matrix.map_injective (Int.castRingHom ℚ).injective_int
      (hG.trans ((mul_smul ..).trans ((congrArg _ e₀.symm).trans (map_smul_ringHom (Int.castRingHom ℚ) ..).symm)))
  have one_le : 1 ≤ √a := one_le_sqrt.2 (mod_cast a_pos)
  refine ⟨a, mod_cast a_pos, rfl, ⟨fun h => h.eq_one fun _ _ => dvd_mul_right .., ?_⟩, by logs, by logs, one_le⟩
  rintro rfl
  simpa

end Scale

/-! ## The text after Theorem 1.4 and the outline of the proof -/

section Outline

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}

/-- PAPER. After Theorem 1.4: the algorithm of part (a) calls the sampler only for multiples `a b` of `b` and for
full-rank sets of norm at most `12 m` with respect to `a b`. That it starts from the dual basis and that the set is the
one already known stands in its text (`dualBy`, `roundBy`); the sampler applies the decoder to the same form and set
(`Draw.decoding`). -/
theorem asks_prepare_multiple (hm : 1 ≤ m) : Alg.Asks ⊤ (prepare G) fun q => ∃ (a : ℕ) (X : Matrix (Fin m) (Fin m) ℤ),
    0 < a ∧ IsShortDual ((a : ℤ) • G) X ((12 * m) ^ 2) ∧
      q = formDraw ((a : ℤ) • G) X (ratM ((a : ℤ) • G)) (widthSq m) := by
  have : NeZero m := ⟨by omega⟩
  intro q hq
  obtain ⟨X, h1, h2, -, rfl⟩ := prepare_spec.asks hm q hq
  exact ⟨_, X, factor_pos (by simpa), by simpa using isShortDual_factor h1 (by simpa), rfl⟩

/-- PAPER. Section 1.2, decoding of a target `t ∈ Λ♯`: for `z = t + y` of norm less than `1` the number
`ϑ = 1 - b(z, z)` lies in `(0, 1]` and is determined by `t`; the lattice `J = Λ ⊕ ℤ (t + e₀)` is integral, and `z + e₀`
has norm one; if `‖z‖ < 1/2`, then `z` is unique and `ϑ > 3/4`. -/
theorem outline_decoding (hG : Matrix.PosDef G) {t z : Fin m → ℚ} (ht : t ∈ Pair.dualLat G) {y : Fin m → ℤ}
    (hz : z = t + ratV y) (h1 : quad (ratM G) z < 1) {ϑ : ℚ} (hϑ : ϑ = 1 - quad (ratM G) z) :
    (∃ n : ℤ, quad (ratM G) z - quad (ratM G) t = n) ∧ ϑ ∈ Set.Ioc 0 1 ∧ ϑ = 1 - Int.fract (quad (ratM G) t) ∧
    (∃ p n, Glue G t ϑ p n ∧ Matrix.PosDef (border n p p G) ∧ quad (border n p p G) (vecCons 1 y) = 1) ∧
    (quad (ratM G) z < 1 / 4 → (∀ z', IsError G t z' → z' = z) ∧ 3 / 4 < ϑ) := by
  have nonneg : 0 ≤ quad (ratM G) z := hG.map_intCast.quad_nonneg z
  obtain ⟨k, hk⟩ := Pair.mem_sharp_std.1 ht y
  have diff : quad (ratM G) z - quad (ratM G) t = (2 * k + quad G y : ℤ) := by
    rw [hz, quad_add hG.map_intCast.isSymm, hk, quad_map, eq_intCast]
    push_cast
    ring
  have mem : ϑ ∈ Set.Ioc 0 1 := ⟨by linarith, by linarith⟩
  obtain ⟨p, products⟩ := (mem_dualLat_iff hG).1 ht
  obtain ⟨glue, form, units⟩ := (short_coset hG products).2 ϑ mem (1 - (2 * k + quad G y))
    (by rw [Int.cast_sub, ← diff, hϑ]; push_cast; ring)
  have fract_eq : Int.fract (quad (ratM G) t) = quad (ratM G) z :=
    Int.fract_eq_iff.2 ⟨nonneg, h1, -_, by rw [Int.cast_neg, ← diff, neg_sub]⟩
  refine ⟨⟨_, diff⟩, mem, by rw [hϑ, fract_eq], ⟨_, _, glue, form, (units.mapsTo (hz ▸ h1 :)).2⟩, fun short => ?_⟩
  exact ⟨fun z' hz' => hz'.unique hG ⟨⟨y, hz⟩, short⟩, by linarith⟩

/-- PAPER. Section 1.2: `q = O(m^(3/2))`, and the width of the samples is `O(√m)`. -/
theorem outline_orders (hm : 1 ≤ m) : (den m : ℝ) ≤ 49 * (m : ℝ) ^ (3 / 2 : ℝ) ∧ √(widthSq m) ≤ 5 * √m := by
  have width_le : widthSq m ≤ 5 ^ 2 * m := by nlinarith [two_mul_widthSq_le hm]
  rw [den_eq_ceil hm]
  exact ⟨by logs [(1 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ)], by logs⟩

/-- PAPER. Section 1.2, a round: a full-rank set `X` of norm `ℓ > 12 m`, divided by `a = ⌈ℓ²/(12 m)²⌉`, has norm at most
`12 m` with respect to `a b`; the multiple by `a` of a set of norm at most `6 m` with respect to `a b` has norm at most
`ℓ/√2`. -/
theorem outline_round (hm : 1 ≤ m) {X : Matrix (Fin m) (Fin m) ℤ} (hX : X.det ≠ 0) (h : (12 * m) ^ 2 < normSq G X)
    {a : ℕ} (ha : a = ⌈normSq G X / (12 * m) ^ 2⌉₊) : IsShortDual ((a : ℤ) • G) X ((12 * m) ^ 2) ∧
      ∀ X', IsShortDual ((a : ℤ) • G) X' ((6 * m) ^ 2) → √(normSq G X') ≤ √(normSq G X) / √2 := by
  have : NeZero m := ⟨by omega⟩
  obtain rfl : a = factor G X := by simpa [factorBy, factorOf] using ha
  refine ⟨by simpa using isShortDual_factor (even := false) hX (by simpa), fun X' h' => ?_⟩
  rw [← sqrt_div' _ zero_le_two]
  exact sqrt_le_sqrt (by exact_mod_cast normSq_next_le (even := false) (by simpa) (by simpa using h'))

/-- PAPER. Section 1.2: after polynomially many rounds the norm is at most `12 m`. Here `L i = ℓ_i²`, the first set is
the dual basis, and `k = ⌈2 lg ℓ₀⌉` as in the proof of Proposition 7.5. -/
theorem outline_rounds {m : ℕ} (hm : 1 ≤ m) (G : Matrix (Fin m) (Fin m) ℤ) (L : ℕ → ℚ) (start : L 0 = normSq G 1)
    (halves : ∀ i, (12 * m) ^ 2 < L i → L (i + 1) ≤ L i / 2) :
    let k := Nat.clog 2 ⌈normSq G 1⌉₊
    k ≤ leafCount G ∧ ∃ i ≤ k, L i ≤ (12 * m) ^ 2 := by
  intro k
  refine ⟨(Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.ceil_le.2 (mod_cast normSq_one_le_leafCount G)), ?_⟩
  by_contra! long
  have shrinks (i) (hi : i ≤ k) : L i * 2 ^ i ≤ L 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := halves i (long i (by omega))
      calc L (i + 1) * 2 ^ (i + 1) ≤ L i / 2 * 2 ^ (i + 1) := by gcongr
        _ = L i * 2 ^ i := by ring
        _ ≤ L 0 := ih (by omega)
  have first : L 0 ≤ 2 ^ k := start ▸ (Nat.le_ceil _).trans (mod_cast Nat.le_pow_clog one_lt_two _)
  have rank : (1 : ℚ) ≤ m := mod_cast hm
  have last : L k ≤ 1 := le_of_mul_le_mul_right (((shrinks k le_rfl).trans first).trans_eq (one_mul _).symm)
    (by positivity)
  nlinarith [long k le_rfl]

end Outline

end QL.Part1

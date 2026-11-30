/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
import QL.Algo.Field.Given.Place
import QL.Lattice.Hermitian.Degree.Extend
import QL.Num.Logs.Basic
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Ideal.Bits

/-! # Integral forms on ideals and short vectors (Theorem 26.3, Proposition 30.5) over the algorithms of Part 1 -/

public section

namespace QL.NumberFields

open Matrix Module FractionalIdeal NumberField

/-! ## Ideals of subfields (Proposition 30.5, Step 1) -/

section Sub

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E] [Algebra E K]
  {I : FractionalIdealOf E} {m : ℕ}

theorem IsIdealBasis.basisIn {I : FractionalIdealOf K} {b : Fin m → K} (hb : IsIdealBasis I b) : IsIdealBasisIn I b :=
  ⟨b, hb, rfl⟩

namespace IsIdealBasisIn

variable {b : Fin m → K} (hb : IsIdealBasisIn I b)
include hb

section
omit [NumberField K]

/-- A basis of an ideal of `E` stays one along an embedding over `E`. -/
theorem map {K' : Type} [Field K'] [Algebra E K'] (φ : K → K') (over : ∀ x, algebraMap E K' x = φ (algebraMap E K x)) :
    IsIdealBasisIn I fun i => φ (b i) :=
  have ⟨d, hd, e⟩ := hb
  ⟨d, hd, funext fun i => e ▸ (over (d i)).symm⟩

theorem ne : I ≠ 0 := hb.elim fun _ h => h.1.ne

theorem span (x : K) : (∃ y ∈ I, algebraMap E K y = x) ↔ ∃ z : Fin m → ℤ, x = ∑ i, z i • b i := by
  obtain ⟨d, hd, rfl⟩ := hb
  simp [hd.span, eq_comm, -zsmul_eq_mul]

/-- The basis as a basis of `E`. -/
theorem exists_eq : m = finrank ℚ E ∧ ∃ d : Fin m → E, IsIdealBasis I d ∧ b = fun i => algebraMap E K (d i) :=
  ⟨hb.elim fun _ h => h.1.card_eq, hb⟩

@[sign] theorem pos : 1 ≤ m := hb.exists_eq.1 ▸ finrank_pos

end

theorem indep : LinearIndependent ℚ b :=
  have ⟨_, hd, e⟩ := hb
  e ▸ hd.indep.map' (IsScalarTower.toAlgHom ℚ E K).toLinearMap (LinearMap.ker_eq_bot.2 (algebraMap E K).injective)

theorem mul_finrank : m * finrank E K = finrank ℚ K := hb.exists_eq.1 ▸ finrank_mul_finrank ℚ E K

theorem le : m ≤ finrank ℚ K := hb.mul_finrank ▸ Nat.le_mul_of_pos_right _ finrank_pos

/-- `subDual b` is a basis of `I^∨`. -/
theorem subDual : IsIdealBasisIn (vee I) (subDual b) := by
  obtain ⟨rfl, d, hd, rfl⟩ := hb.exists_eq
  exact ⟨_, hd.traceDual, funext (subDual_algebraMap (K := K) d)⟩

theorem spanIdeal_eq_extended : spanIdeal b = extendedHom K (𝓞 K) I := by
  refine coeToSubmodule_injective ((coe_spanIdeal b).trans (.symm ((coe_extendedHom_eq_span ..).trans ?_)))
  rw [← Submodule.span_span_of_tower ℤ (𝓞 K) (Set.range b)]
  congr 1
  ext x
  simpa [Submodule.mem_span_range_iff_exists_fun, eq_comm] using hb.span x

theorem spanIdeal_ne_zero : spanIdeal b ≠ 0 := hb.spanIdeal_eq_extended ▸ (extendedHom_eq_zero_iff K (𝓞 K)).not.2 hb.ne

/-- `Nm(𝔞 O_K) = Nm_E(𝔞)^[K:E]`. -/
theorem absNorm_spanIdeal : absNorm (spanIdeal b) = absNorm I ^ finrank E K :=
  hb.spanIdeal_eq_extended ▸ absNorm_extend I

end IsIdealBasisIn

theorem IsIdealBasis.subDual {I : FractionalIdealOf K} {b : Fin m → K} (hb : IsIdealBasis I b) :
    IsIdealBasis (vee I) (subDual b) :=
  have ⟨_, hd, e⟩ := hb.basisIn.subDual
  e ▸ hd

/-- PAPER. In Theorem 26.3 (b) and Proposition 30.6 the ideal that the texts form is `𝔪 = I^∨`, so that `𝔪^∨ = I`. -/
theorem IsIdealBasis.spanIdeal_subDual {K : Type} [Field K] [NumberField K] {m : ℕ} {I : FractionalIdealOf K}
    {b : Fin m → K} (hb : IsIdealBasis I b) :
    spanIdeal (NumberFields.subDual b) = vee I ∧ vee (spanIdeal (NumberFields.subDual b)) = I :=
  ⟨spanIdeal_eq hb.subDual, by rw [spanIdeal_eq hb.subDual, vee_vee]⟩

theorem mem_spanIdeal (b : Fin m → K) (i) : b i ∈ spanIdeal b :=
  (coe_spanIdeal b).ge (Submodule.subset_span ⟨i, rfl⟩)

variable [GaloisOverReal K] {ω : Conjugation K → K} (hω : IsOmega (embV ω))
include hω

/-- Proof of 30.5, Step 1: `b_F = (n_F/n) b_ω` satisfies `7/8 ‖x‖_F² ≤ b_F(x, x) ≤ 9/8 ‖x‖_F²` on `F_ℝ`. -/
private theorem innGram_bounds (hm : m * finrank E K = finrank ℚ K) (d : Fin m → E) (x : Fin m → ℝ) :
    7 / 8 * ‖∑ i, x i • (ι₀ (d i) : RealAlgebra E)‖ ^ 2 ≤ quad ((innGram ω fun i => algebraMap E K (d i)).map (↑)) x ∧
      quad ((innGram ω fun i => algebraMap E K (d i)).map (↑)) x ≤
        9 / 8 * ‖∑ i, x i • (ι₀ (d i) : RealAlgebra E)‖ ^ 2 := by
  have hn : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  set y : RealAlgebra K := ∑ i, x i • ι₀ (algebraMap E K (d i))
  obtain ⟨lower, upper⟩ := hω.bounds y
  have norm : ‖y‖ ^ 2 = finrank E K * ‖∑ i, x i • (ι₀ (d i) : RealAlgebra E)‖ ^ 2 := by
    simp [y, ← RealAlgebra.norm_sq_map]
  have gram : (innGram ω fun i => algebraMap E K (d i)).map (↑) =
      (m / finrank ℚ K : ℝ) • gramOn (form (embV ω)) fun i => ι₀ (algebraMap E K (d i)) := by
    ext i j
    simp [innGram]
  have ratio (c a : ℝ) : m / finrank ℚ K * (c * (finrank E K * a)) = c * a := by
    rw [div_mul_eq_mul_div, div_eq_iff hn.ne', ← hm]
    push_cast
    ring
  rw [norm] at lower upper
  rw [gram, map_smul, Pi.smul_apply, smul_eq_mul, quad_gramOn, ← ratio (7 / 8), ← ratio (9 / 8)]
  exact ⟨by gcongr, by gcongr⟩

/-- The analogue of (29.2) for `E`: the integers that represent `y'` are the coordinates of `y = ι(y')`. As in the proof
of 29.10, the linear form `x ↦ Tr(y x)` takes the value `‖y‖²` at `ȳ ∈ F_ℝ`, and its squared norm for `b_F` is `b_F(y',
y')`. -/
private theorem IsIdealBasisIn.cnorm_sq_le {b : Fin m → K} (hb : IsIdealBasisIn I b) {y : E} {Y : Fin m → ℤ}
    (hy : algebraMap E K y = ∑ j, Y j • b j) :
    canonicalNorm y ^ 2 ≤ 9 / 8 * (quad (innGram ω (NumberFields.subDual b))⁻¹ (ratV Y) : ℚ) := by
  have hm : m * finrank E K = finrank ℚ K := hb.mul_finrank
  have hH : (matR (innGram ω (NumberFields.subDual b))).PosDef :=
    Matrix.posDef_map_ratCast_iff.2 (hω.posDef_innGram hb.subDual.indep)
  obtain ⟨rfl, d, hd, rfl⟩ := hb.exists_eq
  obtain rfl : y = ∑ j, Y j • d j := (algebraMap E K).injective (by simp [hy])
  set y := ∑ j, Y j • d j
  obtain ⟨x, hx⟩ := exists_eq_sum_real (linearIndependent_traceDualBasis hd.indep) (star (ι₀ y))
  set H := matR (innGram ω (NumberFields.subDual fun i => algebraMap E K (d i))) with H_eq
  set Y' : Fin (finrank ℚ E) → ℝ := fun i => Y i with Y_eq
  have value : Y' ⬝ᵥ x = canonicalNorm y ^ 2 := by
    have trace (i) : Algebra.trace ℚ E (y * NumberFields.traceDualBasis d i) = Y i := by
      simpa [y, Int.cast_smul_eq_zsmul] using
        (coordsIn_apply ..).symm.trans (congrFun (coordsIn_sum hd.indep fun j => Y j) i)
    rw [← norm_emb, ← real_inner_self_eq_norm_sq, inner_eq_realTrace, ← hx]
    simp [Y', Finset.mul_sum, dotProduct, ← map_mul, trace, mul_comm (x _), -map_sum, map_sum realTrace]
  have upper : quad H x ≤ 9 / 8 * canonicalNorm y ^ 2 := by
    rw [H_eq, funext (subDual_algebraMap d), ← norm_emb, ← norm_star, ← hx]
    exact (innGram_bounds hω hm (NumberFields.traceDualBasis d) x).2
  have nonneg : 0 ≤ quad H⁻¹ Y' := Matrix.PosSemidef.quad_nonneg hH.inv.posSemidef Y'
  have schwarz : canonicalNorm y ^ 2 * canonicalNorm y ^ 2 ≤ 9 / 8 * quad H⁻¹ Y' * canonicalNorm y ^ 2 :=
    calc canonicalNorm y ^ 2 * canonicalNorm y ^ 2 = (Y' ⬝ᵥ x) ^ 2 := by rw [value, ← sq]
      _ ≤ quad H⁻¹ Y' * quad H x := dotProduct_sq_le hH Y' x
      _ ≤ quad H⁻¹ Y' * (9 / 8 * canonicalNorm y ^ 2) := by gcongr
      _ = _ := by ring
  have cast : quad H⁻¹ Y' = (quad (innGram ω (NumberFields.subDual fun i => algebraMap E K (d i)))⁻¹ (ratV Y) : ℚ) := by
    rw [H_eq, inv_map_ringHom]
    exact quad_map (Rat.castHom ℝ) _ (ratV Y)
  rw [← cast]
  rcases (sq_nonneg (canonicalNorm y)).eq_or_lt with zero | pos
  · rw [← zero]
    positivity
  · exact le_of_mul_le_mul_right schwarz pos

/-- Proof of 30.5, Step 2: the vector `y'` that the integers `Y_i = b_F(y', e_i)` represent, and `y = ι_F(y')`, that is,
`Tr_(F/ℚ)(y x) = b_F(y', x)` for all `x`; `‖ι_F(y')‖_F² ≤ 9/8 b_F(y', y')`. -/
theorem IsIdealBasisIn.exists_iotaF {b : Fin m → K} (hb : IsIdealBasisIn I b) {y : E} {Y : Fin m → ℤ}
    (hy : algebraMap E K y = ∑ j, Y j • b j) :
    let bF (x x' : K) : ℚ := m / finrank ℚ K * traceForm ω x x'
    ∃ y' : E, (∀ i, bF (algebraMap E K y') (NumberFields.subDual b i) = Y i) ∧
      (∀ x, Algebra.trace ℚ E (y * x) = bF (algebraMap E K y') (algebraMap E K x)) ∧
      bF (algebraMap E K y') (algebraMap E K y') = quad (innGram ω (NumberFields.subDual b))⁻¹ (ratV Y) ∧
      canonicalNorm y ^ 2 ≤ 9 / 8 * bF (algebraMap E K y') (algebraMap E K y') := by
  intro bF
  have norm_le := hb.cnorm_sq_le hω hy
  have hH := hω.posDef_innGram hb.subDual.indep
  obtain ⟨rfl, d, hd, rfl⟩ := hb.exists_eq
  obtain rfl : y = ∑ j, Y j • d j := (algebraMap E K).injective (by simp [hy])
  set H := innGram ω (NumberFields.subDual fun i => algebraMap E K (d i)) with H_eq
  set y' : E := ∑ i, (H⁻¹ *ᵥ ratV Y) i • NumberFields.traceDualBasis d i with y'_eq
  have linear (z : Fin _ → ℚ) (x) : bF x (algebraMap E K (∑ i, z i • NumberFields.traceDualBasis d i)) =
      ∑ i, z i * bF x (algebraMap E K (NumberFields.traceDualBasis d i)) := by
    simp only [bF, ← traceLin_apply, map_sum, map_rat_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have products (j) : bF (algebraMap E K y') (algebraMap E K (NumberFields.traceDualBasis d j)) = Y j := by
    have solved : (H *ᵥ H⁻¹ *ᵥ ratV Y) j = Y j := congrFun (mulVec_inv_cancel _ hH.isUnit_det _) j
    rw [← solved, show bF _ _ = bF (algebraMap E K (NumberFields.traceDualBasis d j)) (algebraMap E K y') by
      simp only [bF, traceForm_comm hω.inV (algebraMap E K y')], y'_eq, linear]
    simp [mulVec, dotProduct, H_eq, innGram, subDual_algebraMap, bF, mul_comm]
  have inner : bF (algebraMap E K y') (algebraMap E K y') = quad H⁻¹ (ratV Y) := by
    conv_lhs => rw [y'_eq, linear, ← y'_eq]
    simp [products, quad_apply, dotProduct, mul_comm, ratV]
  refine ⟨y', fun i => subDual_algebraMap (K := K) d i ▸ products i, fun x => ?_, inner, inner ▸ norm_le⟩
  have trace (i) : Algebra.trace ℚ E ((∑ j, Y j • d j) * NumberFields.traceDualBasis d i) = Y i := by
    simpa [Int.cast_smul_eq_zsmul] using
      (coordsIn_apply ..).symm.trans (congrFun (coordsIn_sum hd.indep fun j => Y j) i)
  rw [← sum_coordsIn (linearIndependent_traceDualBasis hd.indep) x, linear]
  simp only [products, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, trace, smul_eq_mul]

/-- Proof of Theorem 26.3(b): the vector `y'` of the dual lattice of `𝔪 = I^∨` with respect to `b_ω` that the integers
`Y_i` represent, and `y = ι_K(y') ∈ 𝔪^∨ = I`. -/
theorem IsIdealBasis.exists_iotaK {I : FractionalIdealOf K} {b : Fin (finrank ℚ K) → K} (hb : IsIdealBasis I b)
    (Y : Fin (finrank ℚ K) → ℤ) :
    ∃ y' ∈ dualForm (embV ω) (vee I), (∀ i, form (embV ω) y' (ι₀ (NumberFields.subDual b i)) = Y i) ∧
      form (embV ω) y' y' = (quad (innGram ω (NumberFields.subDual b))⁻¹ (ratV Y) : ℚ) ∧
      ∑ j, Y j • b j ∈ I ∧ ι₀ (∑ j, Y j • b j) = iotaK (embV ω) y' := by
  have hH := hω.posDef_innGram hb.subDual.indep
  have hn : (finrank ℚ K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  set H := innGram ω (NumberFields.subDual b)
  set y' : RealAlgebra K := ∑ i, ((H⁻¹ *ᵥ ratV Y) i : ℝ) • ι₀ (NumberFields.subDual b i)
  have products (j) : form (embV ω) y' (ι₀ (NumberFields.subDual b j)) = Y j := by
    have e : (H *ᵥ H⁻¹ *ᵥ ratV Y) j = Y j := congrFun (mulVec_inv_cancel _ hH.isUnit_det _) j
    rw [← Rat.cast_intCast, ← e, mulVec, dotProduct, Rat.cast_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, form_embV, ← hH.1.apply, star_trivial]
    simp [H, innGram, hn, mul_comm]
  have dual : y' ∈ dualForm (embV ω) (vee I) := fun x hx => by
    obtain ⟨z, rfl⟩ := (hb.subDual.span x).1 hx
    refine ⟨z ⬝ᵥ Y, ?_⟩
    simp only [map_sum, map_zsmul, products]
    simp [dotProduct]
  obtain ⟨y, hy, e⟩ := mem_lat.1 ((hω.maps.2.1 _ hb.subDual.ne).le ⟨y', dual, rfl⟩)
  obtain rfl : y = ∑ j, Y j • b j := by
    rw [← sum_coordsIn hb.indep y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have trace := (trR_iotaK hω.inV ..).trans (products i)
    rw [← e, ← map_mul, realTrace_emb] at trace
    rw [← Int.cast_smul_eq_zsmul ℚ, ← (mod_cast trace : Algebra.trace ℚ K _ = (Y i : ℚ))]
    rw [coordsIn_apply, subDual_eq_dualFam]
  refine ⟨y', dual, products, ?_, vee_vee (I := I) ▸ hy, e⟩
  change form _ y' (∑ i, _) = _
  simp only [map_sum, map_smul, products]
  simp [quad_apply, dotProduct, mul_comm, ratV]

end Sub

/-! ## The algorithms -/

open Alg Sampler
open scoped ENNReal

/-- The constant `C` of Theorem 26.3 and Propositions 30.5, 30.6. -/
@[expose] def idealC (C₂ : ℕ) : ℕ := 2 ^ 20 * C₂ ^ 2

/-- A bound for the expected numbers of executions of the algorithms of Part 1 and of rounds of loops, if a run of the
LLL algorithm has at most `ρ` rounds. -/
@[expose] def idealCount (n k ρ : ℕ) : ℕ := 2 ^ 8 * n ^ 3 * (ρ + 1) * k ^ Nat.log 2 n

section One

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E] [Algebra E K] {C₂ m : ℕ}

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

/-! ### Numbers -/

/-- Proofs of 26.3(b) and 30.5: the hypothesis on `s` in 30.1 holds by the choice of `s_m`, as `2 b ≤ 2a ⟨·,·⟩`. -/
private theorem shapeData {G X : Matrix (Fin m) (Fin m) ℤ} {H : Matrix (Fin m) (Fin m) ℚ} {a : ℚ} (hm : 1 ≤ m)
    (ha : 0 < a) (hG : Matrix.PosDef G) (hX : IsShortDual G X ((12 * m) ^ 2)) (hH : H.PosDef)
    (le : (a • H - ratM G).PosSemidef) : ShapeData (2 • G) X H (2 * a * widthSq m) := by
  have wide : 2 / Real.pi * (√m + √17) ^ 2 ≤ widthSq m := le_widthSq _
  have width_pos : (0 : ℝ) < widthSq m := lt_of_lt_of_le (by positivity) wide
  have choice : √m + √17 ≤ √(2 * Real.pi) * (√(widthSq m) / 2) := by logs [wide]
  refine ⟨hm, isForm_two_smul hG, hH, isShortDual_two_smul hG hX, mul_pos (by positivity) (mod_cast width_pos),
    width_two_smul (Matrix.posDef_map_ratCast_iff.2 hH) (by norm_num) (posSemidef_cast le) le_rfl le_rfl ?_⟩
  have split (x : ℝ) : √(2 * a * x) = √(2 * a) * √x := Real.sqrt_mul (by positivity) x
  calc √(2 * a * m) + √(2 * (17 / 2) * (2 * a)) = √(2 * a * m) + √(2 * a * 17) := by ring_nf
    _ = √(2 * a) * (√m + √17) := by rw [split, split, mul_add]
    _ ≤ √(2 * a) * (√(2 * Real.pi) * (√(widthSq m) / 2)) := by gcongr
    _ = √(2 * Real.pi) * (√(2 * a * widthSq m : ℚ) / 2) := by
      push_cast
      rw [split]
      ring

/-- The algorithm of Proposition 30.1 for `ε = 1/2` is executed at most twice in expectation. -/
private theorem wp_retry_shape {q : ShapeQuery} (valid : q.Valid) (half : q.ε = 1 / 2) {p : Part1.Query → ℝ≥0∞}
    {T : ℝ≥0∞} (hp : p (Part1.shape q) ≤ T) (τ) :
    (retry (ask (Part1.shape q))).wp (part1Laws.fn p) τ 0 ≤ 2 * (τ + T) := by
  rw [add_comm]
  refine (Spends.retry (ans := ⊤) (ok := ⊤) (L := part1Laws) (P := ⊤) (t := ask (Part1.shape q))
    ((Spends.call trivial).mono hp ?_) ((prob_ask_le (r := 1 / 2) fun μ hμ => ?_).trans_eq ?_)).cost
  · rintro (_ | _) - <;> trivial
  · simpa [shapeTask, half] using (hμ valid).2
  · simp [ENNReal.ofReal_inv_of_pos]

/-- Proof of Theorem 26.3(b): so the circuit of 7.3 is executed at most `6 m ⌈lg 2m⌉` times in expectation. -/
theorem wp_retry_texts {q : ShapeQuery} (valid : q.Valid) (half : q.ε = 1 / 2) :
    ((retry (ask (Part1.shape q))).subst (Part1.texts false)).wp (drawLaws.fn 1) 0 0 ≤
      (6 * q.m * ⌈Real.logb 2 (2 * q.m)⌉₊ : ℕ) := by
  obtain ⟨implements, executions, -⟩ := short_dual_vectors
  have failure : q.alg.prob drawLaws (· = none) ≤ 2⁻¹ :=
    ((prob_mono fun _ _ => not_not.2).trans (implements.prob q valid)).trans_eq
      (by simp [shapeTask, half, ENNReal.ofReal_inv_of_pos])
  refine (Spends.retry (ans := ⊤) (P := ⊤) ((Spends.of_cost ((executions q valid).cost ..)).tick.imp fun o _ => by
    cases o <;> trivial) (wp_tick_le.trans ((zero_add _).trans_le failure))).cost.trans_eq ?_
  rw [(executions q valid).count, half, Algebra.algebraMap_self_apply]
  push_cast
  ring_nf
  exact congrArg (· * 6) (mul_one _)

/-- By (29.1), `Nm(𝔪)^(1/n) = Nm_F(I^∨)^(1/n_F) = rd_F⁻¹ Nm_F(I)^(-1/n_F)` for `𝔪 = I^∨ 𝓞_K`; here to the
power `-2`. -/
private theorem absNorm_rpow {I : FractionalIdealOf E} {b : Fin m → K} (hb : IsIdealBasisIn I b) :
    (absNorm (spanIdeal (subDual b)) : ℝ) ^ (-2 / n : ℝ) = rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ) := by
  have hN : (0 : ℝ) < absNorm I := absNorm_pos hb.ne
  have hm : 0 < m := hb.pos
  have hd : 0 < finrank E K := finrank_pos
  have extend : (absNorm (spanIdeal (subDual b)) : ℝ) ^ (1 / n : ℝ) = (absNorm (vee I) : ℝ) ^ (1 / m : ℝ) := by
    rw [hb.subDual.absNorm_spanIdeal, Rat.cast_pow, ← Real.rpow_natCast_mul (absNorm_pos hb.subDual.ne).le,
      ← hb.mul_finrank]
    congr 1
    push_cast
    field_simp
  have dual : (absNorm (vee I) : ℝ) ^ (1 / m : ℝ) = (rootDiscr E)⁻¹ * (absNorm I : ℝ) ^ (-1 / m : ℝ) := by
    rw [(idealNorm hb.ne).1, ← hb.exists_eq.1]
    logs [hN, hm, rootDiscr_pos E]
  calc (absNorm (spanIdeal (subDual b)) : ℝ) ^ (-2 / n : ℝ)
      = ((absNorm (spanIdeal (subDual b)) : ℝ) ^ (1 / n : ℝ))⁻¹ ^ 2 := by
        logs [absNorm_pos hb.subDual.spanIdeal_ne_zero]
    _ = ((rootDiscr E)⁻¹ * (absNorm I : ℝ) ^ (-1 / m : ℝ))⁻¹ ^ 2 := by rw [extend, dual]
    _ = rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ) := by logs [hN, rootDiscr_pos E]

@[sign] theorem bigZ_nonneg : 0 ≤ conjugationTerm K :=
  have hn : 1 ≤ n := finrank_pos
  add_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by num))

variable [GaloisOverReal K]

/-- `216 A_K ≤ C² n Z`, by (30.1). -/
private theorem mul_bigA_le (hC : 1 ≤ C₂) : (216 * bigA K C₂ : ℝ) ≤ idealC C₂ ^ 2 * n * conjugationTerm K :=
  calc (216 * bigA K C₂ : ℝ) ≤ 216 * (2 ^ 15 * C₂ ^ 2 * n * conjugationTerm K) := by grw [(bigA_bounds hC).le]
    _ = 216 * 2 ^ 15 * C₂ ^ 2 * n * conjugationTerm K := by ring
    _ ≤ idealC C₂ ^ 2 * n * conjugationTerm K := by gcongr ?_ * _ * _; logs [idealC]

/-! ### Theorem 26.3(a) -/

variable [Based K] [Enumeration (Conjugation K)]

/-- Proof of Theorem 26.3(a): `(a/3) ‖x‖² ≤ (2/3)(7/8) T ‖x‖² ≤ b_θ(x, x) ≤ (4/3)(9/8) T ‖x‖² = a ‖x‖²`. -/
private theorem TwoSided.cnorm_bounds {T : ℚ} {θ : Conjugation K → K} (h : TwoSided (omega K) T θ) (hT : 0 < T)
    (x : K) :
    (3 / 2 * T : ℚ) / 3 * canonicalNorm x ^ 2 ≤ traceForm θ x x ∧
      traceForm θ x x ≤ (3 / 2 * T : ℚ) * canonicalNorm x ^ 2 := by
  obtain ⟨lower, upper⟩ := isOmega_omega.traceForm_bounds x
  push_cast
  constructor
  · calc 3 / 2 * T / 3 * canonicalNorm x ^ 2 ≤ 2 / 3 * (7 / 8) * T * canonicalNorm x ^ 2 := by gcongr; num
      _ = 2 / 3 * T * (7 / 8 * canonicalNorm x ^ 2) := by ring
      _ ≤ 2 / 3 * T * traceForm (omega K) x x := by gcongr
      _ ≤ traceForm θ x x := by num [(h x).1]
  · calc (traceForm θ x x : ℝ) ≤ 4 / 3 * T * traceForm (omega K) x x := by num [(h x).2]
      _ ≤ 4 / 3 * T * (9 / 8 * canonicalNorm x ^ 2) := by gcongr
      _ = 3 / 2 * T * canonicalNorm x ^ 2 := by ring

variable (C₂) in
/-- The number `T` and the Gram matrix `G` of `b_θ` on `I^∨`, for `I` with the basis `b` (proofs of 26.3(b), 30.5,
30.6). -/
@[sign] structure IsDualForm (I : FractionalIdealOf E) (b : Fin m → K) (T : ℚ) (G : Matrix (Fin m) (Fin m) ℤ) :
    Prop where
  pos : 0 < T
  form : Matrix.PosDef G
  le : ((4 / 3 * T * (n / m)) • innGram (omega K) (subDual b) - ratM G).PosSemidef
  scale : T ≤ 2 * bigA K C₂ * rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ)

variable (C₂) in
/-- The data that the proofs of Theorem 26.3(b) and Propositions 30.5, 30.6 compute first. -/
structure DualPiece.Correct (I : FractionalIdealOf E) (b : Fin m → K) (p : DualPiece K m) : Prop where
  basis : p.e = subDual b
  gram : p.G = intGram p.θ (subDual b)
  dualForm : IsDualForm C₂ I b p.T p.G
  short : IsShortDual p.G p.X ((12 * m) ^ 2)

variable (hC : 1 ≤ C₂)
include hC

section Forms
variable {𝔪 : FractionalIdealOf K} (h𝔪 : 𝔪 ≠ 0)
include h𝔪

/-- Proof of Theorem 26.3(a): at most `4 j₁ k^j₁ ≤ 16 n³ k^⌊lg n⌋` executions, and rounds of loops at the cost `τ`. -/
private theorem scaled_cost (dev : Deviation K C₂) (τ : ℝ≥0∞) : (scaled C₂ (omega K) 𝔪).wp (part1Laws.fn 1) τ 0 ≤
    (16 * n ^ 3 * k ^ Nat.log 2 n : ℕ) * (1 + (scaledRounds 𝔪 + 5) * τ) := by
  refine (scaled_wp_le hC dev (p := 1) (T := 1) (by simp) τ h𝔪).trans ?_
  gcongr
  exact_mod_cast count_le

/-- Proof of Theorem 26.3(a): the expected number of executions is at most `4 j₁ k^j₁`. -/
theorem scaled_executions (dev : Deviation K C₂) :
    (scaled C₂ (omega K) 𝔪).wp (part1Laws.fn 1) 0 0 ≤ (4 * jOne n * k ^ jOne n : ℕ) := by
  simpa using scaled_wp_le hC dev (p := 1) (T := 1) (by simp) 0 h𝔪

omit hC h𝔪 [Based K] [Enumeration (Conjugation K)] in
/-- Proof of Theorem 26.3(a): `4 j₁ k^j₁ ≤ 16 n³ k^(lg n)`. -/
theorem count_le_rpow : ((4 * jOne n * k ^ jOne n : ℕ) : ℝ) ≤ 16 * n ^ 3 * k ^ Real.logb 2 n := by
  refine (Nat.cast_le.2 count_le).trans ?_
  push_cast
  rw [← Real.rpow_natCast (k : ℝ)]
  gcongr
  exacts [mod_cast one_le_conjCount, Real.natLog_le_logb n 2]

/-- The executions and the rounds of loops together. -/
private theorem events_scaled (dev : Deviation K C₂) :
    (scaled C₂ (omega K) 𝔪).wp (part1Laws.fn 1) 1 0 ≤
      (96 * (n ^ 3 * (scaledRounds 𝔪 + 1) * k ^ Nat.log 2 n) : ℕ) := by
  refine (scaled_cost hC h𝔪 dev 1).trans ?_
  norm_cast
  calc _ ≤ 16 * n ^ 3 * k ^ Nat.log 2 n * (6 * (scaledRounds 𝔪 + 1)) := by gcongr; omega
    _ = _ := by ring

/-- Theorem 26.3(a): every output. -/
theorem integralForm_sure : (integralForm C₂ 𝔪).Sure part1Ans fun r => IsScaledForm (idealC C₂) 𝔪 r.1 r.2 := by
  refine plain_approxText.sure_bind <| (scaled_sure hC h𝔪).bind fun r ⟨out, integral, scale⟩ => .step ?_
  obtain ⟨-, le_bigA, le_bigZ⟩ := scale_le hC scale
  exact
    { fixed c := c.mem_fix.1 (out.mem c).1
      pos := mul_pos (by norm_num) out.pos
      symm := traceForm_comm out.inV
      integral
      bounds := out.twoSided.cnorm_bounds out.pos
      scale := le_bigA.trans (le_bigZ.trans_eq (by push_cast [idealC]; ring)) }

/-- The calls are valid, on lattices of rank at most `n`. -/
theorem integralForm_asks : (integralForm C₂ 𝔪).Asks part1Ans (Part1.Ok n) :=
  plain_approxText.asks_bind <| (scaled_asks hC h𝔪).bind_step

/-- The expected number of executions and rounds of loops. -/
theorem integralForm_events (dev : Deviation K C₂) :
    (integralForm C₂ 𝔪).wp (part1Laws.fn 1) 1 0 ≤ idealCount n k (scaledRounds 𝔪) := by
  refine (plain_approxText.wp ..).trans_le ((events_scaled hC h𝔪 dev).trans (Nat.cast_le.2 ?_))
  rw [idealCount, mul_assoc (2 ^ 8), mul_assoc (2 ^ 8)]
  omega

end Forms

/-! ### What the proofs of Theorem 26.3(b) and Proposition 30.5 share -/

variable {I : FractionalIdealOf E}

section Basis
variable {b : Fin m → K} (hb : IsIdealBasisIn I b)
include hb

/-- The restriction of `b_θ` to `I^∨` is integral, `2 b_θ ≤ (8/3) T (n/n_F) b_F`, and `T` is bounded by (30.2),
(29.1). -/
theorem scaled_dual_sure : (scaled C₂ (omega K) (spanIdeal (subDual b))).Sure part1Ans fun r =>
    IsDualForm C₂ I b r.1 (intGram r.2 (subDual b)) := by
  refine (scaled_sure hC hb.subDual.spanIdeal_ne_zero).mono fun r ⟨out, integral, scale⟩ => ?_
  obtain ⟨form, le⟩ := out.intGram hb.subDual.indep
    (fun i j => integral _ (mem_spanIdeal _ i) _ (mem_spanIdeal _ j)) le_rfl
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hb.pos)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have factor : 4 / 3 * r.1 * (n / m) * (m / n) = 4 / 3 * r.1 := by field_simp
  refine ⟨out.pos, form, by rwa [innGram, smul_smul, factor], ?_⟩
  simpa only [absNorm_rpow hb, mul_assoc] using (scale_le hC scale).1

/-- The data are correct, and the calls are valid. -/
theorem dualPiece_abides :
    (dualPiece C₂ (omega K) b).Abides part1Ans (Part1.Ok n) (DualPiece.Correct C₂ I b) :=
  .step_bind <| .step_bind <| .bind ⟨scaled_dual_sure hC hb, scaled_asks hC hb.subDual.spanIdeal_ne_zero⟩ fun _ form =>
    .step_bind <| .bind ⟨sure_prepare, asks_prepare hb.pos hb.le form.form⟩ fun _ short => .step ⟨rfl, rfl, form, short⟩

/-- The expected number of executions and rounds of loops. -/
theorem dualPiece_events (dev : Deviation K C₂) :
    (dualPiece C₂ (omega K) b).wp (part1Laws.fn 1) 1 0 ≤
      (2 ^ 7 * n ^ 3 * (scaledRounds (spanIdeal (subDual b)) + 1) * k ^ Nat.log 2 n : ℕ) := by
  rw [dualPiece, bind_eq, wp_bind, wp_step, bind_eq, wp_bind, wp_step]
  refine (wp_bind_le (good_part1 1) (events_scaled hC hb.subDual.spanIdeal_ne_zero dev) fun r o =>
    wp_prepare hb.pos (scaled_dual_sure hC hb r o).form (p := 1) (T := 1) le_rfl 1).trans ?_
  norm_cast
  logs [finrank_pos (R := ℚ) (M := K), one_le_conjCount (K := K)]

/-- The input for Proposition 30.1. -/
private noncomputable abbrev DualPiece.shapeQuery (ω : Conjugation K → K) (p : DualPiece K m) : ShapeQuery :=
  ⟨m, 2 • p.G, p.X, innGram ω p.e, 8 / 3 * p.T * (n / m) * widthSq m, 1 / 2⟩

private theorem dualPiece_data : (dualPiece C₂ (omega K) b).Sure part1Ans fun p => (p.shapeQuery (omega K)).Valid := by
  have hm : 1 ≤ m := hb.pos
  have hn : 1 ≤ n := finrank_pos
  refine (dualPiece_abides hC hb).sure.mono fun p ⟨basis, _, ⟨pos, form, le, _⟩, short⟩ => ⟨?_, one_half_pos, le_rfl⟩
  have width : (p.shapeQuery (omega K)).sSq = 2 * (4 / 3 * p.T * (n / m)) * widthSq m := by ring
  have inner : (p.shapeQuery (omega K)).H = innGram (omega K) (subDual b) := basis ▸ rfl
  rw [width, inner]
  exact shapeData hm (by positivity) form short (isOmega_omega.posDef_innGram hb.subDual.indep) le

/-- Proofs of Theorem 26.3(b) and Proposition 30.5: the bound for `T`, and `b_F(y'_i, y'_i) ≤ 2 n_F s² ≤ 96 n n_F T`. -/
private theorem shape_sure : (shortVectors C₂ b).Sure part1Ans fun Y => ∃ T : ℚ,
    T ≤ 2 * bigA K C₂ * rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ) ∧
    (LinearIndependent ℚ fun i => ∑ j, Y i j • b j) ∧
    ∀ i, quad (innGram (omega K) (subDual b))⁻¹ (ratV (Y i)) ≤ 96 * n * m * T := by
  have hm : 1 ≤ m := hb.pos
  refine plain_approxText.sure_bind <| ((dualPiece_abides hC hb).sure.and (dualPiece_data hC hb)).bind
    fun p ⟨⟨basis, _, ⟨pos, _, _, scale⟩, _⟩, valid⟩ =>
      .step_bind <| .step_bind <| .step_bind <| .bind_step (.retry fun (Y : Matrix (Fin m) (Fin m) ℤ) answer => ?_)
  obtain ⟨det, short⟩ := answer valid Y rfl
  refine ⟨p.T, scale, ?_, fun i => ?_⟩
  · have unit : IsUnit (ratM Y) := (isUnit_iff_isUnit_det _).2 ((det_map_ne_zero Int.cast_injective).2 det).isUnit
    convert (linearIndependent_rows_iff_isUnit.2 unit).map' (Fintype.linearCombination ℚ b)
      (LinearMap.ker_eq_bot.2 hb.indep.fintypeLinearCombination_injective) with i
    simp [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul, -zsmul_eq_mul]
  · have width : (2 * m * widthSq m : ℚ) ≤ (6 * m) ^ 2 := mod_cast two_mul_widthSq_le hm
    calc _ ≤ 2 * m * (8 / 3 * p.T * (n / m) * widthSq m) := basis ▸ short i
      _ = 8 / 3 * p.T * (n / m) * (2 * m * widthSq m) := by ring
      _ ≤ 8 / 3 * p.T * (n / m) * (6 * m) ^ 2 := by gcongr
      _ = 96 * n * m * p.T := by field_simp; ring

/-- The calls are valid, on lattices of rank at most `n` (in trusted words: `OnRanks`). -/
theorem shortVectors_asks : (shortVectors C₂ b).Asks part1Ans (Part1.Ok n) :=
  plain_approxText.asks_bind <| (dualPiece_abides hC hb).asks.bind fun r o =>
    .step_bind <| .step_bind <| .step_bind <| .bind_step (.retry (.ask ⟨dualPiece_data hC hb r o, hb.le, _, rfl⟩))

/-- The expected number of calls and rounds of loops; an execution of the algorithm of 30.1 is one call. -/
theorem shortVectors_events (dev : Deviation K C₂) :
    (shortVectors C₂ b).wp (part1Laws.fn 1) 1 0 ≤ idealCount n k (scaledRounds (spanIdeal (subDual b))) := by
  refine (plain_approxText.wp ..).trans_le ((wp_bind_le (good_part1 1) (dualPiece_events hC hb dev) fun r o =>
    wp_retry_shape (dualPiece_data hC hb r o) rfl (T := 1) le_rfl 1).trans ?_)
  rw [idealCount]
  norm_cast
  logs [finrank_pos (R := ℚ) (M := K), one_le_conjCount (K := K)]

end Basis

/-! ### The outputs -/

/-- Theorem 26.3(b): every output. -/
theorem vectors_sure {I : FractionalIdealOf K} {b : Fin n → K} (hb : IsIdealBasis I b) :
    (shortVectors C₂ b).Sure part1Ans fun Y => IsShortSet (idealC C₂) I fun i => ∑ j, Y i j • b j := by
  refine (shape_sure hC hb.basisIn).mono fun Y ⟨T, scale, indep, short⟩ => ?_
  have hN : (0 : ℝ) < absNorm I := absNorm_pos hb.ne
  have hn : 1 ≤ n := hb.basisIn.pos
  obtain ⟨-, -, -, norm_iotaK⟩ := (isOmega_omega (K := K)).maps
  choose y' _ _ norm mem iota using fun i => hb.exists_iotaK isOmega_omega (Y i)
  have inner_le (i) : form (embV (omega K)) (y' i) (y' i) ≤ 96 * n ^ 2 * T := by
    grw [norm, short i]
    exact le_of_eq (by push_cast; ring)
  have norm_sq (i) : canonicalNorm (∑ j, Y i j • b j) ^ 2 ≤
      idealC C₂ ^ 2 * n ^ 3 * conjugationTerm K * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ) :=
    calc canonicalNorm (∑ j, Y i j • b j) ^ 2 = ‖iotaK (embV (omega K)) (y' i)‖ ^ 2 := by rw [← norm_emb, iota]
      _ ≤ 9 / 8 * form (embV (omega K)) (y' i) (y' i) := norm_iotaK _
      _ ≤ 9 / 8 * (96 * n ^ 2 * T) := by grw [inner_le]
      _ = 108 * n ^ 2 * T := by ring
      _ ≤ 108 * n ^ 2 * (2 * bigA K C₂ * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ)) := by gcongr
      _ = 216 * bigA K C₂ * (n ^ 2 * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ)) := by ring
      _ ≤ idealC C₂ ^ 2 * n * conjugationTerm K * (n ^ 2 * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ)) := by
        grw [mul_bigA_le hC]
      _ = _ := by ring
  have root_le : (absNorm I : ℝ) ^ (1 / n : ℝ) ≤ firstMinimum I / √n :=
    (le_div_iff₀' (by positivity)).2 (le_firstMinimum hb.ne)
  have three_halves : (n : ℝ) ^ (3 / 2 : ℝ) = n * √n := by logs [hn]
  refine ⟨indep, mem, fun i => le_of_sq_le_sq ((norm_sq i).trans_eq ?_) (by positivity), ?_⟩
  · logs [hn, hN, bigZ_nonneg (K := K)]
  · grw [root_le, three_halves]
    exact le_of_eq (by field)

/-- Proof of 30.5, Step 2: `‖y_i‖_F² ≤ 108 n n_F T ≤ 216 A_K n n_F rd_F² Nm_F(I)^(2/n_F)`. -/
private theorem subfields_norm_sq {b : Fin m → K} (hb : IsIdealBasisIn I b) :
    (shortVectors C₂ b).Sure part1Ans fun Y => ∃ y : Fin m → E,
      (∀ i, algebraMap E K (y i) = ∑ j, Y i j • b j) ∧ LinearIndependent ℚ y ∧ ∀ i, y i ∈ I ∧
        canonicalNorm (y i) ^ 2 ≤ 216 * bigA K C₂ * n * m * rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ) := by
  refine (shape_sure hC hb).mono fun Y ⟨T, scale, indep, short⟩ => ?_
  choose y mem hy using fun i => (hb.span _).2 ⟨Y i, rfl⟩
  rw [← funext hy] at indep
  refine ⟨y, hy, .of_comp (IsScalarTower.toAlgHom ℚ E K).toLinearMap indep, fun i => ⟨mem i, ?_⟩⟩
  obtain ⟨y', -, -, inner, norm_iota⟩ := hb.exists_iotaF isOmega_omega (hy i)
  calc canonicalNorm (y i) ^ 2 ≤ _ := norm_iota
    _ ≤ 9 / 8 * (96 * n * m * T : ℚ) := by grw [inner.trans_le (short i)]
    _ = 108 * n * m * T := by push_cast; ring
    _ ≤ 108 * n * m * (2 * bigA K C₂ * rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ)) := by gcongr
    _ = 216 * bigA K C₂ * n * m * rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / m : ℝ) := by ring

omit hC [GaloisOverReal K] [Based K] [Enumeration (Conjugation K)] in
/-- `n_F Nm_F(I)^(2/n_F) ≤ λ₁(I)²`, by (29.1) for `F`. -/
private theorem mul_rpow_le_sq (hI : I ≠ 0) :
    finrank ℚ E * (absNorm I : ℝ) ^ (2 / finrank ℚ E : ℝ) ≤ firstMinimum I ^ 2 :=
  have hN : (0 : ℝ) < absNorm I := absNorm_pos hI
  calc finrank ℚ E * (absNorm I : ℝ) ^ (2 / finrank ℚ E : ℝ)
      = (√(finrank ℚ E) * (absNorm I : ℝ) ^ (1 / finrank ℚ E : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_mul_natCast hN.le]
        ring_nf
    _ ≤ firstMinimum I ^ 2 := by gcongr; exact le_firstMinimum hI

/-- Proposition 30.5: every output. -/
theorem subfields_sure {b : Fin (finrank ℚ E) → K} (hb : IsIdealBasisIn I b) :
    (shortVectors C₂ b).Sure part1Ans fun Y => ∃ y, (∀ i, algebraMap E K (y i) = ∑ j, Y i j • b j) ∧
      IsShortSetIn K (idealC C₂) I y := by
  refine (subfields_norm_sq hC hb).mono fun Y ⟨y, hy, indep, h⟩ => ⟨y, hy, indep, fun i => (h i).1, fun i => ?_⟩
  have hN : (0 : ℝ) < absNorm I := absNorm_pos hb.ne
  have min_nonneg : 0 ≤ firstMinimum I := le_trans (by positivity) (le_firstMinimum hb.ne)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc canonicalNorm (y i) ^ 2
      ≤ 216 * bigA K C₂ * n * finrank ℚ E * rootDiscr E ^ 2 * (absNorm I : ℝ) ^ (2 / finrank ℚ E : ℝ) := (h i).2
    _ = 216 * bigA K C₂ * n * rootDiscr E ^ 2 * (finrank ℚ E * (absNorm I : ℝ) ^ (2 / finrank ℚ E : ℝ)) := by ring
    _ ≤ 216 * bigA K C₂ * n * rootDiscr E ^ 2 * firstMinimum I ^ 2 := by grw [mul_rpow_le_sq hb.ne]
    _ ≤ idealC C₂ ^ 2 * n * conjugationTerm K * n * rootDiscr E ^ 2 * firstMinimum I ^ 2 := by grw [mul_bigA_le hC]
    _ = (idealC C₂ * n * √(conjugationTerm K) * rootDiscr E * firstMinimum I) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt bigZ_nonneg]
      ring

end One

/-! ### The time between two executions of an algorithm of Part 1 -/

attribute [fields] instEncDualPiece

/-- The family `b` is a basis of a fractional ideal of a subfield. -/
@[expose] def IsSubBasis {K : Type} [Field K] [NumberField K] {m : ℕ} (b : Fin m → K) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E K) (I : FractionalIdealOf E), IsIdealBasisIn I b

theorem IsSubBasis.le {K : Type} [Field K] [NumberField K] {m : ℕ} {b : Fin m → K} (h : IsSubBasis b) :
    m ≤ finrank ℚ K :=
  have ⟨_, _, _, _, _, basis⟩ := h
  basis.le

private theorem IsSubBasis.dual_ne_zero {K : Type} [Field K] [NumberField K] [Based K] {m : ℕ} {b : Fin m → K}
    (h : IsSubBasis b) : spanIdeal (subDual b) ≠ 0 :=
  have ⟨_, _, _, _, _, basis⟩ := h
  basis.subDual.spanIdeal_ne_zero

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]
  [∀ i, Enumeration (Conjugation (K i))] {m : Γ.ι → ℕ}

/-- The last part of the algorithm of Theorem 26.3(b) and Proposition 30.5. -/
private theorem feas_shapeCall {c : ℕ} {p : ∀ i, DualPiece (K i) (m i)} (h1 : Poly Γ fun i => (1 : K i))
    (le : ∀ i, m i ≤ finrank ℚ (K i)) (hm : PBd Γ m) (hω : Poly Γ fun i => omega (K i)) (hp : Poly Γ p)
    (valid : ∀ i, ((p i).shapeQuery (omega (K i))).Valid) : Feas Γ (fun _ => part1Bits c) fun i => (do
      let G ← Alg.step [30, 5, 2, 1] (2 • (p i).G)
      let H ← Alg.step [30, 5, 2, 2] (innGram (omega (K i)) (p i).e)
      let sSq ← Alg.step [30, 5, 2, 3] (8 / 3 * (p i).T * (finrank ℚ (K i) / m i) * widthSq (m i) : ℚ)
      let Y ← retry (ask (Part1.shape ⟨m i, G, (p i).X, H, sSq, 1 / 2⟩))
      Alg.step [30, 5, 3] Y : Alg Part1 (Matrix (Fin (m i)) (Fin (m i)) ℤ)) := by
  have basis := DualPiece.poly_e hp
  keep form := poly_double (DualPiece.poly_G hp)
  keep inner := poly_innGram h1 le hω basis
  keep width := by poly
  exact .bind (.retry (feas_askShape (ShapeQuery.poly_of form.enum_of_matrix.un form (DualPiece.poly_X hp) inner width
    (.const _)) hm inner.leafCount width.leafCount valid)) (.step _ .var)

variable [∀ i, GaloisOverReal (K i)] {C₂ c : ℕ} (hC : 1 ≤ C₂) (hk : PolyEnum Γ fun i => Conjugation (K i))
  {b : ∀ i, Fin (m i) → K i} (h1 : Poly Γ fun i => (1 : K i)) (hn : PBd Γ fun i => finrank ℚ (K i))
include hC hk h1 hn

/-- The ideal is given by generators of height `a`. -/
private theorem feas_scaled_span (hω : Poly Γ fun i => omega (K i)) (ideal : Poly Γ fun i => spanIdeal (b i))
    (ne : ∀ i, spanIdeal (b i) ≠ 0) {a : Γ.ι → ℕ} (ha : PBd Γ a) (ht : ∀ i, HtOn (a i) fun x => ∃ l, x = b i l) :
    Feas Γ (fun _ => part1Bits c) fun i => scaled C₂ (omega (K i)) (spanIdeal (b i)) :=
  feas_scaled hC h1 hk hω hn ideal ne (by poly) fun i =>
    ((Near.of_span (s := Set.range (b i)) ((ht i).mono fun _ ⟨l, e⟩ => ⟨l, e.symm⟩)
      (coe_spanIdeal _).symm).pi (ne i)).framed

omit hC hk in
private theorem pbd_rounds_span (ne : ∀ i, spanIdeal (b i) ≠ 0) {a : Γ.ι → ℕ} (ha : PBd Γ a)
    (ht : ∀ i, HtOn (a i) fun x => ∃ l, x = b i l) : PBd Γ fun i => scaledRounds (spanIdeal (b i)) :=
  pbd_scaledRounds h1 hn (by poly) ne fun i =>
    ((Near.of_span (s := Set.range (b i)) ((ht i).mono fun _ ⟨l, e⟩ => ⟨l, e.symm⟩)
      (coe_spanIdeal _).symm).pi (ne i)).framed

variable (hb : Poly Γ b)
include hb

omit hC hk in
theorem pbd_rounds_forms (ne : ∀ i, spanIdeal (b i) ≠ 0) : PBd Γ fun i => scaledRounds (spanIdeal (b i)) :=
  pbd_rounds_span h1 hn ne hb.leafCount fun _ => .values _

/-- The steps of the algorithm of Theorem 26.3(a) between the calls. -/
theorem feas_integralForm (ne : ∀ i, spanIdeal (b i) ≠ 0) :
    Feas Γ (fun _ => part1Bits c) fun i => integralForm C₂ (spanIdeal (b i)) :=
  feas_after_omega h1 hk fun le hω => (feas_scaled_span hC (hk.le le) (h1.le le) (hn.le le) hω
    (by poly) (fun _ => ne _) (hb.le le).leafCount fun _ => .values _).bind (.step _ (by poly))

variable (ok : ∀ i, IsSubBasis (b i))
include ok

omit hC hk in
theorem pbd_rounds_dual : PBd Γ fun i => scaledRounds (spanIdeal (subDual (b i))) :=
  pbd_rounds_span h1 hn (fun i => (ok i).dual_ne_zero) (by poly) fun i => htOn_subDual (ok i).le (.values _)

theorem feas_dualPiece (hω : Poly Γ fun i => omega (K i)) :
    Feas Γ (fun _ => part1Bits c) fun i => dualPiece C₂ (omega (K i)) (b i) := by
  have ne i := (ok i).dual_ne_zero
  keep dual := poly_subDual h1 (fun i => (ok i).le) hb
  keep ideal := poly_spanIdeal h1 dual
  refine .bind (feas_scaled_span hC hk h1 hn hω ideal ne (by poly) fun i => htOn_subDual (ok i).le (.values _)) ?_
  enter r hr out
  have form i : Matrix.PosDef (intGram (r i).2 (subDual (b i))) :=
    have ⟨_, _, _, _, _, basis⟩ := ok i
    (scaled_dual_sure hC basis _ ((out i).mono part1Bits_le)).form
  keep gram := poly_intGram h1 (fun i => (ok i).le) hr.snd dual
  exact .bind (feas_prepare (hn.of_le fun i => (ok i).le) gram form)
    (.step _ (DualPiece.poly_of hr.fst.weaken hr.snd.weaken dual.weaken gram.weaken .var))

/-- The steps of the algorithm of Theorem 26.3(b) and Proposition 30.5 between the calls. -/
theorem feas_shortVectors : Feas Γ (fun _ => part1Bits c) fun i => shortVectors C₂ (b i) := by
  refine feas_after_omega h1 hk fun le hω => ?_
  refine (feas_dualPiece hC (hk.le le) (h1.le le) (hn.le le) (hb.le le) (fun _ => ok _) hω).bind
    (feas_shapeCall (h1.le le).weaken (fun _ => (ok _).le) ((hn.le le).weaken.of_le fun _ => (ok _).le) hω.weaken
      .var fun p => ?_)
  obtain ⟨_, _, _, _, _, basis⟩ := ok _
  exact dualPiece_data hC basis _ (p.2.2.mono part1Bits_le)

end QL.NumberFields

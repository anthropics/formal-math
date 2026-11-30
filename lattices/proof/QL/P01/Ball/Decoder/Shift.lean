/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Lists
import QL.Data.Arith.Digits
import QL.Prob.Pmf.Pi
import QL.Data.Real.Rounding
import QL.Algo.Lattice.Rat.Plane
import QL.Num.Interval.Tactic

/-! # The list decoder up to distance one; the classical computations of the list decoders -/

public section

/-! ## The list decoder up to distance one: the shifts and the distribution of its output (Corollary 27.2) -/

namespace QL.Ball

open Matrix QL.Decoder

variable {m : ℕ}

/-- The number `k / D` of Step 1 for `x = 4 m ‖ẽ_i‖²`. -/
@[expose] def invRoot (x : ℚ) : ℚ := sqrtUp ((8 * ⌈x⌉₊ : ℕ) ^ 2 / x) / (8 * ⌈x⌉₊ : ℕ)

/-- Proof of 27.2, Step 1: as `D ≥ 8 √x`, the least `k` with `k² x ≥ D²` has `1 ≤ (k/D)² x ≤ (9/8)²`. -/
theorem invRoot_spec {x : ℚ} (hx : 0 < x) : 1 ≤ invRoot x ^ 2 * x ∧ invRoot x ^ 2 * x ≤ (9 / 8) ^ 2 := by
  have ceil_pos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.2 hx
  have root_le : √x ≤ ⌈x⌉₊ := by
    have le_sq : x ≤ (⌈x⌉₊ : ℚ) ^ 2 := (Nat.le_ceil x).trans (mod_cast Nat.le_self_pow two_ne_zero _)
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, mod_cast le_sq⟩
  have large := (isLeast_sqrtUp ((8 * ⌈x⌉₊ : ℕ) ^ 2 / x)).1.2
  have least := (sqrtUp_bounds ((8 * ⌈x⌉₊ : ℕ) ^ 2 / x)).2
  have den_ge : 8 * √x ≤ (8 * ⌈x⌉₊ : ℕ) := by push_cast; gcongr
  have den_pos : 0 < 8 * ⌈x⌉₊ := by positivity
  rw [invRoot]
  generalize sqrtUp _ = k at large least ⊢
  generalize 8 * ⌈x⌉₊ = D at large least den_ge den_pos ⊢
  refine ⟨by rwa [div_pow, div_mul_eq_mul_div, one_le_div (by positivity), ← div_le_iff₀ hx], ?_⟩
  have x_pos : (0 : ℝ) < x := mod_cast hx
  have ratio_le : k / D * √x ≤ 9 / 8 :=
    calc k / D * √x ≤ (D / √x + 1) / D * √x := by
          gcongr
          simpa [Real.sqrt_div' _ x_pos.le] using least
      _ = 1 + √x / D := by field_simp
      _ ≤ 1 + √x / (8 * √x) := by gcongr
      _ = 9 / 8 := by field_simp; norm_num
  have square := pow_le_pow_left₀ (by positivity) ratio_le 2
  rw [mul_pow, Real.sq_sqrt x_pos.le] at square
  exact Rat.cast_le (K := ℝ).1 (by push_cast; exact square)

variable (G : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)

/-- Step 1: the vector `w_i`. -/
@[expose] noncomputable def shift (i : Fin m) : Fin m → ℚ := invRoot (4 * m * gsSq (ratM G) i) • gsCoef (ratM G) i

/-- Step 1: the vectors `± w_i` and `0`. -/
@[expose] noncomputable def shifts : ℕ → Fin m → ℚ := signed (shift G)

theorem shifts_even (i : Fin m) : shifts G (2 * i) = shift G i := by simp [shifts, signed]

theorem shifts_odd (i : Fin m) : shifts G (2 * i + 1) = -shift G i := by
  simp [shifts, signed, Nat.mul_add_div, pow_succ]

theorem shifts_last : shifts G (2 * m) = 0 := by simp [shifts, signed]

/-- Step 2, when `dec t'` is the law of the output of the list decoder up to distance `1 - 1/(10 m)` on the target
`t'`. -/
@[expose] noncomputable def oneLaw (dec : (Fin m → ℚ) → PMF (List (Fin m → ℚ))) : PMF (List (Fin m → ℚ)) :=
  (PMF.pi fun k : Fin (2 * m + 1) => dec (t + shifts G k)).map fun L =>
    keep G 1 (List.ofFn fun k => (L k).map (· - shifts G k)).flatten

variable {G t}

/-- PAPER. Corollary 27.2, proof, Step 1, the ends of the chain: `1/(4m) ≤ ‖w_i‖² ≤ 1/(3m)` for the vectors `w_i` that
`oneTrial` computes; `(9/8)²/(4m)` is a step of the proof. -/
theorem norm_shift_mem {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) (i : Fin m) :
    let D := 8 * ⌈4 * m * gsSq (ratM G) i⌉₊
    let k := sqrtUp (D ^ 2 / (4 * m * gsSq (ratM G) i))
    quad (ratM G) ((k / D : ℚ) • gsCoef (ratM G) i) ∈ Set.Icc (1 / (4 * m) : ℚ) (1 / (3 * m)) := by
  change quad (ratM G) (shift G i) ∈ _
  have hm : (0 : ℚ) < m := Nat.cast_pos.2 i.pos
  obtain ⟨lower, upper⟩ := invRoot_spec (x := 4 * m * gsSq (ratM G) i) 
    (by have := gsSq_pos hG.map_intCast i; positivity)
  rw [shift, quad_smul_vec, quad_gsCoef hG.map_intCast.isSymm]
  refine ⟨(div_le_iff₀ (by positivity)).2 (by linarith), ?_⟩
  calc _ ≤ (9 / 8) ^ 2 / (4 * m : ℚ) := (le_div_iff₀ (by positivity)).2 (by linarith)
    _ ≤ 1 / (3 * m) := by
        rw [← div_div (b := 4), ← div_div (b := 3)]
        gcongr ?_ / _
        norm_num

theorem quad_shift_mem (hG : Matrix.PosDef G) (i : Fin m) :
    quad (ratM G) (shift G i) ∈ Set.Icc (1 / (4 * m) : ℚ) (1 / (3 * m)) := norm_shift_mem hG i

/-- Section 26.2: the `w_i` are pairwise orthogonal. -/
theorem pair_shift (hG : Matrix.PosDef G) {i j : Fin m} (h : i ≠ j) : (ratM G).bilin (shift G i) (shift G j) = 0 := by
  have symm := hG.map_intCast.isSymm
  rw [shift, shift, LinearMap.map_smul₂, map_smul,
    (isGramSchmidt_gsCoef symm (gsSq_ne_zero hG.map_intCast)).orth symm.bilin_comm h, smul_zero, smul_zero]

/-- Proof of 27.2, Step 1, the display, for `q = ‖z‖²`, `s = ‖w‖²`, `b = b(z, w)`. -/
private theorem add_le_sq {m q s b : ℝ} (hm : 1 ≤ m) (long : 1 / 2 < √q) (short : q ≤ 1) (lower : 1 / (4 * m) ≤ s)
    (upper : s ≤ 1 / (3 * m)) (hb : b ≤ -(√q * √s / √m)) : q + 2 * b + s ≤ (1 - 1 / (10 * m)) ^ 2 := by
  have s_pos : 0 < s := lt_of_lt_of_le (by positivity) lower
  have pair_le : b ≤ -(√s / (2 * √m)) :=
    calc b ≤ -(√q * √s / √m) := hb
      _ ≤ -(1 / 2 * √s / √m) := by gcongr
      _ = _ := by ring
  set γ := √m * √s with γ_def
  have γ_sq : γ ^ 2 = m * s := by rw [γ_def, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt s_pos.le]
  have half_le : 1 / 2 ≤ γ := by
    rw [div_le_iff₀ (by positivity)] at lower
    exact abs_le_of_sq_le_sq' (by linarith) (by positivity) |>.2
  have le_inv_root : γ ≤ 1 / √3 := by
    rw [le_div_iff₀ (by positivity)] at upper
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have twice_pair : 2 * (√s / (2 * √m)) = γ / m := by
    rw [γ_def]
    field_simp
    exact (Real.sq_sqrt (by linarith)).symm
  have s_eq : s = γ ^ 2 / m := by rw [γ_sq]; field_simp
  calc q + 2 * b + s ≤ 1 - γ / m + γ ^ 2 / m := by linarith
    _ = 1 - γ * (1 - γ) / m := by ring
    _ ≤ 1 - 0.24 / m := by
        have le_decimal : γ ≤ 0.6 := le_inv_root.trans (by interval)
        gcongr
        nlinarith
    _ ≤ 1 - 2 * (1 / (10 * m)) := by
        rw [mul_one_div, ← div_div]
        gcongr
        norm_num
    _ ≤ _ := by nlinarith [sq_nonneg (1 / (10 * m))]

/-- `∑ b(z, w_i)² / ‖w_i‖² = ‖z‖²` for `m` pairwise orthogonal vectors. -/
private theorem sum_pair_sq {A : Matrix (Fin m) (Fin m) ℝ} {w : Fin m → Fin m → ℝ}
    (orth : Pairwise fun i j => A.bilin (w i) (w j) = 0) (pos : ∀ i, 0 < quad A (w i)) (z : Fin m → ℝ) :
    ∑ i, A.bilin z (w i) ^ 2 / quad A (w i) = quad A z := by
  have coeff (c : Fin m → ℝ) (i) : A.bilin (∑ j, c j • w j) (w i) = c i * quad A (w i) := by
    rw [LinearMap.map_sum₂, Finset.sum_eq_single i (fun j _ ne => by
      rw [LinearMap.map_smul₂, orth ne, smul_zero]) (by simp), LinearMap.map_smul₂, bilin_self, smul_eq_mul]
  have indep : LinearIndependent ℝ w := Fintype.linearIndependent_iff.2 fun c zero i => by
    simpa [zero, (pos i).ne'] using coeff c i
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    ((indep.span_eq_top_of_card_eq_finrank' (by simp)).ge (Submodule.mem_top (x := z)))
  conv_rhs => rw [← bilin_self, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, coeff, smul_eq_mul]
  field_simp [(pos i).ne']

/-- PAPER. Section 26.2, and Step 1 of the proof of 27.2: for pairwise orthogonal `w_i` with `1/(4m) ≤ ‖w_i‖² ≤ 1/(3m)`
and `‖z‖ ≤ 1`, one of the vectors `w = 0, ± w_i` has `‖z + w‖ ≤ 1 - 1/(10 m)`. -/
theorem exists_add_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hm : 1 ≤ m) {w : Fin m → Fin m → ℝ}
    (orth : Pairwise fun i j => A.bilin (w i) (w j) = 0)
    (length : ∀ i, quad A (w i) ∈ Set.Icc (1 / (4 * m) : ℝ) (1 / (3 * m))) {z : Fin m → ℝ} (hz : quad A z ≤ 1) :
    ∃ v, (v = 0 ∨ ∃ i, v = w i ∨ v = -w i) ∧ quad A (z + v) ≤ (1 - 1 / (10 * m)) ^ 2 := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have symm := hA.isSymm
  have pos (i) : 0 < quad A (w i) := lt_of_lt_of_le (by positivity) (length i).1
  rcases le_or_gt (quad A z) (1 / 4) with small | large
  · have slack : 1 / (10 * m : ℝ) ≤ 1 / 10 := by gcongr; linarith
    refine ⟨0, .inl rfl, ?_⟩
    calc quad A (z + 0) ≤ (1 / 2) ^ 2 := by rw [add_zero]; linarith
      _ ≤ _ := by gcongr; linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (f := fun _ : Fin m => quad A z / m) (g := fun i => A.bilin z (w i) ^ 2 / quad A (w i))
    (by rw [sum_pair_sq orth pos, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])
  have product : √(quad A z) * √(quad A (w i)) / √m ≤ |A.bilin z (w i)| := by
    rw [← Real.sqrt_mul' _ (pos i).le, ← Real.sqrt_div' _ m.cast_nonneg, ← Real.sqrt_sq_eq_abs, mul_div_right_comm]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (pos i)).1 hi)
  have display := add_le_sq hm' (Real.lt_sqrt_of_sq_lt (by linarith)) hz (length i).1 (length i).2 (neg_le_neg product)
  rcases abs_cases (A.bilin z (w i)) with ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨-w i, .inr ⟨i, .inr rfl⟩, by rwa [quad_add symm, map_neg, quad_neg, ← e]⟩
  · exact ⟨w i, .inr ⟨i, .inl rfl⟩, by rwa [quad_add symm, ← neg_neg (A.bilin z _), ← e]⟩

/-- Step 1, the claim. -/
theorem exists_shift (hG : Matrix.PosDef G) (hm : 1 ≤ m) {z : Fin m → ℚ} (hz : z ∈ errors G 1 t) :
    ∃ k : Fin (2 * m + 1), z + shifts G k ∈ errors G (1 - 1 / (10 * m)) (t + shifts G k) := by
  obtain ⟨⟨y, rfl⟩, hz⟩ := hz
  suffices ∃ k : Fin (2 * m + 1), quad (ratM G) (t + ratV y + shifts G k) ≤ (1 - 1 / (10 * m)) ^ 2 from
    this.imp fun k h => ⟨⟨y, add_right_comm ..⟩, h⟩
  generalize t + ratV y = z at hz
  obtain ⟨v, among, le⟩ := exists_add_le (A := matR (ratM G)) (Matrix.posDef_map_ratCast_iff.2 hG.map_intCast) hm
    (w := fun i => castVec (Rat.castHom ℝ) (shift G i))
    (fun i j ne => (Matrix.bilin_map ..).trans (by rw [pair_shift hG ne, map_zero]))
    (fun i => by rw [quad_map]; simpa [← Rat.cast_le (K := ℝ)] using quad_shift_mem hG i)
    (z := castVec (Rat.castHom ℝ) z) (by rw [quad_map, eq_ratCast]; exact_mod_cast one_pow (M := ℚ) 2 ▸ hz)
  obtain ⟨k, rfl⟩ : ∃ k : Fin (2 * m + 1), v = castVec (Rat.castHom ℝ) (shifts G k) := by
    obtain rfl | ⟨i, rfl | rfl⟩ := among
    · exact ⟨.last _, by simp [shifts_last]⟩
    · exact ⟨⟨2 * i, by omega⟩, by rw [shifts_even]⟩
    · exact ⟨⟨2 * i + 1, by omega⟩, by rw [shifts_odd, map_neg]⟩
  refine ⟨k, Rat.cast_le (K := ℝ).1 ?_⟩
  rw [← map_add, quad_map] at le
  simpa using le

/-- Step 2, for any list decoder up to distance `1 - 1/(10 m)`. -/
theorem lists_oneLaw (hG : Matrix.PosDef G) (hm : 1 ≤ m) {dec : (Fin m → ℚ) → PMF (List (Fin m → ℚ))} {ε : ℝ}
    (h : ∀ k : Fin (2 * m + 1),
      Lists (dec (t + shifts G k)) (errors G (1 - 1 / (10 * m)) (t + shifts G k)) (ε / (2 * m + 1))) :
    Lists (oneLaw G t dec) (errors G 1 t) ε := by
  have mem (L : Fin (2 * m + 1) → List (Fin m → ℚ)) (z : Fin m → ℚ) :
      z ∈ keep G 1 (List.ofFn fun k => (L k).map (· - shifts G k)).flatten ↔
        (∃ k : Fin (2 * m + 1), z + shifts G k ∈ L k) ∧ quad (ratM G) z ≤ 1 ^ 2 := by
    simp [keep, retain, passing, sub_eq_iff_eq_add, -List.ofFn_succ]
  have back {z : Fin m → ℚ} {k} (hk : z + shifts G k ∈ errors G (1 - 1 / (10 * m)) (t + shifts G k)) :
      ∃ y : Fin m → ℤ, z = t + ratV y :=
    hk.1.imp fun y hy => add_right_cancel (hy.trans (add_right_comm ..))
  refine ⟨?_, ?_, ?_⟩
  · rw [oneLaw, PMF.support_map]
    rintro _ ⟨L, -, rfl⟩
    exact sorted_tidy _
  · rw [oneLaw, PMF.support_map]
    rintro _ ⟨L, hL, rfl⟩ z hz
    obtain ⟨⟨k, hk⟩, hq⟩ := (mem L z).1 hz
    exact ⟨back ((h k).subset _ ((PMF.mem_support_pi ..).1 hL k) _ hk), hq⟩
  · have := PMF.le_pr_pi_forall _ fun k => (h k).all
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ, Nat.cast_mul, Nat.cast_two,
      mul_div_cancel₀ _ (by positivity)] at this
    rw [oneLaw, PMF.pr_map]
    refine this.trans (PMF.pr_mono _ fun L hL z => (mem L z).trans ⟨fun ⟨⟨k, hk⟩, hq⟩ => ⟨back ((hL k _).1 hk), hq⟩,
      fun hz => ⟨(exists_shift hG hm hz).imp fun k => (hL k _).2, hz.2⟩⟩)

end QL.Ball

/-! ## The classical computations of the list decoders take polynomial time (Proposition 27.1, Corollary 27.2) -/

namespace QL.Poly

open Matrix QL.Ball

variable {Γ : Ctx} {m : Γ.ι → ℕ} {x τ R : Γ.ι → ℚ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}

@[poly] theorem listDen (hm : Poly Γ m) (hτ : Poly Γ τ) (hR : Poly Γ R) : Poly Γ fun i => listDen (m i) (τ i) (R i) :=
  have brief := (((Brief.const 4).mul (.of_poly hm.rat_natCast)).mul (.of_poly hR)).div
    ((Brief.of_poly hτ).pow (.const 2))
  (brief.resize
    ((((const 4).rat_mul hm.rat_natCast).rat_mul hR).rat_div (hτ.rat_pow (const (UnaryNumber.mk 2))))).sqrtUp

@[poly] theorem listBound (hτ : Poly Γ τ) (hR : Poly Γ R) : Poly Γ fun i => listBound (τ i) (R i) :=
  have brief := Brief.of_poly hτ
  ((Brief.one.div brief).max ((Brief.of_poly hR).add (Brief.one.div ((Brief.const 4).mul brief)))).resize
    (((const 1).rat_div hτ).rat_max (hR.rat_add ((const 1).rat_div ((const 4).rat_mul hτ))))

/-- The number `τ = 1/(10 m)` of Corollary 27.2. -/
theorem tenth (hm : PolyU Γ m) : Poly Γ fun i => (1 / (10 * m i) : ℚ) :=
  (Brief.one.div ((Brief.const 10).mul (.natCast hm.bd))).resize (by poly)

/-- The error bound `ε/(2 m + 1)` for one target. -/
theorem div_shifts (hm : PolyU Γ m) (hx : Poly Γ x) : Poly Γ fun i => x i / (2 * m i + 1) :=
  ((Brief.of_poly hx).div (((Brief.const 2).mul (.natCast hm.bd)).add .one)).resize (by poly)

/-- `R₁²` for `R₁ = 12 m`. -/
theorem twelve_sq (hm : PolyU Γ m) : Poly Γ fun i => ((12 * m i) ^ 2 : ℚ) :=
  (((Brief.const 12).mul (.natCast hm.bd)).pow (.const 2)).resize (by poly)

/-- The test, when the form over `ℚ` and the square of the radius are at hand. -/
theorem passing {test : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ × ℚ} {l : ∀ i, List (Fin (m i) → ℚ)} (held : Poly Γ test)
    (hl : Poly Γ l) : Poly Γ fun i => passing (test i) (l i) :=
  hl.list_filter ((held.fst.weaken.quad var).rat_le held.snd.weaken).decide

@[poly] theorem retain {l : ∀ i, List (Fin (m i) → ℚ)} (hG : Poly Γ G) (hx : Poly Γ x) (hl : Poly Γ l) :
    Poly Γ fun i => retain (G i) (x i) (l i) :=
  (hG.matrix_intCast.mk (hx.rat_pow (const (UnaryNumber.mk 2)))).share fun held => passing held hl.weaken

/-! ### Step 1 of Corollary 27.2 -/

section
variable {g : ∀ i, Fin (m i) → ℚ} {D k : ∀ i, Fin (m i) → ℕ} {e w : ∀ i, Fin (m i) → Fin (m i) → ℚ} (hm : PolyU Γ m)
include hm

/-- The numbers `D_i`. -/
theorem shiftDen (hg : Poly Γ g) : Poly Γ fun i l => 8 * ⌈4 * m i * g i l⌉₊ := by
  have rank := PolyEnum.fin hm
  poly

/-- The numbers `k_i`. -/
theorem shiftNum (hg : Poly Γ g) (hD : Poly Γ D) : Poly Γ fun i l => QL.sqrtUp (D i l ^ 2 / (4 * m i * g i l)) := by
  have rank := PolyEnum.fin hm
  poly

/-- The vectors `w_i`. -/
theorem shiftVec (he : Poly Γ e) (hD : Poly Γ D) (hk : Poly Γ k) : Poly Γ fun i l => (k i l / D i l : ℚ) • e i l := by
  have rank := PolyEnum.fin hm
  poly

/-- The shifts. -/
theorem signed (hw : Poly Γ w) : Poly Γ fun i (j : Fin (2 * m i + 1)) => signed (w i) j := by
  have rank := PolyEnum.fin hm
  have count : PolyU Γ fun i => 2 * m i + 1 := by poly
  have sign (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by simp [neg_one_pow_eq_ite, Nat.even_iff]
  refine lam (.fin count) ?_
  simp only [Ball.signed, sign]
  poly

end

end QL.Poly

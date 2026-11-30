/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decoder.Lattices
public import QL.P01.Sampler.Shape
import QL.P01.Part1.Examples
import QL.Num.Logs.Basic

/-! # The running text and the examples of Sections 6 and 7

As in `QL.P01.Decoder.Lattices`, the space `Λ'_ℚ ⊕ ℚ e₀` has the basis `(e₀, e_1, …, e_m)`, on which the extended form
has the Gram matrix `border ϑ 0 0 G`, and `J` has the basis `(x₀ + e₀, e_1, …, e_m)`, the rows of `border 1 x₀ 0 1`. -/

public section

namespace QL.Part1

open Matrix QL.Decoder QL.Sampler

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}

/-! ## The introduction of Section 6 -/

theorem mem_dualLat_iff (hG : Matrix.PosDef G) {t : Fin m → ℚ} : t ∈ Pair.dualLat G ↔ ∃ p, ratM G *ᵥ t = ratV p := by
  rw [Pair.mem_dualLat hG]
  refine exists_congr fun p => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]
  · rw [← h, inv_mulVec_cancel _ hG.map_intCast.isUnit_det]

private theorem existsUnique_add_eq_int (x : ℚ) : ∃! ϑ, ϑ ∈ Set.Ioc (0 : ℚ) 1 ∧ ∃ n : ℤ, x + ϑ = n := by
  obtain ⟨n, mem, unique⟩ := existsUnique_add_zsmul_mem_Ioc one_pos (-x) 0
  refine ⟨-x + n, ⟨by simpa using mem, n, by ring⟩, fun ϑ ⟨mem', n', sum⟩ => ?_⟩
  rw [← unique n' (by simpa [← sum] using mem'), ← sum, neg_add_cancel_left]

/-- The integer `b(x, x) + ϑ` lies strictly between `0` and `2` if `b(x, x) < 1`. -/
private theorem quad_lt_one_iff {t : Fin m → ℚ} {ϑ : ℚ} {p : Fin m → ℤ} {n : ℤ} (h : Glue G t ϑ p n) (hϑ : ϑ ≤ 1)
    (y : Fin m → ℤ) : quad (ratM G) (t + ratV y) < 1 ↔ quad (ratM G) (t + ratV y) = 1 - ϑ := by
  refine ⟨fun short => ?_, fun e => by linarith [h.pos]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = quad (ratM G) (t + ratV y) + ϑ := ⟨_, h.quad_cons y⟩
  have pos : (0 : ℚ) < k := by linarith [h.form.map_intCast.quad_nonneg (t + ratV y), h.pos]
  have lt_two : (k : ℚ) < 2 := by linarith
  obtain rfl : k = 1 := by
    norm_cast at pos lt_two
    omega
  exact eq_sub_of_add_eq (hk.symm.trans Int.cast_one)

/-- PAPER. Section 6, introduction: for `t ∈ Λ♯`, with the products `p`, there is exactly one `ϑ ∈ (0, 1]` with
`b(t, t) + ϑ ∈ ℤ`; Lemma 6.1 applies to `Λ' = Λ`, `x₀ = t` and `ϑ`, and `x ↦ x + e₀` is a bijection of the elements of
`t + Λ` of norm less than `1` onto the vectors of norm one in the coset `t + e₀ + Λ` of the integral lattice `J` of rank
`m + 1`. -/
theorem short_coset {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) {t : Fin m → ℚ} {p : Fin m → ℤ}
    (hp : ratM G *ᵥ t = ratV p) :
    (∃! ϑ, ϑ ∈ Set.Ioc (0 : ℚ) 1 ∧ ∃ n : ℤ, quad (ratM G) t + ϑ = n) ∧
      ∀ ϑ ∈ Set.Ioc (0 : ℚ) 1, ∀ n : ℤ, quad (ratM G) t + ϑ = n → Glue G t ϑ p n ∧ Matrix.PosDef (border n p p G) ∧
        Set.BijOn (vecCons 1) {y : Fin m → ℤ | quad (ratM G) (t + ratV y) < 1}
          {u | u 0 = 1 ∧ quad (border n p p G) u = 1} := by
  refine ⟨existsUnique_add_eq_int _, fun ϑ hϑ n hn => ?_⟩
  have glue : Glue G t ϑ p n := ⟨hG, hp, hϑ.1, hn⟩
  refine ⟨glue, glue.isForm, ?_⟩
  simpa only [quad_lt_one_iff glue hϑ.2] using glue.bijOn_units

/-- PAPER. Section 6, introduction: for `t' ∈ (1/q) Λ♯` the sublattice `Λ'` has index at most `q`, and the cosets of
`Λ'` in `t' + Λ` lie in `Λ'♯`, so that Lemma 6.1 applies to them. -/
theorem index_integralOn {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {q : ℕ} (hq : 0 < q) {t' : Fin m → ℚ} {p : Fin m → ℤ}
    (hp : ratM G *ᵥ (q : ℚ) • t' = ratV p) : (integralOn G t').toAddSubgroup.index ∈ Set.Icc 1 q ∧
      ∀ y, ∀ u ∈ integralOn G t', ∃ n : ℤ, (ratM G).bilin (ratV u) (t' + ratV y) = n := by
  refine ⟨index_integralOn_mem hq hp, fun y u ⟨n, hn⟩ => ⟨n + G.bilin u y, ?_⟩⟩
  rw [map_add, hn, bilin_map, eq_intCast, Int.cast_add]

/-! ## Gluing -/

/-- PAPER. After Lemma 6.1: if `x₀` has the order `k` in `Λ'♯/Λ' ⊆ Λ'_ℚ/Λ'`, then `J` is obtained from its sublattice
`Λ' ⊥ ℤ k e₀`, of index `k`, by adjoining the glue vector `x₀ + e₀`. -/
theorem gluing {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {x₀ : Fin m → ℚ} {ϑ : ℚ} {p : Fin m → ℤ} {n : ℤ}
    (h : Glue G x₀ ϑ p n) {k : ℕ} (hk : k = addOrderOf (x₀ : (Fin m → ℚ) ⧸ (integerVectors _).toAddSubgroup)) :
    0 < k ∧ adjoin k 0 ≤ adjoin 1 x₀ ∧ (adjoin k 0).relIndex (adjoin 1 x₀) = k ∧
      adjoin k 0 ⊔ .zmultiples (vecCons 1 x₀) = adjoin 1 x₀ ∧
      ∀ y, (border ϑ 0 0 (ratM G)).bilin (vecCons 0 y) (vecCons (k : ℚ) 0) = 0 := by
  have dvd_iff (a : ℤ) : (k : ℤ) ∣ a ↔ a • x₀ ∈ integerVectors _ := by
    rw [hk, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    rfl
  have det_smul : ratV (G.adjugate *ᵥ p) = G.det • x₀ := by
    rw [castVec_mulVec, ← h.dual, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul]
    ext
    simp [mulVec, dotProduct, Matrix.intCast_apply]
  have pos : 0 < k := Nat.pos_of_ne_zero fun zero => h.form.det_pos.ne' <| by
    simpa [zero] using (dvd_iff _).2 (mem_integerVectors_iff_ratV.2 ⟨_, det_smul⟩)
  have glue : vecCons 1 x₀ ∈ adjoin 1 x₀ := ⟨1, by simp⟩
  let first : (Fin (m + 1) → ℚ) →+ ℚ := Pi.evalAddMonoidHom _ 0
  have sub_eq : adjoin k 0 = adjoin 1 x₀ ⊓ (AddSubgroup.zmultiples (k : ℚ)).comap first := by
    ext z
    constructor
    · rintro ⟨a, first_eq, mem⟩
      have tail_mem : vecTail z - (a * k) • x₀ ∈ integerVectors _ :=
        sub_mem (by simpa using mem) ((dvd_iff _).1 (dvd_mul_left ..))
      exact ⟨⟨a * k, by simpa using first_eq, tail_mem⟩, a, by simpa using! first_eq.symm⟩
    · rintro ⟨⟨a, first_eq, mem⟩, b, multiple⟩
      have dvd : (k : ℤ) ∣ a := Dvd.intro_left b (by simpa [← Int.cast_inj (α := ℚ)] using! multiple.trans first_eq)
      exact ⟨b, by simpa using! multiple.symm, by simpa using add_mem mem ((dvd_iff a).1 dvd)⟩
  have image : (adjoin 1 x₀).map first = .map (Int.castAddHom ℚ) ⊤ := by
    ext t
    constructor
    · rintro ⟨z, ⟨a, first_eq, -⟩, rfl⟩
      exact ⟨a, trivial, by simpa using! first_eq.symm⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨_, zsmul_mem glue a, by simp [first]⟩
  have index_int : (AddSubgroup.zmultiples (k : ℚ)).relIndex (.map (Int.castAddHom ℚ) ⊤) = k := by
    rw [show (k : ℚ) = Int.castAddHom ℚ k by simp, ← AddMonoidHom.map_zmultiples,
      AddSubgroup.relIndex_map_map_of_injective _ _ Int.cast_injective, AddSubgroup.relIndex_top_right,
      Int.index_zmultiples, Int.natAbs_natCast]
  have index : (adjoin k 0).relIndex (adjoin 1 x₀) = k := by
    rw [sub_eq, AddSubgroup.inf_relIndex_left, AddSubgroup.relIndex_comap, image, index_int]
  have le : adjoin k 0 ≤ adjoin 1 x₀ := sub_eq.trans_le inf_le_left
  refine ⟨pos, le, index, le_antisymm (sup_le le (AddSubgroup.zmultiples_le_of_mem glue)) ?_,
    fun y => by simp [bilin_apply]⟩
  rintro z ⟨a, first_eq, mem⟩
  rw [← sub_add_cancel z (a • vecCons 1 x₀)]
  exact AddSubgroup.add_mem_sup ⟨0, by simp [first_eq], by simpa using mem⟩ ⟨a, rfl⟩

/-! ## The examples -/

private theorem quad_ten (z : Fin 1 → ℚ) : quad (ratM !![10]) z = 10 * z 0 ^ 2 := by
  simp [quad_apply, mulVec, dotProduct]
  ring

private theorem isForm_ten : Matrix.PosDef !![(10 : ℤ)] := isForm_one (by decide)

/-- PAPER. Example 6.2: `Λ = ℤ e` with `b(e, e) = 10`, `t = 21/10 e`. A point lies in `Λ♯` if its product with `e` is an
integer `p`. The Gram matrix of `J` is printed for the basis `(e, t + e₀)`. -/
theorem example_error : Matrix.PosDef !![(10 : ℤ)] ∧
    (∀ y, (∃ p, ratM !![10] *ᵥ y = ratV p) ↔ ∃ n : ℤ, y = ![(n : ℚ) / 10]) ∧
    (∃ p, ratM !![10] *ᵥ ![21 / 10] = ratV p) ∧ quad (ratM !![10]) ![21 / 10] = 44.1 ∧
    (∀ y : Fin 1 → ℤ, (∃ n : ℤ, quad (ratM !![10]) (![21 / 10] + ratV y) = 44.1 + n) ∧
      ∃ n : ℤ, quad (ratM !![10]) (![21 / 10] + ratV y) = 1 / 10 + n) ∧
    (∀ z, IsError !![10] ![21 / 10] z → quad (ratM !![10]) z = 1 / 10 ∧ quad (ratM !![10]) z = 1 - 9 / 10) ∧
    Glue !![10] ![21 / 10] (9 / 10) ![21] 45 ∧
    !![0, 1; 1, 21 / 10] * border (9 / 10) 0 0 (ratM !![10]) * !![0, 1; 1, 21 / 10]ᵀ = ratM !![10, 21; 21, 45] ∧
    Matrix.PosDef !![(10 : ℤ), 21; 21, 45] ∧ ![-2, 1] ᵥ* !![0, 1; 1, 21 / 10] = vecCons (1 : ℚ) ![1 / 10] ∧
    quad !![(10 : ℤ), 21; 21, 45] ![-2, 1] = 4 * 10 - 4 * 21 + 45 ∧ 4 * 10 - 4 * 21 + 45 = (1 : ℤ) ∧
    IsError !![10] ![21 / 10] ![1 / 10] ∧ ![21 / 10] - ![1 / 10] = ratV ![2] := by
  have dual (y) : (∃ p, ratM !![10] *ᵥ y = ratV p) ↔ ∃ n : ℤ, y = ![(n : ℚ) / 10] := by
    simp [funext_iff, mulVec, dotProduct, ratV, eq_div_iff, mul_comm,
      Fin.exists_fin_succ_pi]
  have coset (y : Fin 1 → ℤ) :
      quad (ratM !![10]) (![21 / 10] + ratV y) = 1 / 10 + (44 + 42 * y 0 + 10 * y 0 ^ 2 : ℤ) := by
    simp [quad_ten, vecHead]
    ring
  have glue : Glue !![10] ![21 / 10] (9 / 10) ![21] 45 := by
    refine ⟨isForm_ten, ?_, by norm_num, by norm_num [quad_ten]⟩
    ext i
    simp [mulVec, dotProduct, ratV]
    norm_num
  refine ⟨isForm_ten, dual, (dual _).2 ⟨21, by norm_num⟩, by norm_num [quad_ten], fun y => ⟨?coset, _, coset y⟩, ?error,
    glue, ?gram, ?form, ?coords, by decide, rfl, ⟨⟨![-2], ?close⟩, by norm_num [quad_ten]⟩, ?point⟩
  case coset =>
    refine ⟨42 * y 0 + 10 * y 0 ^ 2, ?_⟩
    rw [coset]
    push_cast
    ring
  case error =>
    rintro _ ⟨⟨y, rfl⟩, short⟩
    have nonneg : 0 ≤ quad (ratM !![10]) (![21 / 10] + ratV y) := isForm_ten.map_intCast.quad_nonneg _
    rw [coset] at short nonneg ⊢
    generalize 44 + 42 * y 0 + 10 * y 0 ^ 2 = n at *
    have lower : (-1 : ℚ) < n := by linarith
    have upper : (n : ℚ) < 1 := by linarith
    obtain rfl : n = 0 := by
      norm_cast at lower upper
      omega
    norm_num
  case gram =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [border, mul_apply, vecMul, dotProduct, Fin.sum_univ_succ, vecHead, vecTail]
  case form =>
    convert glue.isForm.submatrix (Equiv.swap 0 1).injective using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [border]
  all_goals
    ext i
    fin_cases i <;> norm_num [ratV, vecMul, dotProduct]

/-- PAPER. Example 7.6 (it has no label: P01 Section 7.2): for `m = 16` and `ℓ₀ = 2^20` we have `12 m = 192`,
`a = 29826162`, and `ℓ₁ ≤ 96 √a ≈ 2^19`. -/
theorem example_round {G X : Matrix (Fin 16) (Fin 16) ℤ} (h : √(normSq G X) = 2 ^ 20) :
    let a := factorOf false 16 (normSq G X)
    12 * 16 = 192 ∧ a = 29826162 ∧
      (∀ X', IsShortDual ((a : ℤ) • G) X' ((6 * 16) ^ 2) → √(normSq G X') ≤ 96 * √a) ∧
      96 * √a ∈ Set.Icc (2 ^ 19) (2 ^ 19 + 1 / 100) := by
  intro a
  have square : normSq G X = (2 ^ 20) ^ 2 := by
    exact_mod_cast (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).1 h |>.symm.trans (sq _).symm
  have factor_eq : a = 29826162 := by
    rw [show a = _ from ite_eq_right Bool.false_ne_true, square, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have same : factor G X = a := by rw [factor, factorBy, Fintype.card_fin]
  refine ⟨rfl, factor_eq, fun X' short => ?_, by rw [factor_eq]; constructor <;> logs⟩
  have next_le := normSq_next_le_factor (even := false) (G := G) (X := X) (X' := X')
    ((same.trans factor_eq).ge.trans_lt' (by norm_num)) (by simpa [same] using short)
  rw [Fintype.card_fin, show factorBy false G X = a from same] at next_le
  logs

end QL.Part1

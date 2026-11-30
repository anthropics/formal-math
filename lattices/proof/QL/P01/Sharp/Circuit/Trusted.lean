/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Ideals
import QL.P01.Sharp.Circuit.Bridge
public import QL.P01.Twostep.BWGroup
import QL.Data.ZModule.Vectors
import QL.P01.Pair.Poly
public import QL.P01.Pair.Spec
import QL.P01.Twostep.BarnesWall
import QL.P01.Sieve.Group.ClassState
public import QL.P01.Decoder.Lattices

/-! # The notions of `QLStatement/P01/PartFive` and `QLStatement/P01/Ideals` are those of `QL/P01/Pair` -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Sharp
open scoped Pointwise

variable {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℚ} {g B G : Matrix (Fin r) (Fin r) ℤ}

theorem isFrame_sharp_iff (hG : Matrix.PosDef G) {X : Matrix (Fin r) (Fin r) ℤ} {R : ℚ} :
    IsFrame (ratM G) (dualLat G) (dualRows G X) R ↔ Decoder.IsGsDual G X R := by
  refine ⟨fun h => ⟨?_, fun i => gram_dualRows hG X ▸ h.gsSq_le hG.map_intCast i⟩, (·.isFrame hG)⟩
  rw [← Int.cast_ne_zero (α := ℚ), Int.cast_det, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  exact .of_comp (ratM G)⁻¹.mulVecLin h.indep

theorem ratL_rows {ι : Type} {n : ℕ} (B : Fin n → ι → ℤ) : ratL (rows B) = rows fun j => ratV (B j) :=
  (Submodule.map_span ..).trans (congrArg _ (Set.range_comp ..).symm)

private theorem rows_eq_range : rows B = LinearMap.range Bᵀ.mulVecLin := (range_mulVecLin _).symm

theorem kOf_rows : kOf ℤ^r (ratL (rows B)) = max 1 (rankTwo B) := by
  rw [kOf, rows_eq_range, ← ratL_top, ratL, ratL, Submodule.map_top]
  exact congrArg _ ((dimTwo_map ratV_injective _).trans (rank_transpose _))

theorem isIsometry_iff : IsIsometry S S' g ↔ Pair.IsIsometry S (integerVectors _) S' (integerVectors _) (ratM g) :=
  ⟨fun h => ⟨h.2, act_std_iff.2 h.1⟩, fun h => ⟨act_std_iff.1 h.2, h.1⟩⟩

/-- The discriminant group in the coordinates of the dual basis. -/
theorem disc_equiv (hG : Matrix.PosDef G) :
    Nonempty (((Fin r → ℤ) ⧸ rows G) ≃+ BW.Disc (ratM G) (integerVectors _)) := by
  refine ⟨(Submodule.Quotient.equiv _ _ (Sieve.dualVec hG) (Submodule.ext fun y => ?_)).toAddEquiv⟩
  rw [rows_eq_range, hG.isSymm.eq]
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact mem_integerVectors_iff_ratV.2 ⟨u, (Sieve.ofDual_mulVec hG u).symm⟩
  · obtain ⟨u, e⟩ := mem_integerVectors_iff_ratV.1 hy
    exact ⟨_, ⟨u, rfl⟩, Subtype.ext ((Sieve.ofDual_mulVec hG u).trans e)⟩

/-- A basis `b` of `Λ` maps `Λ` with `c ⟨·,·⟩` isometrically onto `ℤ^r` with the Gram matrix `G`. -/
private theorem isIsometry_of_basis {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Submodule ℤ (ι → ℚ)} [Λ.IsLattice ℚ]
    {b : Fin r → ι → ℤ} (hB : IsBasis (fun i => ratV (b i)) Λ ℚ) {c : ℚ} (hc : 0 < c)
    (hG : ∀ i j, G i j = c * (b i ⬝ᵥ b j : ℤ)) : Matrix.PosDef G ∧ ∃ E, Pair.IsIsometry (c • 1) Λ (ratM G)
    (integerVectors _) E := by
  obtain ⟨E, e₁, e₂⟩ := hB.exists_inv
  have form : (of fun i => ratV (b i))ᵀᵀ * (c • 1 : Matrix _ _ ℚ) * (of fun i => ratV (b i))ᵀ = ratM G := by
    ext i k
    simp [hG, mul_apply, dotProduct, Finset.mul_sum, mul_assoc]
  have pos := posDef_conj (PosDef.one.smul hc) e₁
  rw [form] at pos
  have iso : Pair.IsIsometry (ratM G) (integerVectors _) (c • 1) Λ _ := ⟨form, hB.act_std⟩
  exact ⟨posDef_map_intCast_iff.1 pos, E, iso.inv e₁ e₂⟩

theorem isBW {l : ℕ} (h : IsBarnesWall l G) : Matrix.PosDef G ∧ BW.IsBW l (ratM G) (integerVectors _) := by
  obtain ⟨s, b, c, hs, hb, mem, hc, hG⟩ := h
  obtain ⟨Λ, hΛ, lat, e⟩ : ∃ Λ ∈ ({BW.lat l, BW.lat' l} : Set _), Λ.IsLattice ℚ ∧ ratL (rows b) = Λ := by
    have key {Λ : Submodule ℤ (BW.Idx l → ℚ)} (le : Λ ≤ integerVectors _) (h : ∀ x, x ∈ rows b ↔ ratV x ∈ Λ) :
        ratL (rows b) = Λ := by
      obtain ⟨Q, rfl⟩ := exists_ratL_eq le
      exact congrArg _ (Submodule.ext fun x => (h x).trans ratV_mem_ratL)
    simp only [BW.bw_parts.mem] at mem
    rcases hs with rfl | rfl
    · exact ⟨_, .inl rfl, inferInstance, key (fun _ ⟨y, _, h⟩ u => ⟨_, (h u).2⟩) fun x => by
        simpa [← Pi.zero_def] using! mem x⟩
    · exact ⟨_, .inr rfl, inferInstance, key (fun _ ⟨y, _, h⟩ u => ⟨_, (h u).2⟩) fun x => by
        simpa [← Pi.zero_def] using! mem x⟩
  have hB : IsBasis (fun i => ratV (b i)) Λ ℚ :=
    ⟨(LinearIndependent.iff_fractionRing ℤ ℚ).1 (hb.map' ratV
      (LinearMap.ker_eq_bot.2 ratV_injective)), (ratL_rows b).symm.trans e⟩
  obtain ⟨pos, iso⟩ := isIsometry_of_basis hB hc hG
  exact ⟨pos, c, hc, Λ, hΛ, iso⟩

/-- Theorem 31.7 (c), in the form of `QLStatement/P01/PartFive`. -/
theorem barnesWallSpans : BarnesWallSpans := by
  rintro j hj G h ⟨d⟩
  obtain ⟨pos, h⟩ := isBW h
  obtain ⟨d'⟩ := disc_equiv pos
  exact BW.absIrr_Osh hj h std_le_sharp ⟨d'.symm.trans d⟩

/-- PAPER. After Theorem 31.7: the lattices `X` in (c) are `2`-modular, that is, isometric to `X♯` with twice the
form. -/
theorem IsBarnesWall.two_modular {j : ℕ} (hj : 1 ≤ j) {G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ}
    (h : IsBarnesWall (2 * j) G) (scaled : Nonempty (((Fin (4 ^ j) → ℤ) ⧸ rows G) ≃+ (Fin (4 ^ j / 2) → ZMod 2))) :
    ∃ φ, Pair.IsIsometry (ratM G) (integerVectors _) ((2 : ℚ) • ratM G) (Pair.sharp (ratM G) (integerVectors _)) φ := by
  obtain ⟨d⟩ := scaled
  obtain ⟨pos, h⟩ := isBW h
  obtain ⟨d'⟩ := disc_equiv pos
  exact BW.two_modular hj h std_le_sharp ⟨d'.symm.trans d⟩

/-- Every Barnes-Wall lattice of rank `4^j` can be scaled as in Theorem 31.7 (c). -/
theorem IsBarnesWall.exists_scale {j : ℕ} (hj : 1 ≤ j) {G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ}
    (h : IsBarnesWall (2 * j) G) : ∃ (c : ℚ) (G' : Matrix _ _ ℤ), 0 < c ∧ c • ratM G = ratM G' ∧
      IsBarnesWall (2 * j) G' ∧ Nonempty (((Fin (4 ^ j) → ℤ) ⧸ rows G') ≃+ (Fin (4 ^ j / 2) → ZMod 2)) := by
  obtain ⟨c, hc, integral, ⟨d⟩⟩ := (isBW h).2.exists_scale (by omega) (even_two_mul j)
  choose G' hG' using fun i k => Pair.mem_sharp.1 (integral (single_mem_integerVectors i)) _
    (single_mem_integerVectors k)
  have scaled : c • ratM G = ratM (of G') := Matrix.ext fun i k => by simpa [bilin_apply] using hG' i k
  obtain ⟨s, b, c₀, hs, hb, mem, hc₀, gram⟩ := h
  have bw : IsBarnesWall (2 * j) (of G') := ⟨s, b, c * c₀, hs, hb, mem, mul_pos hc hc₀, fun i k => by
    rw [mul_assoc, ← gram]
    exact (congrFun₂ scaled i k).symm⟩
  obtain ⟨d'⟩ := disc_equiv (isBW bw).1
  exact ⟨c, of G', hc, scaled, bw, ⟨d'.trans (pow_mul 2 2 j ▸ scaled ▸ d :)⟩⟩

/-- The coordinates of the basis `2^⌈|S|/2⌉ u_S` of `L_(2j)` are at most `2^j`. -/
private theorem abs_basis_le {j : ℕ} (s u : BW.Idx (2 * j)) :
    |((2 ^ ((BW.wt s + 1) / 2) : ℚ) • (BW.uMat (2 * j) ℚ).col s) u| ≤ 2 ^ j := by
  have wt_le : BW.wt s ≤ 2 * j := by
    simpa [BW.wt] using Finset.sum_le_card_nsmul Finset.univ (fun i => (s i : ℕ)) 1 fun i _ => Nat.le_of_lt_succ (s i).2
  have entry (a b : Fin 2) : |(!![1, 1; 1, 0] : Matrix _ _ ℚ) a b| ≤ 1 := by fin_cases a <;> fin_cases b <;> simp
  have unit : |BW.uMat (2 * j) ℚ u s| ≤ 1 := by
    rw [BW.uMat, tensorMatrixOfFamily, of_apply, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => entry (u i) (s i)
  calc _ = 2 ^ ((BW.wt s + 1) / 2) * |BW.uMat (2 * j) ℚ u s| := by simp [abs_mul]
    _ ≤ 2 ^ j * 1 := by gcongr <;> num
    _ = _ := mul_one _

/-- The hypotheses of Theorem 31.7 (c) are met in every rank `4^j`, by `L_(2j)` with the form of Lemma 41.5 (c); the
entries of the Gram matrix are at most `16^j`. -/
theorem exists_barnesWall {j : ℕ} (hj : 1 ≤ j) : ∃ G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ, IsBarnesWall (2 * j) G ∧
    Nonempty (((Fin (4 ^ j) → ℤ) ⧸ rows G) ≃+ (Fin (4 ^ j / 2) → ZMod 2)) ∧ ∀ i k, |G i k| ≤ 16 ^ j := by
  have rank : 2 ^ (2 * j) = 4 ^ j := pow_mul ..
  let e : Fin (4 ^ j) ≃ BW.Idx (2 * j) := Fintype.equivOfCardEq (by simp [rank])
  obtain ⟨indep, span⟩ := BW.isBasis_lat (l := 2 * j)
  rw [← spannedLattice_comp_of_surjective _ e.surjective] at span
  have mem (i) := span.le (Submodule.subset_span ⟨i, rfl⟩)
  choose y _ hy using mem
  let b (i : Fin (4 ^ j)) (u : BW.Idx (2 * j)) : ℤ := (y i u).re
  have hB : IsBasis (fun i => ratV (b i)) (BW.lat (2 * j)) ℚ := by
    rw [show (fun i => ratV (b i)) = _ from funext₂ fun i u => (hy i u).2.symm]
    exact ⟨indep.comp e e.injective, span⟩
  have basis_mem (i) : ratV (b i) ∈ BW.lat (2 * j) := hB.mem i
  choose G hG using fun i k => Pair.mem_sharp.1 (BW.sharp_lat.1 (basis_mem i)) _ (basis_mem k)
  have gram (i k) : of G i k = (1 / 2 ^ ((2 * j + 1) / 2) : ℚ) * (b i ⬝ᵥ b k : ℤ) := by
    simp [← hG, BW.form, dotProduct, Finset.mul_sum, mul_left_comm]
  obtain ⟨pos, E, iso⟩ := isIsometry_of_basis hB (by positivity) gram
  obtain ⟨d⟩ := disc_equiv pos
  obtain ⟨-, ⟨d'⟩⟩ := BW.disc_equiv BW.posDef_form iso
  obtain ⟨d''⟩ := BW.disc_even (l := 2 * j) (by omega) (even_two_mul j)
  refine ⟨of G, ⟨1, b, _, .inl rfl, ?_, fun x => ?_, by positivity, gram⟩, ⟨d.trans (d'.symm.trans (rank ▸ d''))⟩,
    fun i k => ?_⟩
  · exact .of_comp ratV ((LinearIndependent.iff_fractionRing ℤ ℚ).2 hB.indep)
  · rw [BW.bw_parts.mem, ← ratV_mem_ratL, ratL_rows, Iso.rows]
    simpa [← Pi.zero_def] using hB.spannedLattice_eq ▸ Iff.rfl
  · have small (i u) : |(b i u : ℚ)| ≤ 2 ^ j := (hy i u).2 ▸ abs_basis_le (e i) u
    have scale : (1 / 2 ^ ((2 * j + 1) / 2) : ℚ) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
    rw [← Int.cast_le (R := ℚ), Int.cast_abs, gram, abs_mul, abs_of_pos (by positivity), dotProduct]
    push_cast
    calc _ ≤ 1 * ∑ u, |(b i u : ℚ) * b k u| := by gcongr; exact Finset.abs_sum_le_sum_abs ..
      _ ≤ 1 * ∑ _ : BW.Idx (2 * j), 2 ^ j * 2 ^ j := by simp only [abs_mul]; gcongr <;> exact small ..
      _ = 16 ^ j := by simp [pow_mul, ← mul_pow]; norm_num

theorem valid_endStr {Ω : List (List (Matrix (Fin r) (Fin r) ℚ))} (h : [] ∉ Ω) : (endStr Ω).Valid := by
  simpa [EndStr.Valid, endStr] using fun l hl (e : l = []) => h (e ▸ hl)

end QL.Iso


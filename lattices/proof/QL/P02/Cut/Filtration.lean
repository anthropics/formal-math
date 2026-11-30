/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Smoothing.Closure
public import QL.P02.Background.Basic
import QL.Algo.Lattice.Basis.Lists
import QL.Num.Logs.Basic
import QL.Lattice.Filtration.Profile
import QL.Lattice.Geometry.Transference
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Reduce.Reduced
import QL.Comb.Segments

/-! # Paper 2, Section 3: the smoothing filtration -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {X X' L : Submodule ℤ F} {ε s s' μ γ : ℝ} {k i : ℕ}

section
omit [FiniteDimensional ℝ F]

theorem smoothTerm_le (ε : ℝ) (X : Submodule ℤ F) (s : ℝ) : smoothTerm ε X s ≤ X := sSup_le fun _ h => h.1

theorem isLat_smoothTerm (h : IsDiscreteLattice X) (ε s : ℝ) : IsDiscreteLattice (smoothTerm ε X s) :=
  h.mono (smoothTerm_le ε X s)

theorem le_smoothTerm_of_isSmooth (le : X' ≤ X) (h' : IsSmooth ε s X') : X' ≤ smoothTerm ε X s := le_sSup ⟨le, h'⟩

end

/-- A smooth sublattice of the largest rank. -/
private theorem exists_rk_max (h : IsDiscreteLattice X) (ε s : ℝ) :
    ∃ Λ₀ ≤ X, IsSmooth ε s Λ₀ ∧ ∀ Λ ≤ X, IsSmooth ε s Λ → latticeRank Λ ≤ latticeRank Λ₀ := by
  set S := {Λ | Λ ≤ X ∧ IsSmooth ε s Λ}
  have bdd : BddAbove (latticeRank '' S) := ⟨latticeRank X, Set.forall_mem_image.2 fun _ hΛ => h.rk_mono hΛ.1⟩
  have ne : (latticeRank '' S).Nonempty := ⟨_, ⊥, ⟨bot_le, isSmooth_bot ε s⟩, rfl⟩
  obtain ⟨Λ₀, ⟨le, smooth⟩, e⟩ := Nat.sSup_mem ne bdd
  exact ⟨Λ₀, le, smooth, fun Λ hΛ hΛ' => e ▸ le_csSup bdd ⟨Λ, ⟨hΛ, hΛ'⟩, rfl⟩⟩

/-- Its saturation is the largest smooth sublattice. -/
private theorem exists_greatest (hε : 0 < ε) (h : IsDiscreteLattice X) (hs : 0 < s) :
    ∃ Λ, IsSaturated Λ X ∧ IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} Λ := by
  obtain ⟨Λ₀, le, smooth, top⟩ := exists_rk_max h ε s
  have sat := (satOf X Λ₀).2
  refine ⟨_, sat, ⟨sat.le, smooth.of_rk_eq hε hs (h.mono sat.le) (le_satOf le) (h.rk_satOf le).symm⟩, ?_⟩
  rintro Λ' ⟨le', smooth'⟩ x hx
  have sup : IsDiscreteLattice (Λ₀ ⊔ Λ') := h.mono (sup_le le le')
  have rk_sup : latticeRank (Λ₀ ⊔ Λ') ≤ latticeRank Λ₀ := top _ (sup_le le le') (smooth.sup hε hs h le le' smooth')
  have span_sup : linearSpan Λ₀ = linearSpan (Λ₀ ⊔ Λ') :=
    sup.linearSpan_eq_of_rk_eq le_sup_left ((sup.rk_mono le_sup_left).antisymm rk_sup)
  exact ⟨le' hx, span_sup.ge (subset_span (mem_sup_right hx))⟩

/-- PAPER. P02 Proposition 3.3, first part; P03 Proposition 4.9, first two sentences: `X_(s)` is the largest `s`-smooth
sublattice, it is primitive, and it grows with `s`. -/
theorem smoothTerm_spec (hε : 0 < ε) (h : IsDiscreteLattice X) (hs : 0 < s) :
    IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} (smoothTerm ε X s) ∧ IsSaturated (smoothTerm ε X s) X ∧
      ∀ s' ≥ s, smoothTerm ε X s ≤ smoothTerm ε X s' := by
  obtain ⟨Λ, sat, greatest⟩ := exists_greatest hε h hs
  obtain rfl : smoothTerm ε X s = Λ := greatest.isLUB.sSup_eq
  exact ⟨greatest, sat, fun _ le =>
    le_smoothTerm_of_isSmooth (smoothTerm_le ..) (greatest.1.2.mono hε hs (isLat_smoothTerm h ε s) le)⟩

/-- PAPER. P02 Proposition 3.3 (a). -/
theorem smoothTerm_contains (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) :
    (∀ x ∈ X, integerSmoothing ε * ‖x‖ ≤ s → x ∈ smoothTerm ε X s) ∧ ∀ X' ≤ X, X' ≠ ⊥ → smoothingParameter ε X' ≤ s →
      X' ≤ smoothTerm ε X s := by
  refine ⟨fun x hx le => ?_, fun X' le h0 le' => ?_⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · exact zero_mem _
    · have line : IsSmooth ε s (span ℤ {x}) := (isSmooth_line hε hε' hs h0).2 le
      exact le_smoothTerm_of_isSmooth ((span_singleton_le_iff_mem ..).2 hx) line (mem_span_singleton_self x)
  · exact le_smoothTerm_of_isSmooth le (isSmooth_of_smoothing_le hε (h.mono le) h0 le')

/-- PAPER. P02 Proposition 3.3 (b). -/
theorem along_smoothTerm (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) :
    (∀ X' ≤ quotientLattice (smoothTerm ε X s) X, IsSmooth ε s X' → X' = ⊥) ∧
      (smoothTerm ε X s ≠ X → s / integerSmoothing ε < successiveMinimum (quotientLattice (smoothTerm ε X s) X) 1) := by
  obtain ⟨greatest, sat, -⟩ := smoothTerm_spec hε h hs
  set N := smoothTerm ε X s
  have trivial X' (le : X' ≤ quotientLattice N X) (h' : IsSmooth ε s X') : X' = ⊥ := by
    have quot : quotientLattice N (preim N X X') = X' := along_preim le
    have smooth : IsSmooth ε s (preim N X X') := .extend hε hs (h.mono inf_le_left)
      (sat.of_le (le_preim sat.le X') inf_le_left) greatest.1.2 (quot.symm ▸ h')
    refine le_bot_iff.1 ?_
    calc X' = quotientLattice N (preim N X X') := quot.symm
      _ ≤ quotientLattice N N := along_mono N (greatest.2 ⟨inf_le_left, smooth⟩)
      _ = ⊥ := along_self N
  refine ⟨trivial, fun ne => ?_⟩
  obtain ⟨x, ⟨mem, x0⟩, e⟩ := (isLeast_lam_one (sat.isLat_along h) (sat.along_eq_bot_iff.not.2 ne)).1
  rw [← e, div_lt_iff₀' (etaZ_pos hε), ← not_le, ← isSmooth_line hε hε' hs x0]
  intro smooth
  have line : span ℤ {x} = ⊥ := trivial _ ((span_singleton_le_iff_mem ..).2 mem) smooth
  exact x0 (by simpa using line)

section
variable (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s)
include hε h hs

theorem isGreatest_smoothTerm : IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} (smoothTerm ε X s) :=
  (smoothTerm_spec hε h hs).1

theorem isSmooth_smoothTerm : IsSmooth ε s (smoothTerm ε X s) := (smoothTerm_spec hε h hs).1.1.2

theorem isSat_smoothTerm : IsSaturated (smoothTerm ε X s) X := (smoothTerm_spec hε h hs).2.1

theorem smoothTerm_mono (le : s ≤ s') : smoothTerm ε X s ≤ smoothTerm ε X s' := (smoothTerm_spec hε h hs).2.2 s' le

theorem rk_smoothTerm_mono (le : s ≤ s') : latticeRank (smoothTerm ε X s) ≤ latticeRank (smoothTerm ε X s') :=
  (isLat_smoothTerm h ε s').rk_mono (smoothTerm_mono hε h hs le)

/-- Two terms of the same rank are equal. -/
theorem smoothTerm_eq_of_rk_le (le : s ≤ s') (e : latticeRank (smoothTerm ε X s') ≤ latticeRank (smoothTerm ε X s)) :
    smoothTerm ε X s' = smoothTerm ε X s :=
  have sat := (isSat_smoothTerm hε h hs).of_le (smoothTerm_mono hε h hs le) (smoothTerm_le ..)
  (sat.eq_of_rk_le (isLat_smoothTerm h ..) e).symm

include hε'

theorem mem_smoothTerm {x : F} (hx : x ∈ X) (le : integerSmoothing ε * ‖x‖ ≤ s) : x ∈ smoothTerm ε X s :=
  (smoothTerm_contains hε hε' h hs).1 x hx le

theorem le_smoothTerm (le : X' ≤ X) (h0 : X' ≠ ⊥) (le' : smoothingParameter ε X' ≤ s) : X' ≤ smoothTerm ε X s :=
  (smoothTerm_contains hε hε' h hs).2 X' le h0 le'

theorem lt_succMin_along_smoothTerm (ne : smoothTerm ε X s ≠ X) :
    s / integerSmoothing ε < successiveMinimum (quotientLattice (smoothTerm ε X s) X) 1 :=
  (along_smoothTerm hε hε' h hs).2 ne

end

theorem rk_smoothTerm_le (h : IsDiscreteLattice X) : latticeRank (smoothTerm ε X s) ≤ latticeRank X :=
  h.rk_mono (smoothTerm_le ..)

/-- A subgroup of `ℤ ⊆ ℝ` is cyclic. -/
private theorem exists_eq_span_int {G : Submodule ℤ ℝ} (le : G ≤ span ℤ {(1 : ℝ)}) : ∃ i : ℤ, G = span ℤ {(i : ℝ)} := by
  let f : ℤ →ₗ[ℤ] ℝ := Algebra.linearMap ℤ ℝ
  obtain ⟨i, e⟩ := (IsPrincipalIdealRing.principal (G.comap f)).principal
  have le_range : G ≤ LinearMap.range f := le.trans ((span_singleton_le_iff_mem ..).2 ⟨1, by simp [f]⟩)
  exact ⟨i, by rw [← map_comap_eq_of_le le_range, e, Submodule.map_span]; simp [f]⟩

/-- If `⟨w, ·⟩` maps an `s`-smooth lattice onto `i ℤ` with `i ≠ 0`, then `η_ε(ℤ) ≤ ‖w‖ s` (proof of Proposition 3.3
(c)). -/
theorem etaZ_le_of_integral (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) (smooth : IsSmooth ε s X)
    {w x : F} (int : ∀ y ∈ X, ∃ z : ℤ, ⟪w, y⟫_ℝ = z) (hx : x ∈ X) (ne : ⟪w, x⟫_ℝ ≠ 0) :
    integerSmoothing ε ≤ ‖w‖ * s := by
  have norm_pos : 0 < ‖w‖ := norm_pos_iff.2 fun w0 => ne (by simp [w0])
  have integral : linearImage (innerₗ F w) X ≤ span ℤ {(1 : ℝ)} := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, e⟩ := int y hy
    exact mem_span_singleton.2 ⟨z, by simpa using e.symm⟩
  obtain ⟨i, e⟩ := exists_eq_span_int integral
  have i0 : i ≠ 0 := by
    rintro rfl
    exact ne (by simpa using e.le ⟨x, hx, rfl⟩)
  have ne : (i : ℝ) ≠ 0 := by exact_mod_cast i0
  have image : IsSmooth ε (‖w‖ * s) (span ℤ {(i : ℝ)}) := smooth.of_img hε hs norm_pos h
    (fun x _ => abs_real_inner_le_norm w x) (isLat_span_singleton ne) e.le fun _ hy => subset_span (e.ge hy)
  have wide : integerSmoothing ε * |(i : ℝ)| ≤ ‖w‖ * s := (isSmooth_line hε hε' (by positivity) ne).1 image
  have one : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs i0
  nlinarith [etaZ_pos hε]

/-- PAPER. P02 Proposition 3.3 (c); P03 Proposition 4.9, last sentence. -/
theorem inner_eq_zero_of_mem_smoothTerm (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) {w : F}
    (hw : w ∈ dual X) (lt : ‖w‖ < integerSmoothing ε / s) :
    ∀ y ∈ smoothTerm ε X s, ⟪w, y⟫_ℝ = 0 := by
  intro y hy
  by_contra ne
  have long : integerSmoothing ε ≤ ‖w‖ * s :=
    etaZ_le_of_integral hε hε' (isLat_smoothTerm h ε s) hs (isSmooth_smoothTerm hε h hs)
    (fun y hy => (mem_dual.1 hw).2 y (smoothTerm_le ε X s hy)) hy ne
  exact lt.not_ge ((div_le_iff₀ hs).2 long)

/-- PAPER. P02 Proposition 3.3 (d). -/
theorem img_smoothTerm_le (hε : 0 < ε) (_hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) (hμ : 0 < μ)
    {A : F →ₗ[ℝ] F'}
    (inj : Disjoint (linearSpan X) (LinearMap.ker A)) (hA : ∀ y ∈ linearSpan (smoothTerm ε X s), ‖A y‖ ≤ μ * ‖y‖) :
    linearImage A (smoothTerm ε X s) ≤ smoothTerm ε (linearImage A X) (μ * s) := by
  have le : linearImage A (smoothTerm ε X s) ≤ linearImage A X := map_mono (smoothTerm_le ε X s)
  refine le_smoothTerm_of_isSmooth le ?_
  exact (isSmooth_smoothTerm hε h hs).of_img hε hs hμ (isLat_smoothTerm h ε s) hA
    ((h.isLat_linearImage inj).mono le) le_rfl fun _ hy => subset_span hy

/-- PAPER. P02 Proposition 3.3 (e). -/
theorem smoothTerm_eq_of_le (hε : 0 < ε) (_hε' : ε < 1) (h : IsDiscreteLattice X) (_hs : 0 < s) (le : X' ≤ X)
    (ge : smoothTerm ε X s ≤ X') (hs' : 0 < s') (le' : s' ≤ s) :
    smoothTerm ε X' s' = smoothTerm ε X s' := by
  apply le_antisymm
  · exact le_smoothTerm_of_isSmooth ((smoothTerm_le ..).trans le) (isSmooth_smoothTerm hε (h.mono le) hs')
  · exact le_smoothTerm_of_isSmooth ((smoothTerm_mono hε h hs' le').trans ge) (isSmooth_smoothTerm hε h hs')

/-- PAPER. P02 Example 3.5, first sentence. -/
theorem smoothTerm_of_orthogonal (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) {b : Fin k → F}
    (hb : IsBasis b X) (orth : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) :
    smoothTerm ε X s = span ℤ (b '' {i | integerSmoothing ε * ‖b i‖ ≤ s}) := by
  have contains : span ℤ (b '' {i | integerSmoothing ε * ‖b i‖ ≤ s}) ≤ smoothTerm ε X s := by
    rw [span_le]
    rintro _ ⟨i, le, rfl⟩
    exact mem_smoothTerm hε hε' h hs (hb.mem i) le
  refine le_antisymm (fun y hy => ?_) contains
  obtain ⟨c, rfl⟩ := hb.mem_iff.1 (smoothTerm_le ε X s hy)
  rw [latticePoint_apply] at hy ⊢
  refine sum_mem fun i _ => ?_
  by_cases le : integerSmoothing ε * ‖b i‖ ≤ s
  · exact smul_mem _ _ (subset_span ⟨i, le, rfl⟩)
  have norm_pos : 0 < ‖b i‖ := norm_pos_iff.2 (hb.indep.ne_zero i)
  set w := (‖b i‖ ^ 2)⁻¹ • b i
  have coeff (c : Fin k → ℤ) : ⟪w, ∑ j, c j • b j⟫_ℝ = c i := by
    rw [inner_sum, Finset.sum_eq_single i (fun j _ ne => ?_) (by simp)] <;>
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right]
    · rw [real_inner_self_eq_norm_sq]
      field_simp
    · simp [orth i j ne.symm]
  have mem_dual : w ∈ dual X := by
    refine mem_dual.2 ⟨smul_mem _ _ (subset_span (hb.mem i)), fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := hb.mem_iff.1 hy
    exact ⟨_, coeff c⟩
  have short : ‖w‖ < integerSmoothing ε / s := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm]
    logs [not_le.1 le]
  have zero : (c i : ℝ) = 0 := coeff c ▸ inner_eq_zero_of_mem_smoothTerm hε hε' h hs mem_dual short _ hy
  simp [Int.cast_eq_zero.1 zero]

/-- The step in the proof of Lemma 3.7 (a): a last basis vector with a long Gram-Schmidt vector can be removed. -/
private theorem smoothTerm_le_init (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s) {b : Fin (k + 1) → F} (hb : IsBasis b X)
    (lt : s < integerSmoothing ε * ‖gramSchmidt ℝ b (.last k)‖) :
    smoothTerm ε X s ≤ spannedLattice (b ∘ Fin.castLE k.le_succ) := by
  intro y hy
  have gs_pos : 0 < ‖gramSchmidt ℝ b (.last k)‖ := norm_pos_iff.2 (gramSchmidt_ne_zero (.last k) hb.indep)
  have short : ‖dualFamily b (.last k)‖ < integerSmoothing ε / s := by
    rw [dualFamily_last hb.indep, norm_smul, norm_inv, norm_pow, norm_norm]
    logs
  have zero : ⟪dualFamily b (.last k), y⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_smoothTerm hε hε' hb.isLat hs (hb.dual.mem (.last k)) short y hy
  have mem : y ∈ spannedLattice b := hb.spannedLattice_eq.ge (smoothTerm_le ε X s hy)
  rw [spannedLattice, Fin.range_eq_insert_last, mem_span_insert] at mem
  obtain ⟨z, y', hy', rfl⟩ := mem
  rw [dualFamily_last hb.indep, real_inner_smul_left, inner_add_right,
    inner_gramSchmidtVector_eq_zero (span_le_restrictScalars ℤ ℝ _ hy'), ← Int.cast_smul_eq_zsmul ℝ,
    real_inner_smul_right, inner_gramSchmidtVector_self] at zero
  obtain rfl : z = 0 := by simpa [gs_pos.ne'] using zero
  simpa [spannedLattice, Fin.image_Iio_last] using hy'

/-- The basis vectors from the index `i` on can be removed if their Gram-Schmidt vectors are long. -/
theorem smoothTerm_le_take (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s) {b : Fin k → F} (hb : IsBasis b X) (hi : i ≤ k)
    (lt : ∀ j : Fin k, i ≤ j → s < integerSmoothing ε * ‖gramSchmidt ℝ b j‖) :
    smoothTerm ε X s ≤ spannedLattice (b ∘ Fin.castLE hi) := by
  induction k generalizing X with
  | zero =>
    obtain rfl := Nat.le_zero.1 hi
    exact (smoothTerm_le ..).trans hb.spannedLattice_eq.ge
  | succ k ih =>
    obtain rfl | lt' := hi.eq_or_lt
    · exact (smoothTerm_le ..).trans hb.spannedLattice_eq.ge
    obtain ⟨init, sat, gs_eq⟩ := hb.isSat_take k.le_succ
    have le : i ≤ k := Nat.le_of_lt_succ lt'
    rw [← smoothTerm_eq_of_le hε hε' hb.isLat hs sat.le (smoothTerm_le_init hε hε' hs hb (lt _ le)) hs le_rfl]
    exact ih init le fun j hj => gs_eq j ▸ lt _ hj

/-- Among vectors that are ordered by norm, those of norm at most `r` come first. -/
private theorem norm_le_of_lt_finrank {v : Fin k → F} (ord : Monotone fun i => ‖v i‖) {r : ℝ} {i : Fin k}
    (lt : (i : ℕ) < finrank ℝ (spanOfShort v r)) : ‖v i‖ ≤ r := by
  by_contra! long
  have le : spanOfShort v r ≤ span ℝ (v '' Set.Iio i) :=
    span_mono (Set.image_mono fun j hj => not_le.1 fun le => (long.trans_le (ord le)).not_ge hj)
  exact lt.not_ge ((finrank_mono le).trans (Submodule.finrank_span_image_Iio_le v i))

section
variable (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X)
include hε hε' h

/-- At large scales the term is the lattice. -/
private theorem exists_le_smoothTerm : ∃ s > 0, X ≤ smoothTerm ε X s := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  have pos : 0 < integerSmoothing ε * maxGramSchmidtNorm b + 1 := by
    positivity [maxGramSchmidtNorm_nonneg b, etaZ_pos hε]
  exact ⟨_, pos, le_smoothTerm_of_isSmooth le_rfl (hb.isSmooth hε hε' pos (by linarith))⟩

/-- At small scales the term vanishes. -/
private theorem exists_smoothTerm_eq_bot : ∃ δ > 0, ∀ s, 0 < s → s < δ → smoothTerm ε X s = ⊥ := by
  obtain ⟨c, hc⟩ := exists_isBasis h.isLat_dual
  have pos : 0 < ∑ j, ‖c j‖ + 1 := by positivity
  refine ⟨_, div_pos (etaZ_pos hε) pos, fun s hs lt => eq_bot_iff.2 fun y hy => ?_⟩
  have short (j) : ‖c j‖ < integerSmoothing ε / s :=
    calc ‖c j‖ ≤ ∑ j, ‖c j‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ < ∑ j, ‖c j‖ + 1 := lt_add_one _
      _ < integerSmoothing ε / s := (lt_div_comm₀ hs pos).1 lt
  have orth : span ℝ (Set.range c) ≤ LinearMap.ker ((innerₗ F).flip y) := by
    rw [span_le]
    rintro _ ⟨j, rfl⟩
    exact inner_eq_zero_of_mem_smoothTerm hε hε' h hs (hc.mem j) (short j) y hy
  have mem : y ∈ span ℝ (Set.range c) := by
    rw [← hc.linearSpan_eq, h.linearSpan_dual]
    exact subset_span (smoothTerm_le _ _ _ hy)
  exact inner_self_eq_zero.1 (orth mem)

omit hε' in
/-- The filtration is continuous from the right. -/
private theorem exists_smoothTerm_le (hs : 0 < s) : ∃ s' > s, smoothTerm ε X s' ≤ smoothTerm ε X s := by
  let r (s : ℝ) : ℕ := latticeRank (smoothTerm ε X s)
  set s₁ := Function.argminOn r (Set.Ioi s) Set.nonempty_Ioi
  have lt : s < s₁ := Function.argminOn_mem r _ Set.nonempty_Ioi
  refine ⟨s₁, lt, le_smoothTerm_of_isSmooth (smoothTerm_le ..)
    (.of_forall_gt hs (isLat_smoothTerm h ε s₁) fun s' hs' => ?_)⟩
  rcases le_total s' s₁ with le | le
  · rw [smoothTerm_eq_of_rk_le hε h (hs.trans hs') le (Function.argminOn_le r _ hs')]
    exact isSmooth_smoothTerm hε h (hs.trans hs')
  · exact (isSmooth_smoothTerm hε h (hs.trans lt)).mono hε (hs.trans lt) (isLat_smoothTerm h ε s₁) le

omit hε hε' h in
/-- PAPER. P02, after Definition 3.6: the minimum exists. -/
theorem isLeast_smMin (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hi : 1 ≤ i) (hi' : i ≤ latticeRank X) :
    IsLeast {s | 0 < s ∧ i ≤ latticeRank (smoothTerm ε X s)} (smMin ε X i) := by
  set S := {s | 0 < s ∧ i ≤ latticeRank (smoothTerm ε X s)}
  have ne : S.Nonempty := by
    obtain ⟨s, hs, le⟩ := exists_le_smoothTerm hε hε' h
    exact ⟨s, hs, hi'.trans ((isLat_smoothTerm h ε s).rk_mono le)⟩
  obtain ⟨δ, hδ, bot⟩ := exists_smoothTerm_eq_bot hε hε' h
  have lower : δ ∈ lowerBounds S := by
    rintro s ⟨hs, le⟩
    by_contra! lt
    rw [(isLat_smoothTerm h ε s).rk_eq_zero_iff.2 (bot s hs lt)] at le
    omega
  have pos : 0 < sInf S := hδ.trans_le (le_csInf ne lower)
  refine ⟨⟨pos, ?_⟩, fun _ => csInf_le ⟨δ, lower⟩⟩
  obtain ⟨s₁, lt₁, le₁⟩ := exists_smoothTerm_le hε h pos
  obtain ⟨s₂, ⟨pos₂, le₂⟩, lt₂⟩ := exists_lt_of_csInf_lt ne lt₁
  calc i ≤ latticeRank (smoothTerm ε X s₂) := le₂
    _ ≤ latticeRank (smoothTerm ε X s₁) := rk_smoothTerm_mono hε h pos₂ lt₂.le
    _ ≤ latticeRank (smoothTerm ε X (sInf S)) := (isLat_smoothTerm h ..).rk_mono le₁

theorem smMin_le_iff (hi : 1 ≤ i) (hi' : i ≤ latticeRank X) (hs : 0 < s) :
    smMin ε X i ≤ s ↔ i ≤ latticeRank (smoothTerm ε X s) := by
  obtain ⟨⟨pos, rank⟩, least⟩ := isLeast_smMin hε hε' h hi hi'
  exact ⟨fun le => rank.trans (rk_smoothTerm_mono hε h pos le), fun le => least ⟨hs, le⟩⟩

theorem smMin_pos (hi : 1 ≤ i) (hi' : i ≤ latticeRank X) : 0 < smMin ε X i := (isLeast_smMin hε hε' h hi hi').1.1

theorem le_rk_smoothTerm_smMin (hi : 1 ≤ i) (hi' : i ≤ latticeRank X) :
    i ≤ latticeRank (smoothTerm ε X (smMin ε X i)) :=
  (isLeast_smMin hε hε' h hi hi').1.2

omit hε hε' h in
/-- PAPER. P02, after Definition 3.6: `rk X_(s)` is the number of indices `i` with `𝔰_i(X) ≤ s`. -/
theorem rk_smoothTerm_eq_card (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) :
    latticeRank (smoothTerm ε X s) = {i ∈ Finset.Icc 1 (latticeRank X) | smMin ε X i ≤ s}.card := by
  have indices : {i ∈ Finset.Icc 1 (latticeRank X) | smMin ε X i ≤ s} =
      Finset.Icc 1 (latticeRank (smoothTerm ε X s)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨one, le⟩, below⟩ => ⟨one, (smMin_le_iff hε hε' h one le hs).1 below⟩, fun ⟨one, le⟩ =>
      have le' := le.trans (rk_smoothTerm_le h)
      ⟨⟨one, le'⟩, (smMin_le_iff hε hε' h one le' hs).2 le⟩⟩
  simp [indices]

omit hε hε' h in
/-- PAPER. P02, after Definition 3.6: `𝔰_1 ≤ … ≤ 𝔰_n`. -/
theorem smMin_mono (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) {j : ℕ} (hi : 1 ≤ i) (le : i ≤ j)
    (hj : j ≤ latticeRank X) :
    smMin ε X i ≤ smMin ε X j := by
  rw [smMin_le_iff hε hε' h hi (le.trans hj) (smMin_pos hε hε' h (hi.trans le) hj)]
  exact le.trans (le_rk_smoothTerm_smMin hε hε' h (hi.trans le) hj)

private theorem mul_inf_le_smMin {b : Fin k → F} (hb : IsBasis b X) (i : Fin k) :
    integerSmoothing ε * (Finset.Ici i).inf' Finset.nonempty_Ici (‖gramSchmidt ℝ b ·‖) ≤ smMin ε X (i + 1) := by
  have one : 1 ≤ (i : ℕ) + 1 := Nat.le_add_left ..
  have hi : i + 1 ≤ latticeRank X := hb.latticeRank_eq ▸ i.2
  by_contra! long
  obtain ⟨init, -, -⟩ := hb.isSat_take i.2.le
  have le : smoothTerm ε X (smMin ε X (i + 1)) ≤ spannedLattice (b ∘ Fin.castLE i.2.le) :=
    smoothTerm_le_take hε hε' (smMin_pos hε hε' h one hi) hb i.2.le fun j hj => long.trans_le
      (mul_le_mul_of_nonneg_left (Finset.inf'_le (‖gramSchmidt ℝ b ·‖) (Finset.mem_Ici.2 hj)) (etaZ_pos hε).le)
  have rank : (i : ℕ) + 1 ≤ i :=
    (le_rk_smoothTerm_smMin hε hε' h one hi).trans ((init.isLat.rk_mono le).trans_eq init.latticeRank_eq)
  omega

private theorem smMin_le_mul_sup {b : Fin k → F} (hb : IsBasis b X) (i : Fin k) :
    smMin ε X (i + 1) ≤ integerSmoothing ε * (Finset.Iic i).sup' Finset.nonempty_Iic (‖gramSchmidt ℝ b ·‖) := by
  set top := (Finset.Iic i).sup' Finset.nonempty_Iic (‖gramSchmidt ℝ b ·‖)
  have le_top {j} (hj : j ≤ i) : ‖gramSchmidt ℝ b j‖ ≤ top :=
    Finset.le_sup' (‖gramSchmidt ℝ b ·‖) (Finset.mem_Iic.2 hj)
  have top_pos : 0 < top := (norm_pos_iff.2 (gramSchmidt_ne_zero i hb.indep)).trans_le (le_top le_rfl)
  have pos : 0 < integerSmoothing ε * top := mul_pos (etaZ_pos hε) top_pos
  obtain ⟨init, sat, gs_eq⟩ := hb.isSat_take (l := i + 1) i.2
  have short : maxGramSchmidtNorm (b ∘ Fin.castLE i.2) ≤ top :=
    maxGramSchmidtNorm_le top_pos.le fun l => gs_eq l ▸ le_top (Nat.le_of_lt_succ l.2)
  have le : spannedLattice (b ∘ Fin.castLE i.2) ≤ smoothTerm ε X (integerSmoothing ε * top) :=
    le_smoothTerm_of_isSmooth sat.le (init.isSmooth hε hε' pos (by gcongr))
  exact (smMin_le_iff hε hε' h (Nat.le_add_left ..) (hb.latticeRank_eq ▸ i.2) pos).2
    (init.latticeRank_eq.ge.trans ((isLat_smoothTerm h ..).rk_mono le))

omit hε hε' h in
/-- PAPER. P02 Lemma 3.7 (a); indices of families start at `0`. -/
theorem smMin_bounds (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) :
    (∀ (k : ℕ) (b : Fin k → F), IsBasis b X → ∀ i : Fin k,
      integerSmoothing ε * (Finset.Ici i).inf' Finset.nonempty_Ici (‖gramSchmidt ℝ b ·‖) ≤ smMin ε X (i + 1) ∧
        smMin ε X (i + 1) ≤ integerSmoothing ε * (Finset.Iic i).sup' Finset.nonempty_Iic (‖gramSchmidt ℝ b ·‖)) ∧
    (∀ i, 1 ≤ i → i ≤ latticeRank X → smMin ε X i ≤ integerSmoothing ε * successiveMinimum X i) ∧
      (1 ≤ latticeRank X → smMin ε X (latticeRank X) ≤ smoothingParameter ε X) := by
  refine ⟨fun _ _ hb i => ⟨mul_inf_le_smMin hε hε' h hb i, smMin_le_mul_sup hε hε' h hb i⟩, fun i hi hi' => ?_,
    fun one => ?_⟩
  · have hη : 0 < integerSmoothing ε := etaZ_pos hε
    have pos : 0 < integerSmoothing ε * successiveMinimum X i :=
      mul_pos hη ((ndj_pos _ i).trans_le (ndj_le_lam h hi hi'))
    rw [smMin_le_iff hε hε' h hi hi' pos, (isLat_smoothTerm h ..).rk_eq_finrank_linearSpan]
    refine (isLeast_lam h hi hi').1.trans (finrank_mono (span_mono fun x hx => ?_))
    exact mem_smoothTerm hε hε' h pos hx.1 (mul_le_mul_of_nonneg_left hx.2 hη.le)
  · have ne : X ≠ ⊥ := h.one_le_rk_iff.1 one
    have pos : 0 < smoothingParameter ε X := eta_pos h ne hε
    rw [smMin_le_iff hε hε' h one le_rfl pos]
    exact (isLat_smoothTerm h ..).rk_mono (le_smoothTerm hε hε' h pos le_rfl ne le_rfl)

/-- Lemma 3.7 (a) with indices at which the minimum and the maximum are attained. -/
theorem smMin_mem_of_basis {b : Fin k → F} (hb : IsBasis b X) (i : Fin k) :
    (∃ j, i ≤ j ∧ integerSmoothing ε * ‖gramSchmidt ℝ b j‖ ≤ smMin ε X (i + 1)) ∧
      ∃ j, j ≤ i ∧ smMin ε X (i + 1) ≤ integerSmoothing ε * ‖gramSchmidt ℝ b j‖ := by
  obtain ⟨lower, upper⟩ := (smMin_bounds hε hε' h).1 k b hb i
  obtain ⟨j, hj, least⟩ := (Finset.Ici i).exists_mem_eq_inf' Finset.nonempty_Ici (‖gramSchmidt ℝ b ·‖)
  obtain ⟨j', hj', largest⟩ := (Finset.Iic i).exists_mem_eq_sup' Finset.nonempty_Iic (‖gramSchmidt ℝ b ·‖)
  exact ⟨⟨j, Finset.mem_Ici.1 hj, least ▸ lower⟩, j', Finset.mem_Iic.1 hj', largest ▸ upper⟩

theorem smMin_le_succMin (hi : 1 ≤ i) (hi' : i ≤ latticeRank X) :
    smMin ε X i ≤ integerSmoothing ε * successiveMinimum X i :=
  (smMin_bounds hε hε' h).2.1 i hi hi'

/-- The next smoothing minimum bounds the first minimum of the quotient. -/
private theorem smMin_div_le_lam (hs : 0 < s) (lt : latticeRank (smoothTerm ε X s) < latticeRank X) :
    smMin ε X (latticeRank (smoothTerm ε X s) + 1) / integerSmoothing ε ≤
      successiveMinimum (quotientLattice (smoothTerm ε X s) X) 1 := by
  have hη : 0 < integerSmoothing ε := etaZ_pos hε
  have iff {s'} (pos : 0 < s') := smMin_le_iff hε hε' h (Nat.le_add_left 1 _) lt pos
  have s_lt : s < smMin ε X (latticeRank (smoothTerm ε X s) + 1) :=
    not_le.1 fun le => ((iff hs).1 le).not_gt (Nat.lt_succ_self _)
  rw [div_le_iff₀ hη]
  refine le_of_forall_lt_imp_le_of_dense fun s' lt' => ?_
  have pos : 0 < max s s' := hs.trans_le (le_max_left s s')
  have rank : latticeRank (smoothTerm ε X (max s s')) ≤ latticeRank (smoothTerm ε X s) :=
    Nat.le_of_lt_succ (not_le.1 fun le => ((iff pos).2 le).not_gt (max_lt s_lt lt'))
  have eq : smoothTerm ε X (max s s') = smoothTerm ε X s := smoothTerm_eq_of_rk_le hε h hs (le_max_left s s') rank
  have ne : smoothTerm ε X (max s s') ≠ X := fun e => by
    rw [e] at rank
    omega
  have first : max s s' / integerSmoothing ε < successiveMinimum (quotientLattice (smoothTerm ε X s) X) 1 :=
    eq ▸ lt_succMin_along_smoothTerm hε hε' h pos ne
  exact (le_max_right s s').trans ((div_lt_iff₀ hη).1 first).le

omit hε' in
/-- The block between a term and a larger one, by Minkowski's theorem. -/
private theorem lam_div_le_nd (hs : 0 < s) (le : s ≤ s')
    (lt : latticeRank (smoothTerm ε X s) < latticeRank (smoothTerm ε X s')) :
    successiveMinimum (quotientLattice (smoothTerm ε X s) X) 1 / √(latticeRank X) ≤
      normalizedDet (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s')) := by
  have sat : IsSaturated (smoothTerm ε X s) X := isSat_smoothTerm hε h hs
  have sat' : IsSaturated (smoothTerm ε X s) (smoothTerm ε X s') :=
    sat.of_le (smoothTerm_mono hε h hs le) (smoothTerm_le ..)
  have block : IsDiscreteLattice (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s')) :=
    sat'.isLat_along (isLat_smoothTerm h ..)
  have rank := sat'.rk_along_add (isLat_smoothTerm h ε s')
  have rank' : latticeRank (smoothTerm ε X s') ≤ latticeRank X := rk_smoothTerm_le h
  obtain ⟨x, ⟨mem, x0⟩, e⟩ := (isLeast_lam_one block (block.rk_eq_zero_iff.not.1 (by omega))).1
  rw [div_le_iff₀' (sqrt_pos.2 (by exact_mod_cast (by omega : 0 < latticeRank X)))]
  calc _ ≤ ‖x‖ := lam_one_le (map_mono (smoothTerm_le ..) mem) x0
    _ ≤ √(latticeRank (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s'))) * normalizedDet _ :=
      e.le.trans (minkowski_transference block (by omega)).1
    _ ≤ _ := by
      gcongr
      omega

omit hε hε' h in
/-- PAPER. P02 Lemma 3.7 (b). The proof splits off one block for each of the distinct smoothing minima above `s`. -/
theorem prod_smMin_le_covol (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) :
    ∏ i ∈ Finset.Ioc (latticeRank (smoothTerm ε X s)) (latticeRank X),
      smMin ε X i / (integerSmoothing ε * √(latticeRank X)) ≤ covolume (quotientLattice (smoothTerm ε X s) X) := by
  induction e : latticeRank X - latticeRank (smoothTerm ε X s) using Nat.strong_induction_on
    generalizing s with | _ m ih
  have sat : IsSaturated (smoothTerm ε X s) X := isSat_smoothTerm hε h hs
  rcases (rk_smoothTerm_le h).eq_or_lt with top | lt
  · have rank := sat.rk_along_add h
    rw [top, Finset.Ioc_self, Finset.prod_empty, (sat.isLat_along h).rk_eq_zero_iff.1 (by omega), covol_bot]
  set r := latticeRank (smoothTerm ε X s)
  set s₁ := smMin ε X (r + 1)
  have pos : 0 < s₁ := smMin_pos hε hε' h (Nat.le_add_left 1 r) lt
  have lt₁ : r < latticeRank (smoothTerm ε X s₁) := le_rk_smoothTerm_smMin hε hε' h (Nat.le_add_left 1 r) lt
  have le₁ : latticeRank (smoothTerm ε X s₁) ≤ latticeRank X := rk_smoothTerm_le h
  have le : s ≤ s₁ := le_of_not_ge fun ge => lt₁.not_ge (rk_smoothTerm_mono hε h pos ge)
  have sat₁ : IsSaturated (smoothTerm ε X s₁) X := isSat_smoothTerm hε h pos
  have sat' : IsSaturated (smoothTerm ε X s) (smoothTerm ε X s₁) := sat.of_le (smoothTerm_mono hε h hs le) sat₁.le
  have block : IsDiscreteLattice (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)) :=
    sat'.isLat_along (isLat_smoothTerm h ..)
  have rank := sat'.rk_along_add (isLat_smoothTerm h ε s₁)
  have nonneg (i) (hi : i ∈ Finset.Ioc r (latticeRank X)) :
      0 ≤ smMin ε X i / (integerSmoothing ε * √(latticeRank X)) := by
    rw [Finset.mem_Ioc] at hi
    positivity [smMin_pos hε hε' h (i := i) (by omega) hi.2]
  have first (i) (hi : i ∈ Finset.Ioc r (latticeRank (smoothTerm ε X s₁))) :
      smMin ε X i / (integerSmoothing ε * √(latticeRank X)) ≤
        normalizedDet (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)) := by
    rw [Finset.mem_Ioc] at hi
    calc _ ≤ s₁ / integerSmoothing ε / √(latticeRank X) := by
          rw [div_div]
          gcongr
          exact (smMin_le_iff hε hε' h (by omega) (by omega) pos).2 hi.2
      _ ≤ successiveMinimum (quotientLattice (smoothTerm ε X s) X) 1 / √(latticeRank X) := by
        gcongr
        exact smMin_div_le_lam hε hε' h hs lt
      _ ≤ _ := lam_div_le_nd hε h hs le lt₁
  have split : covolume (quotientLattice (smoothTerm ε X s) X) =
      covolume (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)) *
        covolume (quotientLattice (smoothTerm ε X s₁) X) := by
    refine mul_left_cancel₀ (isLat_smoothTerm h ε s).covol_pos.ne' ?_
    rw [← sat.covol_eq_mul h, ← mul_assoc, ← sat'.covol_eq_mul (isLat_smoothTerm h ..), ← sat₁.covol_eq_mul h]
  rw [split, ← Finset.prod_Ioc_consecutive _ lt₁.le le₁]
  refine mul_le_mul ?_ (ih _ (by omega) pos rfl)
    (Finset.prod_nonneg fun i hi => nonneg i (Finset.Ioc_subset_Ioc_left lt₁.le hi)) block.covol_pos.le
  calc _ ≤ ∏ _i ∈ Finset.Ioc r (latticeRank (smoothTerm ε X s₁)),
    normalizedDet (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)) :=
        Finset.prod_le_prod₀ (fun i hi => nonneg i (Finset.Ioc_subset_Ioc_right le₁ hi)) first
    _ = _ := by
        rw [Finset.prod_const, Nat.card_Ioc, ← block.nd_pow]
        congr 1
        omega

variable {v : Fin k → F}

omit hε hε' h in
/-- PAPER. P02 Lemma 3.9 (a). -/
theorem ApproxSmooth.sub (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hv : ApproxSmooth ε X γ v) (le : X' ≤ X)
    (h0 : X' ≠ ⊥) :
    ∀ x ∈ X', x ∈ spanOfShort v (γ * smoothingParameter ε X') := by
  have pos : 0 < smoothingParameter ε X' := eta_pos (h.mono le) h0 hε
  exact fun x hx => hv.span_le _ pos x (le_smoothTerm hε hε' h pos le h0 le_rfl hx)

omit hε hε' h in
/-- PAPER. P02 Lemma 3.9 (b); P03 Lemma 4.12 is the first claim. -/
theorem ApproxSmooth.vectors (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hv : ApproxSmooth ε X γ v) :
    (∀ x ∈ X, x ∈ spanOfShort v (γ * integerSmoothing ε * ‖x‖)) ∧ (0 < γ → (Monotone fun i => ‖v i‖) → ∀ i : Fin k,
      ‖v i‖ ≤ γ * smMin ε X (i + 1) ∧
        γ * smMin ε X (i + 1) ≤ γ * integerSmoothing ε * successiveMinimum X (i + 1)) := by
  refine ⟨fun x hx => ?_, fun hγ ord i => ?_⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · exact zero_mem _
    · have pos : 0 < integerSmoothing ε * ‖x‖ := mul_pos (etaZ_pos hε) (norm_pos_iff.2 h0)
      rw [mul_assoc]
      exact hv.span_le _ pos x (mem_smoothTerm hε hε' h pos hx le_rfl)
  have one : 1 ≤ (i : ℕ) + 1 := Nat.le_add_left ..
  have hi : i + 1 ≤ latticeRank X := hv.card ▸ i.2
  constructor
  · refine norm_le_of_lt_finrank ord ((le_rk_smoothTerm_smMin hε hε' h one hi).trans ?_)
    rw [(isLat_smoothTerm h ..).rk_eq_finrank_linearSpan]
    exact finrank_mono (Submodule.span_le.2 (hv.span_le _ (smMin_pos hε hε' h one hi)))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (smMin_le_succMin hε hε' h one hi) hγ.le

theorem ApproxSmooth.approxMinima (hv : ApproxSmooth ε X γ v) : ApproxMinima X (γ * integerSmoothing ε) v :=
  ⟨hv.toIsFull, (hv.vectors hε hε' h).1⟩

omit hε hε' h in
/-- PAPER. P02 Lemma 3.9 (c). -/
theorem ApproxSmooth.between (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hγ : 0 < γ)
    (hv : ApproxSmooth ε X γ v) (hs : 0 < s) :
    smoothTerm ε X s ≤ X ⊓ (spanOfShort v (γ * s)).restrictScalars ℤ ∧
      X ⊓ (spanOfShort v (γ * s)).restrictScalars ℤ ≤ smoothTerm ε X (γ * integerSmoothing ε * s) := by
  refine ⟨fun x hx => ⟨smoothTerm_le _ _ _ hx, hv.span_le s hs x hx⟩, le_smoothTerm_of_isSmooth inf_le_left ?_⟩
  set Y := X ⊓ (spanOfShort v (γ * s)).restrictScalars ℤ
  have hY : IsDiscreteLattice Y := h.mono inf_le_left
  let e := (Fintype.equivFin {i // ‖v i‖ ≤ γ * s}).symm
  let u j := v (e j)
  have indep : LinearIndependent ℝ u := hv.indep.comp _ (Subtype.val_injective.comp e.injective)
  have mem j : u j ∈ Y := ⟨hv.mem _, subset_span ⟨_, (e j).2, rfl⟩⟩
  have span_eq : linearSpan Y = span ℝ (Set.range u) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => span_mono ?_ hx.2) (span_mono (Set.range_subset_iff.2 mem))
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨e.symm ⟨i, hi⟩, by simp [u]⟩
  have full : IsFull Y u :=
    ⟨indep, mem, by rw [hY.rk_eq_finrank_linearSpan, span_eq, finrank_span_eq_card indep, Fintype.card_fin]⟩
  obtain ⟨b, hb, le⟩ := exists_isBasis_gramSchmidtVector_le hY full
  have short : maxGramSchmidtNorm b ≤ γ * s :=
    maxGramSchmidtNorm_le (by positivity) fun j => (le j).trans ((norm_gramSchmidtVector_le u j).trans (e j).2)
  exact hb.isSmooth hε hε' (by positivity) (by grw [short, mul_left_comm, mul_assoc])

omit hε hε' h in
/-- An interval `[x, 4^k x]` contains at most `2 k + 1` powers of `2`. -/
private theorem mem_Icc_clog {x : ℝ} (hx : 0 < x) {j : ℤ} (lo : 2⁻¹ ^ k * x ≤ 2 ^ j) (hi : 2 ^ j ≤ 2 ^ k * x) :
    j ∈ Finset.Icc (Int.clog 2 (2⁻¹ ^ k * x)) (Int.clog 2 (2⁻¹ ^ k * x) + 2 * k) := by
  set c := Int.clog 2 (2⁻¹ ^ k * x)
  have le : 2⁻¹ ^ k * x ≤ 2 ^ c := mod_cast Int.self_le_zpow_clog (R := ℝ) one_lt_two _
  refine Finset.mem_Icc.2 ⟨(Int.le_zpow_iff_clog_le one_lt_two (by positivity)).1 (by exact_mod_cast lo), ?_⟩
  clear_value c
  logs

/-- The proof of Lemma 3.10: `x = 𝔰_(i+1) / η_ε(ℤ)` lies within `2^((k-1)/2)` of `‖b̃_i‖`; take the power of `2` in
`[x, 2x)`. -/
private theorem exists_pow_two {b : Fin k → F} (hb : IsBasis b X) (red : IsSiegelReduced b) (i : Fin k) :
    ∃ j : ℤ, (2⁻¹ ^ k * ‖gramSchmidt ℝ b i‖ ≤ 2 ^ j ∧ 2 ^ j ≤ 2 ^ k * ‖gramSchmidt ℝ b i‖) ∧
      smMin ε X (i + 1) ≤ integerSmoothing ε * 2 ^ j ∧ integerSmoothing ε * 2 ^ j ≤ 2 * smMin ε X (i + 1) := by
  have hη : 0 < integerSmoothing ε := etaZ_pos hε
  obtain ⟨⟨j₁, le₁, lower⟩, j₂, le₂, upper⟩ := smMin_mem_of_basis hε hε' h hb i
  rw [← le_div_iff₀' hη] at lower
  rw [← div_le_iff₀' hη] at upper
  set x := smMin ε X (i + 1) / integerSmoothing ε with hx
  have pos : 0 < x := div_pos (smMin_pos hε hε' h (Nat.le_add_left ..) (hb.latticeRank_eq ▸ i.2)) hη
  have lo : x ≤ 2 ^ Int.clog 2 x := by exact_mod_cast Int.self_le_zpow_clog (R := ℝ) one_lt_two x
  have hi : 2 ^ Int.clog 2 x < 2 * x := mod_cast Int.zpow_clog_lt_mul one_lt_two pos
  have root : 1 ≤ √2 := one_le_sqrt.2 one_le_two
  have above : ‖gramSchmidt ℝ b i‖ ≤ √2 ^ (k - 1) * x :=
    calc ‖gramSchmidt ℝ b i‖ ≤ √2 ^ ((j₁ : ℕ) - i) * ‖gramSchmidt ℝ b j₁‖ := red.norm_gramSchmidtVector_le le₁
      _ ≤ √2 ^ (k - 1) * x := by gcongr √2 ^ ?_ * ?_; omega
  have below : x ≤ √2 ^ (k - 1) * ‖gramSchmidt ℝ b i‖ :=
    calc x ≤ √2 ^ ((i : ℕ) - j₂) * ‖gramSchmidt ℝ b i‖ := upper.trans (red.norm_gramSchmidtVector_le le₂)
      _ ≤ √2 ^ (k - 1) * ‖gramSchmidt ℝ b i‖ := by gcongr √2 ^ ?_ * _; omega
  refine ⟨Int.clog 2 x, ⟨?_, ?_⟩, (div_le_iff₀' hη).1 lo, ?_⟩
  · rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    grw [above, lo, sqrt_two_pow_le (Nat.sub_le k 1)]
  · calc 2 ^ Int.clog 2 x ≤ 2 * (√2 ^ (k - 1) * ‖gramSchmidt ℝ b i‖) := by linarith
      _ ≤ 2 * (2 ^ (k - 1) * ‖gramSchmidt ℝ b i‖) := by grw [sqrt_two_pow_le le_rfl]
      _ = 2 ^ k * ‖gramSchmidt ℝ b i‖ := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel i.pos]
  · grw [hi, hx, mul_left_comm, mul_div_cancel₀ _ hη.ne']

omit hε hε' h in
/-- PAPER. P02 Lemma 3.10; `𝒟` holds the exponents `j` of the numbers `d = 2^j`. -/
theorem exists_scale (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) {b : Fin k → F} (hb : IsBasis b X)
    (red : IsSiegelReduced b) :
    let 𝒟 := {j : ℤ | ∃ l, 2⁻¹ ^ k * ‖gramSchmidt ℝ b l‖ ≤ 2 ^ j ∧ 2 ^ j ≤ 2 ^ k * ‖gramSchmidt ℝ b l‖}
    (∀ i, 1 ≤ i → i ≤ k → ∃ j ∈ 𝒟, smMin ε X i ≤ integerSmoothing ε * 2 ^ j ∧ integerSmoothing ε * 2 ^ j ≤
      2 * smMin ε X i) ∧ 𝒟.encard ≤ (k * (2 * k + 1) : ℕ) := by
  refine ⟨fun i hi hi' => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨j, near, bounds⟩ := exists_pow_two hε hε' h hb red ⟨i, hi'⟩
    exact ⟨j, ⟨_, near⟩, bounds⟩
  let c l := Int.clog 2 (2⁻¹ ^ k * ‖gramSchmidt ℝ b l‖)
  let T : Finset ℤ := Finset.univ.biUnion fun l => Finset.Icc (c l) (c l + 2 * k)
  have card : T.card ≤ k * (2 * k + 1) := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    simp [show ∀ l, (c l + 2 * k + 1 - c l).toNat = 2 * k + 1 from fun l => by omega]
  refine (Set.encard_le_encard (t := T) ?_).trans ?_
  · rintro j ⟨l, lo, hi⟩
    have pos : 0 < ‖gramSchmidt ℝ b l‖ := norm_pos_iff.2 (gramSchmidt_ne_zero l hb.indep)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, mem_Icc_clog pos lo hi⟩)
  · rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Lemma 3.10 as it is used: a nonzero vector of `X_(s)` lies in the term at a scale `η_ε(ℤ) d ≤ 2 s` with `d ∈ 𝒟`. -/
theorem exists_scale_mem {b : Fin k → F} (hb : IsBasis b X) (red : IsSiegelReduced b) (hs : 0 < s) {x}
    (hx : x ∈ smoothTerm ε X s) (x0 : x ≠ 0) :
    ∃ j : ℤ, (∃ l, 2⁻¹ ^ k * ‖gramSchmidt ℝ b l‖ ≤ 2 ^ j ∧ 2 ^ j ≤ 2 ^ k * ‖gramSchmidt ℝ b l‖) ∧
      x ∈ smoothTerm ε X (integerSmoothing ε * 2 ^ j) ∧ integerSmoothing ε * 2 ^ j ≤ 2 * s := by
  set r := latticeRank (smoothTerm ε X s)
  have one : 1 ≤ r :=
    Nat.one_le_iff_ne_zero.2 fun e => x0 (by simpa [(isLat_smoothTerm h ε s).rk_eq_zero_iff.1 e] using hx)
  have le_rk : r ≤ latticeRank X := rk_smoothTerm_le h
  obtain ⟨j, hj, lo, hi⟩ := (exists_scale hε hε' h hb red).1 r one (hb.latticeRank_eq ▸ le_rk)
  have pos : 0 < smMin ε X r := smMin_pos hε hε' h one le_rk
  have le : smMin ε X r ≤ s := (smMin_le_iff hε hε' h one le_rk hs).2 le_rfl
  rw [smoothTerm_eq_of_rk_le hε h pos le (le_rk_smoothTerm_smMin hε hε' h one le_rk)] at hx
  exact ⟨j, hj, smoothTerm_mono hε h pos lo hx, by linarith⟩

omit hε hε' h in
/-- PAPER. P02, after Lemma 3.9. -/
theorem ApproxSmooth.eq_of_eq (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hγ : 0 < γ)
    (hv : ApproxSmooth ε X γ v) (hs : 0 < s) (e : smoothTerm ε X s = smoothTerm ε X (γ * integerSmoothing ε * s)) :
    smoothTerm ε X s = X ⊓ (spanOfShort v (γ * s)).restrictScalars ℤ :=
  (hv.between hε hε' h hγ hs).1.antisymm ((hv.between hε hε' h hγ hs).2.trans e.ge)

end

/-! ## The greedy algorithm -/

section
variable {α : Type} {f : α → F} {S : List α}

omit [FiniteDimensional ℝ F]

theorem spanLe_get (S : List α) (r : ℝ) : spanOfShort (f ∘ S.get) r = span ℝ (f '' {u | u ∈ S ∧ ‖f u‖ ≤ r}) := by
  refine congrArg (span ℝ) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨List.get_mem .., hi⟩, rfl⟩
  · rintro ⟨u, ⟨hu, le⟩, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hu
    exact ⟨i, le, rfl⟩

private theorem linearIndependent_concat {T : List α} {u : α} (indep : LinearIndependent ℝ (f ∘ T.get))
    (fresh : f u ∉ span ℝ (f '' {x | x ∈ T})) : LinearIndependent ℝ (f ∘ (T ++ [u]).get) := by
  have snoc : f ∘ (T ++ [u]).get = Fin.snoc (f ∘ T.get) (f u) ∘ Fin.cast (by simp) := by
    funext i
    obtain ⟨i, rfl⟩ : ∃ j : Fin (T.length + 1), i = j.cast (by simp) := ⟨i.cast (by simp), rfl⟩
    induction i using Fin.lastCases <;> simp
  rw [← Set.range_list_get, ← Set.range_comp] at fresh
  rw [snoc]
  exact (linearIndependent_finSnoc.2 ⟨indep, fresh⟩).comp _ (Fin.cast_injective _)

open Classical in
private theorem foldl_spec (ord : S.Pairwise fun u v => ‖f u‖ ≤ ‖f v‖) :
    let T := S.foldl (fun T u => if f u ∈ span ℝ (f '' {x | x ∈ T}) then T else T ++ [u]) []
    LinearIndependent ℝ (f ∘ T.get) ∧ T.Sublist S ∧ ∀ u ∈ S, f u ∈ span ℝ (f '' {x | x ∈ T ∧ ‖f x‖ ≤ ‖f u‖}) := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton S u ih =>
    obtain ⟨ord', -, le⟩ := List.pairwise_append.1 ord
    obtain ⟨indep, sub, mem⟩ := ih ord'
    rw [List.foldl_concat]
    generalize S.foldl _ [] = T at *
    split_ifs with c <;> simp only [List.forall_mem_append, List.forall_mem_singleton]
    · refine ⟨indep, sub.trans (List.sublist_append_left ..), mem, span_mono (Set.image_mono fun x hx => ?_) c⟩
      exact ⟨hx, le x (sub.subset hx) u (by simp)⟩
    · refine ⟨linearIndependent_concat indep c, sub.append_right _, fun v hv => ?_,
        subset_span ⟨u, ⟨by simp, le_rfl⟩, rfl⟩⟩
      exact span_mono (Set.image_mono fun x hx => And.intro (List.mem_append_left _ hx.1) hx.2) (mem v hv)

/-- The selected vectors are independent members of the list, ordered by norm, and every member lies in the span of
the selected vectors of at most its norm. -/
theorem greedyOn_spec (f : α → F) (S : List α) : LinearIndependent ℝ (f ∘ (greedyOn f S).get) ∧
    (∀ u ∈ greedyOn f S, u ∈ S) ∧ (Monotone fun i => ‖(f ∘ (greedyOn f S).get) i‖) ∧
    ∀ r, spanOfShort (f ∘ (greedyOn f S).get) r = spanOfShort (f ∘ S.get) r := by
  have ord : (S.insertionSort fun u v => ‖f u‖ ≤ ‖f v‖).Pairwise fun u v => ‖f u‖ ≤ ‖f v‖ :=
    @List.pairwise_insertionSort _ (fun u v => ‖f u‖ ≤ ‖f v‖) _ ⟨fun _ _ => le_total _ _⟩ ⟨fun _ _ _ => le_trans⟩ S
  obtain ⟨indep, sub, mem⟩ := foldl_spec ord
  have subset u (hu : u ∈ greedyOn f S) : u ∈ S := (List.mem_insertionSort _).1 (sub.subset hu)
  refine ⟨indep, subset, fun i j le => ?_, fun r => ?_⟩
  · obtain rfl | lt := le.eq_or_lt
    exacts [le_rfl, List.pairwise_iff_getElem.1 (ord.sublist sub) i j i.2 j.2 lt]
  rw [spanLe_get, spanLe_get]
  refine le_antisymm (span_mono (Set.image_mono fun u hu => ⟨subset u hu.1, hu.2⟩)) (span_le.2 ?_)
  rintro _ ⟨u, ⟨hu, le⟩, rfl⟩
  exact span_mono (Set.image_mono fun x hx => And.intro hx.1 (hx.2.trans le)) (mem u ((List.mem_insertionSort _).2 hu))

variable [FiniteDimensional ℝ F]

theorem isFull_greedyOn (h : IsDiscreteLattice L) (mem : ∀ u ∈ S, f u ∈ L)
    (spans : span ℝ (Set.range (f ∘ S.get)) = linearSpan L) :
    IsFull L (f ∘ (greedyOn f S).get) := by
  obtain ⟨indep, sub, -, spanLe_eq⟩ := greedyOn_spec f S
  have span_eq : span ℝ (Set.range (f ∘ (greedyOn f S).get)) = linearSpan L := by
    refine le_antisymm (span_le.2 ?_) (spans ▸ span_le.2 ?_) <;> rintro _ ⟨i, rfl⟩
    · exact subset_span (mem _ (sub _ (List.get_mem ..)))
    · exact span_mono (Set.image_subset_range ..) ((spanLe_eq _).ge (subset_span ⟨i, le_refl ‖f (S.get i)‖, rfl⟩))
  refine ⟨indep, fun _ => mem _ (sub _ (List.get_mem ..)), ?_⟩
  rw [h.rk_eq_finrank_linearSpan, ← span_eq, finrank_span_eq_card indep, Fintype.card_fin]

/-- PAPER. P02 Lemma 3.9 (d); `f` is the identity for real vectors, `toSpace` for rational ones. -/
theorem approxSmooth_greedyOn (h : IsDiscreteLattice L) (mem : ∀ u ∈ S, f u ∈ L)
    (spans : span ℝ (Set.range (f ∘ S.get)) = linearSpan L)
    (le : ∀ s > 0, ∀ x ∈ smoothTerm ε L s, x ∈ spanOfShort (f ∘ S.get) (γ * s)) :
    ApproxSmooth ε L γ (f ∘ (greedyOn f S).get) := by
  obtain ⟨-, -, -, spanLe_eq⟩ := greedyOn_spec f S
  exact ⟨isFull_greedyOn h mem spans, fun s hs x hx => (spanLe_eq _).ge (le s hs x hx)⟩

end

variable {n : ℕ}

theorem spanLe_fam (S : List (QVec n)) (r : ℝ) :
    spanOfShort (fam S) r = span ℝ (toSpace '' {u | u ∈ S ∧ ‖toSpace u‖ ≤ r}) :=
  spanLe_get S r

/-- The output of the greedy algorithm (before Lemma 3.9; `out_greedyText`). -/
@[expose]
noncomputable def greedy (S : List (QVec n)) : List (QVec n) :=
  pickBasis (S.insertionSort fun u v => normSq u ≤ normSq v)

theorem greedy_eq (S : List (QVec n)) : greedy S = greedyOn toSpace S := by
  have le (u v : QVec n) : normSq u ≤ normSq v ↔ ‖toSpace u‖ ≤ ‖toSpace v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vecR_sq, norm_vecR_sq, Rat.cast_le]
  simp only [greedy, keepIndep, greedyOn, id]
  congr! 4
  exacts [by rw [Set.image_id, mem_spanQ, spanL, range_fam], le ..]

theorem greedy_spec (S : List (QVec n)) : Indep (greedy S) ∧ (∀ u ∈ greedy S, u ∈ S) ∧
    (Monotone fun i => ‖fam (greedy S) i‖) ∧ ∀ r, spanOfShort (fam (greedy S)) r = spanOfShort (fam S) r :=
  greedy_eq S ▸ greedyOn_spec toSpace S

theorem isFull_greedy {L : Submodule ℤ (Vec (Fin n))} (h : IsDiscreteLattice L) {S : List (QVec n)}
    (mem : ∀ u ∈ S, toSpace u ∈ L) (spans : spanL S = linearSpan L) : IsFull L (fam (greedy S)) :=
  greedy_eq S ▸ isFull_greedyOn h mem spans

/-- Lemma 3.9 (d) for the filtration by minima (proof of Theorem 11.1). -/
theorem approxMinima_greedy {L : Submodule ℤ (Vec (Fin n))} (h : IsDiscreteLattice L) {S : List (QVec n)}
    (mem : ∀ u ∈ S, toSpace u ∈ L) (le : ∀ x ∈ L, x ∈ spanOfShort (fam S) (γ * ‖x‖)) :
    ApproxMinima L γ (fam (greedy S)) := by
  obtain ⟨-, -, -, spanLe_eq⟩ := greedy_spec S
  have spans : spanL S = linearSpan L := by
    refine le_antisymm (span_le.2 ?_) (span_le.2 fun x hx => span_mono (Set.image_subset_range ..) (le x hx))
    rintro _ ⟨i, rfl⟩
    exact subset_span (mem _ (List.getElem_mem _))
  exact ⟨isFull_greedy h mem spans, fun x hx => (spanLe_eq _).ge (le x hx)⟩

end QL.P02

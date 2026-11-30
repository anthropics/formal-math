/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Smoothing.Smooth
public import QL.Lattice.Gauss.Law.Integer
public import QL.Lattice.Gauss.Tail.Subgauss
public import QL.Gauss.Continuous.Line
import QL.Lattice.Gauss.Mass.Quotient
import QL.Num.Logs.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Saturated.Integer

/-! # Bounds for the smoothing parameter: extensions, bases, minima, `ℤ` and `ℤ^ι` -/

public section

namespace QL

open InnerProductSpace (gramSchmidt)
open Euclid Real Submodule Set
open scoped InnerProductSpace Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L M : Submodule ℤ F}
  {s ε : ℝ} {n : ℕ}

namespace Euclid

/-! ## Extensions -/

theorem _root_.QL.IsSaturated.one_add_flatness_le (hM : IsSaturated M L) (h : IsDiscreteLattice L) (hs : 0 < s) :
    1 + flatness L s ≤ (1 + flatness M s) * (1 + flatness (quotientLattice M L) s) := by
  rw [one_add_flatness h hs, one_add_flatness (h.mono hM.le) hs, one_add_flatness (hM.isLat_along h) hs]
  exact hM.gaussianMass_dual_le_mul h hs

/-- The mass and the flatness of a lattice are bounded through the quotients of a chain that need not be strict. -/
theorem mass_le_prod (h : IsDiscreteLattice L) {l : ℕ} {Y : ℕ → Submodule ℤ F} (h0 : Y 0 = ⊥) (hl : Y l = L)
    (le : ∀ j < l, Y j ≤ Y (j + 1)) (sat : ∀ j ≤ l, IsSaturated (Y j) L) (hs : 0 < s) :
    gaussianMass s (L : Set F) ≤ ∏ j ∈ Finset.range l, gaussianMass s (quotientLattice (Y j) (Y (j + 1)) : Set F) ∧
    1 + flatness L s ≤ ∏ j ∈ Finset.range l, (1 + flatness (quotientLattice (Y j) (Y (j + 1))) s) := by
  have upTo n (hn : n ≤ l) :
      gaussianMass s (Y n : Set F) ≤ ∏ j ∈ Finset.range n, gaussianMass s (quotientLattice (Y j) (Y (j + 1)) : Set F) ∧
        1 + flatness (Y n) s ≤ ∏ j ∈ Finset.range n, (1 + flatness (quotientLattice (Y j) (Y (j + 1))) s) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have lattice : IsDiscreteLattice (Y (n + 1)) := h.mono (sat _ hn).le
      have primitive : IsSaturated (Y n) (Y (n + 1)) := (sat n (by omega)).of_le (le n hn) (sat _ hn).le
      obtain ⟨mass, dual_mass⟩ := ih (by omega)
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      constructor
      · exact (primitive.gaussianMass_le_mul lattice hs).trans
          (mul_le_mul_of_nonneg_right mass (gaussianMass_nonneg ..))
      · exact (primitive.one_add_flatness_le lattice hs).trans (mul_le_mul_of_nonneg_right dual_mass (by positivity))
  exact hl ▸ upTo l le_rfl

/-- The masses of a lattice and of its dual, along the flag of a basis. -/
theorem _root_.QL.IsBasis.mass_le_prod {b : Fin n → F} (hb : IsBasis b L) (hs : 0 < s) :
    gaussianMass s (L : Set F) ≤ ∏ j, intMass (s / ‖gramSchmidt ℝ b j‖) 0 ∧
      1 + flatness L s ≤ ∏ j, intMass (s / ‖gramSchmidt ℝ b j‖)⁻¹ 0 := by
  have h0 := hb.gramSchmidtVector_ne_zero
  have := Euclid.mass_le_prod (Y := flag b) (l := n) hb.isLat (flag_zero b)
    ((flag_of_le b le_rfl).trans hb.spannedLattice_eq)
    (fun j _ => flag_mono b j.le_succ) (fun j _ => hb.isSaturated_flag j) hs
  simpa only [Finset.prod_range, along_flag_succ, gaussianMass_span_singleton (h0 _),
    flatness_span_singleton (h0 _) hs, add_sub_cancel] using this

/-- [GPV08, Lemma 3.1], for `rk L` independent vectors of `L`. -/
theorem eta_le_maxGramSchmidtNorm (h : IsDiscreteLattice L) (hn : latticeRank L = n) {b : Fin n → F}
    (mem : ∀ i, b i ∈ L) (hb : LinearIndependent ℝ b) (hε : 0 < ε) :
    smoothingParameter ε L ≤ maxGramSchmidtNorm b * √(log (2 * n * (1 + 1 / ε)) / π) := by
  rcases n.eq_zero_or_pos with rfl | h1
  · simp [h.rk_eq_zero_iff.1 hn]
  have hg := Euclid.maxGramSchmidtNorm_pos hb h1
  obtain ⟨ht, pow⟩ := intMass_inv_pow_le hε h1 le_rfl
  set t := √(log (2 * n * (1 + 1 / ε)) / π)
  refine (eta_le_of_le h (L' :=
    spannedLattice b) (span_le.2 (range_subset_iff.2 mem)) (((isBasis_spannedLattice hb).latticeRank_eq).trans hn.symm)
    hε).trans (eta_le_of_flatness_le (by positivity) ?_)
  rw [← add_le_add_iff_left 1]
  refine ((isBasis_spannedLattice hb).mass_le_prod (by positivity)).2.trans (le_trans ?_ pow)
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => gaussianSum_nonneg _) fun j _ => ?_
  have h0 := norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero j hb)
  refine intMass_mono (by positivity) (inv_anti₀ ht ?_) 0
  rw [le_div_iff₀' h0]
  exact mul_le_mul_of_nonneg_right (norm_gramSchmidtVector_le_maxGramSchmidtNorm b j) ht.le

/-- [MR07, Lemma 3.3]. -/
theorem eta_le_lam (h : IsDiscreteLattice L) (hε : 0 < ε) :
    smoothingParameter ε L ≤ √(log (2 * latticeRank L * (1 + 1 / ε)) / π) * successiveMinimum L (latticeRank L) := by
  obtain ⟨v, mem, hv, e⟩ := exists_minima h le_rfl
  refine (eta_le_maxGramSchmidtNorm h rfl mem hv hε).trans ?_
  rw [mul_comm]
  gcongr
  exact Euclid.maxGramSchmidtNorm_le_of_norm_le (lam_nonneg ..) fun i => (e i).le.trans (lam_mono h i.2 le_rfl)

/-- [Reg09, Claim 2.13], first inequality. -/
theorem sqrt_div_lam_dual_le_eta (h : IsDiscreteLattice L) (hε : 0 < ε) :
    √(log (1 / ε) / π) / successiveMinimum (dual L) 1 ≤ smoothingParameter ε L := by
  rcases eq_or_ne L ⊥ with rfl | h0
  · simp [lam_of_rk_lt (j := 1) h (by simp [latticeRank])]
  obtain ⟨x, hx, x0, e⟩ := exists_shortest h.isLat_dual (h.dual_ne_bot h0)
  have hη := eta_pos h h0 hε
  have term_le : gaussianWeight (1 / smoothingParameter ε L) x ≤ ε :=
    (gaussianWeight_le_gaussianMass h.isLat_dual (one_div_pos.2 hη) sdiff_subset ⟨hx, x0⟩).trans
    ((flatness_le_iff h hη hε).2 le_rfl)
  rw [gaussianWeight] at term_le
  rw [← e, div_le_iff₀ (norm_pos_iff.2 x0), sqrt_le_left (by positivity)]
  logs

end Euclid

/-! ## The smoothing parameter of `ℤ` -/

@[sign] theorem etaZ_pos (hε : 0 < ε) : 0 < integerSmoothing ε :=
  eta_pos (isLat_span_singleton one_ne_zero) (by simp) hε

theorem etaZ_le_iff (hε : 0 < ε) (hs : 0 < s) : integerSmoothing ε ≤ s ↔ intMass s⁻¹ 0 - 1 ≤ ε := by
  rw [← flatness_int hs, flatness_le_iff (isLat_span_singleton one_ne_zero) hs hε, integerSmoothing]

theorem isLeast_etaZ (hε : 0 < ε) : IsLeast {t | 0 < t ∧ intMass t⁻¹ 0 - 1 ≤ ε} (integerSmoothing ε) :=
  ⟨⟨etaZ_pos hε, (etaZ_le_iff hε (etaZ_pos hε)).1 le_rfl⟩, fun _ ht => (etaZ_le_iff hε ht.1).2 ht.2⟩

/-- PAPER. P02 Section 1.1: `η_ε(ℤ x) = η_ε(ℤ) ‖x‖`. -/
theorem eta_line {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {x : F}
    (hx : x ≠ 0) (ε : ℝ) : smoothingParameter ε (span ℤ {x}) = integerSmoothing ε * ‖x‖ := by
  have := ((isLat_span_singleton (one_ne_zero' ℝ)).similar_linearImage (norm_pos_iff.2 hx)
    (f := LinearMap.toSpanSingleton ℝ F x) fun t _ => by simp [norm_smul, mul_comm]).eta_eq ε
  simpa [linearImage, map_span, mul_comm, integerSmoothing] using this

theorem one_le_sqrt_log {x : ℝ} (hx : 24 ≤ x) : 1 ≤ √(log x / π) := one_le_sqrt.2 (by logs)

/-- PAPER. P02 Fact 2.3 (d)(iii); P03 Fact 1.5 (c). -/
theorem etaZ_mem (hε : 0 < ε) (hε' : ε ≤ 1 / 12) :
    √(log (2 / ε) / π) ≤ integerSmoothing ε ∧ integerSmoothing ε ≤ √(log (2.001 / ε) / π) := by
  obtain ⟨pos, mass_le⟩ := (isLeast_etaZ hε).1
  have atLeast : 2 * exp (-π * integerSmoothing ε ^ 2) ≤ ε := (two_mul_exp_le_intMass pos).trans mass_le
  refine ⟨(sqrt_le_left pos.le).2 (by logs), ?_⟩
  set t := √(log (2.001 / ε) / π)
  have one_le : 1 ≤ t := one_le_sqrt_log (by logs)
  have atMost : intMass t⁻¹ 0 - 1 ≤ 2.001 * exp (-π * t ^ 2) := intMass_inv_le one_le
  have value : 2.001 * exp (-π * t ^ 2) = ε := by
    rw [sq_sqrt (by logs)]
    logs
  exact (etaZ_le_iff hε (one_pos.trans_le one_le)).2 (atMost.trans_eq value)

theorem one_le_etaZ (hε : 0 < ε) (hε' : ε ≤ 1 / 12) : 1 ≤ integerSmoothing ε :=
  (one_le_sqrt_log (by rw [le_div_iff₀ hε]; linarith)).trans (etaZ_mem hε hε').1

/-! ## Lattices without short dual vectors; `ℤ^ι` -/

/-- [MR07, Lemma 3.2]: `η_ε(L) ≤ √n / λ₁(L^*)` for `ε = 2^(-n)`. -/
theorem Euclid.eta_two_pow_le (h : IsDiscreteLattice L) :
    smoothingParameter (2⁻¹ ^ latticeRank L) L ≤ √(latticeRank L) / successiveMinimum (dual L) 1 := by
  rcases eq_or_ne L ⊥ with rfl | h0
  · simp
  have hr := h.one_le_rk_iff.2 h0
  have hl := lam_one_pos h.isLat_dual (h.dual_ne_bot h0)
  exact eta_le_of_flatness_le (by positivity) ((gaussianMass_diff_le_inv_pow h.isLat_dual (by positivity) hr
    h.rk_dual.le fun x hx x0 => (le_of_eq (by field_simp)).trans (lam_one_le hx x0)).trans (by logs))

/-- [MR07, Lemma 3.3] for `ℤⁿ`. -/
theorem Euclid.eta_integerLattice_le {ι : Type} [Fintype ι] (hε : 0 < ε) :
    smoothingParameter ε (integerLattice ι) ≤ √(log (2 * Fintype.card ι * (1 + 1 / ε)) / π) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (integerLattice ι) ⊥, eta_bot]
    exact sqrt_nonneg _
  · exact eta_le_of_flatness_le (intMass_inv_pow_le hε Fintype.card_pos le_rfl).1 (flatness_integerLattice_le hε le_rfl)

end QL

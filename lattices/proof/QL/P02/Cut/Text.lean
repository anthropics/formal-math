/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.Cut.Filtration
public import QL.P02.Cut.Dilation
public import QL.Algo.Lattice.Basis.ListsPoly
import QL.Lattice.Smoothing.Closure
public import QL.Lattice.Filtration.Profile
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Filtration.NdMax
public import QL.Lattice.ReverseMinkowski.RS24

/-! # Paper 2, Sections 1 to 4: claims in the running text, and fuller forms of some clauses -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X L : Submodule ℤ F}
  {ε s s' : ℝ} {k : ℕ}

theorem etaZ_anti {ε' : ℝ} (hε : 0 < ε) (le : ε ≤ ε') : integerSmoothing ε' ≤ integerSmoothing ε :=
  (isLeast_etaZ (hε.trans_le le)).2 ⟨etaZ_pos hε, (isLeast_etaZ hε).1.2.trans le⟩

/-- PAPER. P02 Section 1.1: `η_ε(ℤ) = O(√(log (2/ε)))` for `ε < 1`. -/
theorem etaZ_le (hε : 0 < ε) (hε' : ε < 1) : integerSmoothing ε ≤ 2 * √(log (2 / ε)) := by
  have log_le : log 2 ≤ log (2 / ε) := log_le_log two_pos (le_div_self zero_le_two hε hε'.le)
  rcases le_total ε (1 / 12) with small | large
  · exact (etaZ_mem hε small).2.trans (by logs [log (2.001 / ε) ≤ 2 * log (2 / ε), 0 < log (2.001 / ε)])
  · refine (etaZ_anti (by norm_num) large).trans ((etaZ_mem (by norm_num) le_rfl).2.trans ?_)
    logs [log (2.001 / (1 / 12)) ≤ 5 * log (2 / ε)]

/-- PAPER. P02 Example 3.5, the instance `L = ℤ x + T ℤ^(n-1)`; `e` is the standard basis of `ℤ^(n-1)`. -/
theorem smoothTerm_of_one_short (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s) {e : Fin k → F} (he : Orthonormal ℝ e) {x : F}
    (orth : ∀ i, ⟪x, e i⟫_ℝ = 0) {T : ℝ} (pos : 0 < ‖x‖) (lt : ‖x‖ < T) (hL : L = span ℤ {x} ⊔ T • spannedLattice e) :
    (s < integerSmoothing ε * ‖x‖ → smoothTerm ε L s = ⊥) ∧
      (integerSmoothing ε * ‖x‖ ≤ s → s < integerSmoothing ε * T → smoothTerm ε L s = span ℤ {x}) ∧
      (integerSmoothing ε * T ≤ s → smoothTerm ε L s = L) := by
  have lt' : integerSmoothing ε * ‖x‖ < integerSmoothing ε * T := mul_lt_mul_of_pos_left lt (etaZ_pos hε)
  let b : Fin (k + 1) → F := Fin.cons x fun i => T • e i
  have norms (i) : ‖b (.succ i)‖ = T := by simp [b, norm_smul, he.1 i, abs_of_pos (pos.trans lt)]
  have orthogonal : Pairwise fun i j => ⟪b i, b j⟫_ℝ = 0 := by
    intro i j ne
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl ne
    · simp [b, real_inner_smul_right, orth]
    · simp [b, real_inner_comm x, real_inner_smul_right, orth]
    · simp [b, real_inner_smul_left, real_inner_smul_right, he.2 (mt (congrArg Fin.succ) ne)]
  have hb : IsBasis b L := by
    refine ⟨linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => norm_pos_iff.1 ?_) orthogonal, ?_⟩
    · induction i using Fin.cases
      exacts [pos, norms _ ▸ pos.trans lt]
    · rw [hL, spannedLattice, Fin.range_cons, span_insert, spannedLattice, pointwise_smul_def, map_span,
        ← Set.range_comp]
      rfl
  have short : b '' {i | integerSmoothing ε * ‖b i‖ ≤ s} =
      {y | y = x ∧ integerSmoothing ε * ‖x‖ ≤ s} ∪ {y | y ∈ Set.range (b ∘ .succ) ∧ integerSmoothing ε * T ≤ s} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.exists_fin_succ, norms]
    simp [and_comm, eq_comm, b]
  rw [smoothTerm_of_orthogonal hε hε' hb.isLat hs hb orthogonal, short]
  refine ⟨fun below => ?_, fun above below => ?_, fun above => ?_⟩
  · simp [below.not_ge, (below.trans lt').not_ge]
  · simp [above, below.not_ge]
  · rw [← hb.spannedLattice_eq, spannedLattice, Fin.range_fin_succ]
    simp [above, lt'.le.trans above, b, Fin.tail_def, Set.range]

/-- PAPER. P02, after Definition 3.6: the smoothing minima of a lattice with an orthogonal basis. -/
theorem smMin_of_orthogonal (hε : 0 < ε) (hε' : ε < 1) {b : Fin k → F} (hb : IsBasis b X)
    (orth : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) (ord : Monotone fun i => ‖b i‖) (i : Fin k) :
    smMin ε X (i + 1) = integerSmoothing ε * ‖b i‖ := by
  obtain ⟨⟨j, hj, lower⟩, j', hj', upper⟩ := smMin_mem_of_basis hε hε' hb.isLat hb i
  have hη : 0 ≤ integerSmoothing ε := (etaZ_pos hε).le
  rw [show gramSchmidt ℝ b = b from gramSchmidt_of_orthogonal ℝ orth] at lower upper
  apply le_antisymm
  · exact upper.trans (mul_le_mul_of_nonneg_left (ord hj') hη)
  · exact (mul_le_mul_of_nonneg_left (ord hj) hη).trans lower

section
variable {n : ℕ} {M : Submodule ℤ (Vec (Fin n))} {a : Vec (Fin n)}

/-- PAPER. P02 Definition 4.1, after it: smooth lattices. -/
theorem NearOrth.eq_zero_of_smoothTerm_eq (hn : 1 ≤ n) (e : smoothTerm ε M s = M) (mem : a ∈ linearSpan M)
    (ha : NearOrth a (linearSpan (smoothTerm ε M s))) : a = 0 := ha.eq_zero hn (e.symm ▸ mem)

/-- PAPER. P02 Definition 4.1, after it: short dual vectors. -/
theorem nearOrth_of_mem_dual (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice M) (hs : 0 < s) (ha : a ∈ dual M)
    (lt : ‖a‖ < integerSmoothing ε / s) :
    a ∈ linearSpan M ∧ (∀ y ∈ linearSpan (smoothTerm ε M s), ⟪a, y⟫_ℝ = 0) ∧
      NearOrth a (linearSpan (smoothTerm ε M s)) := by
  have orth : linearSpan (smoothTerm ε M s) ≤ LinearMap.ker (innerₗ _ a) :=
    span_le.2 (inner_eq_zero_of_mem_smoothTerm hε hε' h hs ha lt)
  refine ⟨ha.1, orth, fun y hy => ?_⟩
  rw [show ⟪a, y⟫_ℝ = 0 from orth hy, abs_zero]
  positivity

/-- PAPER. P02 Definition 4.1, after it: larger scales. -/
theorem NearOrth.of_le_scale (hε : 0 < ε) (_hε' : ε < 1) (h : IsDiscreteLattice M) (hs : 0 < s) (le : s ≤ s')
    (ha : NearOrth a (linearSpan (smoothTerm ε M s'))) : NearOrth a (linearSpan (smoothTerm ε M s)) :=
  ha.mono (span_mono (smoothTerm_mono hε h hs le))

end

/-! ## Remark 3.11: the canonical filtration -/

/-- P02 Remark 3.11: `L^[μ]` is the term `below h μ` of the canonical filtration. -/
theorem isGreatest_below (h : IsDiscreteLattice X) {μ : ℝ} (hμ : 0 < μ) :
    IsGreatest {Λ | Λ ≤ X ∧ determinantSmoothing Λ ≤ μ} (below h μ) :=
  ⟨⟨below_le h μ, ndMax_below_le h hμ⟩, fun _ hΛ => le_below_of_ndMax_le h hμ hΛ.1 hΛ.2⟩

private theorem smoothTerm_le_below (hε : 0 < ε) (h : IsDiscreteLattice X) (hs : 0 < s) :
    smoothTerm ε X s ≤ below h ((1 + ε) * s) := by
  have term : IsDiscreteLattice (smoothTerm ε X s) := isLat_smoothTerm h ε s
  refine le_below_of_ndMax_le h (by positivity) (smoothTerm_le ..)
    (term.etaDet_le_of_along (by positivity) fun W sat ne => ?_)
  exact (((isSmooth_smoothTerm hε h hs).along hε hs term sat).smoothing_le hε hs (sat.isLat_along term)
    (sat.along_eq_bot_iff.not.2 ne)).2

/-- The smoothing parameter in terms of `η_det`, by the reverse Minkowski theorem for the dual lattice: the mass of the
nonzero vectors is at most `1/2` under `ρ_(1/t₀)`, and `t` with `t² ≥ t₀² + η²` gains the factor `exp (-π η²)`. -/
private theorem eta_le_of_ndMax (hε : 0 < ε) (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {d t₁ : ℝ} (d0 : 0 < d)
    (ed : d = determinantSmoothing L) (le : 10 * (log (latticeRank L) + 2) ≤ t₁) :
    smoothingParameter ε L ≤ (t₁ + integerSmoothing ε) * d := by
  have hη : 0 < integerSmoothing ε := etaZ_pos hε
  have long : ENNReal.ofReal d⁻¹ ≤ extendedMinNormalizedDet (Euclid.dual L) := by
    rw [ENNReal.ofReal_inv_of_pos d0, ENNReal.inv_le_iff_inv_le, ← h.ndMax_eq_inv, ed]
  have t0 : 0 < 10 * (log (latticeRank L) + 2) := by positivity
  have pos : 0 < (t₁ + integerSmoothing ε) * d := by positivity [t0.trans_le le]
  have mass := RS24.rhoSet_le_of_le_ndMin h.isLat_dual (h.dual_ne_bot h0) (inv_pos.2 d0) long (one_div_pos.2 pos)
  rw [h.rk_dual,
    show d⁻¹ ^ 2 / (1 / ((t₁ + integerSmoothing ε) * d)) ^ 2 = (t₁ + integerSmoothing ε) ^ 2 by field] at mass
  generalize 10 * (log (latticeRank L) + 2) = t₀ at *
  have narrow : 1 / ((t₁ + integerSmoothing ε) * d) ≤ d⁻¹ / t₀ := by
    logs [t₀ ≤ t₁ + integerSmoothing ε]
  have squares : t₀ ^ 2 + integerSmoothing ε ^ 2 ≤ (t₁ + integerSmoothing ε) ^ 2 := by
    nlinarith [mul_pos (t0.trans_le le) hη]
  have gain : exp (-π * ((t₁ + integerSmoothing ε) ^ 2 - t₀ ^ 2)) ≤ exp (-π * integerSmoothing ε ^ 2) := by logs
  have small : exp (-π * integerSmoothing ε ^ 2) / 2 ≤ ε := by
    linarith [(two_mul_exp_le_intMass hη).trans (isLeast_etaZ hε).1.2, exp_pos (-π * integerSmoothing ε ^ 2)]
  exact (isLeast_smoothing h h0 hε).2 ⟨pos, by linarith [mass narrow]⟩

private theorem below_le_smoothTerm (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) :
    below h s ≤ smoothTerm ε X ((10 * (log (latticeRank X) + 2) + integerSmoothing ε) * s) := by
  rcases eq_or_ne (below h s) ⊥ with e | h0
  · exact e ▸ bot_le
  have hΛ : IsDiscreteLattice (below h s) := isLat_below h s
  have d_le := ndMax_below_le h hs
  have le : 10 * (log (latticeRank (below h s)) + 2) ≤ 10 * (log (latticeRank X) + 2) := by
    gcongr
    exact h.rk_mono (below_le h s)
  refine le_smoothTerm hε hε' h (by positivity) (below_le h s) h0
    ((eta_le_of_ndMax hε hΛ h0 (hΛ.etaDet_pos h0) rfl le).trans ?_)
  gcongr

/-- P02 Remark 3.11: the two inclusions. -/
theorem smoothTerm_between (hε : 0 < ε) (hε' : ε < 1) (h : IsDiscreteLattice X) (hs : 0 < s) :
    smoothTerm ε X s ≤ below h ((1 + ε) * s) ∧
    below h s ≤ smoothTerm ε X ((10 * (log (latticeRank X) + 2) + integerSmoothing ε) * s) :=
  ⟨smoothTerm_le_below hε h hs, below_le_smoothTerm hε hε' h hs⟩

/-- P02 Remark 3.11: the lattices `L^[μ]`, `μ > 0`, are exactly the terms of the canonical filtration. -/
theorem range_below (h : IsDiscreteLattice X) :
    {Λ | ∃ μ > 0, below h μ = Λ} = {Λ | ∃ i ≤ (degree h).len, term h i = Λ} := by
  refine Set.ext fun Λ => ⟨?_, ?_⟩
  · rintro ⟨μ, -, rfl⟩
    obtain ⟨i, hi, e⟩ := exists_below_eq_term h μ
    exact ⟨i, hi, e.symm⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨l, e⟩ := (degree h).isTerm_iff.2 ⟨i, hi, rfl⟩
    exact ⟨exp (-l), exp_pos _, by simpa [below, term] using congrArg Subtype.val e.symm⟩

end QL.P02

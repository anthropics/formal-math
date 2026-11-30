/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Filtration.Scale
public import QL.Lattice.Hermitian.Degree.Duality

/-! # The canonical filtration (P01 Corollary 10.8) -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι : Type} [Fintype ι]
  (M : HermitianLattice E ι 𝕜)

/-- `W` is a term of the canonical filtration of `M`. -/
abbrev IsTerm (W : M.Saturated) : Prop := M.degree.IsTerm W

/-- P01 Corollary 10.8: the `M^{≥ t}` form the chain `0 = M_0 ⊊ … ⊊ M_s = M`. -/
theorem isFlag_term : IsFlag M.degree.term M.degree.len ∧ ∀ W, M.IsTerm W ↔ ∃ i ≤ M.degree.len, W = M.degree.term i :=
  ⟨M.degree.isCanonical_term.toIsFlag, fun _ => M.degree.isTerm_iff⟩

/-- P01 Corollary 10.8 (a) with (10.3); `M_i^∨` is taken in coordinates of `M_i`. -/
theorem roles [DecidableEq ι] {i : ℕ} (hi : i < M.degree.len) :
    (M.subquotient (M.degree.term i) (M.degree.term (i + 1))).Semistable ∧
      (M.subquotient (M.degree.term i) (M.degree.term (i + 1))).slopeOfLattice = M.degree.muTerm (i + 1) ∧
      (M.quotient (M.degree.term i)).muMax = M.degree.muTerm (i + 1) ∧
      ((M.degree.term (i + 1)).asLattice).muMin = M.degree.muTerm (i + 1) ∧
      -((M.degree.term (i + 1)).asLattice).coords.dual.muMax = M.degree.muTerm (i + 1) := by
  have le := M.degree.term_mono i.le_succ
  have min_eq := (M.muMin_asLattice _).trans (M.degree.muMinOn_term hi)
  refine ⟨(M.semistable_subquotient le).2 (M.degree.isCanonical_term.semistable i hi), M.mu_subquotient le,
    (M.muMax_quotient _).trans (M.degree.muMaxOn_term hi), min_eq, ?_⟩
  rw [muMax_dual, neg_neg]
  exact (exists_iso_coords _).choose.muMin_eq.trans min_eq

/-- P01 Corollary 10.8 (c), first assertion. -/
theorem term_dual [DecidableEq ι] [M.Full] :
    M.dual.degree.len = M.degree.len ∧
      ∀ i ≤ M.degree.len, M.dual.degree.term i = M.perp (M.degree.term (M.degree.len - i)) := by
  obtain ⟨e, he⟩ := M.exists_iso_dual
  exact ⟨e.len_eq.symm.trans M.degree.len_dual, fun i hi => by rw [← e.map_term, M.degree.term_dual hi, he]⟩

/-- P01 Corollary 10.8 (c), first assertion, for a lattice of any rank: the terms for `M^∨` are the `M_i^⊥`. The columns
of `subMat M.span` are the coordinates of `M`. -/
theorem term_dual_coords :
    M.coords.dual.degree.len = M.degree.len ∧ ∀ i ≤ M.degree.len, ∀ u,
      u ∈ (M.coords.dual.degree.term i).1 ↔ u ∈ M.coords.dual.carrierModule ∧
      ∀ x, subMat M.span *ᵥ x ∈ (M.degree.term (M.degree.len - i)).1 → u ⬝ᵥ x = 0 := by
  obtain ⟨e, he⟩ := M.exists_iso_coords
  refine ⟨M.coords.term_dual.1.trans e.len_eq, fun i hi u => ?_⟩
  rw [M.coords.term_dual.2 i (hi.trans_eq e.len_eq.symm), mem_perp, e.len_eq, ← e.map_term, he]
  exact and_congr_right' (forall_congr' fun x => imp_congr_left
    ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, h⟩ => subMat_injective _ h ▸ hy⟩)

/-- P01 Corollary 10.8 (c), second assertion. -/
theorem term_subquotient [DecidableEq ι] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M.degree.len) :
    (M.subquotient (M.degree.term a) (M.degree.term b)).degree.len = b - a ∧ ∀ l, a + l ≤ b →
      ((M.subquotient (M.degree.term a) (M.degree.term b)).degree.term l).1 =
        imageUnder (quotientMatrix (M.degree.term a).span) (M.degree.term (a + l)).1 := by
  obtain ⟨e, he⟩ := M.exists_emb_subquotient _ _ (M.degree.term_mono hab)
  exact ⟨e.len_of_term hb, fun l hl => by rw [← e.term_of_term hb hl, he]⟩

theorem isCanonical_iff [DecidableEq ι] {Y : ℕ → M.Saturated} {p : ℕ} :
    M.degree.IsCanonical Y p ↔
      IsFlag Y p ∧ (∀ i < p, (M.subquotient (Y i) (Y (i + 1))).Semistable) ∧
      ∀ i, i + 1 < p → (M.subquotient (Y (i + 1)) (Y (i + 2))).slopeOfLattice <
        (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice := by
  refine (and_iff_right_of_imp (·.toIsFlag)).symm.trans (and_congr_right fun hY => ?_)
  have semistable (i) (hi : i < p) := M.semistable_subquotient (hY.lt i hi).le
  have slope (i) (hi : i < p) := M.mu_subquotient (hY.lt i hi).le
  exact ⟨fun h => ⟨fun i hi => (semistable i hi).2 (h.semistable i hi), fun i hi => by
      rw [slope i (by omega), slope (i + 1) hi]; exact h.falls i hi⟩,
    fun h => ⟨hY, fun i hi => (semistable i hi).1 (h.1 i hi), fun i hi => by
      rw [← slope i (by omega), ← slope (i + 1) hi]; exact h.2 i hi⟩⟩

/-- (Characterization) of P01 Corollary 10.8, first assertion. -/
theorem eq_term_iff [DecidableEq ι] {Y : ℕ → M.Saturated} {p : ℕ} :
    (p = M.degree.len ∧ ∀ i ≤ p, Y i = M.degree.term i) ↔
    IsFlag Y p ∧ (∀ i < p, (M.subquotient (Y i) (Y (i + 1))).Semistable) ∧
      ∀ i, i + 1 < p → (M.subquotient (Y (i + 1)) (Y (i + 2))).slopeOfLattice <
        (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice :=
  Degree.isCanonical_iff_eq_term.symm.trans M.isCanonical_iff

/-- (Characterization) of P01 Corollary 10.8, second assertion: the points of the terms are the vertices of the polygon,
and a saturated submodule whose point is a vertex is the corresponding term. -/
theorem isTerm_iff_isVertex :
    (∀ W : M.Saturated, M.IsTerm W ↔ IsVertex M.rank M.polygon (QL.moduleRank W.1) ∧
      M.metric.degree W.1 = M.polygon (QL.moduleRank W.1)) ∧
      (∀ g ≤ M.rank, IsVertex M.rank M.polygon g → ∃ W : M.Saturated, M.IsTerm W ∧ QL.moduleRank W.1 = g) ∧
      ∀ W W' : M.Saturated, M.IsTerm W → M.IsTerm W' → QL.moduleRank W.1 = QL.moduleRank W'.1 → W = W' :=
  ⟨fun _ => M.degree.isTerm_iff_isVertex, fun _ => M.degree.exists_isTerm_of_isVertex,
    fun _ _ => Degree.IsTerm.eq_of_rk_eq⟩

end QL.HermitianLattice

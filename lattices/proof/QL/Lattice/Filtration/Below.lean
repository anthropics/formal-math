/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Scale
public import QL.Lattice.Filtration.Extremes

/-! # The sublattices `X^{≤ λ}` of a Euclidean lattice (P01 Definition 11.1, Corollary 11.2) -/

public section

namespace QL.Euclid

open Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X W Y : Submodule ℤ F}
  {l l' : ℝ} {x : F}

/-- P01 Definition 11.1: `X^{≤ λ} = X^{≥ -log λ}`. -/
@[expose] noncomputable def below (h : IsDiscreteLattice X) (l : ℝ) : Submodule ℤ F := ((degree h).ge (-log l)).1

theorem isSat_below (h : IsDiscreteLattice X) (l : ℝ) : IsSaturated (below h l) X := ((degree h).ge _).2

theorem below_le (h : IsDiscreteLattice X) (l : ℝ) : below h l ≤ X := (isSat_below h l).le

theorem isLat_below (h : IsDiscreteLattice X) (l : ℝ) : IsDiscreteLattice (below h l) := h.mono (below_le h l)

/-- P01 Definition 11.1: `X^{≤ λ}` is the only primitive `W` with `η_det W ≤ λ < nd_min (X / W)`. -/
theorem eq_below_iff (h : IsDiscreteLattice X) (hl : 0 < l) : W = below h l ↔ IsBelow X l W := by
  have key (W : Sat X) :
      (determinantSmoothing W.1 ≤ l ∧ .ofReal l < extendedMinNormalizedDet (quotientLattice W.1 X)) ↔
      ((-log l : ℝ) : EReal) ≤ (degree h).muMinOn ⊥ W ∧ (degree h).muMaxOn W ⊤ < (-log l : ℝ) := by
    rw [(h.mono W.2.le).ndMax_le_iff hl, (W.2.isLat_along h).lt_ndMin_iff hl, muMin_sub h W, muMax_along h W ⊤ le_top]
  refine ⟨?_, fun ⟨hs, h'⟩ => congrArg Subtype.val ((degree h).ge_eq_iff.2 ((key ⟨W, hs⟩).1 h')).symm⟩
  rintro rfl
  exact ⟨isSat_below h l, (key _).2 ((degree h).ge_eq_iff.1 rfl)⟩

theorem ndMax_below_le (h : IsDiscreteLattice X) (hl : 0 < l) :
    determinantSmoothing (below h l) ≤ l :=
  ((eq_below_iff h hl).1 rfl).2.1

/-- P01 Theorem 10.7(b) for `X^{≤ λ}`: it contains every sublattice `Y` with `η_det Y ≤ λ`. -/
theorem le_below_of_ndMax_le (h : IsDiscreteLattice X) (hl : 0 < l) (hY : Y ≤ X)
    (h' : determinantSmoothing Y ≤ l) :
    Y ≤ below h l := le_ge h hY (((h.mono hY).ndMax_le_iff hl).1 h')

/-- P01 Theorem 10.7(b) for `X^{≤ λ}`: it lies in every primitive `W` with `nd_min (X / W) > λ`. -/
theorem below_le_of_lt_ndMin (h : IsDiscreteLattice X) (hl : 0 < l) (hs : IsSaturated W X)
    (h' : .ofReal l < extendedMinNormalizedDet (quotientLattice W X)) : below h l ≤ W := by
  rw [(hs.isLat_along h).lt_ndMin_iff hl, muMax_along h ⟨W, hs⟩ ⊤ le_top] at h'
  exact (degree h).ge_le h'

/-! ## Corollary 11.2 -/

/-- P01 Corollary 11.2 (a): `X^{≤ λ}` contains the semistable sublattices `Y` with `nd Y ≤ λ`. -/
theorem le_below (h : IsDiscreteLattice X) (hl : 0 < l) (hY : Y ≤ X) (hs : Semistable Y)
    (h' : normalizedDet Y ≤ l) : Y ≤ below h l :=
  le_below_of_ndMax_le h hl hY ((hs.ndMax_eq (h.mono hY)).trans_le h')

/-- P01 Corollary 11.2 (a): `X^{≤ λ}` contains all `x ∈ X` with `‖x‖ ≤ λ`. -/
theorem mem_below (h : IsDiscreteLattice X) (hl : 0 < l) (hX : x ∈ X) (hx : ‖x‖ ≤ l) : x ∈ below h l := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (le_below h hl ((Submodule.span_singleton_le_iff_mem _ _).2 hX)
      (semistable_span_singleton h0) ((nd_span_singleton h0).trans_le hx))

/-- P01 Theorem 10.7(b) for `X^{≤ λ}`: `λ^(rk W) / det W` is maximal at `W = X^{≤ λ}`. -/
theorem pow_div_covol_le (h : IsDiscreteLattice X) (hl : 0 < l) (hW : W ≤ X) :
    l ^ latticeRank W / covolume W ≤ l ^ latticeRank (below h l) / covolume (below h l) := by
  have covol_pos := (h.mono hW).covol_pos
  have below_pos := (isLat_below h l).covol_pos
  have := deg_sub_le_ge h hW (-log l)
  rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) covol_pos.ne',
    log_div (by positivity) below_pos.ne', log_pow, log_pow]
  simp only [deg] at this
  unfold below
  linarith

/-- P01 Corollary 11.2 (b): `det X^{≤ λ} ≤ λ^(rk X^{≤ λ})`. -/
theorem covol_below_le (h : IsDiscreteLattice X) (hl : 0 < l) :
    covolume (below h l) ≤ l ^ latticeRank (below h l) := by
  have := pow_div_covol_le h hl bot_le
  rwa [covol_bot, latticeRank_bot, pow_zero, div_one, one_le_div (isLat_below h l).covol_pos] at this

/-- P01 Corollary 11.2 (c): `X^{≤ λ} ⊆ X^{≤ λ'}` for `λ ≤ λ'`. -/
theorem below_mono (h : IsDiscreteLattice X) (hl : 0 < l) (h' : l ≤ l') : below h l ≤ below h l' :=
  (degree h).ge_anti (neg_le_neg (log_le_log hl h'))

/-- P01 Corollary 11.2 (c): an isometry of `X` onto itself maps `X^{≤ λ}` onto itself. -/
theorem linearImage_below (h : IsDiscreteLattice X) (f : F →ₗ[ℝ] F) (hm : linearImage f X = X)
    (hf : ∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) (l : ℝ) :
    linearImage f (below h l) = below h l := linearImage_ge_eq h f hm hf _

end QL.Euclid

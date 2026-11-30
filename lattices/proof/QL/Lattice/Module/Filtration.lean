/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Module.Basic
public import QL.Lattice.Filtration.Profile

/-! # The canonical filtration of a module lattice (P01, Theorem 10.1, third assertion; Lemma 11.5 (a), (b)) -/

public section

namespace QL.Euclid.IsModLat

open Finset

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F}
  {ζ : F ≃ₗᵢ[ℝ] F} {n k : ℕ}

section
variable (h : IsModLat n k Λ ζ)
include h

/-- Theorem 10.1, third assertion: the terms are submodules. -/
theorem isSubmod_term (i : ℕ) : IsSubmod ζ ((degree h.isLat).term i).1 Λ :=
  ⟨((degree h.isLat).term i).2.le, linearImage_term_eq h.isLat _ h.act_eq (fun x _ => ζ.norm_map x) i⟩

/-- Theorem 10.1, third assertion: `s ≤ k`. -/
theorem len_le : (degree h.isLat).len ≤ k := by
  have key : ∀ i ≤ (degree h.isLat).len, i * n ≤ latticeRank ((degree h.isLat).term i).1 := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      have grows : latticeRank _ < latticeRank _ :=
        (degree h.isLat).rk_strictMono ((degree h.isLat).term_lt_term i.lt_succ_self hi)
      obtain ⟨c, hc⟩ := h.dvd_rk (h.isSubmod_term (i + 1))
      have lt := (ih (by omega)).trans_lt grows
      rw [hc, mul_comm n] at lt ⊢
      exact Nat.mul_le_mul_right n (Nat.lt_of_mul_lt_mul_right lt)
  have := key _ le_rfl
  rw [Degree.term_len, Sat.coe_top, h.rk_eq] at this
  exact Nat.le_of_mul_le_mul_right this h.pos

/-- P01 Lemma 11.5 (a): `Λ^{≤ λ}` is a saturated submodule. -/
theorem isSubmod_below (l : ℝ) : IsSubmod ζ (below h.isLat l) Λ ∧ IsSaturated (below h.isLat l) Λ :=
  have ⟨i, _, e⟩ := exists_below_eq_term h.isLat l
  e ▸ ⟨h.isSubmod_term i, ((degree h.isLat).term i).2⟩

end

/-- PAPER. The remark after P01 Definition 9.3: it is enough to test the submodules. -/
theorem semistable_iff (h : IsModLat n k Λ ζ) :
    Semistable Λ ↔ Λ ≠ ⊥ ∧ ∀ W, IsSubmod ζ W Λ → W ≠ ⊥ → normalizedDet Λ ≤ normalizedDet W := by
  refine and_congr_right fun h0 => ⟨fun e W hW hb => e ▸ h.isLat.minNormalizedDet_le hW.le hb, fun hW => ?_⟩
  obtain ⟨⟨-, ne, densest⟩, -⟩ := isDestabilizing_term_one h.isLat h0
  exact (h.isLat.minNormalizedDet_le le_rfl h0).antisymm (densest ▸ hW _ (h.isSubmod_term 1) ne)

/-- PAPER. P01 Lemma 11.5 (a): each value of `j ↦ nd_j Λ` occurs with a multiplicity divisible by `n`. -/
theorem dvd_card_ndj_eq (h : IsModLat n k Λ ζ) (v : ℝ) :
    n ∣ #{j ∈ Icc 1 (latticeRank Λ) | successiveNormalizedDet Λ j = v} := by
  rcases ({j ∈ Icc 1 (latticeRank Λ) | successiveNormalizedDet Λ j = v}).eq_empty_or_nonempty with e | ⟨j, hj⟩
  · simp [e]
  simp only [mem_filter, mem_Icc] at hj
  obtain ⟨i, hi, lower, upper⟩ := (degree h.isLat).exists_term_of_le hj.1.1 hj.1.2
  have block : {j ∈ Icc 1 (latticeRank Λ) | successiveNormalizedDet Λ j = v} =
      Ioc (latticeRank (term h.isLat i)) (latticeRank (term h.isLat (i + 1))) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc, ← hj.2, ndj_eq_stepNd h.isLat lower upper]
    refine ⟨fun ⟨⟨a, b⟩, same⟩ => ?_, fun ⟨a, b⟩ => ⟨⟨by omega, b.trans ((degree h.isLat).rk_le_top _)⟩,
      ndj_eq_stepNd h.isLat a b⟩⟩
    obtain ⟨i', hi', lower', upper'⟩ := (degree h.isLat).exists_term_of_le a b
    rw [ndj_eq_stepNd h.isLat lower' upper', stepNd_eq_exp, stepNd_eq_exp, Real.exp_eq_exp, neg_inj] at same
    obtain rfl : i' = i := by
      rcases lt_trichotomy i' i with e | e | e
      · exact absurd same ((degree h.isLat).muTerm_lt (by omega) (by omega) (by omega)).ne'
      · exact e
      · exact absurd same ((degree h.isLat).muTerm_lt (by omega) (by omega) (by omega)).ne
    exact ⟨lower', upper'⟩
  rw [block, Nat.card_Ioc]
  exact Nat.dvd_sub (h.dvd_rk (h.isSubmod_term _)) (h.dvd_rk (h.isSubmod_term _))

/-- PAPER. P01 Lemma 11.5 (a): `nd_min Λ` is attained at a saturated submodule. -/
theorem exists_ndMin_eq (h : IsModLat n k Λ ζ) (h0 : Λ ≠ ⊥) :
    ∃ W, IsSubmod ζ W Λ ∧ IsSaturated W Λ ∧ W ≠ ⊥ ∧ extendedMinNormalizedDet Λ = .ofReal (normalizedDet W) :=
  have densest := isDestabilizing_term_one h.isLat h0
  ⟨_, h.isSubmod_term 1, ((degree h.isLat).term 1).2, densest.1.2.1, densest.ndMin_eq.symm⟩

/-- PAPER. P01 Lemma 11.5 (a): `η_det Λ` is attained at the quotient by a saturated submodule. -/
theorem exists_ndMax_eq (h : IsModLat n k Λ ζ) (h0 : Λ ≠ ⊥) :
    ∃ W, IsSubmod ζ W Λ ∧ IsSaturated W Λ ∧ W ≠ Λ ∧ determinantSmoothing Λ =
      normalizedDet (Euclid.quotientLattice W Λ) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (h.isLat.len_pos h0).ne'
  have last : (degree h.isLat).term (s + 1) = ⊤ := (degree h.isLat).term_eq_top_iff.2 hs.le
  refine ⟨_, h.isSubmod_term s, ((degree h.isLat).term s).2, fun e => ?_, ?_⟩
  · exact absurd ((degree h.isLat).term_eq_top_iff.1 (Subtype.ext e)) (by omega)
  · have nd_eq := stepNd_eq_exp h.isLat (s + 1)
    rw [stepNd, term, term, last, Nat.add_sub_cancel, Sat.coe_top] at nd_eq
    rw [nd_eq, h.isLat.etaDet_eq_exp (by rw [Degree.muMin, ← last, (degree h.isLat).muMinOn_term (by omega)])]

/-- PAPER. P01 Lemma 11.5 (b): a module lattice of rank one is semistable. -/
theorem semistable (h : IsModLat n 1 Λ ζ) : Semistable Λ := by
  have h0 := h.ne_bot le_rfl
  have saturated_eq_top (W) (hW : IsSubmod ζ W Λ) (hs : IsSaturated W Λ) (ne_bot : W ≠ ⊥) : W = Λ := by
    have rank_pos : 0 < latticeRank W := Nat.pos_of_ne_zero ((h.isLat.mono hs.le).rk_eq_zero_iff.not.2 ne_bot)
    have rank_ge : latticeRank Λ ≤ latticeRank W :=
      (h.rk_eq.trans (one_mul n)).trans_le (Nat.le_of_dvd rank_pos (h.dvd_rk hW))
    exact congrArg Subtype.val ((degree h.isLat).eq_of_le_of_rk_eq (a := ⟨W, hs⟩) (b := ⊤) le_top
      (le_antisymm (h.isLat.rk_mono hs.le) rank_ge))
  obtain ⟨W, hW, hs, ne_bot, e⟩ := h.exists_ndMin_eq h0
  exact semistable_iff_ndMin.2 ⟨h0, saturated_eq_top W hW hs ne_bot ▸ e⟩

end QL.Euclid.IsModLat

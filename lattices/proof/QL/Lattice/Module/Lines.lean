/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Module.Filtration

/-! # Lines of a module lattice (P01, Lemma 11.5 (c)) -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ L : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {x y : F}
  {n k : ℕ} {l : ℝ}

/-- `Λ ∩ K x`, the saturation of `R x`. -/
@[expose] def lineOf (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) (x : F) : Submodule ℤ F := (satOf Λ (cyc ζ x)).1

variable [FiniteDimensional ℝ F]

/-- `Λ ∩ K x` consists of the vectors of `Λ` with a nonzero multiple in `R x`. -/
theorem mem_lineOf (h : IsDiscreteLattice Λ) (hx : cyc ζ x ≤ Λ) :
    y ∈ lineOf Λ ζ x ↔ y ∈ Λ ∧ ∃ m : ℕ, 0 < m ∧ m • y ∈ cyc ζ x := by
  refine and_congr_right fun hy => ⟨h.exists_nsmul_mem hx hy, fun ⟨m, hm, e⟩ => ?_⟩
  refine (Submodule.smul_mem_iff (linearSpan _) (by positivity : (m : ℝ) ≠ 0)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  exact Submodule.subset_span e

namespace IsModLat

variable (h : IsModLat n k Λ ζ)
include h

omit [FiniteDimensional ℝ F] in
theorem isSubmod_cyc (hx : x ∈ Λ) : IsSubmod ζ (cyc ζ x) Λ :=
  h.isSubmod_of_le (cyc_le (fun _ => h.apply_mem) hx) fun _ => apply_mem_cyc

theorem rk_cyc (hx : x ∈ Λ) (h0 : x ≠ 0) : latticeRank (cyc ζ x) = n := by
  have dvd := h.dvd_rk (h.isSubmod_cyc hx)
  have lat := h.isLat.mono (h.isSubmod_cyc hx).le
  have ne_zero : latticeRank (cyc ζ x) ≠ 0 := fun e => h0 (lat.rk_eq_zero_iff.1 e ▸ mem_cyc_self ζ x :)
  refine le_antisymm ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero ne_zero) dvd)
  rw [cyc_eq_span h.pos (h.pow_apply x hx)]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin n)

/-- Proof of P01 Lemma 11.5 (c): `Λ ∩ K x` is a line. -/
theorem isLine_lineOf (hx : x ∈ Λ) (h0 : x ≠ 0) : IsLine n ζ (lineOf Λ ζ x) Λ :=
  ⟨h.isSubmod_satOf (h.isSubmod_cyc hx), (satOf _ _).2,
    (h.isLat.rk_satOf (h.isSubmod_cyc hx).le).trans (h.rk_cyc hx h0)⟩

omit [FiniteDimensional ℝ F] in
theorem mem_lineOf_self (hx : x ∈ Λ) : x ∈ lineOf Λ ζ x := le_satOf (h.isSubmod_cyc hx).le (mem_cyc_self ζ x)

/-- `Λ ∩ K x` is the only line that contains `x ≠ 0`. -/
theorem eq_lineOf (hL : IsLine n ζ L Λ) (hx : x ∈ L) (h0 : x ≠ 0) : L = lineOf Λ ζ x :=
  (congrArg Subtype.val ((degree h.isLat).eq_of_le_of_rk_eq (a := satOf Λ (cyc ζ x)) (b := ⟨L, hL.isSat⟩)
    (satOf_le (cyc_le (fun _ => hL.apply_mem) hx)) ((h.isLine_lineOf (hL.le hx) h0).rk_eq.trans hL.rk_eq.symm))).symm

/-- P01 Lemma 11.5 (c): `nd (Λ ∩ K x) ≤ nd (R x)`. -/
theorem nd_lineOf_le (hx : x ∈ Λ) : normalizedDet (lineOf Λ ζ x) ≤ normalizedDet (cyc ζ x) := by
  have le := (h.isSubmod_cyc hx).le
  have lat : IsDiscreteLattice (lineOf Λ ζ x) := h.isLat.mono (satOf _ _).2.le
  have same_rk : latticeRank (lineOf Λ ζ x) = latticeRank (cyc ζ x) := h.isLat.rk_satOf le
  exact lat.nd_le_of_index (le_satOf le) same_rk.symm

omit h in
/-- PAPER. P01 Lemma 11.5 (c): `nd (R x) ≤ ‖x‖`. -/
theorem nd_cyc_le (h : IsModLat n k Λ ζ) (hx : x ∈ Λ) (h0 : x ≠ 0) : normalizedDet (cyc ζ x) ≤ ‖x‖ := by
  have lat := h.isLat.mono (h.isSubmod_cyc hx).le
  have span_eq := cyc_eq_span h.pos (h.pow_apply x hx)
  have indep : LinearIndependent ℝ fun i : Fin n => (ζ ^ (i : ℕ)) x := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Submodule.span_span_of_tower ℤ, ← span_eq]
    exact (h.rk_cyc hx h0).symm.trans lat.rk_eq_finrank_linearSpan
  have hadamard := (IsBasis.mk indep span_eq.symm).covol_le_prod
  rw [← lat.nd_pow, h.rk_cyc hx h0] at hadamard
  exact (pow_le_pow_iff_left₀ lat.nd_pos.le (norm_nonneg _) h.pos.ne').1 (by simpa using hadamard)

/-- P01 Lemma 11.5 (c): `Λ^{≤ λ}` contains every line `L` with `nd L ≤ λ`. -/
theorem line_le_below (hl : 0 < l) (hL : IsLine n ζ L Λ) (h' : normalizedDet L ≤ l) : L ≤ below h.isLat l :=
  le_below _ hl hL.le (h.isModLat_of_rk hL.toIsSubmod (hL.rk_eq.trans (one_mul n).symm)).semistable h'

/-- P01 Lemma 11.5 (c): `Λ^{≤ λ}` contains every `x` with `nd (R x) ≤ λ`. -/
theorem mem_below_of_nd_cyc_le (hl : 0 < l) (hx : x ∈ Λ) (h0 : x ≠ 0) (h' : normalizedDet (cyc ζ x) ≤ l) :
    x ∈ below h.isLat l :=
  h.line_le_below hl (h.isLine_lineOf hx h0) ((h.nd_lineOf_le hx).trans h') (h.mem_lineOf_self hx)

end IsModLat

end QL.Euclid

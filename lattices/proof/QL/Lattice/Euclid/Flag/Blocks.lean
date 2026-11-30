/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Saturated.Integer

/-! # Bases in blocks; bases that extend bases of primitive sublattices -/

public section

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F} {X X₁ : Submodule ℤ F}
  [FiniteDimensional ℝ F]

/-- P02 Fact 2.1 (h); P03 Fact 1.1 (f), for two blocks; longer chains follow by induction. -/
theorem _root_.QL.IsBasis.append (hs : IsSaturated X₁ X) (hb : IsBasis b X₁) {c : Fin l → F}
    (mem : ∀ i, c i ∈ X) (hc : IsBasis ((linearSpan X₁)ᗮ.starProjection ∘ c) (quotientLattice X₁ X)) :
    IsBasis (Fin.append b c) X ∧ (∀ i, gramSchmidt ℝ (Fin.append b c) (.castAdd l i) = gramSchmidt ℝ b i) ∧
      ∀ i, gramSchmidt ℝ (Fin.append b c) (.natAdd k i) =
        gramSchmidt ℝ ((linearSpan X₁)ᗮ.starProjection ∘ c) i := by
  set p := (linearSpan X₁)ᗮ.starProjection
  have pb i : p (b i) = 0 := starProjection_orthogonal_apply_eq_zero (subset_span (hb.mem i))
  have sub y : y - p y ∈ span ℝ (Set.range b) := hb.linearSpan_eq ▸ sub_projAlong_mem (X₁ : Set F) y
  refine ⟨⟨Fintype.linearIndependent_iff.2 fun g hg => ?_, le_antisymm (span_le.2 ?_) fun x hx => ?_⟩, fun i => ?_,
    fun i => ?_⟩
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hg
    have second := Fintype.linearIndependent_iff.1 hc.indep (fun i => g (.natAdd k i))
      (by simpa [pb] using congrArg p hg)
    have first := Fintype.linearIndependent_iff.1 hb.indep (fun i => g (.castAdd l i)) (by simpa [second] using hg)
    exact Fin.addCases first second
  · rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases <;> simp [hs.le (hb.mem _), mem]
  · obtain ⟨z, hz⟩ := mem_spannedLattice.1 (hc.spannedLattice_eq.ge ⟨x, hx, rfl⟩)
    have in_lat : x - ∑ i, (z i : ℝ) • c i ∈ X :=
      sub_mem hx (sum_mem fun i _ => Int.cast_smul_eq_zsmul ℝ (z i) (c i) ▸ smul_mem _ _ (mem i))
    have killed : p (x - ∑ i, (z i : ℝ) • c i) = 0 := by
      rw [map_sub, sub_eq_zero, show p x = _ from hz.symm]
      simp
    obtain ⟨w, hw⟩ := mem_spannedLattice.1 (hb.spannedLattice_eq.ge (hs.mem _ in_lat (projAlong_eq_zero_iff.1 killed)))
    exact mem_spannedLattice.2 ⟨Fin.append w z, by simp [Fin.sum_univ_add, hw]⟩
  · exact (gramSchmidtVector_castLE _ (Nat.le_add_right k l) i).symm.trans
      (congrArg (gramSchmidt ℝ · i) (funext (Fin.append_left b c)))
  · have before : Fin.append b c '' Set.Iio (.natAdd k i) = Set.range b ∪ c '' Set.Iio i := by
      have indices : Set.Iio (Fin.natAdd k i) = Set.range (Fin.castAdd l) ∪ Fin.natAdd k '' Set.Iio i :=
        Set.ext (Fin.addCases (fun j => by simp [Fin.lt_def (a := j.castAdd l), j.2.trans_le])
          fun j => by simpa using fun _ e => absurd (congrArg Fin.val e) (by simp; omega))
      simp [indices, Set.image_union, Set.image_image, ← Set.range_comp']
    rw [gramSchmidtVector_eq_projAlong, before, Fin.append_right, ← gramSchmidtVector_projAlong_comp,
      ← projAlong_congr hb.linearSpan_eq]
    rfl

/-- PAPER. P02 Section 2.1; P03 Section 1.1: every basis of a primitive sublattice extends to a basis of the lattice. -/
theorem _root_.QL.IsBasis.exists_append {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {X X₁ : Submodule ℤ F} {k : ℕ} {b : Fin k → F} (h : IsDiscreteLattice X) (hs : IsSaturated X₁ X)
    (hb : IsBasis b X₁) :
    ∃ (l : ℕ) (c : Fin l → F), IsBasis (Fin.append b c) X := by
  obtain ⟨q, hq⟩ := exists_isBasis (hs.isLat_along h)
  choose c hc e using fun i => hq.mem i
  exact ⟨_, c, (hb.append hs hc ((funext e : _ ∘ c = q) ▸ hq)).1⟩

/-- A basis of `X` whose first vectors generate the primitive sublattice `X₁`. -/
theorem _root_.QL.IsSaturated.exists_basis_first (hM : IsSaturated X₁ X) (h : IsDiscreteLattice X)
    (hk : latticeRank X = k)
    (le : latticeRank X₁ ≤ k) :
    ∃ d : Fin k → F, IsBasis d X ∧ IsBasis (d ∘ Fin.castLE le) X₁ := by
  obtain ⟨c, hc⟩ := exists_isBasis (h.mono hM.le)
  obtain ⟨l, d, hd⟩ := hc.exists_append h hM
  obtain rfl : latticeRank X₁ + l = k := hd.latticeRank_eq.symm.trans hk
  exact ⟨_, hd, (funext (Fin.append_left c d) : Fin.append c d ∘ Fin.castLE le = c).symm ▸ hc⟩

/-- A primitive vector is the first member of a basis. -/
theorem IsPrim.exists_basis_first {x : F} (hx : IsPrim X x) (h : IsDiscreteLattice X) :
    ∃ k, ∃ b : Fin (k + 1) → F, IsBasis b X ∧ b 0 = x := by
  obtain ⟨l, c, hc⟩ := (isBasis_single hx.1).exists_append h hx.2
  exact ⟨l, Fin.append ![x] c ∘ Fin.cast (add_comm ..),
    hc.comp_equiv (finCongr (add_comm ..)), Fin.append_left ![x] c 0⟩

/-- The number of members of the first `j` blocks. -/
@[expose] def blockLen (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockLen m j + m j

/-- The first `j` blocks, one after the other. -/
@[expose] def blocks {α : Type} {m : ℕ → ℕ} (c : ∀ i, Fin (m i) → α) : ∀ j, Fin (blockLen m j) → α
  | 0 => Fin.elim0
  | j + 1 => Fin.append (blocks c j) (c j)

/-- P02 Fact 2.1 (h); P03 Fact 1.1 (f), for a chain `0 = Y_0 ⊆ Y_1 ⊆ ⋯ ⊆ Y_j` of primitive sublattices of `X`. -/
theorem isBasis_blocks {Y : ℕ → Submodule ℤ F} {m : ℕ → ℕ} {c : ∀ i, Fin (m i) → F} {j : ℕ} (h0 : Y 0 = ⊥)
    (hs : ∀ i ≤ j, IsSaturated (Y i) X) (le : ∀ i < j, Y i ≤ Y (i + 1)) (mem : ∀ i < j, ∀ l, c i l ∈ Y (i + 1))
    (hc : ∀ i < j, IsBasis ((linearSpan (Y i))ᗮ.starProjection ∘ c i) (quotientLattice (Y i) (Y (i + 1)))) :
    IsBasis (blocks c j) (Y j) ∧
      gramSchmidt ℝ (blocks c j) =
        blocks (fun i => gramSchmidt ℝ ((linearSpan (Y i))ᗮ.starProjection ∘ c i)) j := by
  induction j with
  | zero => exact ⟨⟨linearIndependent_empty_type (ι := Fin 0), by
      rw [h0, spannedLattice, span_eq_bot]; rintro _ ⟨i, rfl⟩; exact i.elim0⟩, funext fun i => i.elim0⟩
  | succ j ih =>
    obtain ⟨earlier, gs_earlier⟩ := ih (fun i hi => hs i (by omega)) (fun i hi => le i (by omega))
      (fun i hi => mem i (by omega)) fun i hi => hc i (by omega)
    obtain ⟨basis, gs_left, gs_right⟩ :=
      earlier.append ((hs j (by omega)).of_le (le j (by omega)) (hs _ le_rfl).le)
      (mem j (by omega)) (hc j (by omega))
    refine ⟨basis, funext (Fin.addCases (fun i => (gs_left i).trans ?_) fun i => (gs_right i).trans ?_)⟩
    · rw [gs_earlier]; exact (Fin.append_left ..).symm
    · exact (Fin.append_right ..).symm

end QL.Euclid

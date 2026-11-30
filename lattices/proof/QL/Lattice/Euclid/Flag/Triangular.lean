/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Euclid.Flag.Complete
import QL.LinAlg.Saturated.Integer

/-! # Sublattices along the flag of a basis -/

public section

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L W : Submodule ℤ F}
  {k : ℕ} {b : Fin k → F}

/-- A sublattice `W` has a basis `u` with `u_s ∈ L_(i_s + 1) ∖ L_(i_s)` for indices `i_1 < i_2 < …`: the quotients
`(W ∩ L_(t+1)) / (W ∩ L_t)` embed into `L_(t+1) / L_t ≅ ℤ` (proof of P04 Lemma 2.4 (d)). -/
theorem _root_.QL.IsBasis.exists_triangular (hb : IsBasis b L) (hW : W ≤ L) :
    ∃ (m : ℕ) (u : Fin m → F) (i : Fin m → Fin k),
      IsBasis u W ∧ StrictMono i ∧ ∀ s, u s ∈ flag b (i s + 1) ∧ u s ∉ flag b (i s) := by
  have key (t) (ht : t ≤ k) : ∃ (m : ℕ) (u : Fin m → F) (i : Fin m → Fin k), IsBasis u (W ⊓ flag b t) ∧
      StrictMono i ∧ ∀ s, (i s).1 < t ∧ u s ∈ flag b (i s + 1) ∧ u s ∉ flag b (i s) := by
    induction t with
    | zero => exact ⟨0, nofun, nofun, ⟨linearIndependent_empty_type, by simp [spannedLattice]⟩, nofun, nofun⟩
    | succ t ih =>
      obtain ⟨m, u, i, hu, mono, place⟩ := ih (by omega)
      have meet : W ⊓ flag b (t + 1) ⊓ flag b t = W ⊓ flag b t := by
        rw [inf_assoc, inf_eq_right.2 (flag_mono b t.le_succ)]
      by_cases same : W ⊓ flag b t = W ⊓ flag b (t + 1)
      · exact ⟨m, u, i, same ▸ hu, mono, fun s => (place s).imp_left Nat.lt_succ_of_lt⟩
      have upper : IsDiscreteLattice (W ⊓ flag b (t + 1)) := hb.isLat.mono (inf_le_left.trans hW)
      have sat : IsSaturated (W ⊓ flag b t) (W ⊓ flag b (t + 1)) := meet ▸
        (hb.isSaturated_flag_succ t).inf_left inf_le_right
      have rank : latticeRank (quotientLattice (W ⊓ flag b t) (W ⊓ flag b (t + 1))) = 1 := by
        refine le_antisymm ?_ ((sat.isLat_along upper).one_le_rk_iff.2 (sat.along_eq_bot_iff.not.2 same))
        rw [← meet, ← ((hb.isSaturated_flag_succ t).along_inf (hb.take ht).isLat inf_le_right).1]
        exact ((isLat_span_singleton (hb.gramSchmidtVector_ne_zero _)).rk_mono ((along_mono _ inf_le_right).trans_eq
          (along_flag_succ b ⟨t, ht⟩))).trans_eq (latticeRank_span_singleton (hb.gramSchmidtVector_ne_zero _))
      obtain ⟨_, -, line⟩ := (sat.isLat_along upper).exists_eq_line rank
      obtain ⟨w, hw, rfl⟩ := line.ge (mem_span_singleton_self _)
      have gen : W ⊓ flag b (t + 1) = W ⊓ flag b t ⊔ ℤ ∙ w := sat.eq_sup_span (by simpa) (by rwa [Set.image_singleton])
      refine ⟨m + 1, Fin.snoc u w, Fin.snoc i ⟨t, ht⟩, isBasis_of_spannedLattice_eq upper ?_ ?_, fun s s' lt => ?_,
        Fin.lastCases ?_ fun s => by simpa using (place s).imp_left Nat.le_of_lt⟩
      · rw [spannedLattice, Fin.range_snoc, span_insert, ← spannedLattice, hu.spannedLattice_eq, gen, sup_comm]
      · rw [← sat.rk_along_add upper, rank, hu.latticeRank_eq, Fintype.card_fin, add_comm]
      · obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt lt)
        induction s' using Fin.lastCases with
        | last => simpa using! (place s).1
        | cast s' => simpa using mono (by simpa using lt)
      · simp only [Fin.snoc_last]
        exact ⟨t.lt_succ_self, hw.2, fun mem => same (gen.trans (sup_eq_left.2 (by simpa using ⟨hw.1, mem⟩))).symm⟩
  obtain ⟨m, u, i, hu, mono, place⟩ := key k le_rfl
  rw [flag_of_le b le_rfl, hb.spannedLattice_eq, inf_eq_left.2 hW] at hu
  exact ⟨m, u, i, hu, mono, fun s => (place s).2⟩

/-- `det W ≥ ∏_s ‖b̃_(i_s)‖`: the distance of `u_s` from the span of `L_(i_s)`, which contains the earlier vectors, is a
positive integral multiple of `‖b̃_(i_s)‖` (proof of P04 Lemma 2.4 (d)). -/
theorem _root_.QL.IsBasis.exists_prod_gramSchmidtVector_le_covol (hb : IsBasis b L) (hW : W ≤ L) :
    ∃ i : Fin (latticeRank W) → Fin k, StrictMono i ∧ ∏ s, ‖gramSchmidt ℝ b (i s)‖ ≤ covolume W := by
  obtain ⟨m, u, i, hu, mono, place⟩ := hb.exists_triangular hW
  obtain rfl := hu.latticeRank_eq
  refine ⟨i, mono, hu.covol_eq ▸ Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => ?_⟩
  have earlier : flag u s ≤ flag b (i s) :=
    span_le.2 (Set.forall_mem_image.2 fun s' lt => flag_mono b (mono lt) (place s').1)
  obtain ⟨z, pos, dist_eq⟩ :=
    hb.isFullFlag.dist_eq hb.isLat (i := i s + 1) (by simp [hb.latticeRank_eq]) (place s).1 (place s).2
  calc ‖gramSchmidt ℝ b (i s)‖ ≤ z * ‖gramSchmidt ℝ b (i s)‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (mod_cast pos)
    _ = ‖projAlong (flag b (i s)) (u s)‖ := by rw [norm_projAlong, ← hb.profile_flag, ← dist_eq, Nat.add_sub_cancel]
    _ ≤ ‖projAlong (flag u s) (u s)‖ := norm_projAlong_anti (span_mono earlier) _
    _ = ‖gramSchmidt ℝ u s‖ := congrArg norm (gramSchmidtVector_eq_along_flag u s).symm

theorem _root_.QL.IsBasis.pow_le_covol (hb : IsBasis b L) (hW : W ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (le : ∀ i, x ≤ ‖gramSchmidt ℝ b i‖) :
    x ^ latticeRank W ≤ covolume W := by
  obtain ⟨i, -, prod_le⟩ := hb.exists_prod_gramSchmidtVector_le_covol hW
  rw [← Fin.prod_const]
  exact (Finset.prod_le_prod₀ (fun _ _ => hx) fun s _ => le (i s)).trans prod_le

end QL.Euclid

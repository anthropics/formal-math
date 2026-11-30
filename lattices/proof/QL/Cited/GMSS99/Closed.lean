/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GMSS99.Svp
public import QL.Algo.Problems.Untold
import QL.Algo.Lattice.Basis.Solve
import QL.Text.Alg.Runs.History
import QL.Tree.Bits

/-! # [GMSS99, Theorem 6] on the trusted machine -/

public section

namespace QL.Common.GMSS99

/-- [GMSS99, Theorem 6], search version. -/
theorem exists_svp : ∃ᵈ s : Tape.Source × ℕ, Theorem6Search (asker s) := by
  let ι := Σ d n, {B : RatMatrix d n // HasIndependentColumns B}
  let ans (i : ι) (b : ℕ) : AllowedAnswers (Cvp i.1 i.2.1) := fun _ o => ∀ y ∈ o, leafCount y ≤ b
  let Γ := untoldCtx (fun p : ι × ℕ => 0 + p.2) fun p => p.1.2.2.1
  have hB : Poly Γ fun p => p.1.2.2.1 := poly_untold
  have ⟨hd, hn⟩ := shape_of_isBasis hB (·.1.2.2.2)
  have longest : PBd Γ fun p => p.2 := pbd_untold.of_le fun _ => Nat.le_add_left ..
  have short : Short Γ (fun _ q => HasIndependentColumns q.1) fun p => ans p.1 p.2 :=
    (Small.of_le longest.weaken fun _ _ => id).option
  obtain ⟨s, closes⟩ := exists_converser (ans := ans) (u := fun _ => 0) (x := fun i => i.2.2.1)
    (t := fun i => svp i.2.2.1) (brisk_svp short hn hB (·.1.2.2.2)) (polyDec_vec (.fin hd.weaken))
    (fun _ _ _ le _ _ answer y hy => (answer y hy).trans le) fun _ _ => nofun
  refine ⟨s, fun d n B pos basis => ?_⟩
  have carries L := closes ⟨d, n, B, basis⟩ 1 L (by simp)
    fun _ _ _ _ _ _ _ brief y hy => (leafCount_le_length_bitsOf y).trans (brief y hy)
  have finds L := (carries L).2 (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (Alg.wp_on_le_top.trans
    (queries_svp B).calls_le))
  refine ⟨Alg.callsAtMost (queries_svp B).calls_le fun q asked => ⟨asks_inside basis q asked,
    (queries_svp B).asks q asked⟩, (carries _).1, fun γ one =>
      ⟨total_CVP one, fun p le => ⟨(total_CVP one).spec le, finds _ p _ le ?_⟩, ?_⟩⟩
  · simpa using (det_svp one pos basis).prob_spec p
  · obtain ⟨j, det⟩ := det_svp_one one pos basis
    exact ⟨j, Search.Total.spec fun q asked =>
      total_CVP one q (asked ▸ isBasis_scaleCol basis two_ne_zero),
      finds _ 1 _ le_rfl (by simpa using det.prob_spec 1)⟩

end QL.Common.GMSS99

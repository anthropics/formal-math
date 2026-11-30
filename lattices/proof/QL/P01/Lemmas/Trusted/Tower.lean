/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Tower
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.Tower.Slope

/-! # The trusted statements of 23.1 (b) to (e) and 23.2, as instances of the labeled theorems -/

public section

namespace QL.Tower

open Module Real

variable {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {β : Basis κ (EN k) (ι → EN (k + 1))}
  {M : HermitianLattice (EN (k + 1)) ι} {M' : HermitianLattice (EN k) κ}

omit [DecidableEq ι] in
private theorem IsRes.eq (h : IsRes β M M') : M' = M.res β := by
  obtain ⟨G, over, over'⟩ := h.form
  refine HermitianLattice.ext (Submodule.ext fun c => ?_)
    (Metric.ext (funext fun v => (over' v).trans (over.res β v).symm))
  obtain ⟨x, rfl⟩ := β.equivFun.surjective c
  exact (h.mod x).trans (equivFun_mem_resMod β).symm

private theorem resLaws : ResLaws β M (M.res β) :=
  have g := fieldStep_theta k
  have degree : (finrank ℚ (EN (k + 1)) : ℝ) = 2 ^ (k + 1) := by simp [finrank_EN]
  { rank := M.rk_res β g.finrank
    norm x := by
      simpa only [Metric.inner_real, Metric.squaredNormAt_eq_bilinearAt] using! M.metric.inner_res β g.finrank x x
    sum := by
      rintro v₁ v₂ _ ⟨ne, rfl, e⟩
      exact ⟨bijOn_upAt β g.1 e.symm ne M.carrierModule, fun c c' => by
        simpa only [Metric.form_real] using! M.metric.dot_res_pair β g.1 e.symm ne c c'⟩
    acts := by
      rintro v₁ v₂ _ ⟨-, rfl, -⟩ c
      have scaled := M.metric.dot_res_mulMat β g.1 (v₁.below _) c c
      rw [← g.sq_place] at scaled
      simp only [Metric.normOver, Metric.squaredNormOver, Metric.form_real, RCLike.re_to_real]
      rw [← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _)]
      exact congrArg _ scaled
    shift _ le ne := degree ▸ M.mu_thetaMul β g le ne
    slope ne := degree ▸ M.mu_res β g ne
    line := HermitianLattice.deg_le_deg_cut_upSpan β g
    form F' symm valued :=
      { value := dot_liftForm β F' g.1
        symm := isSymm_liftForm β symm
        valued := valued.liftForm β g
        places := by
          rintro v₁ v₂ _ ⟨ne, rfl, e⟩ c c'
          exact dot_liftForm_map β F' g.1 e.symm ne
        bounds _ _ pos _ := HermitianLattice.isIntegralForm_liftForm β g symm valued pos } }

/-- PAPER. Lemma 23.1 (b) to (e); (a) is `ring_tower`. -/
theorem restriction {G} (over : M.metric.Over G) : (∃ M', IsRes β M M') ∧ ∀ M', IsRes β M M' → ResLaws β M M' :=
  ⟨⟨M.res β, fun _ => equivFun_mem_resMod β, G, over, over.res β⟩, fun _ h => h.eq ▸ resLaws⟩

omit [DecidableEq ι] in
/-- PAPER. Lemma 23.2, for the space `lineSpace` that Construction 23.4 computes. -/
theorem positiveSlope (h : IsRes β M M') (rank : M.rank = 2) (deg : M.deg = 0) {Y : M'.Saturated} (ne_bot : Y ≠ ⊥)
    (ne_top : Y ≠ ⊤) (pos : 0 < M'.metric.submoduleSlope Y.1) : IsLineFor β M M' Y (lineSpace β (θ₁ k) Y.span) := by
  obtain rfl := h.eq
  obtain ⟨dim, line, le⟩ := HermitianLattice.mu_le_deg_cut_lineSpace β (fieldStep_theta k) rank deg Y ne_bot ne_top pos
  refine ⟨fun low => ite_eq_left low, fun three x => ?_, dim, line, le⟩
  have space : lineSpace β (θ₁ k) Y.span = upSpan β (thetaInf β (θ₁ k) Y.span) :=
    ite_eq_right ((Nat.lt_succ_self 2).trans_eq three.symm).not_ge
  rw [space, ← equivFun_mem_resSpace β, resSpace_upSpan_thetaInf β (isSqrtGen_theta k)]

end QL.Tower

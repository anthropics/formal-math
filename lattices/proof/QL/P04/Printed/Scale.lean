/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Printed.Family
import QL.P04.Prelim.Reverse
import QL.P04.Printed.Schur
import QL.Prob.Measure.Kernel
import QL.P04.Hybrid.Haar
import QL.P04.Prelim.Lattice
import QL.Lattice.Euclid.Sub.Quot
import QL.Prob.Measure.Bounded
import QL.LinAlg.Matrix.Dot

/-! # Paper 4, Lemma 3.9 -/

public section

namespace QL.P04.Printed

open MeasureTheory ProbabilityTheory Matrix Real Euclid Module
open scoped MatrixOrder InnerProductSpace

variable {ι κ : Type} {j : ℕ}

section Scale

variable {P : Par} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- As `√(n/(2π)) F/q ≥ T`, Fact 2.3 gives (3.1) with `ε/(8 m_*)` in place of `ε`, if `Σ'' ⪰ n/(2π) N''`; the lattice
has the basis `b`. -/
private theorem flooded [Fintype ι] [Nonempty ι] (b : Basis ι ℝ W) (card : Fintype.card ι ≤ P.n) {N Ω : W →L[ℝ] W}
    (hN : IsPosDef N) (hΩ : IsPosDef Ω) (lower : (P.n / (2 * π)) • N ≤ Ω)
    (hF : P.F ≤ minNormalizedDet (linearImage (CFC.sqrt N).toLinearMap (.span ℤ (Set.range b)))) :
    ∑' w : {w // w ∈ Submodule.span ℤ (Set.range b) ∧ w ≠ 0}, exp (-π * ⟪w.1, Ω w⟫_ℝ / P.q ^ 2) ≤
      P.eps / (8 * P.ms) := by
  classical
  have root := hN.inner_sqrt
  rw [IsPosDef, ← posDef_gramOp b] at hN hΩ
  have scaled : (√(P.n / (2 * π)) / P.q) ^ 2 • gramOp b N ≤ ((P.q : ℝ) ^ 2)⁻¹ • gramOp b Ω := by
    rw [div_pow, sq_sqrt (by positivity), div_eq_inv_mul, ← smul_smul, ← map_smul (gramOp b) (_ / _)]
    exact smul_le_smul_of_nonneg_left ((gramOp_le_iff b).2 lower) (by positivity)
  rw [← formMass_gramOp b hΩ (by positivity)]
  refine formMass_le (hΩ.smul (by positivity)) (card.trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
    (fun _ => Par.smoothing_le) ?_
  calc (P.T : ℝ) = √P.n / 3 * P.F / P.q := by rw [Par.F]; field_simp
    _ ≤ √(P.n / (2 * π)) * P.F / P.q := by
        rw [sqrt_div P.n.cast_nonneg]
        gcongr
        linarith [sqrt_two_pi_bounds.2]
    _ ≤ √(P.n / (2 * π)) * dminG (gramOp b N) / P.q := by
        gcongr
        exact hF.trans_eq (dmin_gramOp b hN root)
    _ = dminG ((√(P.n / (2 * π)) / P.q) ^ 2 • gramOp b N) := by
        rw [dminG_smul hN (by positivity), div_mul_eq_mul_div]
    _ ≤ _ := dminG_mono (hN.smul (by positivity)) scaled

/-- PAPER. P04 Lemma 3.9. The lattice `L''`, which is `pr_(V'')(Λ_j)` with the norm `w ↦ (wᵀ N'' w)^(1/2)`, is given as
`N''^(1/2) pr_(V'')(Λ_j)`. -/
theorem forget_scale (O : Oracle P.Query) (hP : P.Ok) {B} (hB : IsUnit B.det) {L : ℕ → Submodule ℤ (Amb P.k P.n)}
    (hj : j ≤ P.k) (h : IsFamily B L j) {H : Space L →L[ℝ] Space L} (hH : IsPosDef H) {Λ'} (hΛ : IsSaturated Λ' (L j))
    (ne : Λ' ≠ L j)
    (hF : P.F ≤ minNormalizedDet (linearImage (CFC.sqrt (schur _ (schur (linearSpan (L j)) H)) :
      Operator.Op (linearSpan (quotientLattice Λ' (L j)))).toLinearMap (inside (quotientLattice Λ' (L j))))) :
    |accept O B H - accept O B (L := Function.update L j Λ') (compress _ H)| ≤ P.eps ∧
      (Λ' = ⊥ → IsFamily B (Function.update L j Λ') (j + 1) ∧ (j = P.k →
        accept O B (L := Function.update L j Λ') (compress _ H) = P.acc O (uniformSample P.k P.n P.q))) := by
  classical
  refine ⟨?_, by
    rintro rfl
    exact ⟨h.update_bot, by rintro rfl; exact accept_bot O hB h.update_top (hH.compress (space_update_le bot_le))⟩⟩
  have hms : (1 : ℝ) ≤ P.ms := mod_cast Par.ms_pos
  have hε : (0 : ℝ) < P.eps := mod_cast Par.eps_pos
  have hε₁ : (P.eps : ℝ) ≤ 1 := mod_cast Par.eps_le_one
  have hc : 0 < P.n / (2 * π) := by positivity
  have h' := h.fam.update hΛ
  have inBlock := sp_along_le hΛ.le
  have inSpace := space_update_le hΛ.le
  have hN := hH.schur (le_space j)
  obtain ⟨ι, κ, _, _, F, e, he, hb, out, kept⟩ := exists_adapted h.fam hB hΛ
  obtain ⟨-, nonempty, b, lat, -⟩ := hb.adapted he out kept
  have := nonempty.1 ne
  have card : Fintype.card (Out e) ≤ P.n := le_trans (Fintype.card_le_of_injective (fun a => ⟨a.1, out a⟩)
    fun _ _ same => Subtype.ext (congrArg (·.1) same)) (hb.card_at (one_le_two.trans P.two_le_n) j)
  let bad := {Ω : Space L →L[ℝ] Space L | ¬(P.n / (2 * π)) • schur (linearSpan (L j)) H ≤ schur (linearSpan (L j)) Ω}
  have close : ∀ᵐ Ω ∂wishart P.R H, Ω ∉ bad → |P.acc O (hybrid P.q B Ω) -
      P.acc O (hybrid (L := Function.update L j Λ') P.q B (compress _ Ω))| ≤ P.ms * (4 * (P.eps / (8 * P.ms))) := by
    filter_upwards [h.fam.ae_posDef hB hH] with Ω hΩ good
    have lower : (P.n / (2 * π)) • schur (linearSpan (quotientLattice Λ' (L j))) (schur (linearSpan (L j)) H) ≤
        schur _ Ω := by
      rw [← hN.schur_smul inBlock hc.ne', ← schur_schur hΩ inBlock (le_space j)]
      exact schur_mono inBlock (hN.smul hc) (not_not.1 good)
    have := h.fam.isProb_hybrid P.q hB hΩ
    have := h'.isProb_hybrid P.q hB (hΩ.compress inSpace)
    refine Par.acc_close (forget P.q hB hj h hΩ hΛ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) ?_).1
    rw [lat] at hF ⊢
    exact flooded b card (hN.schur inBlock) (hΩ.schur (inBlock.trans (le_space j))) lower hF
  have := isProb_wishart P.R hH
  rw [accept, accept, ← wishart_compress _ inSpace hH,
    integral_map measurable_compress.aemeasurable (h'.measurable_acc hB O).aestronglyMeasurable]
  have half : P.ms * (4 * (P.eps / (8 * P.ms))) = (P.eps / 2 : ℝ) := by field
  rw [half] at close
  calc _ ≤ P.eps / 2 + (wishart P.R H).real bad :=
        Measure.abs_integral_sub_le_of_close (h.fam.measurable_acc hB O)
          ((h'.measurable_acc hB O).comp measurable_compress) ((h.fam.ae_posDef hB hH).mono fun _ => h.fam.acc_mem hB O)
          ((h.fam.ae_posDef hB hH).mono fun _ hΩ => h'.acc_mem hB O (hΩ.compress inSpace)) (by positivity) bad close
    _ ≤ P.eps / 2 + exp (-P.n / 2) := by gcongr; exact h.fam.res_lower hB hH j
    _ ≤ P.eps / 2 + P.eps ^ 2 / (8 * P.ms) := by gcongr; exact hP.exp_le
    _ = P.eps / 2 + P.eps * (P.eps / (8 * P.ms)) := by ring
    _ ≤ P.eps / 2 + P.eps * (1 / (8 * 1)) := by gcongr
    _ ≤ P.eps := by linarith

end Scale

/-- Lemma 3.9 for the lattices and the operator `H` that bases `F` and a Gram matrix `G` represent (Appendix A.2): the
basis vectors `e a` are kept, and `L''` has the Gram matrix `sch val G`. -/
theorem _root_.QL.P04.Par.forget_scale {P : Par} {O : Oracle P.Query} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {F : Fam P.n ι} {G : Matrix ι ι ℝ} (hP : P.Ok) (hF : F.From P.k j) (hG : G.PosDef) {e : κ → ι}
    (he : e.Injective) [Nonempty (Out e)] (out : ∀ a : Out e, F.lev a = j)
    (h : P.F ≤ dminG (sch (Subtype.val : Out e → ι) G)) :
    |P.accept O F G - P.accept O (F.comap e) (G.submatrix e e)| ≤ P.eps := by
  obtain ⟨L, hb⟩ : ∃ L, Bases 1 L F := ⟨_, hF.toValid.bases (by simp)⟩
  obtain ⟨c, ec⟩ := hb.frames
  obtain ⟨H, rfl⟩ : ∃ H, gramOp (proj (Space L) (vec P.k 1 F)) H = G := ec ▸ (gramOpEquiv c).surjective G
  have hH := hb.frames.posDef_iff.1 hG
  obtain ⟨Λ', kept⟩ : ∃ Λ', Λ' = Submodule.span ℤ (vec P.k 1 F '' {a ∈ Set.range e | F.lev a = j}) := ⟨_, rfl⟩
  obtain ⟨hb', nonempty, b, lat, gram⟩ := hb.adapted he out kept
  have le : Λ' ≤ L j := by
    rw [kept, hb.span]
    exact Submodule.span_mono (Set.image_mono fun _ ha => ha.2)
  have sat : IsSaturated Λ' (L j) := (Function.update_self j Λ' L ▸ hb'.isFam j).of_le le (hb.isFam j).le
  have inBlock := sp_along_le sat.le
  have root := ((hH.schur (le_space j)).schur inBlock).inner_sqrt
  have level : j ≤ P.k := (out (Classical.arbitrary _)).ge.trans (hF.lev_le _)
  rw [← hb'.gramOp_compress, ← hb.accept_eq O hH, ← hb'.accept_eq O (hH.compress (space_update_le sat.le))]
  refine (Printed.forget_scale O hP hb.unit level (hb.isFamily hF) hH sat (nonempty.2 inferInstance) ?_).1
  rw [schur_schur hH inBlock (le_space j)] at root ⊢
  rwa [lat, dmin_gramOp b ((gram H).symm ▸ posDef_sch Subtype.val_injective hG) root, gram]

end QL.P04.Printed

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Slopes
public import QLStatement.P01.Side.NTRU.Trapdoors
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.NTRU.Text
import QL.P01.Lemmas.Rational
import QL.Lattice.Hermitian.Rational
import QL.P01.NTRU.RankTwo
import QL.P01.MLWE.Lattice

/-! # The trusted statements on slopes and canonical filtrations, as instances of the labeled theorems -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.ModuleLattices

open Euclid MLWE

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}
  (h : IsDiscreteLattice X)

/-- Proof of Theorem 10.1, second assertion: Theorem 10.7 (c) for `𝓞 = ℤ`. -/
private theorem img_term {f : F →ₗ[ℝ] F} (hm : linearImage f X = X) (hf : ∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) (i : ℕ) :
    linearImage f (term h i) = term h i := by
  obtain ⟨t, term_eq⟩ := (degree h).isTerm_term i
  obtain ⟨n, M, φ, -, r, rfl⟩ := h.exists_lat
  obtain ⟨e, he⟩ := HermitianLattice.exists_iso_euclid r h
  obtain ⟨A, image, hA⟩ := HermitianLattice.exists_matrix_realizing r f hm.le
  have onto := (image _ le_rfl).trans hm
  rw [Euclid.term, term_eq, ← e.map_ge, he, ← image _ (M.ge t).2.le,
    M.imageUnder_ge_eq (le_antisymm (r.imageZ_le_iff.1 onto.le) (r.imageZ_le_iff.1 onto.ge)) fun v x hx => ?_]
  rw [← Metric.normAt_sq, ← Metric.normAt_sq, ← Metric.norm_rat, ← Metric.norm_rat, ← r, ← r, hA x hx,
    hf (φ x) (Submodule.subset_span ⟨x, hx, rfl⟩)]

end

/-- Theorem 10.1. -/
theorem canonicalFiltration : CanonicalFiltration := fun _ _ _ _ _ h =>
  have chain {Y s} : IsStableChain _ Y s ↔ s = (degree h).len ∧ ∀ i ≤ s, Y i = term h i := isStableChain_iff h
  ⟨term h, (degree h).len,
    { stable := chain.2 ⟨rfl, fun _ _ => rfl⟩
      unique _ _ H := ⟨(chain.1 H).1, fun i hi => (chain.1 H).2 i (hi.trans (chain.1 H).1.ge)⟩
      isometry _ onto norm_eq i _ := img_term h onto norm_eq i
      submodules _ _ _ H := ⟨fun i _ => H.isSubmod_term i, H.len_le⟩
      canonical _ _ := (isCanonical_iff h).trans chain.symm }⟩

/-- Corollary 13.6. -/
theorem rankTwoModules : RankTwoModules := by
  intro F _ _ _ M ζ n h
  refine ⟨h.semistable_iff_not_denseLine, fun z hz h0 lt => ?_, fun hs => ?_, fun Y hY => ?_⟩
  · exact lt.elim (h.not_semistable_of_nd_cyc_lt hz h0) (h.not_semistable_of_norm_lt hz h0)
  · exact (h.exists_denseLine hs).imp fun _ hL => h.isTheLine hL.1
  · exact h.chain_two hY

/-- Proposition 12.7. -/
theorem randomMatrices : RandomMatrices := by
  intro a d m q ω t₀ η hd hm hq hω ht large hη Good
  have : NeZero q := ⟨by omega⟩
  rw [← unif_real]
  exact almost hd hm hq hω.one_le ht large hη

open NTRU in
/-- Corollary 13.8. -/
theorem ntruFiltration : NTRUFiltration := fun _ _ h f g hq mem ne =>
  have q_ne := (two_pos.trans_le hq).ne'
  ⟨line h f g, fun _ => (eq_line_iff q_ne mem ne).symm,
    fun lt => (isCanonicalList_iff (isModLat_lat q_ne h).isLat).2 (terms_lat q_ne mem ne lt).1.symm⟩

open NTRU in
/-- PAPER. The text after Corollary 13.8. The search NTRU module problem [PS21, Definition 3.6] asks for the element
`x = g/f` of `K`, which is the same for all trapdoors. It gives the line `L` that contains them, and is given by any
nonzero point of `L`. -/
theorem ntruModule :
    ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (γ : ℝ) (f g : Negacyclic ℤ (2 ^ a)) (K : Type) [Field K]
    [Algebra (Negacyclic ℤ (2 ^ a)) K]
      [IsFractionRing (Negacyclic ℤ (2 ^ a)) K] (L), 2 ≤ q → √2 < γ → IsTrapdoor γ h f g →
      IsLine (2 ^ a) (zetaVec _ (2 ^ a)) L (NTRU.lat h) → vec f g ∈ L →
      let ι := algebraMap (Negacyclic ℤ (2 ^ a)) K
      let x := ι g / ι f
      IsCanonicalList (NTRU.lat h) [⊥, L, NTRU.lat h] ∧ (∀ f' g', IsTrapdoor γ h f' g' → ι g' / ι f' = x) ∧
        (∀ u v, vec u v ∈ L ↔ pair u v ∈ ntru h ∧ ι v = x * ι u) ∧
        ∀ u v, vec u v ∈ L → pair u v ≠ 0 → ι v / ι u = x := by
  intro _ _ h _ f g _ _ _ _ _ hq hγ trapdoor isLine mem
  have q_ne := (two_pos.trans_le hq).ne'
  obtain rfl := (eq_line_iff q_ne trapdoor.mem trapdoor.ne_zero).2 ⟨isLine, mem⟩
  have chain := terms_lat q_ne trapdoor.mem trapdoor.ne_zero (norm_rpow_lt trapdoor.ne_zero (trapdoor.norm_lt q_ne hγ))
  exact ⟨(isCanonicalList_iff (isModLat_lat q_ne h).isLat).2 chain.1.symm, trapdoor.line_iff_quotient q_ne hγ rfl⟩

end QL.ModuleLattices

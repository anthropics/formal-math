/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Module.Lines
public import QL.P01.Exact.Query
public import QLStatement.P01.Side.NTRU.UniqueSVP

/-! # Module lattices of rank two (Corollary 13.6 and the text after it) -/

public section

namespace QL

open Euclid

namespace Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {M L L' : Submodule ℤ F}
  {ζ : F ≃ₗᵢ[ℝ] F} {n : ℕ} {z : F} {l : ℝ}

namespace IsModLat

variable (h : IsModLat n 2 M ζ)
include h

private theorem ne_bot_two : M ≠ ⊥ := h.isLat.rk_eq_zero_iff.not.1 (by simpa [h.rk_eq] using h.pos.ne')

private theorem line_ne_bot (hL : IsLine n ζ L M) : L ≠ ⊥ :=
  (h.isLat.mono hL.le).rk_eq_zero_iff.not.1 (hL.rk_eq ▸ h.pos.ne')

/-- `nd (M/L) = (nd M)² / nd L`. -/
theorem nd_along_line (hL : IsLine n ζ L M) :
    normalizedDet (Euclid.quotientLattice L M) = normalizedDet M ^ 2 / normalizedDet L := by
  have hl := h.isLat.mono hL.le
  have ha := hL.isSat.isLat_along h.isLat
  have e := hL.isSat.covol_eq_mul h.isLat
  have r := hL.isSat.rk_along_add h.isLat
  rw [hL.rk_eq, h.rk_eq, two_mul, add_left_inj] at r
  rw [← h.isLat.nd_pow, ← hl.nd_pow, ← ha.nd_pow, r, hL.rk_eq, h.rk_eq, pow_mul, ← mul_pow,
    pow_left_inj₀ (sq_nonneg _) (mul_pos hl.nd_pos ha.nd_pos).le h.pos.ne'] at e
  rw [e, mul_div_cancel_left₀ _ hl.nd_pos.ne']

/-- `nd L < nd M` if and only if `nd M < (nd M)² / nd L`. -/
theorem lt_sq_div (hL : IsLine n ζ L M) :
    normalizedDet M < normalizedDet M ^ 2 / normalizedDet L ↔ normalizedDet L < normalizedDet M := by
  rw [lt_div_iff₀ (h.isLat.mono hL.le).nd_pos, _root_.sq, mul_lt_mul_iff_right₀ h.isLat.nd_pos]

/-- Proof of Corollary 13.6, 2 (case 2). -/
structure SecondCase (L : Submodule ℤ F) : Prop where
  line : IsLine n ζ L M
  eq_term : L = term h.isLat 1
  len : (degree h.isLat).len = 2
  chain : terms h.isLat = [⊥, L, M]
  lt_along : normalizedDet L < normalizedDet (Euclid.quotientLattice L M)
  along_eq : normalizedDet (Euclid.quotientLattice L M) = normalizedDet M ^ 2 / normalizedDet L
  lt_nd : normalizedDet L < normalizedDet M
  nd_lt : normalizedDet M < normalizedDet M ^ 2 / normalizedDet L

private theorem secondCase (len : (degree h.isLat).len = 2) : h.SecondCase (term h.isLat 1) := by
  have top : term h.isLat 2 = M := congrArg Subtype.val ((degree _).term_eq_top_iff.2 len.le)
  have line : IsLine n ζ (term h.isLat 1) M := by
    refine ⟨h.isSubmod_term 1, ((degree _).term 1).2, ?_⟩
    have pos := (degree h.isLat).rk_strictMono ((degree _).term_lt_term one_pos (one_le_two.trans len.ge))
    have lt : latticeRank _ < latticeRank (term h.isLat 2) :=
      (degree h.isLat).rk_strictMono ((degree _).term_lt_term one_lt_two len.ge)
    rw [top, h.rk_eq] at lt
    exact Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_zero_of_lt pos) (h.dvd_rk (h.isSubmod_term 1)) lt
  have rises : stepNd h.isLat 1 < stepNd h.isLat 2 := by
    rw [stepNd_eq_exp, stepNd_eq_exp]
    exact Real.exp_lt_exp.2 (neg_lt_neg ((degree _).muTerm_lt le_rfl one_lt_two len.ge))
  have lt_along : normalizedDet (term h.isLat 1) < normalizedDet (Euclid.quotientLattice (term h.isLat 1) M) :=
    calc normalizedDet (term h.isLat 1) = stepNd h.isLat 1 := (congrArg normalizedDet (along_bot _)).symm
      _ < stepNd h.isLat 2 := rises
      _ = _ := by rw [stepNd, top]
  have lt_nd : normalizedDet (term h.isLat 1) < normalizedDet M := by
    rw [h.nd_along_line line, lt_div_iff₀ (h.isLat.mono line.le).nd_pos, ← _root_.sq] at lt_along
    exact lt_of_pow_lt_pow_left₀ 2 h.isLat.nd_pos.le lt_along
  refine ⟨line, rfl, len, ?_, lt_along, h.nd_along_line line, lt_nd, (h.lt_sq_div line).2 lt_nd⟩
  rw [terms, len]
  exact congrArg (fun a => [⊥, _, a]) top

/-- Proof of Corollary 13.6: the terms of the canonical filtration are saturated submodules; hence there are two cases.
In 1 (case 1) the filtration is `0 ⊊ M`, and `M` is semistable. -/
theorem two_cases : (terms h.isLat = [⊥, M] ∧ Semistable M) ∨ ∃ L, h.SecondCase L := by
  have le_two := h.len_le
  have pos := h.isLat.len_pos h.ne_bot_two
  obtain len | len : (degree h.isLat).len = 1 ∨ (degree h.isLat).len = 2 := by omega
  · refine .inl ⟨?_, h.isLat.semistable_iff.2 ((degree h.isLat).len_eq_one_iff.1 len)⟩
    rw [terms, len]
    exact congrArg (fun a => [⊥, a]) (congrArg Subtype.val ((degree _).term_eq_top_iff.2 len.le))
  · exact .inr ⟨_, h.secondCase len⟩

/-- Proof of Corollary 13.6 (b): the assertion on `M^{≤ λ}` is Corollary 11.4 (a). -/
theorem SecondCase.below_eq (case : h.SecondCase L) (le : normalizedDet L ≤ l)
    (lt : l < normalizedDet M ^ 2 / normalizedDet L) :
    below h.isLat l = L := by
  have top : term h.isLat 2 = M := congrArg Subtype.val ((degree _).term_eq_top_iff.2 case.len.le)
  obtain rfl := case.eq_term
  have first : stepNd h.isLat 1 = normalizedDet (term h.isLat 1) := congrArg normalizedDet (along_bot _)
  have second : stepNd h.isLat 2 = normalizedDet M ^ 2 / normalizedDet (term h.isLat 1) := by
    rw [← case.along_eq, stepNd, top]
  exact (below_eq_term_iff _ ((h.isLat.mono case.line.le).nd_pos.trans_le le) (one_le_two.trans case.len.ge)).2
    ⟨.inr (first ▸ le), .inr (second ▸ lt)⟩

/-- Corollary 13.6 (a), first sentence. -/
theorem semistable_iff_not_denseLine : Semistable M ↔ ¬∃ L, IsDenseLine n ζ L M := by
  have le_line (semistable : Semistable M) {L} (hL : IsLine n ζ L M) : normalizedDet M ≤ normalizedDet L :=
    (h.isLat.semistable_iff_forall h.ne_bot_two).1 semistable L hL.le (h.line_ne_bot hL)
  obtain ⟨-, semistable⟩ | ⟨L, case⟩ := h.two_cases
  · exact iff_of_true semistable fun ⟨L, hL⟩ => (le_line semistable hL.toIsLine).not_gt hL.nd_lt
  · exact iff_of_false (fun semistable => (le_line semistable case.line).not_gt case.lt_nd)
      (not_not_intro ⟨L, case.line, case.lt_nd⟩)

/-- The same, as in Theorem D (b): `M` is semistable if and only if `nd L' ≥ nd M` for all lines
`L'`. -/
theorem semistable_iff_lines : Semistable M ↔ ∀ L', IsLine n ζ L' M → normalizedDet M ≤ normalizedDet L' :=
  h.semistable_iff_not_denseLine.trans ⟨fun H _ hL => not_lt.1 fun e => H ⟨_, hL, e⟩,
    fun H ⟨_, hL⟩ => hL.nd_lt.not_ge (H _ hL.toIsLine)⟩

/-- Corollary 13.6 (a), second sentence. -/
theorem not_semistable_of_nd_cyc_lt (hz : z ∈ M) (h0 : z ≠ 0) (lt : normalizedDet (cyc ζ z) < normalizedDet M) :
    ¬Semistable M :=
  fun hs => h.semistable_iff_not_denseLine.1 hs ⟨_, h.isLine_lineOf hz h0, (h.nd_lineOf_le hz).trans_lt lt⟩

/-- Corollary 13.6 (a), «in particular». -/
theorem not_semistable_of_norm_lt (hz : z ∈ M) (h0 : z ≠ 0) (lt : ‖z‖ < normalizedDet M) : ¬Semistable M :=
  h.not_semistable_of_nd_cyc_lt hz h0 ((h.nd_cyc_le hz h0).trans_lt lt)

/-- Corollary 13.6 (b): if `M` is not semistable, its canonical filtration is `0 ⊊ L ⊊ M` for a line `L` with
`nd L < nd M`. -/
theorem exists_denseLine (hs : ¬Semistable M) : ∃ L, IsDenseLine n ζ L M ∧ terms h.isLat = [⊥, L, M] :=
  (h.two_cases.resolve_left fun case => hs case.2).imp fun _ case => ⟨⟨case.line, case.lt_nd⟩, case.chain⟩

/-- A line that is contained in a line is equal to it. -/
theorem line_eq (hL : IsLine n ζ L M) (hL' : IsLine n ζ L' M) (le : L' ≤ L) : L' = L :=
  congrArg Subtype.val ((degree h.isLat).eq_of_le_of_rk_eq (a := ⟨L', hL'.isSat⟩) (b := ⟨L, hL.isSat⟩) le
    (hL'.rk_eq.trans hL.rk_eq.symm))

variable (hL : IsDenseLine n ζ L M)
include hL

/-- A line with `nd L < nd M` is the line of the second case. -/
private theorem secondCase_of_dense : h.SecondCase L := by
  obtain ⟨L', case⟩ := h.two_cases.resolve_left fun case => h.semistable_iff_not_denseLine.1 case.2 ⟨_, hL⟩
  have le := h.line_le_below (lt_max_of_lt_left (h.isLat.mono hL.le).nd_pos) hL.toIsLine
    (le_max_left _ (normalizedDet L'))
  rw [case.below_eq h (le_max_right ..) ((max_lt hL.nd_lt case.lt_nd).trans case.nd_lt)] at le
  rwa [h.line_eq case.line hL.toIsLine le]

private theorem below_max (lt : l < normalizedDet M ^ 2 / normalizedDet L) :
    0 < max l (normalizedDet L) ∧ below h.isLat (max l (normalizedDet L)) = L :=
  have case := h.secondCase_of_dense hL
  ⟨lt_max_of_lt_right (h.isLat.mono hL.le).nd_pos,
    case.below_eq h (le_max_right ..) (max_lt lt (case.lt_nd.trans case.nd_lt))⟩

/-- Corollary 13.6 (b): the canonical filtration. -/
theorem terms_eq_of_denseLine : terms h.isLat = [⊥, L, M] := (h.secondCase_of_dense hL).chain

/-- Corollary 13.6 (b): `L = M^{≤ λ}` for `nd L ≤ λ < (nd M)² / nd L`. -/
theorem below_eq_denseLine (h₁ : normalizedDet L ≤ l) (h₂ : l < normalizedDet M ^ 2 / normalizedDet L) :
    below h.isLat l = L :=
  (h.secondCase_of_dense hL).below_eq h h₁ h₂

/-- Corollary 13.6 (b): `L` is the only line with `nd L < nd M`. -/
theorem denseLine_unique (hL' : IsDenseLine n ζ L' M) : L' = L := by
  simpa using (h.terms_eq_of_denseLine hL').symm.trans (h.terms_eq_of_denseLine hL)

/-- Corollary 13.6 (b): `L` contains every line `L'` with `nd L' < (nd M)² / nd L`. -/
theorem line_le_denseLine (hL' : IsLine n ζ L' M) (lt : normalizedDet L' < normalizedDet M ^ 2 / normalizedDet L) :
    L' ≤ L :=
  (h.line_le_below (h.below_max hL lt).1 hL' (le_max_left ..)).trans_eq (h.below_max hL lt).2

/-- Corollary 13.6 (b): `L` contains every `z ≠ 0` in `M` with `nd (R z) < (nd M)² / nd
L`. -/
theorem mem_denseLine_of_nd_cyc_lt (hz : z ∈ M) (h0 : z ≠ 0)
    (lt : normalizedDet (cyc ζ z) < normalizedDet M ^ 2 / normalizedDet L) : z ∈ L :=
  (h.below_max hL lt).2.le (h.mem_below_of_nd_cyc_le (h.below_max hL lt).1 hz h0 (le_max_left ..))

/-- Corollary 13.6 (b): `L` contains every `z` in `M` with `‖z‖ ≤ nd M`. -/
theorem mem_denseLine_of_norm_le (hz : z ∈ M) (le : ‖z‖ ≤ normalizedDet M) : z ∈ L := by
  obtain rfl | h0 := eq_or_ne z 0
  · exact L.zero_mem
  · exact h.mem_denseLine_of_nd_cyc_lt hL hz h0
      (((h.nd_cyc_le hz h0).trans le).trans_lt ((h.lt_sq_div hL.toIsLine).2 hL.nd_lt))

/-- Corollary 13.6 (b), all assertions on `L`. -/
theorem isTheLine : ModuleLattices.IsTheLine n ζ L M where
  filtration := (isCanonicalList_iff h.isLat).2 (h.terms_eq_of_denseLine hL).symm
  below _ le lt :=
    (eq_below_iff h.isLat ((h.isLat.mono hL.le).nd_pos.trans_le le)).1 (h.below_eq_denseLine hL le lt).symm
  only _ := ⟨h.denseLine_unique hL, fun e => e ▸ hL⟩
  lines _ := h.line_le_denseLine hL
  cyclic _ := h.mem_denseLine_of_nd_cyc_lt hL
  short _ := h.mem_denseLine_of_norm_le hL

omit h hL

/-- PAPER. Text after Corollary 13.6: `L` is the densest line, and the gap is `nd M / nd L`. -/
theorem isLeast_nd_denseLine (h : IsModLat n 2 M ζ) (hL : IsDenseLine n ζ L M) :
    IsLeast (normalizedDet '' {L | IsLine n ζ L M}) (normalizedDet L) ∧
      gap n ζ M = normalizedDet M / normalizedDet L := by
  have : IsLeast (normalizedDet '' {L | IsLine n ζ L M}) (normalizedDet L) := ⟨⟨L, hL.toIsLine, rfl⟩, by
    rintro _ ⟨L', hL', rfl⟩
    exact not_lt.1 fun e => e.ne (congrArg normalizedDet (h.denseLine_unique hL ⟨hL', e.trans hL.nd_lt⟩))⟩
  exact ⟨this, by rw [gap, this.csInf_eq]⟩

/-- PAPER. Text after Corollary 13.6: the minimum in the definition of the gap is attained. -/
theorem exists_isLeast_nd_line (h : IsModLat n 2 M ζ) :
    ∃ L, IsLine n ζ L M ∧ IsLeast (normalizedDet '' {L | IsLine n ζ L M}) (normalizedDet L) := by
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 h.ne_bot_two
  have hz := h.isLine_lineOf hz h0
  have d (W) (hW : IsLine n ζ W M) : normalizedDet W = Real.exp (-(deg W / n)) := by
    rw [(h.isLat.mono hW.le).nd_eq_exp, mu, hW.rk_eq]
  obtain ⟨a, ha, hm⟩ := (degree h.isLat).exists_max_sub 0 (S := {a | IsLine n ζ a.1 M}) ⟨⟨_, hz.isSat⟩, hz⟩
  refine ⟨a.1, ha, ⟨_, ha, rfl⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  rw [d _ ha, d _ hW]
  gcongr
  simpa using! hm ⟨W, hW.isSat⟩ hW

/-- PAPER. Text after Corollary 13.6: `M` is semistable if and only if its gap is at most `1`. -/
theorem semistable_iff_gap_le (h : IsModLat n 2 M ζ) : Semistable M ↔ gap n ζ M ≤ 1 := by
  obtain ⟨L, hL, H⟩ := h.exists_isLeast_nd_line
  rw [gap, H.csInf_eq, div_le_one (h.isLat.mono hL.le).nd_pos, h.semistable_iff_lines]
  exact ⟨fun H' => H' L hL, fun e L' hL' => e.trans (H.2 ⟨L', hL', rfl⟩)⟩

/-- PAPER. Text after Corollary 13.6: the instances of `γ`-wc-uSVP_mod have gap at least `γ`. -/
theorem le_gap (h : IsModLat n 2 M ζ) {γ : ℝ} (hγ : 0 < γ) (hM : IsUSVP n γ M) : γ ≤ gap n ζ M := by
  obtain ⟨s, hs, h0, short⟩ := hM
  obtain ⟨L, hL, least⟩ := h.exists_isLeast_nd_line
  have one_le : 1 ≤ √n := Real.one_le_sqrt.2 (mod_cast h.pos)
  rw [gap, least.csInf_eq, le_div_iff₀' (h.isLat.mono hL.le).nd_pos, ← le_div_iff₀ hγ]
  calc normalizedDet L ≤ normalizedDet (lineOf M ζ s) := least.2 ⟨_, h.isLine_lineOf hs h0, rfl⟩
    _ ≤ ‖s‖ := (h.nd_lineOf_le hs).trans (h.nd_cyc_le hs h0)
    _ ≤ _ := (le_mul_of_one_le_left (norm_nonneg s) one_le).trans short

/-- PAPER. Text after Corollary 13.6: `L` is the densest submodule of rank one, saturated or not, the solution of
`γ`-wc-uSVP_mod [FPS22, Definition 2.14]. -/
theorem isDensest (h : IsModLat n 2 M ζ) (hL : IsDenseLine n ζ L M) : IsDensest n ζ L M := by
  refine ⟨hL.toIsSubmod, hL.rk_eq, fun N hN rk_eq => ?_⟩
  have rk_sat : latticeRank (satOf M N).1 = latticeRank N := h.isLat.rk_satOf hN.le
  exact ((h.isLeast_nd_denseLine hL).1.2 ⟨_, ⟨h.isSubmod_satOf hN, (satOf M N).2, rk_sat.trans rk_eq⟩, rfl⟩).trans
    ((h.isLat.mono (satOf M N).2.le).nd_le_of_index (le_satOf hN.le) rk_sat.symm)

/-- If `M` has a dense line, there is no other densest submodule of rank one. -/
theorem eq_of_isDensest (h : IsModLat n 2 M ζ) (hL : IsDenseLine n ζ L M) (hL' : IsDensest n ζ L' M) : L' = L := by
  have rk_sat : latticeRank (satOf M L').1 = latticeRank L' := h.isLat.rk_satOf hL'.le
  have line : IsLine n ζ (satOf M L').1 M := ⟨h.isSubmod_satOf hL'.toIsSubmod, (satOf M L').2, rk_sat.trans hL'.rk_eq⟩
  have sat := h.isLat.mono line.le
  have nd_le : normalizedDet L' ≤ normalizedDet (satOf M L').1 := hL'.nd_le _ line.toIsSubmod line.rk_eq
  have saturated : L' = (satOf M L').1 := by
    refine sat.eq_of_covol_le (le_satOf hL'.le) rk_sat.symm ?_
    rw [← sat.nd_pow, ← (h.isLat.mono hL'.le).nd_pow, rk_sat]
    exact pow_le_pow_left₀ (h.isLat.mono hL'.le).nd_pos.le nd_le _
  exact h.denseLine_unique hL ⟨saturated ▸ line, (hL'.nd_le _ hL.toIsSubmod hL.rk_eq).trans_lt hL.nd_lt⟩

end IsModLat

end Euclid

variable {r n : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {q : Given r}
  {b : Fin r → F} {M : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}

/-- The chain `Y`, in the coordinates `b`, is `0 ⊊ L ⊊ M` for the line `L` with `nd L < nd M`, or
it is `0 ⊊ M` and `nd L' ≥ nd M` for all lines `L'`. -/
@[expose] def IsRankTwoChain (n : ℕ) (b : Fin r → F) (M : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F)
    (Y : List (Submodule ℤ (Fin r → ℤ))) : Prop :=
  (∃ L, Y = [⊥, L, ⊤] ∧ IsDenseLine n ζ (latOf b L) M) ∨
    Y = [⊥, ⊤] ∧ ∀ L', IsLine n ζ L' M → normalizedDet M ≤ normalizedDet L'

/-- PAPER. Corollary 13.6 (c), of every chain `Y` that is the canonical filtration: by Theorem A (a), (b) this holds for
the outputs of Find (`find_rankTwo`) and of the algorithm of Corollary 9.9, and for every chain that Verify accepts. -/
theorem Euclid.IsModLat.chain_two (hM : IsModLat n 2 M ζ) {Y} (hY : IsCanonicalList M Y) :
    (∃ L, Y = [⊥, L, M] ∧ ModuleLattices.IsTheLine n ζ L M) ∨
      Y = [⊥, M] ∧ ∀ L', IsLine n ζ L' M → normalizedDet M ≤ normalizedDet L' := by
  obtain rfl := (isCanonicalList_iff hM.isLat).1 hY
  obtain ⟨chain, semistable⟩ | ⟨L, case⟩ := hM.two_cases
  · exact .inr ⟨chain, hM.semistable_iff_lines.1 semistable⟩
  · exact .inl ⟨L, case.chain, hM.isTheLine ⟨case.line, case.lt_nd⟩⟩

/-- `chain_two`, for the list `terms`. -/
theorem Euclid.IsModLat.terms_two (hM : IsModLat n 2 M ζ) : (∃ L, terms hM.isLat = [⊥, L, M] ∧ IsDenseLine n ζ L M) ∨
    terms hM.isLat = [⊥, M] ∧ ∀ L', IsLine n ζ L' M → normalizedDet M ≤ normalizedDet L' :=
  (hM.chain_two ((isCanonicalList_iff hM.isLat).2 rfl)).imp_left
    (.imp fun L => .imp_right fun line => (line.only L).2 rfl)

theorem Given.Realizes.isRankTwoChain (hq : q.Realizes b M ζ) (hM : IsModLat n 2 M ζ) :
    IsRankTwoChain n b M ζ (filtrationOf q.G) := by
  have e := hq.map_filtration hM.isLat
  have inj := List.map_injective_iff.2 hq.latOf_injective
  have h0 := (hq.latOf_eq_bot_iff (W := ⊥)).2 rfl
  obtain ⟨L, e', hL⟩ | ⟨e', lines⟩ := hM.terms_two
  · have : latOf b (L.comap (latticePoint b)) = L :=
      Submodule.map_comap_eq_self ((hL.le.trans hq.lat_eq.ge).trans (Submodule.map_top _).le)
    refine .inl ⟨L.comap (latticePoint b), inj ?_, this.symm ▸ hL⟩
    simp [e, e', h0, hq.lat_eq, this]
  · refine .inr ⟨inj ?_, lines⟩
    simp [e, e', h0, hq.lat_eq]

omit [FiniteDimensional ℝ F] in
theorem Given.Realizes.valid_two (hq : q.Realizes b M ζ) (hM : IsModLat n 2 M ζ) :
    (FiltQuery.mk n r q).Valid ∧ (FiltQuery.mk n r q).k = 2 :=
  have e : (FiltQuery.mk n r q).k = 2 := Nat.div_eq_of_eq_mul_left hM.pos (hq.valid hM).rank_eq
  ⟨(e.symm ▸ hq.valid hM : q.Valid n (FiltQuery.mk n r q).k), e⟩

/-- PAPER. Corollary 13.6 (c), in the printed form, for every sampling oracle; `(M, ζ)` is given by `q` in the basis
`b`. The string `π` is a certificate: Verify accepts it, and accepts a string with the chain `0 ⊊ M` only if
`nd L' ≥ nd M` for all lines `L'`. -/
theorem Given.Realizes.find_rankTwo [Part3.Apps] (hq : q.Realizes b M ζ) (hM : IsModLat n 2 M ζ)
    (valid : (FiltQuery.mk n r q).Valid) :
    let x := FiltQuery.mk n r q
    ((x.find Approx.approxN).Sure ⊤ fun o => (∃ L, o.1 = [⊥, L, ⊤] ∧ ModuleLattices.IsTheLine n ζ (latOf b L) M) ∨
      o.1 = [⊥, ⊤] ∧ (x.verify (S := noInterface) o.1 o.2).Out ⊤ true) ∧
    ∀ π, (x.verify (S := noInterface) [⊥, ⊤] π).Out ⊤ true →
      ∀ L', IsLine n ζ L' M → normalizedDet M ≤ normalizedDet L' := by
  have one_le := one_le_two.trans (hq.valid_two hM).2.ge
  refine ⟨(valid.find_sure one_le _).mono fun o ⟨chain, accepted⟩ => ?_, fun π accepted => ?_⟩
  · obtain ⟨L, three, dense⟩ | ⟨two, -⟩ := hq.isRankTwoChain hM
    · exact .inl ⟨L, chain.trans three, hM.isTheLine dense⟩
    · obtain ⟨verdict, out⟩ := valid.exists_out_verify o.1 o.2
      exact .inr ⟨chain.trans two, (valid.verify_sure _ _ verdict out).2 accepted ▸ out⟩
  · have only := ((valid.verify_sure _ _ _ accepted).1 rfl).eq _ one_le
    obtain ⟨_, three, -⟩ | ⟨-, lines⟩ := hq.isRankTwoChain hM
    · simpa using congrArg List.length (only.trans three)
    · exact lines

end QL

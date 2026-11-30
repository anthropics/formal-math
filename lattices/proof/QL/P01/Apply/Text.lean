/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Codes.Rotation
public import QL.P01.Pair.Spec
import QL.P01.Pair.Signs
import QL.P01.Exchange.Flags.Basic
import QL.Poly.Tactic.Enc.Derive
import QL.Lattice.Geometry.Codes
import QL.P01.Pair.Integral
import QL.P01.Eight.Isometry.Blocks
import QL.LinAlg.Matrix.Inverse
import QL.LinAlg.Integer.Codes

/-! # Proposition 42.1; the algorithms of Remarks 42.2 and 42.3 and of Corollary 42.4 -/

public section

/-! ## The graph of an isometry as an orthogonal summand (Section 42.1) -/


namespace QL.Pair.Residue

open LinearMap.BilinForm (eq_bot_of_le_perp isSummand_of_mem)
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G₁ G₂ U : Matrix ι ι ℤ} {c : ℤ}

section
omit [DecidableEq ι]

/-- PAPER. Remark 42.2, first sentence: `𝖬` is determined by `c` and the residue of `U` modulo `c`. -/
theorem lat_congr {U' : Matrix ι ι ℤ} (h : ∀ i j, U i j ≡ U' i j [ZMOD c]) : lat U c = lat U' c := by
  have e (u : ι → ℤ) (i) : (U *ᵥ u) i ≡ (U' *ᵥ u) i [ZMOD c] := Int.modEq_iff_dvd.2 <| by
    rw [mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => ((h i j).mul_right _).dvd
  ext
  exact exists₂_congr fun u _ => and_congr_right fun _ => forall_congr' fun i =>
    ⟨(·.trans (e u i)), (·.trans (e u i).symm)⟩

theorem isLattice_lat (hc : c ≠ 0) : (lat U c).IsLattice ℚ := by
  refine ⟨.of_le (Submodule.IsLattice.fg (A := ℚ) (M := integerVectors _)) ?_, eq_top_iff.2 ?_⟩
  · rintro _ ⟨u, w, rfl, -⟩ (i | i)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  · rw [← Submodule.IsLattice.span_eq_top (A := ℚ) (M := integerVectors (ι ⊕ ι)), Submodule.span_le]
    intro y hy
    choose n hn using hy
    refine (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hc : (c : ℚ) ≠ 0)).1 (Submodule.subset_span
      ⟨c • (n ∘ .inl), c • (n ∘ .inr), by ext (i | i) <;> simp [ratV, hn], fun i => ?_⟩)
    rw [mulVec_smul]; simp [Int.ModEq]

theorem pair_form (y y' : ι ⊕ ι → ℚ) : (form G₁ G₂ c).bilin y y' =
    ((ratM G₁).bilin (y ∘ .inl) (y' ∘ .inl) + (c - 1) * (ratM G₂).bilin (y ∘ .inr) (y' ∘ .inr)) / c := by
  simp [bilin_apply, form, smul_mulVec, fromBlocks_mulVec, dotProduct_block, div_eq_inv_mul]

theorem mem_act_std {κ : Type} {g : Matrix κ ι ℚ} {y} : y ∈ act g (integerVectors ι) ↔ ∃ x : ι → ℤ, g *ᵥ ratV x = y :=
  ⟨fun ⟨x, hx, e⟩ => by choose n hn using hx; exact ⟨n, by rw [← e, funext hn]; rfl⟩,
    fun ⟨x, e⟩ => ⟨_, fun i => ⟨x i, rfl⟩, e⟩⟩

end

theorem graphMap_mulVec (x : ι → ℚ) : graphMap U *ᵥ x = Sum.elim x (ratM U *ᵥ x) := by
  simp [graphMap]

theorem otherMap_mulVec (x : ι → ℚ) : otherMap U c *ᵥ x = Sum.elim (-(c - 1 : ℚ) • x) (ratM U *ᵥ x) := by
  simp [otherMap, smul_mulVec, -neg_sub, neg_mulVec]

variable (h : Hyp G₁ G₂ U c)

include h

private theorem Hyp.eq' : (ratM U)ᵀ * ratM G₂ * ratM U = ratM G₁ := by
  rw [h.eq, ratM, ratM, ratM, Matrix.map_mul, Matrix.map_mul]; rfl

private theorem Hyp.pair_U (x z : ι → ℚ) : (ratM G₂).bilin (ratM U *ᵥ x) (ratM U *ᵥ z) = (ratM G₁).bilin x z :=
  isFormMap_mulVecLin h.eq' x z

@[sign] private theorem Hyp.le' : (3 : ℚ) ≤ c := by exact_mod_cast h.three_le

private theorem Hyp.posDef : (form G₁ G₂ c).PosDef :=
  have := h.le'
  (h.form₁.map_intCast.fromBlocks (h.form₂.map_intCast.smul (by linarith))).smul (by positivity)

private theorem Hyp.pair_gg (x z : ι → ℚ) :
    (form G₁ G₂ c).bilin (graphMap U *ᵥ x) (graphMap U *ᵥ z) = (ratM G₁).bilin x z := by
  simp only [pair_form, graphMap_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h.pair_U]
  field_simp; ring

private theorem Hyp.pair_go (x z : ι → ℚ) :
    (form G₁ G₂ c).bilin (graphMap U *ᵥ x) (otherMap U c *ᵥ z) = 0 := by
  simp only [pair_form, graphMap_mulVec, otherMap_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h.pair_U,
    map_smul]
  ring

private theorem Hyp.pair_oo (x z : ι → ℚ) :
    (form G₁ G₂ c).bilin (otherMap U c *ᵥ x) (otherMap U c *ᵥ z) = (c - 1) * (ratM G₁).bilin x z := by
  simp only [pair_form, otherMap_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h.pair_U,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  have factor : (c - 1 : ℚ) ^ 2 + (c - 1) = c * (c - 1) := by ring
  rw [div_eq_iff (by positivity)]
  linear_combination (ratM G₁).bilin x z * factor

private theorem Hyp.sup_eq : graph U ⊔ other U c = lat U c := by
  refine le_antisymm (sup_le (fun y hy => ?_) fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := mem_act_std.1 hy
    exact ⟨x, U *ᵥ x, by rw [graphMap_mulVec, ← castVec_mulVec], fun _ => rfl⟩
  · obtain ⟨z, rfl⟩ := mem_act_std.1 hy
    refine ⟨-(c - 1) • z, U *ᵥ z, by rw [otherMap_mulVec, ← castVec_mulVec]; congr; ext; simp [ratV], fun i => ?_⟩
    exact Int.modEq_iff_dvd.2 ⟨-(U *ᵥ z) i, by simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring⟩
  · rintro _ ⟨u, w, rfl, hw⟩
    -- the vectors `z = (U⁻¹ w - u) / c` and `x = u + (c - 1) z` are integral
    choose n hn using fun i => (hw i).symm.dvd
    obtain ⟨z, rfl⟩ : ∃ z, U *ᵥ z = n := ⟨U⁻¹ *ᵥ n, by rw [mulVec_inv_cancel _ h.unit]⟩
    refine Submodule.mem_sup.2 ⟨_, mem_act_std.2 ⟨u + (c - 1) • z, rfl⟩, _, mem_act_std.2 ⟨z, rfl⟩, ?_⟩
    rw [graphMap_mulVec, otherMap_mulVec, ← castVec_mulVec, ← castVec_mulVec, mulVec_add, mulVec_smul]
    ext (i | i)
    · simp [ratV]; ring
    · simp [ratV, sub_eq_iff_eq_add.1 (hn i)]; ring

private theorem Hyp.le_perp : other U c ≤ (form G₁ G₂ c).bilin.perp (graph U) := by
  rintro _ ⟨z, -, rfl⟩ _ ⟨x, -, rfl⟩
  exact h.pair_go x z

private theorem Hyp.integral : lat U c ≤ sharp (form G₁ G₂ c) (lat U c) := by
  refine fun y hy => mem_sharp.2 fun y' hy' => ?_
  rw [← h.sup_eq, Submodule.mem_sup] at hy hy'
  obtain ⟨_, hx, _, hz, rfl⟩ := hy
  obtain ⟨_, hx', _, hz', rfl⟩ := hy'
  obtain ⟨x, rfl⟩ := mem_act_std.1 hx
  obtain ⟨z, rfl⟩ := mem_act_std.1 hz
  obtain ⟨x', rfl⟩ := mem_act_std.1 hx'
  obtain ⟨z', rfl⟩ := mem_act_std.1 hz'
  refine ⟨G₁.bilin x x' + (c - 1) * G₁.bilin z z', ?_⟩
  rw [LinearMap.map_add₂, map_add, map_add, h.pair_gg, h.pair_go, h.pair_oo,
    h.posDef.isSymm.bilin_comm (_ *ᵥ ratV z), h.pair_go, bilin_map, bilin_map]
  simp

omit h in
/-- PAPER. Proposition 42.1. -/
theorem Hyp.residue (h : Hyp G₁ G₂ U c) : Splits G₁ G₂ U c where
  posDef := h.posDef
  isLattice := isLattice_lat (by linarith [h.three_le])
  integral := h.integral
  sup_eq := h.sup_eq
  le_perp := h.le_perp
  form_graph := h.pair_gg
  form_other := h.pair_oo

omit h in
private theorem Splits.inf_perp (h : Splits G₁ G₂ U c) : graph U ⊓ (form G₁ G₂ c).bilin.perp (graph U) = ⊥ :=
  eq_bot_of_le_perp h.posDef.isInner.isAnisotropic inf_le_left inf_le_right

omit h in
/-- PAPER. Remark 42.2, second sentence: every indecomposable summand lies in one of the two summands. -/
theorem Hyp.le_or_le (h : Hyp G₁ G₂ U c) {P} (hs : (form G₁ G₂ c).bilin.IsSummand P (lat U c))
    (hi : (form G₁ G₂ c).bilin.IsIndecomposable P) :
    P ≤ graph U ∨ P ≤ other U c := by
  replace h := h.residue
  have hP : IsPair (form G₁ G₂ c) (lat U c) (lat U c) := ⟨h.posDef, h.isLattice, h.isLattice, le_rfl,
    by_contra fun e => hi.1 (by rw [not_nonempty_iff] at e; exact Subsingleton.elim ..)⟩
  have hB : lat U c ⊓ (form G₁ G₂ c).bilin.perp (graph U) = other U c := by
    rw [← h.sup_eq, sup_comm, sup_inf_assoc_of_le _ h.le_perp, h.inf_perp, sup_bot_eq]
  have hl : P ≤ lat U c := hs.le
  obtain ⟨p, hp, rfl⟩ := hP.levelTwo.summands.surjOn ⟨hs, hl⟩
  obtain ⟨a, ha, e⟩ := hP.levelTwo.summands.surjOn (show graph U ∈ _ from
    ⟨by rw [LinearMap.BilinForm.IsSummand, hB, h.sup_eq], h.sup_eq ▸ le_sup_left⟩)
  have hc := (hP.levelTwo.idems.comm hp ha).eq
  rcases ((hP.levelTwo.atoms _ hp).2 hi).2.2 _ (hP.levelTwo.idems.mul hp ha) (by rw [← mul_assoc, hp.1]) with e' | e'
  · exact .inr (hB ▸ le_inf hl (e ▸ (act_le_perp hP.nested ha).2 (hc ▸ e')))
  · exact .inl (e ▸ (act_le_act hP.nested ha hp).2 (hc ▸ e'))

private theorem Hyp.first {P} (hP : P ≤ graph U) : First G₁ G₂ c P := fun y hy y' hy' => by
  obtain ⟨x, -, rfl⟩ := hP hy
  obtain ⟨x', -, rfl⟩ := hP hy'
  simpa [graphMap_mulVec] using h.residue.form_graph x x'

private theorem Hyp.eq_bot {P} (hP : P ≤ other U c) (hf : First G₁ G₂ c P) : P = ⊥ := eq_bot_iff.2 fun y hy => by
  have e := hf y hy y hy
  obtain ⟨z, -, rfl⟩ : ∃ z ∈ integerVectors ι, otherMap U c *ᵥ z = y := hP hy
  rw [h.residue.form_other, otherMap_mulVec, Sum.elim_comp_inl, LinearMap.map_smul₂, map_smul, bilin_self,
    smul_eq_mul, smul_eq_mul] at e
  obtain rfl : z = 0 := by_contra fun hz => by
    have := h.le'
    nlinarith [mul_pos (h.form₁.map_intCast.quad_pos hz)
      (mul_pos (by linarith : (0 : ℚ) < c - 1) (by linarith : (0 : ℚ) < c - 2))]
  simp

omit h in
/-- PAPER. Remark 42.2, end: the graph of `U` is the sum of the indecomposable summands on which
`b((u, w), (u', w')) = uᵀ G₁ u'`. -/
theorem Hyp.graph_eq (h : Hyp G₁ G₂ U c) : graph U = sSup {P | (form G₁ G₂ c).bilin.IsSummand P (lat U c) ∧
    (form G₁ G₂ c).bilin.IsIndecomposable P ∧ First G₁ G₂ c P} := by
  refine le_antisymm ?_ (sSup_le fun P ⟨hs, hi, hf⟩ =>
    (h.le_or_le hs hi).resolve_right fun hP => hi.1 (h.eq_bot hP hf))
  have splits := h.residue
  have := splits.isLattice
  obtain ⟨D, ⟨hi, ho, hD⟩, -⟩ := existsUnique_decomposition (L := lat U c) splits.posDef
  have hs (P) (hP : P ∈ D) := isSummand_of_mem ho hD hP
  have hl : lat U c ≤ sSup {P ∈ D | P ≤ graph U} ⊔ (form G₁ G₂ c).bilin.perp (graph U) :=
    hD.ge.trans <| sSup_le fun P hP => (h.le_or_le (hs P hP) (hi P hP)).elim
      (fun e => le_sup_of_le_left (le_sSup ⟨hP, e⟩)) fun e => le_sup_of_le_right (e.trans splits.le_perp)
  have hg := le_inf ((splits.sup_eq ▸ le_sup_left : graph U ≤ lat U c).trans hl) le_rfl
  rw [sup_inf_assoc_of_le _ (sSup_le fun _ hP => hP.2), inf_comm, splits.inf_perp, sup_bot_eq] at hg
  exact hg.trans (sSup_le_sSup fun P hP => ⟨hs P hP.1, hi P hP.1, h.first hP.2⟩)

end QL.Pair.Residue

namespace QL.Pair

open Matrix Alg
open scoped Pointwise

/-! ## Remark 42.2 -/

/-- `U` is as in Proposition 42.1 and has the given residue. -/
@[expose]
def ResidueQuery.Solves (q : ResidueQuery) (U : Matrix (Fin q.m) (Fin q.m) ℤ) : Prop :=
  Residue.Hyp q.G₁ q.G₂ U q.c ∧ ∀ i j, U i j ≡ q.R i j [ZMOD q.c]

/-- The hypotheses. -/
structure ResidueQuery.Valid (q : ResidueQuery) : Prop where
  pos : 1 ≤ q.m
  ex : ∃ U, q.Solves U
  eps : SmallEps q.ε

attribute [fields] encResidueQuery

/-- The computation of `U`. -/
@[expose] def residueTask : Task residueSig where
  Valid := ResidueQuery.Valid
  Ok _ _ := True
  Good q A := ∀ U, q.Solves U → A = ratM U
  eps q := q.ε

namespace ResidueQuery

variable {q : ResidueQuery} {U : Matrix (Fin q.m) (Fin q.m) ℤ} {V : Blocks (q.m + q.m)}

theorem Solves.posDef (hU : q.Solves U) : q.call.G.PosDef := by
  have hc : (q.c : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by linarith [hU.1.three_le])
  refine posDef_conj hU.1.residue.posDef
    (E₁ := (fromBlocks 1 0 (-(q.c : ℚ)⁻¹ • ratM q.R) ((q.c : ℚ)⁻¹ • 1)).submatrix finSumFinEquiv.symm id) ?_
  rw [basis, ← submatrix_mul _ _ _ id _ Function.bijective_id]
  simp [fromBlocks_multiply, smul_smul, hc]

theorem Solves.isIsometry (hU : q.Solves U) :
    IsIsometry q.call.G (integerVectors _) (Residue.form q.G₁ q.G₂ q.c) (Residue.lat U q.c) q.basis := by
  have e (u n : Fin q.m → ℤ) : q.basis *ᵥ ratV (Sum.elim u n ∘ finSumFinEquiv.symm) =
      Sum.elim (ratV u) (ratV (q.R *ᵥ u + q.c • n)) := by
    rw [basis, submatrix_mulVec_equiv, fromBlocks_mulVec]
    ext (i | i) <;> simp [ratV, mulVec, dotProduct, one_apply, -Fin.natAdd_eq_addNat]
  rw [Residue.lat_congr hU.2]
  refine ⟨rfl, le_antisymm (act_le_iff.2 fun y hy => ?_) ?_⟩
  · obtain ⟨x, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
    obtain ⟨x, rfl⟩ := (finSumFinEquiv.arrowCongr (.refl ℤ)).surjective x
    rw [← Sum.elim_comp_inl_inr x]
    exact ⟨_, _, e _ _, fun i => by simp [Int.ModEq]⟩
  · rintro _ ⟨u, w, rfl, h⟩
    choose n hn using fun i => (h i).symm.dvd
    exact ⟨_, mem_integerVectors_iff_ratV.2 ⟨_, rfl⟩, (e u n).trans (by congr; ext i; simp [← hn])⟩

theorem Valid.call {q : ResidueQuery} (hq : q.Valid) : q.call.Valid :=
  ⟨le_add_right hq.pos, hq.ex.elim fun _ => Solves.posDef, hq.eps⟩

open Classical in
private theorem kept_col (i) : (q.kept q.basis q.call.G V).col i =
    if Residue.First q.G₁ q.G₂ q.c (act q.basis (V.span i)) then q.basis *ᵥ ratV (V.1.col i) else 0 := by
  let D := q.call.G - q.basis.toRows₁ᵀ * ratM q.G₁ * q.basis.toRows₁
  have first_iff (y y') : (Residue.form q.G₁ q.G₂ q.c).bilin (q.basis *ᵥ y) (q.basis *ᵥ y') =
      (ratM q.G₁).bilin ((q.basis *ᵥ y) ∘ .inl) ((q.basis *ᵥ y') ∘ .inl) ↔ D.bilin y y' = 0 := by
    rw [← sub_eq_zero, sesq_mulVec, show (q.basis *ᵥ y) ∘ .inl = q.basis.toRows₁ *ᵥ y from rfl,
      show (q.basis *ᵥ y') ∘ .inl = q.basis.toRows₁ *ᵥ y' from rfl, sesq_mulVec]
    simp [D]
  have difference : (ratM V.1)ᵀ * q.call.G * ratM V.1 -
      (q.basis * ratM V.1).toRows₁ᵀ * ratM q.G₁ * (q.basis * ratM V.1).toRows₁ = (ratM V.1)ᵀ * D * ratM V.1 := by
    rw [show (q.basis * ratM V.1).toRows₁ = q.basis.toRows₁ * ratM V.1 from rfl]
    simp only [D, transpose_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]
  have entry (j j') : ((ratM V.1)ᵀ * D * ratM V.1) j j' = D.bilin (ratV (V.1.col j)) (ratV (V.1.col j')) :=
    conj_ratM_apply ..
  ext a
  have mem {j} (hj : V.2 j = V.2 i) : q.basis *ᵥ ratV (V.1.col j) ∈ act q.basis (V.span i) :=
    mulVec_mem_act (Submodule.subset_span ⟨j, hj, rfl⟩)
  simp only [kept, difference, entry, col_apply, of_apply, ite_apply]
  refine if_congr ⟨fun h => ?_, fun h j hj j' hj' => (first_iff ..).1 (h _ (mem hj) _ (mem hj'))⟩ rfl rfl
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  refine (first_iff ..).2 ?_
  induction hy, hy' using Submodule.span_induction₂ with
  | mem_mem _ _ hy hy' =>
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨j', hj', rfl⟩ := hy'
    exact h j hj j' hj'
  | _ => simp [-zsmul_eq_mul, *]

/-- The columns that are kept span the graph of `U`, so that the map that is read off them is `U`. -/
theorem read_eq {q : ResidueQuery} {U V} (hU : q.Solves U) (good : Blocks.Good q.call.G V) :
    q.read (q.kept q.basis q.call.G V) = ratM U := by
  have := hU.1.residue.isLattice
  have hB := hU.isIsometry
  obtain ⟨E, e, e'⟩ := hB.exists_inv hU.posDef
  have mem (i) : ratV (V.1.col i) ∈ V.span i := Submodule.subset_span ⟨i, rfl, rfl⟩
  have col_mem (i) : (q.kept q.basis q.call.G V).col i ∈ Residue.graph U := by
    rw [kept_col, hU.1.graph_eq]
    split_ifs with hi
    · obtain ⟨summand, indec⟩ := (good _).2 ⟨i, rfl⟩
      exact Submodule.mem_sSup.2 fun _ h => h _ ⟨hB.isSummand summand, hB.isIndecomposable e indec, hi⟩
        (mulVec_mem_act (mem i))
    · exact zero_mem _
  have graph_le : Residue.graph U ≤ act (q.kept q.basis q.call.G V) (integerVectors _) := by
    rw [hU.1.graph_eq]
    refine sSup_le fun P ⟨hs, hi, hf⟩ => ?_
    obtain ⟨i, hP⟩ := (good _).1 ⟨(hB.inv e e').isSummand hs, (hB.inv e e').isIndecomposable e' hi⟩
    obtain rfl : act q.basis (V.span i) = P := by rw [← hP, ← act_mul, e', act_one]
    refine Submodule.map_span_le .. |>.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨_, single_mem_integerVectors j, ?_⟩
    have := kept_col (V := V) j
    rw [ite_eq_left (by simpa [Blocks.span, hj] using hf)] at this
    exact (mulVec_single_one ..).trans this
  have lower : (q.kept q.basis q.call.G V).toRows₂ = ratM U * (q.kept q.basis q.call.G V).toRows₁ := by
    ext a i
    obtain ⟨x, -, hx⟩ := col_mem i
    simp [toRows₁, toRows₂, mul_apply, show ∀ a, q.kept q.basis q.call.G V a i = _ from fun a => (congrFun hx a).symm,
      Residue.graphMap, mulVec, dotProduct, one_apply]
  choose y _ hy using fun j => graph_le (mulVec_mem_act (single_mem_integerVectors j))
  have onto : of y * (q.kept q.basis q.call.G V).toRows₁ᵀ = 1 := by
    ext j a
    simpa [Residue.graphMap, mul_apply, mulVec, dotProduct, mul_comm, one_apply, eq_comm, Pi.single_apply] using
      congrFun (hy j) (.inl a)
  have unit := (posDef_conj .one onto).isUnit_det
  rw [Matrix.mul_one, transpose_transpose] at unit
  rw [ResidueQuery.read, lower, Matrix.mul_assoc (ratM U), Matrix.mul_assoc, mul_nonsing_inv _ unit, Matrix.mul_one]

end ResidueQuery

/-- Remark 42.2: the output is `U` with probability at least `1 - ε`. -/
theorem implements_recover : residueTask.Implements blocksTask.ans blocksTask.laws recover :=
  ⟨fun _ _ _ _ => trivial, fun _ hq => (prob_mono (t := ask (S := blocksSig) _) fun _ _ hn hg =>
    hn fun _ hU => ResidueQuery.read_eq hU hg.1).trans (blocksTask.prob_ask hq.call)⟩

theorem asks_recover (q : ResidueQuery) {ans} : (recover q).Asks ans (· = q.call) :=
  .step_bind (.step_bind (.bind (.ask rfl) fun _ _ => .step_bind .step))

/-! ## Remark 42.3 -/

/-- The hypotheses. -/
structure ImageQuery.Valid (q : ImageQuery) : Prop extends q.toGramQuery.Valid where
  one_le : 1 ≤ q.k
  indep : LinearIndependent (ZMod 2) q.w

/-- `(P + 2L)/2L ⊆ W` -/
@[expose] def ImageQuery.Inside (q : ImageQuery) (P : Submodule ℤ (Fin q.m → ℚ)) : Prop :=
  Codes.codeOf 2 P ≤ q.space.toAddSubgroup

attribute [fields] encImageQuery

/-- The indecomposable summands whose image modulo `2` lies in `W`. -/
@[expose] def imageTask : Task imageSig where
  Valid := ImageQuery.Valid
  Ok q l := SummandsOk q.G (integerVectors _) q.call.N l ∧ ∀ P ∈ l, q.G.bilin.IsSummand P
    (integerVectors _) ∧ q.Inside P
  Good q l := ∀ P, P ∈ l ↔ q.G.bilin.IsSummand P (integerVectors _) ∧ q.G.bilin.IsIndecomposable P ∧ q.Inside P
  eps q := q.ε

theorem latA_le_std {q m} {C : Codes.Code q m} : Codes.latA C ≤ integerVectors _ := fun _
    ⟨z, _, e⟩ => mem_integerVectors_iff_ratV.2 ⟨z, e⟩

theorem latA_bot_le {q m} {C : Codes.Code q m} : Codes.latA (⊥ : Codes.Code q m) ≤ Codes.latA C :=
  fun _ ⟨z, h, e⟩ => ⟨z, Codes.mem_preimage.2 (bot_le (a := C) h), e⟩

private theorem relIndex_latA {q m} (C : Codes.Code q m) :
    (Codes.latA (⊥ : Codes.Code q m)).toAddSubgroup.relIndex (Codes.latA C).toAddSubgroup = Nat.card C := by
  let π : (Fin m → ℤ) →+ Fin m → ZMod q := (Int.castAddHom _).compLeft _
  have e (C : Codes.Code q m) : (Codes.latA C).toAddSubgroup = (C.comap π).map ((Int.castAddHom ℚ).compLeft _) := rfl
  rw [e, e, AddSubgroup.relIndex_map_map_of_injective _ _ ratV_injective, AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self_of_surjective ZMod.intCast_surjective.comp_left, AddSubgroup.relIndex_bot_left]

/-- The call is valid, and its number `k` is the dimension of `W`. -/
theorem ImageQuery.Valid.call {q : ImageQuery} (hq : q.Valid) : q.call.Valid ∧ kOf q.call.L q.call.N = q.k := by
  refine ⟨⟨⟨hq.posDef, inferInstance, inferInstance, latA_le_std, ⟨⟨0, hq.pos⟩⟩⟩, hq.eps⟩, ?_⟩
  have e : (2 : ℤ) • ℤ^q.m = Codes.latA (⊥ : Codes.Code 2 q.m) := Codes.latA_bot.symm
  have hc : Nat.card q.space = 2 ^ q.k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), space, finrank_span_eq_card hq.indep]; simp
  rw [kOf, dimTwo, e, sup_eq_left.2 latA_bot_le, relIndex_latA,
    show Nat.card q.space.toAddSubgroup = _ from hc, Nat.log_pow one_lt_two, max_eq_right hq.one_le]

theorem ImageQuery.inside_iff {q : ImageQuery} {P} (hP : q.G.bilin.IsSummand P (integerVectors _)) :
    q.Inside P ↔ P ≤ q.call.N :=
    by
  refine ⟨fun h y hy => ?_, fun h _ ⟨z, hz, e⟩ => e ▸ Codes.ratV_mem_latA.1 (h hz)⟩
  obtain ⟨z, rfl⟩ := mem_integerVectors_iff_ratV.1 ((hP ▸ le_sup_left : P ≤ _) hy)
  exact Codes.ratV_mem_latA.2 (h ⟨z, hy, rfl⟩)

/-- Remark 42.3: outputs and probability. -/
theorem implements_imageSummands : imageTask.Implements summandsTask.ans summandsTask.laws imageSummands :=
  ⟨fun _ hq => .step_bind fun _ o => have o := o hq.call.1
      ⟨o, fun P hP => ⟨o.summand P hP, (ImageQuery.inside_iff (o.summand P hP)).2 (o.le P hP)⟩⟩,
    fun q hq => (prob_mono (t := ask (S := summandsSig) q.call) fun _ _ hn hg =>
      hn fun P => (hg P).trans <| and_congr_right fun hP =>
      and_congr_right' (ImageQuery.inside_iff hP).symm).trans (summandsTask.prob_ask hq.call.1)⟩

/-! ## Corollary 42.4: orthogonal decomposition from a basis of small Gram-Schmidt norm -/

namespace FormQuery

variable (q : FormQuery)

/-- `g`, the square of the Gram-Schmidt norm of the standard basis. -/
@[expose] def g : ℚ := gsNormSq (ratM q.G) q.units

variable {q}

/-- `g ≥ 1` because `det G ≥ 1`. -/
theorem Valid.one_le_g (h : q.Valid) : 1 ≤ q.g := by
  have e : gramOn (ratM q.G).bilin q.units = ratM q.G := gramOn_bilin_single _
  have d : 1 ≤ (ratM q.G).det := by rw [det_map_ringHom, eq_intCast]; exact_mod_cast h.form.det_pos
  have form : (ratM q.G).PosDef := h.form.map_intCast
  refine not_lt.1 fun lt => d.not_gt ?_
  rw [det_eq_prod_gsSq (gsSq_ne_zero form)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (fun i _ => gsSq_pos form i) (fun i _ => ?_)
    ⟨⟨0, h.pos⟩, Finset.mem_univ _⟩).trans_eq Finset.prod_const_one
  rw [← e, ← quad_gs_eq form.isSymm]
  exact (le_gsNormSq i).trans_lt lt

/-- The call is valid, and `R = g`. -/
theorem Valid.frames (h : q.Valid) : q.frames.Valid ∧ q.frames.R = q.g := by
  have frame {L} (le : integerVectors _ ≤ L) : IsFrame (ratM q.G) L q.units q.g :=
    ⟨Fintype.card_fin _, fun i => le (single_mem_integerVectors i), Pi.linearIndependent_single_one ..,
      fun i => mod_cast le_gsNormSq i⟩
  have lat : (ℤ^q.m).IsLattice ℚ := inferInstance
  have basis : IsBasis q.units (integerVectors _) ℚ := isBasis_integerVectors
  refine ⟨⟨⟨⟨h.form.map_intCast, lat, lat, le_rfl, ⟨⟨0, h.pos⟩⟩⟩, h.eps⟩, frame le_rfl, frame std_le_sharp, basis,
    basis⟩, ?_⟩
  change √((max 1 (q.g * q.g) : ℚ) : ℝ) = _
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le h.one_le_g h.one_le_g), Rat.cast_mul,
    Real.sqrt_mul_self (mod_cast zero_le_one.trans h.one_le_g)]

end FormQuery

/-- A matrix `U` with the properties stated in Theorem 31.1. -/
@[expose] def shortTask : Task shortSig where
  Valid := FormQuery.Valid
  Ok q := Blocks.Ok (ratM q.G)
  Good q U := U.Good (ratM q.G) ∧ U.Signed (ratM q.G)
  eps q := q.ε

/-- The bound in Corollary 42.4. -/
@[expose] noncomputable def shortSteps (C m : ℕ) (g : ℝ) (β : ℕ) : ℝ := ((m : ℝ) ^ 2 + 1) ^ (Real.logb 2 g + C) * β ^ C

/-- Corollary 42.4: outputs and probability. -/
theorem implements_short : shortTask.Implements framesTask.ans framesTask.laws short :=
  ⟨fun _ v _ ⟨_, o, e⟩ => out_step.1 e ▸ Eight.blocksOf_ok v.form.map_intCast (o v.frames.1), fun q v =>
    (prob_mono (ans := framesTask.laws.ans) (t := ask (S := framesSig) q.frames) fun _ o n g =>
      have o := Task.ans_of_laws o v.frames.1
      have g := Eight.blocksOf_good v.form.map_intCast o g
      n ⟨g, g.signed (Eight.blocksOf_ok v.form.map_intCast o)⟩).trans
      (Task.prob_ask (T := framesTask) v.frames.1)⟩

theorem asks_short (q : FormQuery) {ans} : (short q).Asks ans (· = q.frames) :=
  .bind (.ask rfl) fun _ _ => .step

theorem framesSteps_le {C m k β : ℕ} {g : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hg : 1 ≤ g) :
    framesSteps C m k g β ≤ shortSteps C m g β := by
  have : 0 ≤ Real.logb 2 g := Real.logb_nonneg one_lt_two hg
  have : 0 ≤ Real.logb 2 (4 * m * g) := Real.logb_nonneg one_lt_two (by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm])
  unfold framesSteps shortSteps
  gcongr
  exact min_le_left ..

end QL.Pair

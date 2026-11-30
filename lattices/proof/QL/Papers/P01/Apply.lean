/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Model.Quantum
public import QLStatement.P01.Applications
import QL.Papers.P01.Five
import QL.Papers.P01.Gap
import QL.P01.Twostep.BarnesWall
import QL.P01.Apply.Solves
import QL.Papers.P01.Runs
import QL.Close.Short.FP
import QL.P01.Codes.Gap
import QL.P01.Conjectures.Gap
import QL.Papers.P01.Hermite

/-! # Paper 1, Sections 41 and 42 in their minimal forms, from the statements on programs -/

public section

namespace QL.P01

open Matrix Real

/-! ## Barnes-Wall lattices -/

private theorem barnesWall_one (l : ℕ) :
    Submodule.span ℤ ((fun z u => (z u : ℚ)) '' barnesWall l 1) = BW.lat l := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x ⟨y, mem, parts⟩ => Submodule.subset_span ?_
  · rintro _ ⟨z, mem, rfl⟩
    exact ⟨_, mem, by simp⟩
  · refine ⟨fun u => (y u).re, ?_, funext fun u => (parts u).2.symm⟩
    rwa [show y = fun u => 1 * ((y u).re : ℤ√2) from funext fun u => by ext <;> simp [(parts u).1]] at mem

private theorem barnesWall_sqrt (l : ℕ) :
    Submodule.span ℤ ((fun z u => (z u : ℚ)) '' barnesWall l .sqrtd) = BW.lat' l := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x ⟨y, mem, parts⟩ => Submodule.subset_span ?_
  · rintro _ ⟨z, mem, rfl⟩
    exact ⟨_, mem, by simp⟩
  · refine ⟨fun u => (y u).im, ?_, funext fun u => (parts u).2.symm⟩
    rwa [show y = fun u => .sqrtd * ((y u).im : ℤ√2) from funext fun u => by ext <;> simp [(parts u).1]] at mem

theorem corollary_41_6 : Corollary_41_6 := by
  intro l hl lattice X L G J
  have group := BW.cor_bw hl
  have le : BW.lat l ≤ BW.lat' l := (BW.bw_parts (l := l)).le
  have turn : J = BW.J l := by
    refine congrArg tensorMatrixOfFamily (funext fun i => ?_)
    congr 1
    ext j k
    fin_cases j <;> fin_cases k <;> simp [BW.σx, BW.σz]
  simp only [X, L, lattice, barnesWall_one, barnesWall_sqrt, turn, twoStepGroup_eq le, toBilin'_eq_bilin]
  exact ⟨congrArg _ group.eq, group.irr.span, group.half, group.sharp_le,
    fun even => ⟨(group.even even).1, (group.even even).2.2⟩⟩

/-! ## The graph of an isometry -/

private theorem graphMap_mulVec {m : ℕ} (U : Square m) (x : Fin m → ℤ) :
    Pair.Residue.graphMap U *ᵥ ratV x = Sum.elim (ratV x) (ratV (U *ᵥ x)) := by
  simp [Pair.Residue.graphMap, ← castVec_mulVec]

private theorem otherMap_mulVec {m : ℕ} (U : Square m) (c : ℤ) (z : Fin m → ℤ) :
    Pair.Residue.otherMap U c *ᵥ ratV z = Sum.elim (ratV (-(c - 1) • z)) (ratV (U *ᵥ z)) := by
  simp only [Pair.Residue.otherMap, fromRows_mulVec, ← castVec_mulVec, smul_mulVec, one_mulVec]
  congr
  ext
  simp [ratV]

theorem proposition_42_1 : Proposition_42_1 := by
  intro m G₁ G₂ U c form₁ form₂ unit eq three_le b InM
  have splits := Pair.Residue.Hyp.residue ⟨form₁.posDef, form₂.posDef, (isUnit_iff_isUnit_det U).1 unit, eq, three_le⟩
  have cast (G : Square m) x y : ratV x ⬝ᵥ ratM G *ᵥ ratV y = (x ⬝ᵥ G *ᵥ y : ℤ) :=
    bilin_map (Int.castRingHom ℚ) G x y
  have form u w u' w' : (Pair.Residue.form G₁ G₂ c).bilin (Sum.elim (ratV u) (ratV w)) (Sum.elim (ratV u') (ratV w')) =
      b u w u' w' := by
    simp [b, bilin_apply, Pair.Residue.form, smul_mulVec, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      div_eq_inv_mul, cast]
  have graph := graphMap_mulVec U
  have other := otherMap_mulVec U c
  have parts {u₁ w₁ u₂ w₂ u w : Fin m → ℤ} (sum : Sum.elim (ratV u₁) (ratV w₁) + Sum.elim (ratV u₂) (ratV w₂) =
      Sum.elim (ratV u) (ratV w)) : u₁ + u₂ = u ∧ w₁ + w₂ = w :=
    ⟨funext fun i => Int.cast_injective (α := ℚ) ((Int.cast_add ..).trans (congrFun sum (.inl i))),
      funext fun i => Int.cast_injective (α := ℚ) ((Int.cast_add ..).trans (congrFun sum (.inr i)))⟩
  have integral (x : Fin m → ℤ) : ratV x ∈ integerVectors _ := fun i => ⟨x i, rfl⟩
  refine ⟨fun u w u' w' mem mem' => ?_, fun u w => ⟨fun mem => ?_, ?_⟩, fun x z => ⟨?_, ?_, ?_⟩⟩
  · exact form .. ▸ Pair.mem_sharp.1 (splits.integral ⟨u, w, rfl, mem⟩) _ ⟨u', w', rfl, mem'⟩
  · obtain ⟨_, ⟨_, first, rfl⟩, _, ⟨_, second, rfl⟩, sum⟩ := Submodule.mem_sup.1 (splits.sup_eq.ge ⟨u, w, rfl, mem⟩)
    obtain ⟨x, rfl⟩ := mem_integerVectors_iff_ratV.1 first
    obtain ⟨z, rfl⟩ := mem_integerVectors_iff_ratV.1 second
    replace sum := (congrArg₂ (· + ·) (graph x) (other z)).symm.trans sum
    exact ⟨x, z, (parts sum).1.symm, (parts sum).2.symm⟩
  · rintro ⟨x, z, rfl, rfl⟩ i
    obtain ⟨u, w, sum, mem⟩ := splits.sup_eq.le (Submodule.add_mem_sup (Pair.mulVec_mem_act (integral x))
      (Pair.mulVec_mem_act (integral z)))
    rw [graph, other] at sum
    obtain ⟨rfl, rfl⟩ := parts sum
    exact mem i
  · rw [← form, ← graph, ← other]
    exact splits.le_perp (Pair.mulVec_mem_act (integral z)) _ (Pair.mulVec_mem_act (integral x))
  · rw [← form, ← graph, ← graph, splits.form_graph, bilin_map]
    rfl
  · rw [← form, ← other, ← other, splits.form_other, bilin_map, eq_intCast]
    norm_cast

section
variable {q : Pair.ResidueQuery} {U : Square q.m}

private theorem IsResidueOf.solves (h : IsResidueOf q U) : q.Solves U :=
  have ⟨_, form₁, form₂, unit, eq, three_le, residue, _⟩ := h
  ⟨⟨form₁.posDef, form₂.posDef, unit, eq, three_le⟩, residue⟩

open Pair Residue in
/-- The assertions on `𝖬` are carried to `ℤ^(2m)` by the isometry that the basis defines. -/
private theorem IsResidueOf.splitsAlongGraph (h : IsResidueOf q U) : SplitsAlongGraph q U := by
  have hU := h.solves
  have := hU.1.residue.isLattice
  have iso := hU.isIsometry
  obtain ⟨E, left, right⟩ := iso.exists_inv hU.posDef
  have inGraph y : y ∈ graph U ↔ ∃ x, y = Sum.elim (ratV x) (ratV (U *ᵥ x)) :=
    mem_act_std.trans (exists_congr fun x => graphMap_mulVec U x ▸ eq_comm)
  have inOther y : y ∈ other U q.c ↔ ∃ z, y = Sum.elim (ratV (-(q.c - 1) • z)) (ratV (U *ᵥ z)) :=
    mem_act_std.trans (exists_congr fun z => otherMap_mulVec U q.c z ▸ eq_comm)
  have first {Q} : First q.G₁ q.G₂ q.c (act q.basis Q) ↔ ∀ y ∈ Q, ∀ y' ∈ Q,
      y ⬝ᵥ q.gram *ᵥ y' = P01.form q.G₁ ((q.basis *ᵥ y) ∘ .inl) ((q.basis *ᵥ y') ∘ .inl) :=
    ⟨fun h y hy y' hy' => (sesq_mulVec (.id ℚ) ..).symm.trans (h _ (mulVec_mem_act hy) _ (mulVec_mem_act hy')),
      fun h => by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact (sesq_mulVec (.id ℚ) _ _ y y').trans (h y hy y' hy')⟩
  simp only [SplitsAlongGraph, Set.mem_ofPred_eq, ← first, toBilin'_eq_bilin]
  refine ⟨fun z => mem_act.symm.trans (SetLike.ext_iff.1 iso.onto z), fun Q ⟨summand, indecomposable⟩ =>
    (hU.1.le_or_le (iso.isSummand summand) (iso.isIndecomposable left indecomposable)).imp
      (fun le y hy => (inGraph _).1 (le (mulVec_mem_act hy))) fun le y hy => (inOther _).1 (le (mulVec_mem_act hy)),
    fun y => .trans ?_ (inGraph _)⟩
  have back := iso.inv left right
  rw [hU.1.graph_eq]
  refine ⟨act_le_iff.1 (Submodule.map_le_iff_le_comap.2 (sSup_le ?_)) y, fun mem => ?_⟩
  · rintro Q ⟨⟨summand, indecomposable⟩, isFirst⟩
    exact Submodule.map_le_iff_le_comap.1 (le_sSup
      ⟨iso.isSummand summand, iso.isIndecomposable left indecomposable, isFirst⟩)
  · rw [← one_mulVec y, ← left, ← mulVec_mulVec]
    refine act_le_iff.1 (Submodule.map_le_iff_le_comap.2 (sSup_le ?_)) _ mem
    rintro P ⟨summand, indecomposable, isFirst⟩
    refine Submodule.map_le_iff_le_comap.1 (le_sSup
      ⟨⟨back.isSummand summand, back.isIndecomposable right indecomposable⟩, ?_⟩)
    rwa [← act, ← act_mul, right, act_one]

end

/-! ## Codes -/

section
variable {n q : ℕ} {C : AddSubgroup (Fin n → ZMod q)} {S : Square n ℚ}

private theorem hasTrivialHull_iff : HasTrivialHull C ↔ Codes.hull C = ⊥ :=
  ⟨fun h => eq_bot_iff.2 fun y mem => h y mem.1 mem.2, fun h _ mem orth => h.le ⟨mem, orth⟩⟩

theorem isConstructionA_iff : IsConstructionA C S ↔ Iso.IsConstructionA S C :=
  exists_congr fun _ => and_congr_left' (SetLike.ext_iff (q := Codes.preimage C)).symm

end

theorem corollary_42_6b : Corollary_42_6b := by
  intro m two even p _ large Subspaces
  have inhabited : 0 < Nat.card Subspaces := Codes.Grass.card_pos (m.div_le_self 2)
  refine ((le_div_iff₀ (mod_cast inhabited)).1 (Codes.pr_hull_gap two even large)).trans (Nat.cast_le.2 ?_)
  refine Nat.card_le_card_of_injective (Subtype.map id ?_) (Subtype.map_injective _ Function.injective_id)
  exact fun D ⟨trivial, small⟩ => ⟨hasTrivialHull_iff.2 trivial,
    fun S lattice => ((gap_eq (one_le_two.trans two) (isConstructionA_iff.1 lattice).posDef).trans
      (Iso.formGap_constructionA (isConstructionA_iff.1 lattice))).trans_lt small⟩

/-! ## Programs -/

section
variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {P : Crypto.Prog Empty Empty} {C : ℕ}

omit [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] in
private theorem ContainsDual.isOver {n : ℕ} {G : Square n} {B : Square n ℚ} (h : ContainsDual G B) : Iso.IsOver G B :=
  ⟨h.1.posDef, by simpa only [toBilin'_eq_bilin] using! h.2⟩

omit [Means] [Pair.Sines] [(r ν : ℕ) → (smithTask r ν).Method] in
private theorem ContainsDual.group_eq {n : ℕ} {G : Square n} {B : Square n ℚ} (h : ContainsDual G B) :
    twoStepGroup (rational G) (.span ℤ (.range B)) ℤ^n = Iso.tw G B :=
  twoStepGroup_eq (Pair.std_le_sharp.trans h.isOver.2)

theorem theorem_41_3a_of (h : Iso.TwGenerators P C) : Theorem_41_3a := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun n hn G B ε over pos le κ => ?_⟩
  rw [← T_eq (one_le_two.trans hn), ← T_eq le_rfl, over.group_eq]
  exact returns_generators (h ⟨n, G, ε⟩ B hn over.isOver ⟨pos, le⟩) (congrArg (fun t => (t ⫶ _) ⫶ _) (enc_unary n)) κ

theorem theorem_41_3b_of [∀ n, (Pair.elementsTask n).Method] [∀ n, (Pair.elementsUpToTask n).Method]
    [∀ n, (Pair.classBasisTask n).Method] [∀ n, (Pair.spanningTask n).Method] (h : Iso.TwIsometries P C) :
    Theorem_41_3b := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun n hn G G' B B' ε => ?_⟩
  intro L L' over over' pos le spans κ
  rw [SpansMatrices, over.group_eq] at spans
  have lists := h ⟨n, G, ε⟩ G' B B' hn over.isOver over'.isOver ⟨pos, le⟩ ⟨⟨⟨0, two_pos.trans_le hn⟩⟩, spans⟩
  have wanted : Pair.IsomQuery.Wanted ⟨⟨⟨n, G, ε⟩, L⟩, G', L'⟩ = fun φ =>
      IsIsometry (rational G) ℤ^n (rational G') ℤ^n φ ∧ image φ L = L' :=
    funext fun φ => propext <| by
      rw [isIsometry_iff]
      rfl
  rw [← T_eq (one_le_two.trans hn), ← T_eq le_rfl, ← wanted]
  exact returns_all lists (congrArg (fun t => (t ⫶ _) ⫶ _) (enc_unary n)) κ

theorem remark_42_2_of [Lagrange.Program] (h : Iso.FromResidue P C) : Remark_42_2 := by
  obtain ⟨_, h⟩ := h
  have both := Poly.given (x := fun x : Σ q : Pair.ResidueQuery, Pair.Blocks (q.m + q.m) => x)
  refine ⟨fun q U residue => ⟨residue.splitsAlongGraph, fun P C decomposes κ => ?_⟩,
    (Pair.ResidueQuery.poly_callGram .given).fp, (Pair.ResidueQuery.poly_recovered both.sigma_fst both.sigma_snd).fp,
    P, C, fun q U residue κ => ?_⟩
  · obtain ⟨hm, -, -, -, -, -, -, pos, le⟩ := id residue
    exact (decomposes _ (le_add_right hm) _ _ residue.solves.posDef pos le κ).oneSided (f := id) (fun _ => rfl)
      (fun _ => id) fun V good =>
        ⟨good, Pair.ResidueQuery.read_eq residue.solves (areIndecomposableBlocks_iff.1 good).1⟩
  obtain ⟨hm, h₁, h₂, unit, form, large, residue, pos, le⟩ := residue
  have isometry : Iso.IsIsometry (ratM q.G₁) (ratM q.G₂) U :=
    ⟨(isUnit_iff_isUnit_det U).2 unit, by simp only [form, ratM, Matrix.map_mul, transpose_map]⟩
  rw [← T_eq (by omega), ← T_eq le_rfl]
  exact returns_of_solves (h q U hm h₁.posDef h₂.posDef isometry large residue ⟨pos, le⟩) rfl
    (fun y _ => ⟨y, trivial, rfl⟩) (fun y good => ⟨y, good, rfl⟩) κ

theorem corollary_42_4_of (h : Iso.DecomposesShort P C) : Corollary_42_4 := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun m hm G ε g hG pos le short κ => ?_⟩
  have units : (1 : Square m ℚ) = fun i => Pi.single i 1 := by
    ext i j
    simp [one_apply, Pi.single_apply, eq_comm]
  have frame := short.isFrame hG
  rw [units] at frame
  exact returns_blocks (h ⟨m, G, ε⟩ g hm hG.posDef ⟨pos, le⟩ frame) rfl κ

theorem corollary_42_6a_of [Lagrange.Program] [Bab16.Methods] (h : Iso.CodeIsometry P C) : Corollary_42_6a := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun m hm q hq code G G' ε trivial lattice hG' pos le κ => ?_⟩
  simp only [← T_eq hm, ← T_eq le_rfl, isIsometry_iff]
  exact returns_of_solves
    (h ⟨⟨m, G, ε⟩, q, G'⟩ hm hq ⟨code, hasTrivialHull_iff.1 trivial, isConstructionA_iff.1 lattice⟩ hG' ⟨pos, le⟩)
    rfl (fun o ok => ⟨o, ok, rfl⟩) (fun o good => ⟨o, good, rfl⟩) κ

end

/-- The hypotheses of Theorem 41.3 and Corollary 42.6 (a) are met by `ℤ^n`, the lattice of the whole space as a code. -/
example (n q : ℕ) : ContainsDual (1 : Square n) 1 ∧ HasTrivialHull (⊤ : AddSubgroup (Fin n → ZMod q)) ∧
    IsConstructionA (⊤ : AddSubgroup (Fin n → ZMod q)) 1 := by
  have cast : rational (1 : Square n) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have span (R : Type) [Ring R] (y : Fin n → R) (z : Fin n → ℤ) (e : ∀ i, y i = z i) :
      y ∈ Submodule.span ℤ (Set.range (1 : Square n R)) :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, funext fun i => by simp [one_apply, e]⟩
  refine ⟨⟨(congrArg PosDef cast).mpr .one, fun y mem => ?_⟩, fun y _ orth => funext fun i => ?_,
    1, fun x => iff_of_true (span ℤ x x fun _ => rfl) trivial, by simp [cast]⟩
  · rw [cast, toBilin'_eq_bilin] at mem
    choose z e using fun i => Pair.mem_sharp.1 mem _ (single_mem_integerVectors i)
    exact span ℚ y z fun i => by simpa [-mulVec_single] using e i
  · simpa using orth (Pi.single i 1) trivial

end QL.P01

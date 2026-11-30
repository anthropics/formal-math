/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Group
import QL.LinAlg.Field.Rank
public import QL.Data.Matrix.F2
import QL.Data.Matrix.Basic
import QL.Num.ZMod.Basic

/-! # Linear relations between vectors over `𝔽₂` -/

public section

namespace QL.Sieve

open F2 Matrix

variable {w D : ℕ} {η : Fin w → V D} {y y' : V w}

/-- Over `𝔽₂` the span consists of the sums. -/
theorem span_induction_add {s : Set (V D)} {p : V D → Prop} (mem : ∀ x ∈ s, p x) (zero : p 0)
    (add : ∀ x x', p x → p x' → p (x + x')) {x : V D} (hx : x ∈ Submodule.span (ZMod 2) s) : p x := by
  refine Submodule.span_induction mem zero (fun x x' _ _ => add x x') (fun a x _ h => ?_) hx
  obtain rfl | rfl := ZMod.two_cases a
  · rwa [zero_smul]
  · rwa [one_smul]

private theorem val_injective : Function.Injective (Bits.val (g := w)) := fun y y' h => by
  have : finFunctionFinEquiv (m := 2) y = finFunctionFinEquiv (m := 2) y' := Fin.ext h
  exact finFunctionFinEquiv.injective this

private theorem val_lt {j : Fin w} (h : y j = 1) (h' : ∀ l, y' l ≠ 0 → l < j) : Bits.val y' < Bits.val y :=
  calc Bits.val y' = ∑ l ∈ (Finset.univ.filter (y' · = 1)).map Fin.valEmbedding, 2 ^ l := by
        rw [Finset.sum_map, Finset.sum_filter]
        exact Finset.sum_congr rfl fun l _ => by obtain e | e := ZMod.two_cases (y' l) <;> simp [e, ZMod.val_one]
    _ < 2 ^ (j : ℕ) := Nat.geomSum_lt le_rfl (by simpa using fun l hl => h' l (by simp [hl]))
    _ = (y j).val * 2 ^ (j : ℕ) := by simp [h, ZMod.val_one]
    _ ≤ Bits.val y := Finset.single_le_sum (f := fun l => (y l).val * 2 ^ (l : ℕ)) (by simp) (Finset.mem_univ j)

/-- `ker η = {y | ∑ j, y_j η_j = 0}`. -/
@[expose] def relations (η : Fin w → V D) : Finset (V w) := {y | ∑ j, y j • η j = 0}

private theorem transpose_mulVec : (of η)ᵀ *ᵥ y = ∑ j, y j • η j := by
  ext; simp [mulVec, dotProduct, mul_comm]

theorem relations_eq (η : Fin w → V D) : relations η = ({y | (of η)ᵀ *ᵥ y = 0} : Finset (V w)) :=
  Finset.filter_congr fun y _ => by rw [transpose_mulVec]

/-- If the `η_j` lie in a subspace of dimension `μ'`, there are at least `2^(w - μ')` relations. -/
theorem le_card_relations {W : Submodule (ZMod 2) (V D)} (hW : ∀ j, η j ∈ W) :
    2 ^ (w - Module.finrank (ZMod 2) W) ≤ (relations η).card := by
  have rank : (of η)ᵀ.rank ≤ Module.finrank (ZMod 2) W := by
    rw [rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hW))
  rw [relations_eq, ← Nat.subtype_card _ fun _ => Finset.mem_filter_univ _, natCard_solutions ⟨0, mulVec_zero _⟩,
    Nat.card_zmod, Fintype.card_fin]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- The basis in reduced row echelon form of the relations between the `η_j`, taken in reverse order. -/
@[expose] def reversedBasis (η : Fin w → V D) : List (V w) := Echelon.orthList w (List.ofFn (of (η ∘ Fin.rev))ᵀ)

private theorem mem_span_reversedBasis :
    y ∘ Fin.rev ∈ Submodule.span (ZMod 2) {b | b ∈ reversedBasis η} ↔ ∑ j, y j • η j = 0 := by
  rw [reversedBasis, Echelon.span_orthList_ofFn, LinearMap.mem_ker, mulVecLin_apply, transpose_mulVec,
    ← Equiv.sum_comp Fin.revPerm fun j => y j • η j]
  rfl

/-- The last member of the basis has the last pivot, so in the given order its last nonzero entry comes first. -/
private theorem getLast_least (ne : reversedBasis η ≠ []) : IsRelation η ((reversedBasis η).getLast ne ∘ Fin.rev) ∧
    ∀ y, IsRelation η y → Bits.val ((reversedBasis η).getLast ne ∘ Fin.rev) ≤ Bits.val y := by
  have reduced : IsReducedList (reversedBasis η) := Echelon.isReducedList_orthList _
  have mem := @mem_span_reversedBasis _ _ η
  generalize reversedBasis η = B at *
  have hb : B.getLast ne ∈ B := List.getLast_mem ne
  have rev_rev (b : V w) : (b ∘ Fin.rev) ∘ Fin.rev = b := by ext; simp
  have rev_ne {b : V w} (h : b ≠ 0) : b ∘ Fin.rev ≠ 0 := fun e => h (by rw [← rev_rev b, e]; rfl)
  have b_ne := ne_of_mem_of_not_mem hb reduced.zero_notMem
  refine ⟨⟨rev_ne b_ne, mem.1 ((rev_rev _).symm ▸ Submodule.subset_span hb)⟩, fun y hy => ?_⟩
  obtain ⟨d, hd⟩ := exists_leadsAt b_ne
  have pivot_le {v c} (hv : v ∈ Submodule.span (ZMod 2) {b | b ∈ B}) (hc : LeadsAt v c) : c ≤ d := by
    obtain ⟨l, hl, -⟩ := reduced.echelon.isRowEchelon.exists_pivot (Set.range_list_get B ▸ hv) hc
    have last : (of B.get).IsLeadingEntry ⟨B.length - 1, Nat.sub_one_lt (mt List.length_eq_zero_iff.1 ne)⟩ d := by
      rwa [List.getLast_eq_getElem] at hd
    exact not_lt.1 fun lt => (reduced.echelon.isRowEchelon.lt_of_lt_pivot lt last hl).not_ge (Nat.le_sub_one_of_lt l.2)
  have one {v : V w} {c} (hc : LeadsAt v c) : v c = 1 := (ZMod.two_cases _).resolve_left hc.2
  obtain ⟨c, hc⟩ := exists_leadsAt (rev_ne hy.1)
  obtain lt | rfl := (pivot_le (mem.2 hy.2) hc).lt_or_eq
  · exact (val_lt (j := c.rev) (one hc :) fun l hl =>
      Fin.lt_rev_iff.2 (lt.trans_le (not_lt.1 fun h => hl (hd.1 l.rev h)))).le
  · have same : y ∘ Fin.rev = B.getLast ne := sub_eq_zero.1 <| by_contra fun ne' => by
      obtain ⟨e, he⟩ := exists_leadsAt ne'
      obtain lt | rfl := (pivot_le (sub_mem (mem.2 hy.2) (Submodule.subset_span hb)) he).lt_or_eq
      · exact he.2 (sub_eq_zero.2 ((hc.1 e lt).trans (hd.1 e lt).symm))
      · exact he.2 (sub_eq_zero.2 ((one hc).trans (one hd).symm))
    rw [← same, rev_rev]

/-- Elimination finds the least relation. -/
theorem leastRel_eq (η : Fin w → V D) : leastRel η = (reversedBasis η).getLastD 0 ∘ Fin.rev := by
  by_cases empty : reversedBasis η = []
  · rw [empty, leastRel, dite_eq_right]
    · rfl
    · rintro ⟨y, hy, -⟩
      have mem := mem_span_reversedBasis.2 hy.2
      rw [empty] at mem
      exact hy.1 (Fin.rev_surjective.injective_comp_right (by simpa using mem))
  · have last := getLast_least empty
    have least : ∃ y, IsRelation η y ∧ ∀ y', IsRelation η y' → Bits.val y ≤ Bits.val y' := ⟨_, last⟩
    rw [leastRel, dite_eq_left least, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast empty]
    exact val_injective ((least.choose_spec.2 _ last.1).antisymm (last.2 _ least.choose_spec.1))

private theorem leastRel_least (hy : IsRelation η y) :
    IsRelation η (leastRel η) ∧ ∀ y', IsRelation η y' → Bits.val (leastRel η) ≤ Bits.val y' := by
  have least : ∃ y, IsRelation η y ∧ ∀ y', IsRelation η y' → Bits.val y ≤ Bits.val y' :=
    ⟨_, Function.argminOn_mem Bits.val {y | IsRelation η y} ⟨y, hy⟩,
      fun _ => Function.argminOn_le _ {y | IsRelation η y}⟩
  rw [leastRel, dite_eq_left least]
  exact least.choose_spec

theorem isRelation_leastRel (h : D < w) (η : Fin w → V D) : IsRelation η (leastRel η) :=
  (leastRel_least ((Echelon.kerVec_spec ((rank_le_height _).trans_lt h)).imp_right transpose_mulVec.symm.trans)).1

theorem val_leastRel_le (hy : IsRelation η y) : Bits.val (leastRel η) ≤ Bits.val y := (leastRel_least hy).2 y hy

theorem leastRel_eq_iff {η : Fin (D + 1) → V D} {y : V (D + 1)} :
    leastRel η = y ↔ IsRelation η y ∧ ∀ y', IsRelation η y' → Bits.val y ≤ Bits.val y' := by
  have rel := isRelation_leastRel D.lt_succ_self η
  exact ⟨fun e => e ▸ ⟨rel, fun _ => val_leastRel_le⟩,
    fun h => val_injective ((val_leastRel_le h.1).antisymm (h.2 _ rel))⟩

end QL.Sieve

namespace QL.Poly

open Matrix Sieve F2

variable {Γ : Ctx} {μ D : Γ.ι → ℕ}

@[poly] theorem leastRel {η : ∀ i, Fin (μ i) → V (D i)} (hμ : PolyU Γ μ) (hD : PolyU Γ D) (hη : Poly Γ η) :
    Poly Γ fun i => leastRel (η i) := by
  have zero : Poly Γ fun i => (0 : V (μ i)) := pi_zero (.fin hμ) (const 0)
  have reversed : Poly Γ fun i => η i ∘ Fin.rev := by poly
  have columns : Poly Γ fun i => List.ofFn (of (η i ∘ Fin.rev))ᵀ := ofFn_fun (transpose (.fin hD) reversed.matrix_of)
  have last : Poly Γ fun i => (reversedBasis (η i)).getLastD 0 :=
    ((orthList hμ columns).list_getLastD zero).resize_small zero.small_vec fun _ => trivial
  simp only [leastRel_eq]
  poly

end QL.Poly

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Echelon.Lists
public import QL.LinAlg.Field.Perp
public import Mathlib.LinearAlgebra.Matrix.Rank
import QL.LinAlg.Field.Rank

/-! # Gaussian elimination over a field

From a basis `B` of a space, `o.foldl eliminate B` computes a basis of the vectors of this space that are orthogonal to
the members of `o`. A reduced echelon form whose pivots decrease along the list stays such a form. -/

public section

namespace QL.Echelon

open Matrix Submodule

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] {B o : List (ι → K)} {u z : ι → K}

/-- The first member of `B` that is not orthogonal to `u`. -/
@[expose] def pivot (B : List (ι → K)) (u : ι → K) : ι → K := (B.find? fun p => u ⬝ᵥ p ≠ 0).getD 0

/-- Make all members orthogonal to `u` by subtracting multiples of the pivot, and drop the zero. -/
@[expose] def eliminate (B : List (ι → K)) (u : ι → K) : List (ι → K) :=
  (B.map fun b => b - (u ⬝ᵥ b * (u ⬝ᵥ pivot B u)⁻¹) • pivot B u).filter (· ≠ 0)

private theorem pivot_cases (B : List (ι → K)) (u : ι → K) : pivot B u = 0 ∧ (∀ b ∈ B, u ⬝ᵥ b = 0) ∨
    u ⬝ᵥ pivot B u ≠ 0 ∧ ∃ s t, B = s ++ pivot B u :: t ∧ ∀ b ∈ s, u ⬝ᵥ b = 0 := by
  rw [pivot]
  cases h : B.find? fun p => u ⬝ᵥ p ≠ 0 with
  | none => exact .inl ⟨rfl, by simpa using h⟩
  | some p => exact .inr (by simpa using List.find?_eq_some_iff_append.1 h)

private theorem span_eliminate : span K {b | b ∈ eliminate B u} = span K {b | b ∈ B} ⊓ (K ∙ u).perp := by
  have hp := pivot_cases B u
  rw [eliminate]
  generalize pivot B u = p at *
  let f : (ι → K) →ₗ[K] ι → K := .id - (dotProductBilin K K u).smulRight ((u ⬝ᵥ p)⁻¹ • p)
  have hf (b) : f b = b - (u ⬝ᵥ b * (u ⬝ᵥ p)⁻¹) • p := by simp [f, mul_smul]
  refine le_antisymm (span_le.2 fun _ h => ?_) fun z ⟨h, hz⟩ => ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1
    refine ⟨sub_mem (subset_span hb) (smul_mem _ _ ?_), mem_perp_span.2 (Set.forall_mem_singleton.2 ?_)⟩
    · obtain ⟨rfl, -⟩ | ⟨-, s, t, rfl, -⟩ := hp
      exacts [zero_mem _, subset_span (by simp)]
    · obtain ⟨-, hp⟩ | ⟨hp, -⟩ := hp
      · simp [hp b hb]
      · simp [hp]
  · rw [show z = f z by simp [hf, mem_perp_span.1 hz u rfl], ← mem_comap]
    refine span_le.2 (fun b hb => ?_) h
    by_cases h0 : f b = 0
    · simp [h0]
    · exact subset_span (List.mem_filter.2 ⟨List.mem_map.2 ⟨b, hb, (hf b).symm⟩, by simpa⟩)

theorem span_foldl_eliminate :
    span K {b | b ∈ o.foldl eliminate B} = span K {b | b ∈ B} ⊓ (span K {u | u ∈ o}).perp := by
  induction o generalizing B with
  | nil => exact (inf_eq_left.2 fun _ _ => mem_perp_span.2 (by simp)).symm
  | cons u o ih =>
    rw [List.foldl_cons, ih, span_eliminate, List.setOfPred_mem_cons, span_insert, inf_assoc]
    exact congrArg _ (orthogonalBilin_sup ..).symm

/-! ## Echelon forms -/

section
variable [LinearOrder ι]

/-- Reduced echelon form with decreasing pivots, in terms of the list. -/
private def Reduced (B : List (ι → K)) : Prop :=
  (∀ b ∈ B, ∃ i, LeadsAt b i ∧ b i = 1) ∧
    B.Pairwise fun b b' => ∀ i i', LeadsAt b i → LeadsAt b' i' → i' < i ∧ b' i = 0

private theorem Reduced.eliminate (h : Reduced B) (u : ι → K) : Reduced (eliminate B u) := by
  have hp := pivot_cases B u
  rw [Echelon.eliminate]
  generalize pivot B u = p at *
  have survives b (hb : b ∈ B) (ne : b - (u ⬝ᵥ b * (u ⬝ᵥ p)⁻¹) • p ≠ 0) i (hi : LeadsAt b i) :
      p i = 0 ∧ LeadsAt (b - (u ⬝ᵥ b * (u ⬝ᵥ p)⁻¹) • p) i := by
    obtain ⟨rfl, -⟩ | ⟨hq, s, t, rfl, hs⟩ := hp
    · simpa using hi
    obtain ⟨k, hk, -⟩ := h.1 p (by simp)
    obtain ⟨-, later, earlier⟩ := List.pairwise_append.1 h.2
    obtain hb | rfl | hb : b ∈ s ∨ b = p ∨ b ∈ t := by simpa using hb
    · exact ⟨(earlier b hb p (by simp) i k hi hk).2, by simpa [hs b hb] using hi⟩
    · simp [hq] at ne
    · have lt := ((List.pairwise_cons.1 later).1 b hb k i hk hi).1
      exact ⟨hk.1 i lt, fun j hj => by simp [hk.1 j (hj.trans lt), hi.1 j hj], by simpa [hk.1 i lt] using hi.2⟩
  refine ⟨?_, List.pairwise_filter.2 (List.pairwise_map.2
    (h.2.imp_of_mem fun {b b'} hb hb' R ne ne' i i' hi hi' => ?_))⟩
  · simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨⟨b, hb, rfl⟩, ne⟩
    exact (h.1 b hb).imp fun i hi => (survives b hb ne i hi.1).elim fun zero leads => ⟨leads, by simp [zero, hi.2]⟩
  obtain ⟨k, hk, -⟩ := h.1 b hb
  obtain ⟨k', hk', -⟩ := h.1 b' hb'
  obtain ⟨pivot_zero, leads⟩ := survives b hb (by simpa using ne) k hk
  obtain rfl := leads.unique hi
  obtain rfl := (survives b' hb' (by simpa using ne') k' hk').2.unique hi'
  simpa [pivot_zero] using R _ _ hk hk'

omit [DecidableEq K] [Fintype ι] in
private theorem Reduced.isReducedList (h : Reduced B) : IsReducedList B.reverse := by
  choose c hc one using fun k => h.1 _ (List.mem_reverse.1 (List.get_mem B.reverse k))
  have ordered {k k'} (lt : k < k') := (List.pairwise_reverse.2 h.2).rel_get_of_lt lt _ _ (hc k') (hc k)
  have lead {k j} (hj : (of B.reverse.get).IsLeadingEntry k j) : j = c k := hj.unique (hc k)
  exact ⟨⟨fun k k' lt j hj => (hc k').1 j ((not_lt.1 fun l => (hc k).2 (hj _ l)).trans_lt (ordered lt).1),
    fun k j hj => lead hj ▸ one k, fun k k' j lt hj => lead hj ▸ (ordered lt).2⟩,
    fun mem => (h.1 0 (List.mem_reverse.1 mem)).elim fun _ hi => hi.1.2 rfl⟩

omit [DecidableEq K] [Fintype ι] in
private theorem reduced_units {l : List ι} (hl : l.Pairwise (· > ·)) : Reduced (l.map (Pi.single · (1 : K))) := by
  have leads (i : ι) : LeadsAt (Pi.single i (1 : K)) i := ⟨fun j hj => by simp [hj.ne], by simp⟩
  refine ⟨by simpa using fun i _ => ⟨i, leads i, by simp⟩, List.pairwise_map.2 (hl.imp fun {i j} lt k k' hk hk' => ?_)⟩
  obtain rfl := (leads i).unique hk
  obtain rfl := (leads j).unique hk'
  exact ⟨lt, by simp [lt.ne']⟩

end

/-! ## The complement of a list and the kernel of a matrix -/

variable {D m : ℕ} {o : List (Fin D → K)} {z : Fin D → K}

/-- The basis in reduced row echelon form of the space of the vectors orthogonal to all members of `o`: the
elimination starts from the unit vectors in decreasing order. -/
@[expose] def orthList (D : ℕ) (o : List (Fin D → K)) : List (Fin D → K) :=
  (o.foldl eliminate ((List.finRange D).reverse.map (Pi.single · 1))).reverse

theorem isReducedList_orthList (o : List (Fin D → K)) : IsReducedList (orthList D o) :=
  Reduced.isReducedList (List.foldlRecOn o _ (reduced_units (List.pairwise_reverse.2 (List.pairwise_lt_finRange D)))
    fun _ h u _ => h.eliminate u)

theorem span_orthList : span K {b | b ∈ orthList D o} = (span K {u | u ∈ o}).perp := by
  rw [orthList, List.setOfPred_mem_reverse, span_foldl_eliminate, inf_eq_right.2 (le_top.trans_eq ?_)]
  rw [← (Pi.basisFun K (Fin D)).span_eq]
  simp [Set.range]

/-- The test for membership in a span. -/
theorem mem_span_iff_orthList : z ∈ span K {u | u ∈ o} ↔ ∀ b ∈ orthList D o, b ⬝ᵥ z = 0 := by
  rw [← perp_perp (span K _), ← span_orthList]
  exact mem_perp_span

theorem span_orthList_ofFn (A : Matrix (Fin m) (Fin D) K) :
    span K {b | b ∈ orthList D (List.ofFn A)} = LinearMap.ker A.mulVecLin :=
  span_orthList.trans ((congrArg (span K · |>.perp) (List.setOfPred_mem_ofFn A.row)).trans (perp_span_row A))

theorem length_orthList_add_rank (A : Matrix (Fin m) (Fin D) K) :
    (orthList D (List.ofFn A)).length + A.rank = D := by
  rw [← (isReducedList_orthList _).finrank_span, span_orthList_ofFn, A.finrank_ker_add_rank, Fintype.card_fin]

/-- The rows are a basis of the kernel of `A` if `h` is its dimension. -/
@[expose] def kerRows (h : ℕ) (A : Matrix (Fin m) (Fin D) K) : Matrix (Fin h) (Fin D) K :=
  of (padRows h (orthList D (List.ofFn A)))

theorem kerRows_spec {h : ℕ} {A : Matrix (Fin m) (Fin D) K} (e : h + A.rank = D) :
    LinearIndependent K (kerRows h A).row ∧ span K (Set.range (kerRows h A).row) = LinearMap.ker A.mulVecLin := by
  obtain rfl : h = (orthList D (List.ofFn A)).length := by have := length_orthList_add_rank A; omega
  rw [show (kerRows _ A).row = _ from padRows_length _, Set.range_list_get]
  exact ⟨(isReducedList_orthList _).linearIndependent, span_orthList_ofFn A⟩

/-- A nonzero solution of `A z = 0`, if there is one. -/
@[expose] def kerVec (A : Matrix (Fin m) (Fin D) K) : Fin D → K := (orthList D (List.ofFn A)).headD 0

theorem kerVec_spec {A : Matrix (Fin m) (Fin D) K} (h : A.rank < D) : kerVec A ≠ 0 ∧ A *ᵥ kerVec A = 0 := by
  have mem : kerVec A ∈ orthList D (List.ofFn A) := by
    have len := length_orthList_add_rank A
    rw [kerVec]
    cases e : orthList D (List.ofFn A) with
    | nil => simp [e] at len; omega
    | cons => simp
  exact ⟨ne_of_mem_of_not_mem mem (isReducedList_orthList _).zero_notMem, (span_orthList_ofFn A).le (subset_span mem)⟩

end QL.Echelon

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Order
public import QL.Algo.Field.Order.Atoms
import QL.Algebra.Ring.Integers
import QL.NumberField.Order.Embeddings
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Topology.Algebra.Semigroup

/-! # The minimal and the maximal prime ideals of an order (LS19, Theorem 16.1 and Algorithm 16.3, step (i))

LS19 cites both tasks from other papers. The minimal prime ideals are the annihilators of the atoms; the maximal ideals
above `p` belong to the primitive idempotents of `A / p A`. -/

public section

namespace QL.LS

open Module

/-- The characteristic of `A / 𝔭`. -/
@[expose] noncomputable def residueChar {A : Type} [CommRing A] (𝔭 : Ideal A) : ℕ := ringChar (A ⧸ 𝔭)

/-- The rank `d_𝔯` of `A / 𝔯`. -/
@[expose] noncomputable def quotRank {A : Type} [CommRing A] (𝔯 : Ideal A) : ℕ := finrank ℤ (A ⧸ 𝔯)

section Math

variable {A : Type} [CommRing A] {p : ℕ} {e : A} {𝔭 : Ideal A}

theorem residueChar_eq (h : 𝔭.IsMaximal) (hp : p.Prime) (mem : (p : A) ∈ 𝔭) : residueChar 𝔭 = p := by
  have := Ideal.Quotient.nontrivial_iff.2 h.ne_top
  have := charP_quotient hp mem
  exact ringChar.eq _ p

private theorem exists_pow_idempotent {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ m, 0 < m ∧ x ^ m * x ^ m = x ^ m := by
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  obtain ⟨_, ⟨m, pos, rfl⟩, idem⟩ := exists_idempotent_in_compact_subsemigroup (fun _ => continuous_of_discreteTopology)
    {y | ∃ m, 0 < m ∧ x ^ m = y} ⟨_, 1, one_pos, rfl⟩ (Set.toFinite _).isCompact
    (by rintro _ ⟨i, pos, rfl⟩ _ ⟨j, -, rfl⟩; exact ⟨i + j, by omega, pow_add ..⟩)
  exact ⟨m, pos, idem⟩

/-- For a primitive idempotent `e` modulo `p`, the ring `A / (p, 1 - e)` is local. -/
private theorem isMaximal_radical [Module.Finite ℤ A] (hp : p.Prime)
    (he : IsPrimIdem (Ideal.Quotient.mk (.span {(p : A)}) e)) : (Ideal.span {(p : A), 1 - e}).radical.IsMaximal := by
  set J := Ideal.span {(p : A), 1 - e}
  have mem {x y : A} (h : (p : A) ∣ x - (1 - e) * y) : x ∈ J := by
    obtain ⟨c, hc⟩ := h
    exact Ideal.mem_span_pair.2 ⟨c, y, by linear_combination -hc⟩
  refine Ideal.isMaximal_iff.2 ⟨fun one_mem => he.ne_zero (mk_eq_zero.2 ?_), fun I x le notMem mem_I => ?_⟩
  · obtain ⟨a, c, eq⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1
      (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 one_mem)))
    obtain ⟨d, hd⟩ : (p : A) ∣ e * e - e := mk_eq.1 he.idem
    exact ⟨a * e - c * d, by linear_combination -e * eq - c * hd⟩
  have := finite_quotient_of_natCast_mem hp.pos (Ideal.mem_span_singleton_self (p : A))
  obtain ⟨m, pos, idem⟩ := exists_pow_idempotent (Ideal.Quotient.mk (Ideal.span {(p : A)}) x)
  rw [← map_pow] at idem
  rcases (he.prim _ idem).imp mk_eq_zero.1 mk_eq.1 with killed | fixed
  · exact absurd ⟨m, mem (y := x ^ m) (by convert killed using 1; ring)⟩ notMem
  · have one_sub : 1 - x ^ m ∈ J := mem (y := 1 - x ^ m) (by convert fixed.neg_right using 1; ring)
    simpa using I.add_mem (le (Ideal.le_radical one_sub)) (I.pow_mem_of_mem mem_I m pos)

/-- The radical of an ideal above `p` is the kernel of a power of the Frobenius map. -/
theorem mem_radical_iff_pow {n : ℕ} (b : Basis (Fin n) ℤ A) (hp : p.Prime) {J : Ideal A} (hJ : (p : A) ∈ J) {x : A} :
    x ∈ J.radical ↔ x ^ p ^ n ∈ J := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨_, h⟩⟩
  have := Fact.mk hp
  set φ := Ideal.Quotient.mk J
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow] at hk ⊢
  nontriviality A ⧸ J
  have := charP_quotient hp hJ
  let := ZMod.algebra (A ⧸ J) p
  have top : Submodule.span (ZMod p) (Set.range fun i => φ (b i)) = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← b.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have : Module.Finite (ZMod p) (A ⧸ J) := ⟨top ▸ Submodule.fg_span (Set.finite_range _)⟩
  have rank_le : finrank (ZMod p) (A ⧸ J) ≤ n := by simpa using finrank_le_of_span_eq_top top
  have nil := Module.End.ker_pow_le_ker_pow_finrank (Algebra.lmul (ZMod p) _ (φ x)) k
    (show 1 ∈ _ by rw [← map_pow, hk]; simp)
  rw [← map_pow] at nil
  exact pow_eq_zero_of_le (rank_le.trans (Nat.lt_pow_self hp.one_lt).le) (by simpa using nil)

/-- The maximal ideals above `p` belong to the primitive idempotents modulo `p`. -/
theorem exists_idem_iff [IsReduced A] [Nontrivial A] {n : ℕ} (b : Basis (Fin n) ℤ A) (hp : p.Prime) :
    (∃ e ∈ idems (tab b) p, (Ideal.span {(p : A), 1 - el b e}).radical = 𝔭) ↔ 𝔭.IsMaximal ∧ (p : A) ∈ 𝔭 := by
  have := Module.Finite.of_basis b
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨isMaximal_radical hp (isPrimIdem_idems hp he), Ideal.le_radical (Ideal.subset_span (by simp))⟩
  rintro ⟨maximal, mem⟩
  have of_dvd {x : A} (h : (p : A) ∣ x) : x ∈ 𝔭 := Ideal.mem_of_dvd _ h mem
  obtain ⟨e, he, notMem⟩ : ∃ e ∈ idems (tab b) p, el b e ∉ 𝔭 := by
    by_contra! all
    have sum_mem : ((idems (tab b) p).map (el b)).sum ∈ 𝔭 :=
      list_sum_mem (List.forall_mem_map.2 all)
    exact maximal.ne_top
      ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔭.sub_mem sum_mem (of_dvd (sum_idems (b := b) hp))))
  have prim := isPrimIdem_idems hp he
  have one_sub : 1 - el b e ∈ 𝔭 :=
    (maximal.isPrime.mem_or_mem (of_dvd (by convert (mk_eq.1 prim.idem).neg_right using 1; ring))).resolve_left notMem
  refine ⟨e, he, (isMaximal_radical hp prim).eq_of_le maximal.ne_top (maximal.isPrime.radical_le_iff.2 ?_)⟩
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨mem, one_sub⟩

end Math

variable (K : Type) [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The prime ideals of `A / p A`, as ideals of `A` (the task of LS19, Theorem 16.1). -/
@[expose] noncomputable def maximalOfIdems (p : ℕ) : List (Ideal (order K)) :=
  if rank K = 0 then [] else
    ((idems (tab (basisZ K)) p).map fun e => (Ideal.span {(p : order K), 1 - el (basisZ K) e}).radical).dedup

/-- The minimal prime ideals of `A` (the task of LS19, Algorithm 16.3, step (i)). -/
@[expose] noncomputable def minSpecOfAtoms : List (Ideal (order K)) :=
  (atoms (tab (basisZ K))).map fun η => Ideal.torsionOf (order K) (order K) (el (basisZ K) η)

variable {K} {p : ℕ} {𝔭 𝔯 : Ideal (order K)}

instance [Nontrivial K] : Nontrivial (order K) := Subring.instNontrivialSubtypeMem _

theorem rank_pos [Nontrivial K] : 0 < rank K := Fin.pos_iff_nonempty.2 (basisZ K).index_nonempty

theorem finrank_order : finrank ℤ (order K) = rank K := by simpa using finrank_eq_card_basis (basisZ K)

theorem nodup_maximalOfIdems : (maximalOfIdems K p).Nodup := by
  unfold maximalOfIdems
  split_ifs
  exacts [List.nodup_nil, List.nodup_dedup _]

/-- LS19, Theorem 16.1. -/
theorem mem_maximalOfIdems (hp : p.Prime) :
    𝔭 ∈ maximalOfIdems K p ↔ 𝔭.IsMaximal ∧ (p : order K) ∈ 𝔭 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have zero : rank K = 0 := finrank_order.symm.trans finrank_zero_of_subsingleton
    simpa [maximalOfIdems, zero] using fun maximal => absurd (Subsingleton.elim ..) maximal.ne_top
  simp only [maximalOfIdems, rank_pos.ne', ite_false, List.mem_dedup, List.mem_map]
  exact exists_idem_iff _ hp

theorem mem_minSpecOfAtoms : 𝔯 ∈ minSpecOfAtoms K ↔ 𝔯 ∈ minimalPrimes (order K) := by
  obtain ⟨s, hs, -, minimal⟩ := exists_atoms (basisZ K)
  simp only [minSpecOfAtoms, List.mem_map, mem_atoms, minimal, hs, (el (basisZ K)).surjective.exists]

/-- `A / 𝔯` is an order. -/
theorem free_quotient (h : 𝔯 ∈ minimalPrimes (order K)) : Module.Free ℤ (order K ⧸ 𝔯) := by
  have := h.1.1
  have : CharZero (order K ⧸ 𝔯) := charZero_of_inj_zero fun m zero => by
    by_contra ne
    rw [← map_natCast (Ideal.Quotient.mk 𝔯), Ideal.Quotient.eq_zero_iff_mem] at zero
    exact intCast_notMem (basisZ K) (N := m) (mod_cast ne) h (mod_cast zero)
  infer_instance

theorem quotRank_pos (h : 𝔯 ∈ minimalPrimes (order K)) : 0 < quotRank 𝔯 := by
  have := h.1.1
  have := free_quotient h
  exact finrank_pos

theorem quotRank_add (𝔯 : Ideal (order K)) : quotRank 𝔯 + finrank ℤ (𝔯.restrictScalars ℤ) = rank K := by
  rw [← finrank_order, ← (𝔯.restrictScalars ℤ).finrank_quotient_add_finrank,
    (Submodule.Quotient.restrictScalarsEquiv ℤ 𝔯).finrank_eq]
  rfl

theorem quotRank_le (𝔯 : Ideal (order K)) : quotRank 𝔯 ≤ rank K := quotRank_add 𝔯 ▸ Nat.le_add_right ..

end QL.LS

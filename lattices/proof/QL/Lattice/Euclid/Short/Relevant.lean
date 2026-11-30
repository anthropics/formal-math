/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Group.Coset
public import QL.Lattice.Euclid.Basic
import QL.Comb.Sequence
import Mathlib.LinearAlgebra.FreeModule.ModN

/-! # Shortest vectors of cosets and Voronoi-relevant vectors

`L` is a subgroup of an abelian group `A` and `q` a squared norm on `A`. The vocabulary of [MV13, Sections 2, 3]. -/

public section

namespace QL.Voronoi

open Pointwise

variable {A A' K K' : Type*} [AddCommGroup A] [AddCommGroup A'] {L : Submodule ℤ A} {t t' u v w x y : A}

section Order

variable [LinearOrder K] [LinearOrder K'] {q : A → K} {q' : A' → K'}

/-- `u` is a shortest vector of the coset `t + L`. -/
structure ShortestIn (q : A → K) (L : Submodule ℤ A) (t u : A) : Prop where
  modEq : u ≡ t [SMOD L]
  le : ∀ w, w ≡ t [SMOD L] → q u ≤ q w

theorem ShortestIn.congr (h : ShortestIn q L t u) (e : t ≡ t' [SMOD L]) : ShortestIn q L t' u :=
  ⟨h.modEq.trans e, fun w hw => h.le w (hw.trans e.symm)⟩

theorem ShortestIn.self (h : ShortestIn q L t u) : ShortestIn q L u u := h.congr h.modEq.symm

theorem ShortestIn.of_le (h : ShortestIn q L t u) (hw : w ≡ t [SMOD L]) (le : q w ≤ q u) : ShortestIn q L t w :=
  ⟨hw, fun y hy => le.trans (h.le y hy)⟩

theorem ShortestIn.le_add (h : ShortestIn q L t u) (hy : y ∈ L) : q u ≤ q (u + y) :=
  h.le _ ((add_modEq u hy).trans h.modEq)

theorem shortestIn_two_iff : ShortestIn q ((2 : ℤ) • L) u u ↔ ∀ y ∈ L, q u ≤ q (u + 2 • y) := by
  refine ⟨fun h y hy => h.le _ (modEq_two_iff.2 ⟨y, hy, rfl⟩), fun h => ⟨.rfl, fun w hw => ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := modEq_two_iff.1 hw
  exact h y hy

theorem ShortestIn.smul (h : ShortestIn q L t u) (c : ℤ) : ShortestIn q (c • L) u u :=
  ⟨.rfl, fun w hw => h.self.le w (modEq_of_smul hw)⟩

/-- `v ∈ L` is nonzero, and `±v` are the only vectors of least norm in `v + 2L`. -/
structure IsRel (q : A → K) (L : Submodule ℤ A) (v : A) : Prop where
  mem : v ∈ L
  ne : v ≠ 0
  only : ∀ y ∈ L, q (v + 2 • y) ≤ q v → v + 2 • y = v ∨ v + 2 • y = -v

theorem IsRel.eq_or_eq_neg (hv : IsRel q L v) (hw : w ≡ v [SMOD (2 : ℤ) • L]) (le : q w ≤ q v) : w = v ∨ w = -v := by
  obtain ⟨y, hy, rfl⟩ := modEq_two_iff.1 hw
  exact hv.only y hy le

/-- The shortest vectors of the class of a relevant vector `v` are `±v`. -/
theorem IsRel.eq_or_eq_neg_of_shortestIn (hv : IsRel q L v) (hu : ShortestIn q ((2 : ℤ) • L) v u) : u = v ∨ u = -v :=
  hv.eq_or_eq_neg hu.modEq (hu.le v .rfl)

/-- The definition uses only the group `L` and the order of the norms. -/
theorem isRel_map_iff {f : A →ₗ[ℤ] A'} (inj : Set.InjOn f L)
    (le_iff : ∀ x ∈ L, ∀ y ∈ L, q' (f x) ≤ q' (f y) ↔ q x ≤ q y) (hx : x ∈ L) :
    IsRel q' (L.map f) (f x) ↔ IsRel q L x := by
  have ne : f x ≠ 0 ↔ x ≠ 0 := map_zero f ▸ inj.ne_iff hx L.zero_mem
  have only (y) (hy : y ∈ L) : (q' (f x + 2 • f y) ≤ q' (f x) → f x + 2 • f y = f x ∨ f x + 2 • f y = -f x) ↔
      (q (x + 2 • y) ≤ q x → x + 2 • y = x ∨ x + 2 • y = -x) := by
    have mem : x + 2 • y ∈ L := L.add_mem hx (nsmul_mem hy 2)
    rw [← map_nsmul, ← map_add, ← map_neg, le_iff _ mem _ hx, inj.eq_iff mem hx, inj.eq_iff mem (L.neg_mem hx)]
  refine ⟨fun h => ⟨hx, ne.1 h.ne, fun y hy => (only y hy).1 (h.only _ ⟨y, hy, rfl⟩)⟩,
    fun h => ⟨⟨x, hx, rfl⟩, ne.2 h.ne, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (only y hy).2 (h.only y hy)

private theorem image_isRel : Subtype.val '' {v : L | IsRel q L v} = {v | IsRel q L v} :=
  Set.ext fun v => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨v, h.mem⟩, h, rfl⟩⟩

end Order

/-! ## Squared norms -/

variable [Field K] {q : A → K}

/-- `q` satisfies the parallelogram law. -/
class Parallelogram (q : A → K) : Prop where
  law (x y : A) : q (x + y) + q (x - y) = 2 * q x + 2 * q y

variable [LinearOrder K]

/-- `q` is positive definite, and its values on `L` admit induction. -/
structure Discrete (q : A → K) (L : Submodule ℤ A) : Prop where
  pos : ∀ x ≠ 0, 0 < q x
  wellFounded : (L : Set A).WellFoundedOn fun x y => q x < q y

theorem Discrete.of_finite (pos : ∀ x ≠ 0, 0 < q x) (finite : ∀ r, {x ∈ L | q x ≤ r}.Finite) : Discrete q L := by
  refine ⟨pos, WellFounded.wellFounded_iff_has_min.2 fun s ⟨x, hx⟩ => ?_⟩
  obtain ⟨w, hw, least⟩ := Set.exists_min_of_finite_le (fun w : L => q w) hx
    (((finite (q x)).preimage Subtype.val_injective.injOn).subset fun w h => ⟨w.2, h.2⟩)
  exact ⟨w, hw, fun y hy lt => not_le_of_gt lt (least y hy)⟩

/-- A nonempty set of lattice vectors has a member of least norm. -/
theorem Discrete.exists_min (h : Discrete q L) {p : A → Prop} (hx : x ∈ L) (px : p x) :
    ∃ w ∈ L, p w ∧ ∀ y ∈ L, p y → q w ≤ q y :=
  have ⟨w, hw, min⟩ := WellFounded.has_min h.wellFounded {w | p w} ⟨⟨x, hx⟩, px⟩
  ⟨w, w.2, hw, fun y hy py => not_lt.1 (min ⟨y, hy⟩ py)⟩

variable [IsStrictOrderedRing K] [Parallelogram q]

theorem Parallelogram.zero : q 0 = 0 := by
  have := law (q := q) 0 0
  rw [add_zero, sub_zero] at this
  linarith

theorem Parallelogram.neg (x : A) : q (-x) = q x := by
  have := law (q := q) 0 x
  rw [zero_add, zero_sub, zero (q := q)] at this
  linarith

theorem IsRel.neg (hv : IsRel q L v) : IsRel q L (-v) := by
  refine ⟨L.neg_mem hv.mem, neg_ne_zero.2 hv.ne, fun y hy le => ?_⟩
  have same_class : -v + 2 • y ≡ v [SMOD (2 : ℤ) • L] := modEq_two_iff.2 ⟨y - v, L.sub_mem hy hv.mem, by module⟩
  rw [neg_neg]
  exact (hv.eq_or_eq_neg same_class (le.trans_eq (Parallelogram.neg v))).symm

theorem IsRel.shortestIn (hv : IsRel q L v) : ShortestIn q ((2 : ℤ) • L) v v := by
  refine ⟨.rfl, fun w hw => (le_total _ _).elim id fun le => ?_⟩
  rcases hv.eq_or_eq_neg hw le with rfl | rfl <;> simp [Parallelogram.neg]

theorem IsRel.le (hv : IsRel q L v) (hy : y ∈ L) : q v ≤ q (v + 2 • y) := shortestIn_two_iff.1 hv.shortestIn y hy

/-- A class modulo `2L` contains at most one pair `±v` of relevant vectors. -/
private theorem subset_pair {v : L} (hv : IsRel q L v) :
    {w : L | IsRel q L w} ∩ ModN.mkQ 2 ⁻¹' {ModN.mkQ 2 v} ⊆ {v, -v} := fun w ⟨hw, same⟩ => by
  obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).1 same
  have modEq : (w : A) ≡ v [SMOD (2 : ℤ) • L] :=
    modEq_smul_iff.2 ⟨y, y.2, sub_eq_iff_eq_add'.1 (congrArg Subtype.val hy).symm⟩
  exact (hv.eq_or_eq_neg_of_shortestIn (hw.shortestIn.congr modEq)).imp Subtype.ext Subtype.ext

theorem finite_isRel [Module.Free ℤ L] [Module.Finite ℤ L] : {v | IsRel q L v}.Finite := by
  refine image_isRel (q := q) ▸ (Set.Finite.of_finite_fibers (ModN.mkQ 2) (Set.toFinite _) ?_).image _
  rintro _ ⟨v, hv, rfl⟩
  exact (Set.toFinite _).subset (subset_pair hv)

variable (h : Discrete q L)
include h

/-- The class of zero contains no relevant vector. -/
theorem IsRel.ne_two_smul (hv : IsRel q L v) (hy : y ∈ L) : v ≠ 2 • y := fun e => by
  have short := hv.le (L.neg_mem hy)
  rw [smul_neg, ← e, add_neg_cancel, Parallelogram.zero (q := q)] at short
  exact short.not_gt (h.pos v hv.ne)

/-- There are fewer than `2^(r + 1)` relevant vectors, `r` the rank. -/
theorem ncard_isRel_lt [Module.Free ℤ L] [Module.Finite ℤ L] :
    {v | IsRel q L v}.ncard < 2 ^ (Module.finrank ℤ L + 1) := by
  classical
  have := Fintype.ofFinite (ModN L 2)
  have finite : {v : L | IsRel q L v}.Finite := (finite_isRel (q := q)).preimage Subtype.val_injective.injOn
  have count := Finset.card_le_mul_card_image_of_maps_to (f := ModN.mkQ 2) (s := finite.toFinset)
    (t := Finset.univ.erase (0 : ModN L 2)) (fun v hv => ?_) 2 fun c _ => ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq] at count
    have : 0 < 2 ^ Module.finrank ℤ L := by positivity
    rw [← image_isRel, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card _ finite,
      pow_succ]
    omega
  · refine Finset.mem_erase.2 ⟨fun zero => ?_, Finset.mem_univ _⟩
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 zero
    exact (finite.mem_toFinset.1 hv).ne_two_smul h y.2 (by simpa [two_smul] using (congrArg Subtype.val hy).symm)
  · rcases ({v ∈ finite.toFinset | ModN.mkQ 2 v = c}).eq_empty_or_nonempty with empty | ⟨v, hv⟩
    · simp [empty]
    · refine (Finset.card_le_card (t := {v, -v}) fun w hw => ?_).trans Finset.card_le_two
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hv hw
      simpa using subset_pair hv.1 ⟨hw.1, hw.2.trans hv.2.symm⟩

/-- Half of a relevant vector `v` is closer to `0` than to every lattice vector but `0` and `v`. -/
theorem IsRel.lt_sub (hv : IsRel q L v) (hw : w ∈ L) (ne_zero : w ≠ 0) (ne : w ≠ v) : q v < q (v - 2 • w) := by
  have cancel {x : A} (e : x + x = 0) : x = 0 := by_contra fun ne => by
    have law := Parallelogram.law (q := q) x x
    rw [e, sub_self, Parallelogram.zero (q := q)] at law
    linarith [h.pos x ne]
  by_contra! le
  rcases hv.only (-w) (L.neg_mem hw) (by rwa [smul_neg, ← sub_eq_add_neg]) with e | e
  · exact ne_zero (cancel (by linear_combination (norm := module) -e))
  · exact ne (sub_eq_zero.1 (cancel (by linear_combination (norm := module) -e)))

omit h in
/-- The halves of the sum and difference of `v` and `v + 2y ≠ ±v`. -/
theorem halves (hv : v ∈ L) (hy : y ∈ L) (ne : v + 2 • y ≠ v) (ne_neg : v + 2 • y ≠ -v) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ 0 ∧ b ≠ 0 ∧ v = a + b ∧ q a + q b = (q v + q (v + 2 • y)) / 2 := by
  refine ⟨v + y, L.add_mem hv hy, -y, L.neg_mem hy, fun e => ne_neg ?_, fun e => ne ?_, by simp, ?_⟩
  · linear_combination (norm := module) 2 • e
  · simp [neg_eq_zero.1 e]
  · have law := Parallelogram.law (q := q) (v + y) (-y)
    rw [add_neg_cancel_right, sub_neg_eq_add, add_assoc, ← two_nsmul] at law
    linarith

omit h in
/-- A vector that is neither zero nor relevant is the sum of two nonzero vectors whose norms add up to at most its norm.
-/
theorem exists_split (hv : v ∈ L) (ne_zero : v ≠ 0) (not_rel : ¬IsRel q L v) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ 0 ∧ b ≠ 0 ∧ v = a + b ∧ q a + q b ≤ q v := by
  obtain ⟨y, hy, le, ne, ne_neg⟩ : ∃ y ∈ L, q (v + 2 • y) ≤ q v ∧ v + 2 • y ≠ v ∧ v + 2 • y ≠ -v := by
    by_contra! only
    exact not_rel ⟨hv, ne_zero, fun y hy le => or_iff_not_imp_left.2 (only y hy le)⟩
  obtain ⟨a, ha, b, hb, a_ne, b_ne, sum_eq, norms⟩ := halves (q := q) hv hy ne ne_neg
  exact ⟨a, ha, b, hb, a_ne, b_ne, sum_eq, by linarith⟩

/-- Induction on the norm along such sums. -/
theorem rel_induction {p : A → Prop} (rel : ∀ v, IsRel q L v → p v)
    (add : ∀ a b, a ≠ 0 → b ≠ 0 → q a + q b ≤ q (a + b) → p a → p b → p (a + b)) (hv : v ∈ L) (h0 : v ≠ 0) : p v := by
  refine h.wellFounded.induction (P := fun v => v ≠ 0 → p v) hv (fun w hw shorter w_ne => ?_) h0
  by_cases w_rel : IsRel q L w
  · exact rel w w_rel
  obtain ⟨a, ha, b, hb, a_ne, b_ne, rfl, le⟩ := exists_split hw w_ne w_rel
  refine add a b a_ne b_ne le (shorter a ha ?_ a_ne) (shorter b hb ?_ b_ne)
  · linarith [h.pos b b_ne]
  · linarith [h.pos a a_ne]

/-- Shortest vectors are relevant. -/
theorem isRel_of_shortest (hv : v ∈ L) (ne : v ≠ 0) (least : ∀ y ∈ L, y ≠ 0 → q v ≤ q y) : IsRel q L v := by
  refine ⟨hv, ne, fun y hy le => by_contra fun neither => ?_⟩
  obtain ⟨a, ha, b, hb, a_ne, b_ne, -, norms⟩ := halves (q := q) hv hy (not_or.1 neither).1 (not_or.1 neither).2
  have three : 3 * q v ≤ q (v + 2 • y) := by linarith [least a ha a_ne, least b hb b_ne]
  linarith [h.pos v ne]

end QL.Voronoi

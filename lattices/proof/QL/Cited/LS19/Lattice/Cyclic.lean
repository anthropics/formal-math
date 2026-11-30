/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algebra.Ring.Index
import QL.Cited.LS19.Lattice.IdealsPoly
public import QL.Cited.LS19.Lattice.Vigilant
import Mathlib.GroupTheory.FiniteAbelian.Basic
public import QL.Algo.Field.Order.Products
public import QL.Cited.LS19.Order.Modules
import QL.NumberField.Order.Embeddings
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Positive.Relative

/-! # Generators of `X / 𝔞 X` (LS19, Section 10)

Proposition 10.5 cites an algorithm that finds a generator of a finite module, if there is one; `findGenerator` is
such an algorithm. -/

public section

namespace QL.LS

open Submodule
open scoped Pointwise

namespace Generates

variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] {𝔞 𝔟 𝔪 : Ideal A} {X : Submodule A V} {e e' : V}

theorem _root_.QL.LS.le_colon_sup (𝔞 : Ideal A) (X Y : Submodule A V) : 𝔞 ≤ (Y ⊔ 𝔞 • X).colon X :=
  fun _ ha => mem_colon.2 fun _ hx => mem_sup_right (smul_mem_smul ha hx)

theorem exists_sub_mem (h : Generates 𝔞 X e) {x : V} (hx : x ∈ X) : ∃ a : A, x - a • e ∈ 𝔞 • X := by
  obtain ⟨_, hy, z, hz, rfl⟩ := mem_sup.1 (h.le hx)
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hy
  exact ⟨a, by simpa using hz⟩

theorem of_forall (he : e ∈ X) (h : ∀ x ∈ X, ∃ a : A, x - a • e ∈ 𝔞 • X) : Generates 𝔞 X e := by
  refine ⟨he, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h x hx
  exact mem_sup.2 ⟨_, smul_mem _ a (mem_span_singleton_self e), _, ha, add_sub_cancel ..⟩

theorem mono (h : Generates 𝔞 X e) (le : 𝔞 ≤ 𝔟) : Generates 𝔟 X e :=
  ⟨h.mem, h.le.trans (sup_le_sup_left (smul_mono_left le) _)⟩

theorem of_sub_mem (h : Generates 𝔞 X e) (he : e' - e ∈ 𝔞 • X) : Generates 𝔞 X e' := by
  refine of_forall (by simpa using X.add_mem (smul_le_right he) h.mem) fun x hx => ?_
  obtain ⟨a, ha⟩ := h.exists_sub_mem hx
  refine ⟨a, ?_⟩
  have := sub_mem ha (smul_mem _ a he)
  rwa [smul_sub, sub_sub, add_sub_cancel] at this

/-- A generator modulo `𝔞` is a generator modulo the powers of `𝔞`. -/
theorem pow_ideal (h : Generates 𝔞 X e) (k : ℕ) : Generates (𝔞 ^ k) X e := by
  refine ⟨h.mem, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    calc X ≤ span A {e} ⊔ 𝔞 • X := h.le
      _ ≤ span A {e} ⊔ 𝔞 • (span A {e} ⊔ 𝔞 ^ k • X) := by gcongr
      _ ≤ span A {e} ⊔ 𝔞 ^ (k + 1) • X := by
        rw [smul_sup, ← sup_assoc, pow_succ', mul_smul]
        exact sup_le_sup_right (sup_le le_rfl smul_le_right) _

/-- Nakayama's lemma (LS19, Proposition 8.1) for `X / A e`. -/
theorem exists_smul_le (h : Generates 𝔞 X e) (fg : X.FG) : ∃ r : A, r - 1 ∈ 𝔞 ∧ r • X ≤ span A {e} :=
  exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl h.le

/-- If `X / 𝔪 X` is cyclic, each of its nonzero elements generates it. -/
theorem of_notMem [𝔪.IsMaximal] (h : Generates 𝔪 X e) (mem : e' ∈ X) (notMem : e' ∉ 𝔪 • X) : Generates 𝔪 X e' := by
  obtain ⟨a, ha⟩ := h.exists_sub_mem mem
  have a_notMem : a ∉ 𝔪 := fun ha' => notMem (by simpa using add_mem ha (smul_mem_smul ha' h.mem))
  obtain ⟨b, c, hc, inverse⟩ := ‹𝔪.IsMaximal›.exists_inv a_notMem
  refine of_forall mem fun x hx => ?_
  obtain ⟨d, hd⟩ := h.exists_sub_mem hx
  have split : x - (d * b) • e' = x - d • e + d • c • e - (d * b) • (e' - a • e) := by
    have : (d * b) • a • e + d • c • e = d • e := by rw [smul_smul, smul_smul, ← add_smul, mul_assoc, ← mul_add,
      inverse, mul_one]
    rw [smul_sub, ← this]
    abel
  exact ⟨d * b, split ▸ sub_mem (add_mem hd (smul_mem _ d (smul_mem_smul hc h.mem))) (smul_mem _ _ ha)⟩

/-- Above `𝔞`, the element `e` generates modulo exactly those maximal ideals that do not contain
`(A e + 𝔞 X : X)`. -/
theorem iff_not_colon_le [𝔪.IsMaximal] (fg : X.FG) (mem : e ∈ X) (le : 𝔞 ≤ 𝔪) :
    Generates 𝔪 X e ↔ ¬(span A {e} ⊔ 𝔞 • X).colon X ≤ 𝔪 := by
  refine ⟨fun h colon_le => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, smul_le⟩ := h.exists_smul_le fg
    have r_mem : r ∈ 𝔪 := colon_le (mem_colon_iff_le.2 (smul_le.trans le_sup_left))
    exact ‹𝔪.IsMaximal›.ne_top (𝔪.eq_top_iff_one.2 (by simpa using sub_mem r_mem hr))
  · obtain ⟨a, ha, a_notMem⟩ := SetLike.not_le_iff_exists.1 h
    obtain ⟨b, c, hc, inverse⟩ := ‹𝔪.IsMaximal›.exists_inv a_notMem
    refine ⟨mem, fun x hx => ?_⟩
    have split : x = b • a • x + c • x := by rw [smul_smul, ← add_smul, inverse, one_smul]
    refine split ▸ add_mem (smul_mem _ b ?_) (mem_sup_right (smul_mem_smul hc hx))
    have widen : span A {e} ⊔ 𝔞 • X ≤ span A {e} ⊔ 𝔪 • X := sup_le_sup_left (smul_mono_left le) _
    exact widen (mem_colon.1 ha x hx)

/-- A generator modulo all maximal ideals above `𝔞` is a generator modulo `𝔞`. -/
theorem of_forall_isMaximal (fg : X.FG) (mem : e ∈ X) (h : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → 𝔞 ≤ 𝔪 → Generates 𝔪 X e) :
    Generates 𝔞 X e := by
  have colon_eq : (span A {e} ⊔ 𝔞 • X).colon X = ⊤ := by
    by_contra ne
    obtain ⟨𝔪, max, le⟩ := Ideal.exists_le_maximal _ ne
    have above : 𝔞 ≤ 𝔪 := (le_colon_sup ..).trans le
    exact (iff_not_colon_le fg mem above).1 (h 𝔪 max above) le
  exact ⟨mem, fun x hx => by simpa using mem_colon.1 (colon_eq.ge (mem_top (x := 1))) x hx⟩

/-- LS19, Lemma 10.8 (i): an integer that is prime to `m` kills `X / A e`. -/
theorem exists_int_smul_le {m : ℕ} (h : Generates (.span {(m : A)}) X e) (fg : (X.restrictScalars ℤ).FG) :
    ∃ r : ℤ, (m : ℤ) ∣ r - 1 ∧ ∀ x ∈ X, r • x ∈ span A {e} := by
  have le : X.restrictScalars ℤ ≤ (span A {e}).restrictScalars ℤ ⊔ Ideal.span {(m : ℤ)} • X.restrictScalars ℤ := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 (h.le hx)
    rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine add_mem (mem_sup_left hy) (mem_sup_right ?_)
    simpa [Nat.cast_smul_eq_nsmul] using smul_mem_smul (Ideal.mem_span_singleton_self (m : ℤ))
      (show w ∈ X.restrictScalars ℤ from hw)
  obtain ⟨r, hr, smul_le⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl le
  exact ⟨r, Ideal.mem_span_singleton.1 hr, fun x hx => smul_le (smul_mem_pointwise_smul x r _ hx)⟩

/-- LS19, Lemma 10.8 (i): `X / A e` is finite. -/
theorem relIndex_ne_zero {m : ℕ} (h : Generates (.span {(m : A)}) X e) (fg : (X.restrictScalars ℤ).FG) (hm : 1 < m) :
    (span A {e}).toAddSubgroup.relIndex X.toAddSubgroup ≠ 0 := by
  obtain ⟨r, dvd, kills⟩ := h.exists_int_smul_le fg
  have r_ne : r ≠ 0 := by
    rintro rfl
    have := Int.le_of_dvd one_pos (by simpa using dvd)
    omega
  have : Module.Finite ℤ (X.restrictScalars ℤ) := .iff_fg.2 fg
  let N : Submodule ℤ (X.restrictScalars ℤ) := ((span A {e}).restrictScalars ℤ).comap (Submodule.subtype _)
  have : Finite (X.restrictScalars ℤ ⧸ N) := Module.finite_of_fg_torsion _ fun x => by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero r_ne⟩, (Quotient.mk_eq_zero N).2 (kills x x.2)⟩
  exact Nat.card_ne_zero.2 ⟨inferInstance, this⟩

variable {K : Type} [CommRing K] [Algebra A K] {I J : Submodule A K} {x y : K}

theorem mul (h : Generates 𝔞 I x) (h' : Generates 𝔞 J y) : Generates 𝔞 (I * J) (x * y) := by
  refine ⟨mul_mem_mul h.mem h'.mem, mul_le.2 fun u hu v hv => ?_⟩
  obtain ⟨a, ha⟩ := h.exists_sub_mem hu
  obtain ⟨b, hb⟩ := h'.exists_sub_mem hv
  have split : u * v = (a * b) • (x * y) + ((u - a • x) * v + a • x * (v - b • y)) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  refine split ▸ add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _))) (mem_sup_right (add_mem ?_ ?_))
  · exact smul_mul_assoc 𝔞 I J ▸ mul_mem_mul ha hv
  · exact mul_smul_comm 𝔞 I J ▸ mul_mem_mul (smul_mem _ a h.mem) hb

theorem pow (h : Generates 𝔞 I x) (k : ℕ) : Generates 𝔞 (I ^ k) (x ^ k) := by
  induction k with
  | zero => simpa [one_eq_span] using ⟨mem_span_singleton_self 1, le_sup_left⟩
  | succ k ih => simpa only [pow_succ] using ih.mul h

/-- An invertible fractional ideal is cyclic modulo every maximal ideal (compare LS19, Lemma 10.2). -/
theorem exists_of_mul_eq_one [𝔪.IsMaximal] (inverse : I * J = 1) : ∃ x, Generates 𝔪 I x := by
  have value {x y} (hx : x ∈ I) (hy : y ∈ J) : ∃ a : A, algebraMap A K a = x * y :=
    mem_one.1 (inverse.le (mul_mem_mul hx hy))
  by_cases trivial : I ≤ 𝔪 • I
  · exact ⟨0, zero_mem _, le_sup_of_le_right trivial⟩
  obtain ⟨x, hx, y, hy, a, ha, a_notMem⟩ : ∃ x ∈ I, ∃ y ∈ J, ∃ a, algebraMap A K a = x * y ∧ a ∉ 𝔪 := by
    by_contra! all_mem
    have one_mem : (1 : K) ∈ (1 : Submodule A K) := one_le.1 le_rfl
    have product_le : I * J ≤ 𝔪 • 1 := mul_le.2 fun x hx y hy => by
      obtain ⟨a, ha⟩ := value hx hy
      simpa [← ha, Algebra.smul_def] using smul_mem_smul (all_mem x hx y hy a ha) one_mem
    exact trivial (by simpa using mul_le_mul_left (inverse.ge.trans product_le) I)
  obtain ⟨b, c, hc, unit⟩ := ‹𝔪.IsMaximal›.exists_inv a_notMem
  refine ⟨x, of_forall hx fun z hz => ?_⟩
  obtain ⟨d, hd⟩ := value hz hy
  have rest : z - (b * d) • x = c • z := by
    have := congrArg (algebraMap A K) unit
    simp only [Algebra.smul_def, map_mul, map_add, map_one, ha, hd] at this ⊢
    linear_combination -z * this
  exact ⟨b * d, rest ▸ smul_mem_smul hc hz⟩

end Generates

/-! ## The part of `A / 𝔞` above an ideal -/

section Stable

variable {A : Type} [CommRing A] {𝔞 𝔠 𝔪 : Ideal A}

/-- The ideal `𝔠 ^ N + 𝔞` for large `N`, by repeated squaring. -/
@[expose] noncomputable def stablePower (𝔞 𝔠 : Ideal A) : Ideal A := (fun J => J * J ⊔ 𝔞)^[(cardQuot 𝔞).size] 𝔠

private theorem iterate_square_mem (le : 𝔞 ≤ 𝔠) (k : ℕ) : (fun J => J * J ⊔ 𝔞)^[k] 𝔠 ∈ Set.Icc 𝔞 𝔠 := by
  induction k with
  | zero => exact ⟨le, le_rfl⟩
  | succ k ih => exact Function.iterate_succ_apply' .. ▸ ⟨le_sup_right, sup_le (Ideal.mul_le_right.trans ih.2) le⟩

private theorem le_of_iterate_square_le [𝔪.IsPrime] (k : ℕ) (h : (fun J => J * J ⊔ 𝔞)^[k] 𝔠 ≤ 𝔪) : 𝔠 ≤ 𝔪 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (or_self_iff.1 (‹𝔪.IsPrime›.mul_le.1 (le_sup_left.trans h)))

/-- The index at least doubles in each step that changes the ideal. -/
private theorem fixed_or_two_pow_le (finite : cardQuot 𝔞 ≠ 0) (le : 𝔞 ≤ 𝔠) (k : ℕ) :
    Function.IsFixedPt (fun J => J * J ⊔ 𝔞) ((fun J => J * J ⊔ 𝔞)^[k] 𝔠) ∨
      2 ^ k ≤ cardQuot ((fun J => J * J ⊔ 𝔞)^[k] 𝔠) := by
  have pos {J : Ideal A} (h : 𝔞 ≤ J) : 0 < cardQuot J :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero finite (AddSubgroup.index_dvd_of_le h))
  induction k with
  | zero => exact .inr (pos le)
  | succ k ih =>
    have above := (iterate_square_mem le k).1
    rw [Function.iterate_succ_apply']
    generalize (fun J => J * J ⊔ 𝔞)^[k] 𝔠 = J at ih above ⊢
    by_cases fixed : J * J ⊔ 𝔞 = J
    · exact .inl (by simp only [Function.IsFixedPt, fixed])
    have doubled := two_mul_cardQuot_le ((sup_le Ideal.mul_le_right above).lt_of_ne fixed) (pos le_sup_right).ne'
    exact .inr (pow_succ' 2 k ▸ (Nat.mul_le_mul_left 2 (ih.resolve_left fixed)).trans doubled)

private theorem stablePower_fixed (finite : cardQuot 𝔞 ≠ 0) (le : 𝔞 ≤ 𝔠) :
    stablePower 𝔞 𝔠 * stablePower 𝔞 𝔠 ⊔ 𝔞 = stablePower 𝔞 𝔠 := by
  refine (fixed_or_two_pow_le finite le _).resolve_right fun large => (cardQuot 𝔞).lt_size_self.not_ge (large.trans ?_)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero finite) (AddSubgroup.index_dvd_of_le (iterate_square_mem le _).1)

/-- Modulo `𝔞`, the stable power is generated by an idempotent `1 - u`. -/
theorem exists_mem_colon_stablePower [IsNoetherianRing A] (finite : cardQuot 𝔞 ≠ 0) (le : 𝔞 ≤ 𝔠) :
    ∃ u ∈ 𝔞.colon (stablePower 𝔞 𝔠), u - 1 ∈ stablePower 𝔞 𝔠 := by
  obtain ⟨u, hu, smul_le⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := stablePower 𝔞 𝔠) (N := 𝔞)
    (IsNoetherian.noetherian _) le_rfl ((stablePower_fixed finite le).ge.trans (sup_comm ..).le)
  exact ⟨u, mem_colon_iff_le.2 smul_le, hu⟩

variable {V : Type} [AddCommGroup V] [Module A V] {X : Submodule A V} {x y : V} {u : A}

/-- One step: modulo `𝔪`, the vector `y + u x` is `y` if `y` generates `X`, and `x` otherwise. -/
private theorem generates_add_smul [𝔪.IsMaximal] (fg : X.FG) (le : 𝔞 ≤ 𝔪) (cyclic : ∃ e, Generates 𝔪 X e) (hx : x ∈ X)
    (hy : y ∈ X) (kills : u ∈ 𝔞.colon (stablePower 𝔞 ((span A {y} ⊔ 𝔞 • X).colon X)))
    (one : u - 1 ∈ stablePower 𝔞 ((span A {y} ⊔ 𝔞 • X).colon X)) :
    (Generates 𝔪 X y → Generates 𝔪 X (y + u • x)) ∧ (x ∉ 𝔪 • X → Generates 𝔪 X (y + u • x)) := by
  have keep (h : Generates 𝔪 X y) : Generates 𝔪 X (y + u • x) := by
    have not_le : ¬stablePower 𝔞 _ ≤ 𝔪 := mt (le_of_iterate_square_le _) ((Generates.iff_not_colon_le fg hy le).1 h)
    obtain ⟨c, hc, c_notMem⟩ := SetLike.not_le_iff_exists.1 not_le
    have u_mem : u ∈ 𝔪 := (‹𝔪.IsMaximal›.isPrime.mem_or_mem (le (mem_colon.1 kills c hc))).resolve_right c_notMem
    exact h.of_sub_mem (by simpa using smul_mem_smul u_mem hx)
  refine ⟨keep, fun x_notMem => ?_⟩
  by_cases h : Generates 𝔪 X y
  · exact keep h
  obtain ⟨e, he⟩ := cyclic
  have y_mem : y ∈ 𝔪 • X := by_contra fun notMem => h (he.of_notMem hy notMem)
  have colon_le := not_not.1 (mt (Generates.iff_not_colon_le fg hy le).2 h)
  have sub_one_mem : u - 1 ∈ 𝔪 := colon_le ((iterate_square_mem (le_colon_sup ..) _).2 one)
  refine (he.of_notMem hx x_notMem).of_sub_mem ?_
  simpa [sub_smul, add_sub_assoc] using add_mem y_mem (smul_mem_smul sub_one_mem hx)

/-- The map `next` replaces `y` by `y + u x` modulo `𝔞 X`, where `u` is `0` on the part of `A / 𝔞` on which `y`
generates `X`, and `1` on the rest. -/
@[expose] def Improves (𝔞 : Ideal A) (X : Submodule A V) (next : V → V → V) : Prop := ∀ y ∈ X, ∀ x ∈ X, next y x ∈ X ∧
  ∃ u ∈ 𝔞.colon (stablePower 𝔞 ((span A {y} ⊔ 𝔞 • X).colon X)),
    u - 1 ∈ stablePower 𝔞 ((span A {y} ⊔ 𝔞 • X).colon X) ∧ next y x - (y + u • x) ∈ 𝔞 • X

/-- After one step for each member of a generating list, a generator is found if `X` is locally cyclic. -/
theorem Improves.generates_foldl {next : V → V → V} (h : Improves 𝔞 X next) {l : List V}
    (span_eq : span A {x | x ∈ l} = X) (cyclic : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → 𝔞 ≤ 𝔪 → ∃ e, Generates 𝔪 X e) :
    Generates 𝔞 X (l.foldl next 0) := by
  have fg : X.FG := span_eq ▸ fg_span l.finite_toSet
  have invariant (𝔪 : Ideal A) [𝔪.IsMaximal] (le : 𝔞 ≤ 𝔪) (u : List V) (hu : ∀ x ∈ u, x ∈ X) :
      u.foldl next 0 ∈ X ∧ (Generates 𝔪 X (u.foldl next 0) ∨ ∀ x ∈ u, x ∈ 𝔪 • X) := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨zero_mem _, .inr nofun⟩
    | append_singleton u x ih =>
      obtain ⟨hy, earlier⟩ := ih fun x hx => hu x (by simp [hx])
      have hx := hu x (by simp)
      obtain ⟨mem, a, kills, one, close⟩ := h _ hy x hx
      obtain ⟨keep, replace⟩ := generates_add_smul fg le (cyclic 𝔪 ‹_› le) hx hy kills one
      rw [List.foldl_concat, or_iff_not_imp_right]
      refine ⟨mem, fun not_all => .of_sub_mem ?_ (smul_mono_left le close)⟩
      refine earlier.elim keep fun all => replace fun x_mem => not_all ?_
      simpa [or_imp, forall_and, x_mem] using all
  have mem_of_mem (x) (hx : x ∈ l) : x ∈ X := span_eq.le (subset_span hx)
  have mem : l.foldl next 0 ∈ X := List.foldlRecOn l next (zero_mem X) fun y hy x hx => (h y hy x (mem_of_mem x hx)).1
  refine .of_forall_isMaximal fg mem fun 𝔪 max le => ((invariant 𝔪 le l mem_of_mem).2.elim id fun all => ?_)
  exact ⟨mem, le_sup_of_le_right (span_eq.ge.trans (span_le.2 all))⟩

/-- A module that is cyclic modulo the maximal ideals above `𝔞` is cyclic modulo `𝔞`. -/
theorem exists_generates_of_forall_isMaximal [IsNoetherianRing A] (finite : cardQuot 𝔞 ≠ 0) (fg : X.FG)
    (cyclic : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → 𝔞 ≤ 𝔪 → ∃ e, Generates 𝔪 X e) : ∃ e, Generates 𝔞 X e := by
  choose u kills one using fun y => exists_mem_colon_stablePower finite (le_colon_sup 𝔞 X (span A {y}))
  obtain ⟨s, hs⟩ := fg
  have improves : Improves 𝔞 X fun y x => y + u y • x := fun y hy x hx =>
    ⟨add_mem hy (smul_mem _ _ hx), u y, kills y, one y, by simp⟩
  exact ⟨_, improves.generates_foldl (l := s.toList) (by simpa using hs) cyclic⟩

end Stable

section Order

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {L : IdealLattice K} {𝔞 : Ideal (order K)}

@[poly_side] theorem cardQuot_span_two_ne_zero : cardQuot (Ideal.span {(2 : order K)}) ≠ 0 :=
  Nat.card_ne_zero.2 ⟨inferInstance, (good_span_natCast one_lt_two).finite⟩

/-- LS19, Corollary 10.4. -/
theorem IdealLattice.Invertible.exists_generates (hL : L.Invertible) (finite : cardQuot 𝔞 ≠ 0) :
    ∃ e, Generates 𝔞 L.ideal e := by
  have inverse : L.ideal * (conjugate L.ideal * span _ {Ring.inverse L.weight}) = 1 := by
    rw [← mul_assoc, hL.mul_conjugate, span_mul_span, Set.singleton_mul_singleton,
      Ring.mul_inverse_cancel _ hL.pos.isUnit, one_eq_span]
  exact exists_generates_of_forall_isMaximal finite hL.fg fun _ _ _ => Generates.exists_of_mul_eq_one inverse

/-- LS19, Lemma 10.8 (iii) for an invertible lattice: a generator modulo a good ideal is a unit of `A_ℚ`. -/
theorem Generates.isUnit (hL : L.Invertible) (good : Good 𝔞) {e : K} (h : Generates 𝔞 L.ideal e) : IsUnit e := by
  obtain ⟨r, hr, smul_le⟩ := h.exists_smul_le hL.fg
  have r_unit : IsUnit (r : K) := isUnit_iff_forall_map_ne_zero.2 fun ψ zero => by
    refine good.ne_top _ (ker_mem_minimalPrimes (ψ.comp (order K).subtype)) ((Ideal.eq_top_iff_one _).2 ?_)
    simpa using sub_mem (mem_sup_left (show r ∈ RingHom.ker (ψ.comp (order K).subtype) from zero)) (mem_sup_right hr)
  obtain ⟨d, pos, mem⟩ := hL.exists_nsmul_mem 1
  obtain ⟨a, ha⟩ := mem_span_singleton.1 (smul_le (smul_mem_pointwise_smul _ r _ mem))
  have product : (a : K) * e = r * d := by simpa [Subring.smul_def] using ha
  exact isUnit_of_mul_isUnit_right (product ▸ r_unit.mul (isUnit_natCast pos))

/-! ## The algorithm -/

variable {V : Type} [AddCommGroup V] [Module ℚ V] [Module K V] [QCoord V] {X : Submodule (order K) V}

/-- An element `u` of `A` with `u J ⊆ 𝔞` and `u ≡ 1` modulo `J`, if there is one. -/
@[expose]
noncomputable def complement (𝔞 J : Ideal (order K)) : K := meetMod (grp (toFrac (𝔞.colon J))) (grp (toFrac J)) 1

/-- The vector `y + u x` of `Improves`, reduced modulo `𝔞 X`. -/
@[expose] noncomputable def improve (𝔞 : Ideal (order K)) (X : Submodule (order K) V) (y x : V) : V :=
  reduceIn (zgen (grp X)) (𝔞 • X) (y + complement 𝔞 (stablePower 𝔞 ((span _ {y} ⊔ 𝔞 • X).colon X)) • x)

variable (𝔞 X) in
open Classical in
/-- A generator of `X / 𝔞 X`, if this module is cyclic (the task of LS19, Proposition 10.5). -/
@[expose] noncomputable def findGenerator : Option V :=
  let y := (List.ofFn (zgen (grp X))).foldl (improve 𝔞 X) 0
  if X ≤ span _ {y} ⊔ 𝔞 • X then some y else none

private theorem improves (finite : cardQuot 𝔞 ≠ 0) : Improves 𝔞 X (improve 𝔞 X) := fun y hy x hx => by
  obtain ⟨v, kills, one⟩ := exists_mem_colon_stablePower finite (le_colon_sup 𝔞 X (span _ {y}))
  have close := reduceIn_sub_mem (zgen (grp X)) (𝔞 • X)
  unfold improve
  generalize stablePower 𝔞 _ = J at kills one ⊢
  obtain ⟨u, hu, (same : (u : K) = complement 𝔞 J)⟩ := meetMod_mem (fg_grp (fg_toFrac (𝔞.colon J))) (grp (toFrac J)) 1
  have sub_one : complement 𝔞 J - 1 ∈ grp (toFrac J) :=
    meetMod_sub_mem (M := K) (fg_grp (fg_toFrac (𝔞.colon J))) (fg_grp (fg_toFrac J))
      ⟨v, coe_mem_toFrac.2 kills, coe_mem_toFrac.2 one⟩
  rw [← same] at sub_one ⊢
  refine ⟨?_, u, hu, coe_mem_toFrac.1 sub_one, close _⟩
  simpa [Subring.smul_def] using add_mem (smul_le_right (close (y + (u : K) • x))) (add_mem hy (smul_mem _ u hx))

private theorem improve_reduced (finite : cardQuot 𝔞 ≠ 0) (fg : X.FG) {x y : V} (hy : y ∈ X) (hx : x ∈ X) :
    improve 𝔞 X y x ∈ X ∧ ∃ c, (∀ j, |c j| ≤ (cardQuot 𝔞 : ℤ)) ∧ improve 𝔞 X y x = latticePoint (zgen (grp X)) c := by
  have mem := (improves finite y hy x hx).1
  have before : _ ∈ X := sub_sub_cancel (improve 𝔞 X y x) _ ▸ sub_mem mem (smul_le_right (reduceIn_sub_mem ..))
  obtain ⟨c, bound, same⟩ := reduceIn_eq (X := 𝔞 • X) (Nat.pos_of_ne_zero finite) (fun j => by
    simpa [Nat.cast_smul_eq_nsmul] using smul_mem_smul (natCast_cardQuot_mem 𝔞)
      ((isBasis_zgen (fg_grp fg)).mem j : _ ∈ X))
    ((isBasis_zgen (fg_grp fg)).spannedLattice_eq.ge before)
  exact ⟨mem, c, fun j => (abs_of_nonneg (bound j).1).trans_le (bound j).2.le, same⟩

theorem findGenerator_reduced (finite : cardQuot 𝔞 ≠ 0) (fg : X.FG) : ∀ e ∈ findGenerator 𝔞 X,
    ∃ c, (∀ j, |c j| ≤ (cardQuot 𝔞 : ℤ)) ∧ e = latticePoint (zgen (grp X)) c := by
  have reduced := List.foldlRecOn (motive := fun y => y ∈ X ∧ ∃ c, (∀ j, |c j| ≤ (cardQuot 𝔞 : ℤ)) ∧
      y = latticePoint (zgen (grp X)) c) (List.ofFn (zgen (grp X))) (improve 𝔞 X) (b := 0)
    ⟨zero_mem _, 0, by simp, by simp⟩ fun y hy x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact improve_reduced finite fg hy.1 ((isBasis_zgen (fg_grp fg)).mem j)
  intro e he
  rw [findGenerator] at he
  split_ifs at he
  exacts [Option.some.inj he ▸ reduced.2, nomatch he]

/-- LS19, Proposition 10.5. -/
theorem findGenerator_spec (fg : X.FG) (finite : cardQuot 𝔞 ≠ 0) :
    (∀ e ∈ findGenerator 𝔞 X, Generates 𝔞 X e) ∧ ((∃ e, Generates 𝔞 X e) → (findGenerator 𝔞 X).isSome) := by
  have mem (x) (hx : x ∈ List.ofFn (zgen (grp X))) : x ∈ X := (span_ofFn_zgen (fg_grp fg)).le (subset_span hx)
  have span_eq : span (order K) {x | x ∈ List.ofFn (zgen (grp X))} = X :=
    (span_le.2 mem).antisymm fun x hx => span_le_restrictScalars ℤ _ _ ((span_ofFn_zgen (fg_grp fg)).ge hx)
  simp only [findGenerator, Option.mem_ite_none_right, Option.mem_some_iff, Option.isSome_ite]
  refine ⟨?_, fun ⟨e, he⟩ => ((improves finite).generates_foldl span_eq fun _ _ le => ⟨e, he.mono le⟩).le⟩
  rintro _ ⟨le, rfl⟩
  exact ⟨List.foldlRecOn _ _ (zero_mem X) fun y hy x hx => (improves finite y hy x (mem x hx)).1, le⟩

end Order

section Poly

variable {Γ : Ctx} {K V : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
  [∀ i, Enc (V i)] [PCoord V] {𝔞 𝔠 : ∀ i, Ideal (order (K i))} {X : ∀ i, Submodule (order (K i)) (V i)}
  {x y : ∀ i, V i} (h𝔞 : Poly Γ 𝔞) (finite : ∀ i, cardQuot (𝔞 i) ≠ 0)
include h𝔞 finite

private theorem poly_stablePower (h𝔠 : Poly Γ 𝔠) (le : ∀ i, 𝔞 i ≤ 𝔠 i) : Poly Γ fun i => stablePower (𝔞 i) (𝔠 i) := by
  refine Poly.iterate_inv (fun i _ J => 𝔞 i ≤ J) (by poly) h𝔠 le (fun _ _ _ _ _ => le_sup_right)
    ((small_ideal_above h𝔞 finite).mono fun _ _ ⟨_, _, h⟩ => h) ?_
  poly

variable (act : PolySMul Γ K V) (hX : Poly Γ X) (fg : ∀ i, (X i).FG)
include act hX fg

section
variable (h1 : Poly Γ fun i => (1 : K i)) (sub : Poly Γ fun i => 𝔞 i • X i) (hy : Poly Γ y)
include h1 sub hy

omit h𝔞 finite in
private theorem poly_span_sup : Poly Γ fun i => span (order (K i)) {y i} ⊔ 𝔞 i • X i :=
  have h0 := poly_zero_of_module hX
  poly_of_grp (.congr (.zsup (poly_grp (poly_span_list act h1 h0 (hy.cons .nil))) (poly_grp sub)
    (fun _ => fg_grp (fg_span (List.finite_toSet _))) fun i => fg_grp (fg_smul _ (fg i)))
    fun _ => by simp [grp, restrictScalars_sup])

private theorem poly_improve (hx : Poly Γ x) : Poly Γ fun i => improve (𝔞 i) (X i) (y i) (x i) := by
  have above := small_ideal_above h𝔞 finite
  refine (poly_stablePower h𝔞 finite (𝔠 := fun i => (span _ {y i} ⊔ 𝔞 i • X i).colon (X i))
    ((poly_colon act h1 (poly_span_sup act hX fg h1 sub hy) hX (fun i => (fg_span_singleton _).sup (fg_smul _ (fg i)))
      fg).resize_small above fun _ => le_colon_sup ..)
    fun _ => le_colon_sup ..).share ?_
  keep stable
  have quotient := (poly_ideal_colon h𝔞 stable).resize_small above fun _ _ ha =>
    mem_colon.2 fun _ _ => Ideal.mul_mem_right _ _ ha
  have h0 := poly_zero_of_module hX
  have unit := poly_meetMod h1.ring_zero (poly_grp (poly_toFrac quotient)) (poly_grp (poly_toFrac stable)) h1
    fun _ => fg_grp (fg_toFrac _)
  exact poly_reduceIn h0 ((poly_grp hX).enum_zrank h0).un (poly_grp hX).zBasis sub
    (hy.z_add (act.smul unit hx)) fun i => fg_smul _ (fg i)

end

/-- LS19, Proposition 10.5: the time. -/
theorem poly_findGenerator (sub : Poly Γ fun i => 𝔞 i • X i) : Poly Γ fun i => findGenerator (𝔞 i) (X i) := by
  have h1 := poly_one_of_ideal h𝔞
  have index := poly_cardQuot h𝔞
  let Reduced i (y : V i) : Prop := y ∈ X i ∧ ∃ c, (∀ j, |c j| ≤ (cardQuot (𝔞 i) : ℤ)) ∧ y = latticePoint
    (zgen (grp (X i))) c
  have h0 := poly_zero_of_module hX
  have height := (index.leafCount.add hX.leafCount).add hX.leafCount
  have small := (Small.coords h0 (.qdim h0) height height).mono
    fun i y (⟨_, _, _, c, hc, e⟩ : ∃ u, u <+: List.ofFn (zgen (grp (X i))) ∧ Reduced i y) j =>
      have coords : CoordHt _ _ := HtOn.of_le (coordHt_leafCount (V := V) (fg_grp (fg i))).combinations
        (Nat.add_le_add_left ((finrank_le_qdim _).trans (qdim_le_leafCount (grp (X i)))) _)
      have bits t : |c t| ≤ 2 ^ leafCount (cardQuot (𝔞 i)) := (hc t).trans (mod_cast (lt_two_pow_leafCount _).le)
      ⟨coords.den_le y ⟨c, bits, e⟩ j, coords.abs_le y ⟨c, bits, e⟩ j⟩
  have result : Poly Γ fun i => (List.ofFn (zgen (grp (X i)))).foldl (improve (𝔞 i) (X i)) 0 := by
    refine Poly.foldl_inv (fun i _ y => Reduced i y) (poly_grp hX).zgen_list (poly_zero_of_module hX)
      (fun _ => ⟨zero_mem _, 0, by simp, by simp⟩) (fun i u x v y split hy => ?_) small
      (poly_improve h𝔞.weaken (fun _ => finite _) (act.le Ctx.Le.refl.ext) hX.weaken (fun _ => fg _) h1.weaken
        sub.weaken (by poly) (by poly))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (split ▸ List.mem_append_right u List.mem_cons_self)
    exact improve_reduced (finite i) (fg i) hy.1 ((isBasis_zgen (fg_grp (fg i))).mem j)
  classical
  exact .ite' (poly_module_le hX (poly_span_sup act hX fg h1 sub result) fg fun i =>
    (fg_span_singleton _).sup (fg_smul _ (fg i))) result.some .none

end Poly

end QL.LS

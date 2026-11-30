/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Rings
public import QL.Tactic.Small

/-! # Adjoint groups of nilpotent rings (Lemma 35.1)

The ring `𝔮̄` is a subgroup `q`, closed under products, of a ring `A` with identity, and the elements `1 + X` are
taken in `A`. The paper's `A` is the ring obtained from `𝔮̄` by adjoining an identity element
(`adjointGroups_unitization`). Products and powers of subgroups are those of `Submodule ℤ A`. -/

public section

namespace QL.Adjoint

variable {A : Type} [Ring A] {q a a' : Submodule ℤ A}

open scoped Pointwise in
theorem mul_smul_le (hq : q * q ≤ q) (ha : a ≤ q) (c : ℤ) : a * c • q ⊔ c • q * a ≤ c • q := by
  rw [mul_smul_comm, smul_mul_assoc]
  exact sup_le (smul_mono_right _ ((mul_le_mul_left ha _).trans hq))
    (smul_mono_right _ ((mul_le_mul_right ha _).trans hq))

/-- PAPER. After Definition 35.2: `𝔮^(c+1) ⊆ 𝔮^c`, because `𝔮 𝔮 ⊆ 𝔮`. -/
theorem pow_anti (h : q * q ≤ q) {i j : ℕ} (hi : 1 ≤ i) (hj : i ≤ j) : q ^ j ≤ q ^ i := by
  induction hj with
  | refl => rfl
  | @step j hj ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hj)
    refine le_trans ?_ ih
    rw [pow_succ, pow_succ, mul_assoc]
    exact mul_le_mul_right h _

theorem pow_succ_le (h : q * q ≤ q) (j : ℕ) : q ^ (j + 1) ≤ q :=
  (pow_anti h le_rfl (Nat.le_add_left ..)).trans (pow_one q).le

theorem IsIdeal.self (h : NilRing q) : IsIdeal q q := ⟨le_rfl, sup_le h.mul_le h.mul_le⟩

theorem IsIdeal.mul_mem_left (ha : IsIdeal q a) {x y : A} (hx : x ∈ q) (hy : y ∈ a) : x * y ∈ a :=
  ha.mul_le (Submodule.mem_sup_left (Submodule.mul_mem_mul hx hy))

theorem IsIdeal.mul_mem_right (ha : IsIdeal q a) {x y : A} (hx : x ∈ a) (hy : y ∈ q) : x * y ∈ a :=
  ha.mul_le (Submodule.mem_sup_right (Submodule.mul_mem_mul hx hy))

theorem IsIdeal.nilRing (h : NilRing q) (ha : IsIdeal q a) : NilRing a := by
  obtain ⟨c, hc, pow_eq⟩ := h.pow_eq
  refine ⟨Submodule.mul_le.2 fun _ hx _ hy => ha.mul_mem_left (ha.le hx) hy, c, hc, le_bot_iff.1 ?_⟩
  exact pow_eq ▸ pow_le_pow_left' ha.le c

theorem NilRing.isNilpotent (h : NilRing q) {X : A} (hX : X ∈ q) : IsNilpotent X := by
  obtain ⟨c, -, pow_eq⟩ := h.pow_eq
  exact ⟨c, by simpa [pow_eq] using Submodule.pow_mem_pow q hX c⟩

/-- The sum `∑ i ≤ c, X^i` lies in `1 + q`. -/
theorem geom_sum_sub_one_mem (mul_le : q * q ≤ q) {X : A} (hX : X ∈ q) (c : ℕ) :
    ∑ i ∈ Finset.range (c + 1), X ^ i - 1 ∈ q := by
  rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  exact sum_mem fun i _ => pow_succ_le mul_le i (Submodule.pow_mem_pow q hX _)

/-! ## Part (a) -/

/-- The inverse of `1 + X` is `∑ i < c, (-X)^i`, where `q^c = 0`. -/
private theorem inv_sub_one_mem (h : NilRing q) {g : Aˣ} (hg : (g : A) - 1 ∈ q) : ((g⁻¹ : Aˣ) : A) - 1 ∈ q := by
  have neg_mem : 1 - (g : A) ∈ q := by simpa using q.neg_mem hg
  obtain ⟨c, pos, pow_eq⟩ := h.pow_eq
  have zero : (1 - (g : A)) ^ c = 0 := by simpa [pow_eq] using Submodule.pow_mem_pow q neg_mem c
  have inv_eq : ((g⁻¹ : Aˣ) : A) = ∑ i ∈ Finset.range c, (1 - (g : A)) ^ i :=
    Units.inv_eq_of_mul_eq_one_right (by simpa [zero] using mul_neg_geom_sum (1 - (g : A)) c)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' pos
  exact inv_eq ▸ geom_sum_sub_one_mem h.mul_le neg_mem c

/-- 35.1 (a): the set `1 + q` is a group. -/
@[expose] def adjoint (q : Submodule ℤ A) (h : NilRing q) : Subgroup Aˣ where
  carrier := {g | (g : A) - 1 ∈ q}
  one_mem' := by simp
  mul_mem' {g g'} hg hg' := by
    have expand : (g * g' : A) - 1 = (g - 1) * (g' - 1) + (g - 1) + (g' - 1) := by noncomm_ring
    rw [Set.mem_ofPred_eq, Units.val_mul, expand]
    exact add_mem (add_mem (h.mul_le (Submodule.mul_mem_mul hg hg')) hg) hg'
  inv_mem' := by exact inv_sub_one_mem h

theorem mem_adjoint {h : NilRing q} {g : Aˣ} : g ∈ adjoint q h ↔ (g : A) - 1 ∈ q := Iff.rfl

/-- The element `1 + X` of the adjoint group. -/
@[expose] noncomputable def NilRing.onePlus (h : NilRing q) (X : q) : adjoint q h :=
  ⟨(h.isNilpotent X.2).isUnit_one_add.unit, by simp [mem_adjoint]⟩

@[simp] theorem NilRing.val_onePlus (h : NilRing q) (X : q) : ((h.onePlus X : Aˣ) : A) = 1 + X := rfl

/-- `X ↦ 1 + X` is a bijection of `q` onto the adjoint group. -/
@[expose] noncomputable def NilRing.equiv (h : NilRing q) : q ≃ adjoint q h where
  toFun := h.onePlus
  invFun g := ⟨((g : Aˣ) : A) - 1, g.2⟩
  left_inv X := by ext; simp
  right_inv g := by ext; simp

/-- 35.1 (a): the order. -/
theorem card_adjoint (h : NilRing q) : Nat.card (adjoint q h) = Nat.card q := Nat.card_congr h.equiv.symm

/-! ## Part (b) -/

private theorem mem_image_add {x y : A} : x ∈ (y + ·) '' (a : Set A) ↔ x - y ∈ a :=
  ⟨fun ⟨_, hX, sum⟩ => by simpa [← sum] using hX, fun hx => ⟨_, hx, add_sub_cancel ..⟩⟩

variable (h : NilRing q) (ha : IsIdeal q a) (ha' : IsIdeal q a')

local notation "↑↑" g:max => ((g : Aˣ) : A)

section
include ha

/-- Proof of 35.1 (b): `g 𝔞 = 𝔞` and `𝔞 g = 𝔞`. -/
theorem IsIdeal.image_mul (g : adjoint q h) : (↑↑g * ·) '' a = a ∧ (· * ↑↑g) '' a = a := by
  have left (g : adjoint q h) {x : A} (hx : x ∈ a) : ↑↑g * x ∈ a := by
    simpa [sub_mul] using a.add_mem (ha.mul_mem_left g.2 hx) hx
  have right (g : adjoint q h) {x : A} (hx : x ∈ a) : x * ↑↑g ∈ a := by
    simpa [mul_sub] using a.add_mem (ha.mul_mem_right hx g.2) hx
  constructor
  · exact (Set.image_subset_iff.2 fun _ => left g).antisymm fun x hx => ⟨_, left g⁻¹ hx, by simp⟩
  · exact (Set.image_subset_iff.2 fun _ => right g).antisymm fun x hx => ⟨_, right g⁻¹ hx, by simp⟩

/-- 35.1 (b): `g (1 + 𝔞) = g + 𝔞 = (1 + 𝔞) g`. -/
theorem IsIdeal.cosets (g : adjoint q h) :
    (fun X => ↑↑g * (1 + X)) '' a = (↑↑g + ·) '' a ∧ (↑↑g + ·) '' a = (fun X => (1 + X) * ↑↑g) '' a := by
  constructor
  · conv_rhs => rw [← (ha.image_mul h g).1, Set.image_image]
    simp only [mul_add, mul_one]
  · conv_lhs => rw [← (ha.image_mul h g).2, Set.image_image]
    simp only [add_mul, one_mul]

/-- Proof of 35.1 (b): for `g ∈ 1 + 𝔞` the equalities give `g (1 + 𝔞) = 1 + 𝔞`. -/
theorem IsIdeal.coset_eq {g : adjoint q h} (hg : ↑↑g - 1 ∈ a) : (fun X => ↑↑g * (1 + X)) '' a = (1 + ·) '' a := by
  ext x
  rw [(ha.cosets h g).1, mem_image_add, mem_image_add, ← a.add_mem_iff_left hg, sub_add_sub_cancel]

/-- `1 + 𝔞` as a subgroup of `1 + q`. -/
@[expose] def IsIdeal.sub : Subgroup (adjoint q h) where
  carrier := {g | ↑↑g - 1 ∈ a}
  one_mem' := by simp
  mul_mem' {g g'} hg hg' := by exact mem_image_add.1 ((ha.coset_eq h hg).le ⟨_, hg', by simp⟩)
  inv_mem' {g} hg := by
    obtain ⟨X, hX, mul_eq_one⟩ := (ha.coset_eq h hg).ge ⟨0, zero_mem _, rfl⟩
    exact mem_image_add.1 ⟨X, hX, (Units.inv_eq_of_mul_eq_one_right (by simpa using mul_eq_one)).symm⟩

end

theorem IsIdeal.mem_sub {h : NilRing q} {ha : IsIdeal q a} {g : adjoint q h} : g ∈ ha.sub h ↔ ↑↑g - 1 ∈ a := Iff.rfl

/-- 35.1 (b): `1 + a` is normal. -/
instance IsIdeal.normal_sub : (ha.sub h).Normal := by
  refine ⟨fun γ hγ g => ?_⟩
  obtain ⟨X, hX, mul_eq⟩ := ((ha.cosets h g).1.trans (ha.cosets h g).2).le ⟨_, hγ, rfl⟩
  exact mem_image_add.1 ⟨X, hX, by simpa [← Units.eq_mul_inv_iff_mul_eq] using mul_eq⟩

/-- 35.1 (b): `g' ∈ g (1 + a)` if and only if `g' ∈ g + a`. -/
theorem IsIdeal.inv_mul_mem_sub (g g' : adjoint q h) : g⁻¹ * g' ∈ ha.sub h ↔ ↑↑g' - ↑↑g ∈ a := by
  rw [← mem_image_add, ← (ha.cosets h g).1, IsIdeal.mem_sub]
  exact ⟨fun mem => ⟨_, mem, by simp⟩, fun ⟨X, hX, mul_eq⟩ => by simpa [← mul_eq] using hX⟩

/-- 35.1 (b): `g' ∈ (1 + a) g` if and only if `g' ∈ g + a`. -/
theorem IsIdeal.mul_inv_mem_sub (g g' : adjoint q h) : g' * g⁻¹ ∈ ha.sub h ↔ ↑↑g' - ↑↑g ∈ a := by
  rw [← mem_image_add, (ha.cosets h g).2, IsIdeal.mem_sub]
  exact ⟨fun mem => ⟨_, mem, by simp⟩, fun ⟨X, hX, mul_eq⟩ => by simpa [← mul_eq] using hX⟩

/-! ## Part (c) -/

private theorem IsIdeal.conj_mem (hc : q * a ⊔ a * q ≤ a') (g : adjoint q h) (X : q) (hX : X.1 ∈ a) :
    (h.onePlus X)⁻¹ * (g * h.onePlus X * g⁻¹) ∈ ha'.sub h := by
  have diff : ↑↑g * (1 + X.1) - (1 + X.1) * ↑↑g = (↑↑g - 1) * X.1 - X.1 * (↑↑g - 1) := by noncomm_ring
  have same_coset : (h.onePlus X * g)⁻¹ * (g * h.onePlus X) ∈ ha'.sub h := by
    rw [ha'.inv_mul_mem_sub]
    exact diff ▸ sub_mem (hc (Submodule.mem_sup_left (Submodule.mul_mem_mul g.2 hX)))
      (hc (Submodule.mem_sup_right (Submodule.mul_mem_mul hX g.2)))
  simpa [mul_assoc] using (ha'.normal_sub h).conj_mem _ same_coset g

/-- The coset `(1 + X)(1 + a')` in `(1 + a)/(1 + a')`. -/
@[expose] noncomputable def IsIdeal.coset (X : a) : ha.sub h ⧸ (ha'.sub h).subgroupOf (ha.sub h) :=
  QuotientGroup.mk ⟨h.onePlus ⟨X.1, ha.le X.2⟩, by simp [IsIdeal.mem_sub]⟩

/-- 35.1 (c). -/
theorem IsIdeal.layer (hm : a * a ≤ a') :
    (∀ X X', ha.coset h ha' (X + X') = ha.coset h ha' X * ha.coset h ha' X') ∧ (ha.coset h ha').Surjective ∧
    (∀ X, ha.coset h ha' X = 1 ↔ X.1 ∈ a') ∧
    (q * a ⊔ a * q ≤ a' → ∀ (g : adjoint q h) (X : q), X.1 ∈ a →
      (h.onePlus X)⁻¹ * (g * h.onePlus X * g⁻¹) ∈ ha'.sub h) := by
  refine ⟨fun X X' => ?_, ?_, fun X => ?_, fun hc => ha'.conj_mem h hc⟩
  · have diff : (1 + X.1) * (1 + X'.1) - (1 + (X.1 + X'.1)) = X.1 * X'.1 := by noncomm_ring
    exact QuotientGroup.eq.2 ((ha'.inv_mul_mem_sub h ..).2 (diff ▸ hm (Submodule.mul_mem_mul X.2 X'.2)))
  · rintro ⟨g⟩
    refine ⟨⟨_, g.2⟩, congrArg QuotientGroup.mk ?_⟩
    ext; simp
  · simp [IsIdeal.coset, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, IsIdeal.mem_sub]

theorem IsIdeal.commutator_mem (hc : q * a ⊔ a * q ≤ a') (g : adjoint q h) {γ : adjoint q h} (hγ : γ ∈ ha.sub h) :
    g * γ * g⁻¹ * γ⁻¹ ∈ ha'.sub h := by
  obtain ⟨X, rfl⟩ := h.equiv.surjective γ
  have hX : X.1 ∈ a := by simpa [IsIdeal.mem_sub, NilRing.equiv] using hγ
  rw [ha'.mul_inv_mem_sub, ← ha'.inv_mul_mem_sub]
  have square : a * a ≤ a' := (mul_le_mul_left ha.le a).trans (le_sup_left.trans hc)
  exact (ha.layer h ha' square).2.2.2 hc g X hX

end QL.Adjoint

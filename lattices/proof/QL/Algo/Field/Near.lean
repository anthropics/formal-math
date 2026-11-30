/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Size
public import QL.Algo.Field.Order.Subgroups
public import QL.Data.Algebra.House
public import QL.NumberField.Ideal.Dual

/-! # The distance of a fractional ideal from the ring of integers -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal TableAlg
open scoped nonZeroDivisors

variable {K ι : Type} [Field K] {I J : FractionalIdealOf K} {𝔞 : ι → FractionalIdealOf K} {a b d m n q₁ q₂ : ℕ}

/-- `q₂ 𝓞_K ⊆ q₁ I ⊆ 𝓞_K` (proof of P01 Proposition 30.4 (b)). -/
structure Between (I : FractionalIdealOf K) (q₁ q₂ : ℕ) : Prop where
  low : ∀ x : K, IsIntegral ℤ x → ∃ y ∈ I, q₂ * x = q₁ * y
  up : ∀ x ∈ I, IsIntegral ℤ (q₁ * x)

namespace Between

theorem one : Between (1 : FractionalIdealOf K) 1 1 :=
  ⟨fun x hx => ⟨x, isIntegral_iff_mem_one.1 hx, rfl⟩, fun x hx => by simpa using isIntegral_iff_mem_one.2 hx⟩

theorem mul {a₁ a₂ b₁ b₂ : ℕ} (h : Between I a₁ a₂) (h' : Between J b₁ b₂) : Between (I * J) (a₁ * b₁) (a₂ * b₂) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := h.low x hx
    obtain ⟨z, hz, e'⟩ := h'.low 1 isIntegral_one
    exact ⟨y * z, mul_mem_mul hy hz, by push_cast; linear_combination b₂ * e + a₁ * y * e'⟩
  · refine FractionalIdeal.mul_induction_on hx (fun y hy z hz => ?_) fun _ _ h h' => mul_add (_ : K) _ _ ▸ h.add h'
    simpa [mul_mul_mul_comm] using (h.up y hy).mul (h'.up z hz)

/-- Both numbers may be multiplied by the same factor, and `q₂` by any factor. -/
theorem of_dvd (h : Between I q₁ q₂) (a b : ℕ) : Between I (a * q₁) (a * (b * q₂)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := h.low _ ((isIntegral_natCast b).mul hx)
    exact ⟨y, hy, by push_cast; linear_combination a * e⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast a).mul (h.up x hx)

/-- A denominator `d` of the ideal and an integer `m` in it. -/
theorem of_mem (up : ∀ x ∈ I, IsIntegral ℤ (d * x)) (mem : (m : K) ∈ I) : Between I d (d * m) :=
  ⟨fun x hx => ⟨x * m, (I : Submodule (𝓞 K) K).smul_mem ⟨x, hx⟩ mem, by push_cast; ring⟩, up⟩

theorem mul_mem [CharZero K] (h : Between I d (d * m)) (pos : 0 < d) {x : K} (hx : IsIntegral ℤ x) : m * x ∈ I := by
  obtain ⟨y, hy, e⟩ := h.low x hx
  rw [Nat.cast_mul, mul_assoc] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 pos.ne') e ▸ hy

end Between

/-- There is `q ≤ 2^b` with `q 𝔞_j ⊆ 𝓞` and `q 𝓞 ⊆ 𝔞_j` for all `j`. -/
@[expose] def PiNear (b : ℕ) (𝔞 : ι → FractionalIdealOf K) : Prop :=
  ∃ q ∈ Set.Ioc 0 (2 ^ b), ∀ j, Between (𝔞 j) q (q * q)

/-- The ideal is zero, or there is `q ≤ 2^b` with `q I ⊆ 𝓞` and `q 𝓞 ⊆ I`. -/
@[expose] def Near (b : ℕ) (I : FractionalIdealOf K) : Prop := I = 0 ∨ PiNear b fun _ : Unit => I

namespace PiNear

theorem of_le (h : PiNear a 𝔞) (le : a ≤ b) : PiNear b 𝔞 :=
  h.imp fun _ ⟨⟨pos, hq⟩, h⟩ => ⟨⟨pos, hq.trans (Nat.pow_le_pow_right two_pos le)⟩, h⟩

theorem comp {κ : Type} (h : PiNear a 𝔞) (f : κ → ι) : PiNear a fun p => 𝔞 (f p) :=
  h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem mul {𝔟 : ι → FractionalIdealOf K} (h : PiNear a 𝔞) (h' : PiNear b 𝔟) : PiNear (a + b) fun j => 𝔞 j * 𝔟 j :=
  have ⟨p, ⟨p_pos, p_le⟩, hp⟩ := h
  have ⟨q, ⟨q_pos, q_le⟩, hq⟩ := h'
  ⟨p * q, ⟨mul_pos p_pos q_pos, pow_add 2 a b ▸ Nat.mul_le_mul p_le q_le⟩,
    fun j => mul_mul_mul_comm p p q q ▸ (hp j).mul (hq j)⟩

/-- The product of the numbers serves all ideals at once. -/
theorem of_forall [Fintype ι] {c : ι → ℕ} (h : ∀ j, PiNear (c j) fun _ : Unit => 𝔞 j) : PiNear (∑ j, c j) 𝔞 := by
  choose q hq between using h
  refine ⟨∏ j, q j, ⟨Finset.prod_pos fun j _ => (hq j).1,
    (Finset.prod_le_prod fun j _ => (hq j).2).trans_eq (Finset.prod_pow_eq_pow_sum ..)⟩, fun j => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ j)
  convert (between j ()).of_dvd e e using 1 <;> rw [he] <;> ring

theorem inv [NumberField K] (h : PiNear a 𝔞) : PiNear a fun j => (𝔞 j)⁻¹ := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, fun j => ?_⟩
  have mem : (q : K) ∈ 𝔞 j := by simpa using (h j).mul_mem hq.1 isIntegral_one
  have ne : 𝔞 j ≠ 0 := fun zero => hq.1.ne' (by simpa [zero] using mem)
  exact .of_mem (fun x hx => isIntegral_iff_mem_one.2 (mul_comm x q ▸ (mem_inv_iff ne).1 hx _ mem))
    ((mem_inv_iff ne).2 fun x hx => isIntegral_iff_mem_one.1 ((h j).up x hx))

end PiNear

namespace Near

theorem of_mem (hd : d ∈ Set.Ioc 0 (2 ^ a)) (hm : m ∈ Set.Ioc 0 (2 ^ b)) (up : ∀ x ∈ I, IsIntegral ℤ (d * x))
    (mem : I ≠ 0 → (m : K) ∈ I) : Near (b + a) I :=
  or_iff_not_imp_left.2 fun ne => ⟨m * d, ⟨mul_pos hm.1 hd.1, pow_add 2 b a ▸ Nat.mul_le_mul hm.2 hd.2⟩,
    fun _ => by convert (Between.of_mem up (mem ne)).of_dvd m d using 1; ring⟩

theorem of_le (h : Near a I) (le : a ≤ b) : Near b I := h.imp_right (·.of_le le)

theorem pi (h : Near a I) (ne : I ≠ 0) : PiNear a fun _ : ι => I := (h.resolve_left ne).comp fun _ => ()

theorem one : Near 0 (1 : FractionalIdealOf K) := .inr ⟨1, by simp, fun _ => .one⟩

theorem mul (h : Near a I) (h' : Near b J) : Near (a + b) (I * J) :=
  or_iff_not_imp_left.2 fun ne => (h.pi (left_ne_zero_of_mul ne)).mul (h'.pi (right_ne_zero_of_mul ne))

theorem inv [NumberField K] (h : Near a I) : Near a I⁻¹ := h.imp (by simp [·]) PiNear.inv

end Near

variable [NumberField K]

/-! ## Fields with an integral basis -/

attribute [local instance] toQCoord

variable [Enc K] {β : Basis (Fin n) ℚ K} [TableAlg K β] [Maximal K]

variable (K) in
theorem orderGrp_eq : orderGrp K = (1 : Submodule (𝓞 K) K).restrictScalars ℤ := Submodule.ext fun _ =>
  mem_order_iff.trans (isIntegral_iff_mem_one.trans (by rw [← mem_coe, coe_one]; rfl))

theorem PiNear.znear (h : PiNear m 𝔞) (j) : ZNear m (grp (𝔞 j)) (orderGrp K) :=
  have ⟨q, ⟨pos, le⟩, h⟩ := h
  ⟨q, pos, le, fun x hx => nsmul_eq_mul q x ▸ mem_order_iff.2 ((h j).up x hx),
    fun x hx => nsmul_eq_mul q x ▸ (h j).mul_mem pos (mem_order_iff.1 hx)⟩

theorem Near.coordHt (h : Near m I) : CoordHt m (Set.range (zBasis (grp I))) := by
  obtain rfl | h := h
  · refine ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, l, rfl⟩
    simpa [(mem_zero_iff (𝓞 K)⁰).1 ((isBasis_zBasis (fg_grp (0 : FractionalIdealOf K))).mem j)] using Tame.zero (R := ℚ)
  · exact (h.znear ()).coordHt_of_order

/-- An ideal with generators of height `a`: a generator `x ≠ 0` divides a small integer. -/
theorem Near.of_span {s : Set K} (h : HtOn a (· ∈ s)) (span : Submodule.span (𝓞 K) s = I) :
    Near (n * (2 * a) + a) I := by
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨x, hx, x_ne⟩ : ∃ x ∈ s, x ≠ 0 := by
    by_contra! zero
    exact ne (coeToSubmodule_eq_bot.1 (span.symm.trans (Submodule.span_eq_bot.2 zero)))
  obtain ⟨m, hm, inverse⟩ := (h.mono (S' := (· = x)) fun _ e => e ▸ hx).exists_tame_inv
  obtain ⟨d, pos, le, tame⟩ := h
  rw [finrank_eq_card_basis β, Fintype.card_fin] at hm
  refine (of_mem ⟨pos, le⟩ hm (fun y hy => ?_) fun _ => ?_).resolve_left ne
  · refine Submodule.span_induction (p := fun y _ => IsIntegral ℤ ((d : K) * y))
      (fun y hy => (tame_iff.1 (tame y hy)).1) (by simpa using isIntegral_zero)
      (fun _ _ _ _ hy hz => mul_add (d : K) _ _ ▸ hy.add hz) (fun z _ _ hy => ?_) (span.ge hy)
    rw [mul_smul_comm]
    exact z.isIntegral_coe.mul hy
  · exact inv_mul_cancel_right₀ x_ne (m : K) ▸ (I : Submodule (𝓞 K) K).smul_mem ⟨_, (tame_iff.1 inverse).1⟩
      (span.le (Submodule.subset_span hx))

theorem Near.of_leafCount (I : FractionalIdealOf K) : Near (3 * (n * leafCount (grp I))) I := by
  have pos : 0 < n := (Fintype.card_fin n).symm.trans (finrank_eq_card_basis β).symm ▸ finrank_pos
  refine (of_span (htOn_zBasis _) (span_eq_of_span_int (isBasis_zBasis (fg_grp I)).spannedLattice_eq)).of_le ?_
  linarith [Nat.le_mul_of_pos_left (leafCount (grp I)) pos]

end QL.NumberFields

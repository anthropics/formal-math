/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Trace
import QL.Num.Logs.Basic

/-! # Short vectors and isomorphisms of invertible lattices (LS19, Sections 4, 7, 9 and 11) -/

public section

namespace QL.LS

open scoped Pointwise ComplexOrder

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-! ## Fractional ideals -/

section
variable {I : Submodule (order K) K} {u x : K}

theorem smul_eq_span_mul (u : K) (I : Submodule (order K) K) : u • I = .span _ {u} * I :=
  (Submodule.span_singleton_mul (R := order K)).symm

theorem mem_smul_iff : x ∈ u • I ↔ ∃ y ∈ I, u * y = x := Submodule.mem_smul_pointwise_iff_exists ..

theorem mul_mem_smul_iff (hu : IsUnit u) : u * x ∈ u • I ↔ x ∈ I :=
  ⟨fun h => let ⟨_, hy, e⟩ := mem_smul_iff.1 h; hu.mul_left_cancel e ▸ hy, fun h => mem_smul_iff.2 ⟨x, h, rfl⟩⟩

theorem ideal_smul_smul (𝔞 : Ideal (order K)) (u : K) (I : Submodule (order K) K) : 𝔞 • u • I = u • 𝔞 • I := by
  rw [Submodule.pointwise_smul_def, Submodule.pointwise_smul_def, Submodule.map_smul'']

theorem smul_mul_smul (u v : K) (I J : Submodule (order K) K) : u • I * v • J = (u * v) • (I * J) := by
  simp only [smul_eq_span_mul, mul_mul_mul_comm _ I, Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem conjugate_smul (u : K) (I : Submodule (order K) K) : conjugate (u • I) = star u • conjugate I := by
  ext x
  simp only [mem_conjugate, mem_smul_iff]
  constructor
  · rintro ⟨y, hy, e⟩
    exact ⟨star y, by simpa using hy, by rw [← star_mul', e, star_star]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨star y, hy, by simp⟩

end

namespace IdealLattice

variable (L : IdealLattice K) {M : IdealLattice K} {x y u c : K} {𝔞 : Ideal (order K)}

/-! ## The inner product -/

/-- The element `φ(x ⊗ ȳ) = x ȳ / w` (LS19, Theorem 9.1). -/
@[expose] noncomputable def herm (x y : K) : K := x * star y * Ring.inverse L.weight

theorem inner_eq (x y : K) : L.inner x y = Algebra.trace ℚ K (L.herm x y) := rfl

/-- The inner product as a bilinear form on `K`. -/
@[expose] noncomputable def form : K →ₗ[ℚ] K →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ L.inner (by simp [inner, add_mul]) (by simp [inner]) (by simp [inner, add_mul, mul_add])
    (by simp [inner])

@[simp] theorem form_apply (x y : K) : L.form x y = L.inner x y := rfl

/-- `⟨a x, y⟩ = ⟨x, ā y⟩` -/
theorem inner_mul_left (a x y : K) : L.inner (a * x) y = L.inner x (star a * y) := by
  simp [inner, mul_assoc, mul_left_comm]

/-- LS19, condition (6.2.1): the nonzero vectors of `𝔞 L` have squared length at least `(2 ^ (n / 2) + 1)² n`. -/
@[expose] def Long (𝔞 : Ideal (order K)) : Prop :=
  ∀ β ∈ 𝔞 • L.ideal, β ≠ 0 → (√2 ^ rank K + 1) ^ 2 * rank K ≤ (L.inner β β : ℝ)

variable {L}

namespace Invertible

variable (hL : L.Invertible)
include hL

theorem herm_mul_weight (x y : K) : L.herm x y * L.weight = x * star y :=
  Ring.inverse_mul_cancel_right _ _ hL.pos.isUnit

theorem star_herm (x y : K) : star (L.herm x y) = L.herm y x := by
  rw [herm, star_mul', star_mul', star_star, hL.pos.inverse.star_eq, herm, mul_comm y]

theorem inner_comm (x y : K) : L.inner x y = L.inner y x := by
  rw [inner_eq, ← trace_star, hL.star_herm, inner_eq]

/-- LS19, Proposition 4.1 (ii) (c). -/
theorem map_herm_self_nonneg (x : K) (ψ : K →+* ℂ) : 0 ≤ ψ (L.herm x x) := by
  rw [herm, map_mul]
  exact mul_nonneg (map_mul_star_nonneg ψ x) (totallyPositive_iff.1 hL.pos.inverse ψ).le

theorem totallyPositive_herm (hx : IsUnit x) : TotallyPositive (L.herm x x) :=
  (totallyPositive_mul_star hx).mul hL.pos.inverse

theorem inner_self_pos (hx : x ≠ 0) : 0 < L.inner x x := trace_mul_star_mul_pos hL.pos.inverse hx

@[sign] theorem inner_self_nonneg (x : K) : 0 ≤ L.inner x x := trace_nonneg_of_map (hL.map_herm_self_nonneg x)

/-- The Cauchy-Schwarz inequality. -/
theorem inner_sq_le (x y : K) : L.inner x y ^ 2 ≤ L.inner x x * L.inner y y :=
  LinearMap.BilinForm.apply_sq_le_of_symm L.form hL.inner_self_nonneg ⟨hL.inner_comm⟩ x y

/-- Multiplication by `x̄ / w` maps `J I` into `J`, since `I Ī = w A`. -/
theorem star_mul_mem (hx : x ∈ L.ideal) {J : Submodule (order K) K} (hy : y ∈ J * L.ideal) :
    star x * Ring.inverse L.weight * y ∈ J := by
  refine Submodule.mul_induction_on hy (fun u hu v hv => ?_) fun u v hu hv => mul_add (_ : K) u v ▸ add_mem hu hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (hL.mul_conjugate.le (Submodule.mul_mem_mul hv (mem_conjugate.2 (star_star x ▸ hx))))
  have value : star x * Ring.inverse L.weight * (u * v) = a • u := by
    rw [Subring.smul_def, smul_eq_mul] at ha ⊢
    linear_combination -Ring.inverse L.weight * u * ha + a * u * Ring.mul_inverse_cancel _ hL.pos.isUnit
  exact value ▸ J.smul_mem a hu

theorem herm_mem (hx : x ∈ L.ideal) (hy : y ∈ L.ideal) : L.herm x y ∈ order K := by
  rw [herm, mul_assoc, mul_comm, ← mem_one_iff]
  exact hL.star_mul_mem hy (by rwa [one_mul])

/-- The lattice is integral. -/
theorem inner_mem_int (hx : x ∈ L.ideal) (hy : y ∈ L.ideal) : ∃ z : ℤ, L.inner x y = z :=
  trace_mem_int (hL.herm_mem hx hy)

theorem one_le_inner_self (hx : x ∈ L.ideal) (ne : x ≠ 0) : 1 ≤ L.inner x x := by
  obtain ⟨z, hz⟩ := hL.inner_mem_int hx hx
  have pos := hL.inner_self_pos ne
  rw [hz] at pos ⊢
  exact_mod_cast pos

/-- If `y x̄ / w ∈ A` for all `x ∈ I`, then `y ∈ I`, because `I Ī = w A`. -/
theorem mem_of_forall_herm_mem (h : ∀ x ∈ L.ideal, L.herm y x ∈ order K) : y ∈ L.ideal := by
  have weight_mem : L.weight ∈ L.ideal * conjugate L.ideal := hL.mul_conjugate ▸ Submodule.mem_span_singleton_self _
  rw [← Ring.mul_inverse_cancel_right L.weight y hL.pos.isUnit]
  refine Submodule.mul_induction_on weight_mem (C := fun w => y * w * Ring.inverse L.weight ∈ L.ideal)
    (fun a ha b hb => ?_) fun _ _ ha hb => by simpa only [mul_add, add_mul] using L.ideal.add_mem ha hb
  convert L.ideal.smul_mem ⟨_, h _ (mem_conjugate.1 hb)⟩ ha using 1
  simp only [Subring.smul_def, smul_eq_mul, herm, star_star]
  ring

/-- The discriminant times the dual lattice lies in the lattice (in place of LS19, Lemma 5.4). -/
theorem disc_smul_mem (h : ∀ x ∈ L.ideal, ∃ z : ℤ, L.inner x y = z) : disc (tab (basisZ K)) • y ∈ L.ideal := by
  refine hL.mem_of_forall_herm_mem fun x hx => ?_
  rw [zsmul_eq_mul, herm, mul_assoc, mul_assoc, ← mul_assoc y]
  refine disc_mul_mem fun a ha => ?_
  obtain ⟨z, hz⟩ := h _ (L.ideal.smul_mem (star ⟨a, ha⟩) hx)
  refine ⟨z, ?_⟩
  rw [← hz, hL.inner_comm, Subring.smul_def, smul_eq_mul, coe_star, ← inner_mul_left, inner, mul_assoc a, mul_assoc a]

/-- An invertible lattice contains a positive integer multiple of every element of `K`. -/
theorem exists_nsmul_mem (x : K) : ∃ d : ℕ, 0 < d ∧ d * x ∈ L.ideal := by
  obtain ⟨s, hs⟩ := hL.fg
  choose d pos mem using fun y => exists_den (L.herm x y)
  refine ⟨∏ y ∈ s, d y, Finset.prod_pos fun y _ => pos y, hL.mem_of_forall_herm_mem fun y hy => ?_⟩
  rw [← hs] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d hy
    simpa [hm, herm, mul_assoc, mul_left_comm] using (order K).mul_mem (natCast_mem _ m) (mem y)
  | zero => simp [herm]
  | add y z _ _ hy hz => simpa [herm, mul_add, add_mul] using (order K).add_mem hy hz
  | smul a y _ hy =>
    simpa [herm, Subring.smul_def, mul_assoc, mul_comm, mul_left_comm] using (order K).mul_mem (star a).2 hy

theorem scale (hu : IsUnit u) : (L.scale u).Invertible where
  fg := hL.fg.map _
  pos := (totallyPositive_mul_star hu).mul hL.pos
  mul_conjugate := by
    rw [ideal_scale, conjugate_smul, smul_mul_smul, hL.mul_conjugate, smul_eq_span_mul, Submodule.span_mul_span,
      Set.singleton_mul_singleton, weight_scale]

end Invertible

/-! ## Short vectors -/

section
variable (hL : L.Invertible)
include hL

theorem Short.isUnit (h : L.Short x) : IsUnit x := isUnit_of_mul_isUnit_left (h.mul_star ▸ hL.pos.isUnit)

theorem Short.herm_self (h : L.Short x) : L.herm x x = 1 := by
  rw [herm, h.mul_star, Ring.mul_inverse_cancel _ hL.pos.isUnit]

theorem Short.inner_self (h : L.Short x) : L.inner x x = rank K := by
  rw [inner_eq, h.herm_self hL, trace_one_eq_rank]

/-- LS19, Theorem 11.1 (ii): a short vector generates the lattice. -/
theorem Short.ideal_eq_span (h : L.Short x) : L.ideal = .span _ {x} := by
  refine le_antisymm (fun y hy => Submodule.mem_span_singleton.2 ⟨⟨_, hL.herm_mem hy h.mem⟩, ?_⟩) (by simpa using h.mem)
  refine (h.isUnit hL).star.mul_right_cancel ?_
  rw [Subring.smul_def, smul_eq_mul, mul_assoc, h.mul_star, hL.herm_mul_weight]

/-- LS19, Theorem 11.1 (i): multiplication by a short vector is an isomorphism from the standard lattice. -/
theorem Short.eq_scale (h : L.Short x) : L = scale 1 x :=
  ext (by rw [h.ideal_eq_span hL, ideal_scale, ideal_one, smul_eq_span_mul, mul_one]) (by simp [h.mul_star])

end

theorem short_one : (1 : IdealLattice K).Short 1 := ⟨Submodule.one_le.1 le_rfl, by simp⟩

theorem Short.mul (hx : L.Short x) (hy : M.Short y) : (L * M).Short (x * y) :=
  ⟨Submodule.mul_mem_mul hx.mem hy.mem, by rw [star_mul', mul_mul_mul_comm, hx.mul_star, hy.mul_star, weight_mul]⟩

theorem Short.pow (hx : L.Short x) (k : ℕ) : (L ^ k).Short (x ^ k) := by
  induction k with
  | zero => simpa using short_one
  | succ k ih => simpa only [pow_succ] using ih.mul hx

theorem ShortMod.congr (h : L.ShortMod 𝔞 c) (e : c - y ∈ 𝔞 • L.ideal) : L.ShortMod 𝔞 y :=
  let ⟨x, short, mem⟩ := h
  ⟨x, short, by simpa using Submodule.add_mem _ mem e⟩

/-! ## Isomorphisms (LS19, Theorem 9.3) -/

@[simp] theorem scale_one : L.scale 1 = L := ext (one_smul ..) (by simp)

theorem scale_scale (u v : K) : (L.scale u).scale v = L.scale (v * u) :=
  ext (mul_smul ..).symm (by simp only [weight_scale, star_mul']; ring)

theorem scale_mul_scale (u v : K) : L.scale u * M.scale v = (L * M).scale (u * v) :=
  ext (smul_mul_smul ..) (by simp only [weight_mul, weight_scale, star_mul']; ring)

theorem scale_pow (u : K) (k : ℕ) : L.scale u ^ k = (L ^ k).scale (u ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, scale_mul_scale, ← pow_succ, ← pow_succ]

theorem Short.scale (hx : L.Short x) (u : K) : (L.scale u).Short (u * x) :=
  ⟨mem_smul_iff.2 ⟨x, hx.mem, rfl⟩, by rw [weight_scale, star_mul', mul_mul_mul_comm, hx.mul_star]⟩

theorem mul_mem_smul_scale (hx : x ∈ 𝔞 • L.ideal) (u : K) : u * x ∈ 𝔞 • (L.scale u).ideal := by
  rw [ideal_scale, ideal_smul_smul]
  exact mem_smul_iff.2 ⟨x, hx, rfl⟩

theorem ShortMod.scale (hc : L.ShortMod 𝔞 c) (u : K) : (L.scale u).ShortMod 𝔞 (u * c) :=
  let ⟨x, short, mem⟩ := hc
  ⟨u * x, short.scale u, mul_sub u x c ▸ mul_mem_smul_scale mem u⟩

theorem generates_scale (hx : Generates 𝔞 L.ideal x) (u : K) : Generates 𝔞 (L.scale u).ideal (u * x) := by
  refine ⟨mem_smul_iff.2 ⟨x, hx.mem, rfl⟩, fun y hy => ?_⟩
  obtain ⟨y, mem, rfl⟩ := mem_smul_iff.1 hy
  obtain ⟨_, multiple, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx.le mem)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 multiple
  rw [mul_add, mul_smul_comm]
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨a, rfl⟩) (mul_mem_smul_scale hz u)

variable (hu : IsUnit u)
include hu

theorem scale_scale_inverse : (L.scale u).scale (Ring.inverse u) = L := by
  rw [scale_scale, Ring.inverse_mul_cancel _ hu, scale_one]

theorem herm_scale (x y : K) : (L.scale u).herm (u * x) (u * y) = L.herm x y := by
  have cancel := Ring.mul_inverse_cancel _ (hu.mul hu.star)
  rw [herm, weight_scale, Ring.mul_inverse_rev, star_mul', herm]
  linear_combination x * star y * Ring.inverse L.weight * cancel

theorem inner_scale (x y : K) : (L.scale u).inner (u * x) (u * y) = L.inner x y := by
  rw [inner_eq, herm_scale hu, inner_eq]

theorem shortMod_scale_iff : (L.scale u).ShortMod 𝔞 (u * c) ↔ L.ShortMod 𝔞 c :=
  ⟨fun h => by simpa [scale_scale_inverse hu, Ring.inverse_mul_cancel_left _ _ hu] using h.scale (Ring.inverse u),
    fun h => h.scale u⟩

end IdealLattice

theorem long_bound_le (n : ℕ) : (√2 ^ n + 1) ^ 2 * n ≤ (2 : ℝ) ^ (2 * (n + 1)) := by logs

/-- LS19, Remark 6.4. -/
theorem IdealLattice.Invertible.long_twoIdeal {L : IdealLattice K} (hL : L.Invertible) : L.Long (twoIdeal K) := by
  intro β hβ ne
  rw [twoIdeal, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hβ
  obtain ⟨x, hx, rfl⟩ := hβ
  have scalar : (2 ^ (rank K + 1) : order K) • x = (2 ^ (rank K + 1) : ℚ) • x := by
    simp [Algebra.smul_def, map_ofNat]
  have one_le : (1 : ℝ) ≤ L.inner x x := mod_cast hL.one_le_inner_self hx (by rintro rfl; simp at ne)
  have norm : L.inner ((2 ^ (rank K + 1) : ℚ) • x) ((2 ^ (rank K + 1) : ℚ) • x) =
      2 ^ (2 * (rank K + 1)) * L.inner x x := by
    rw [← form_apply, LinearMap.map_smul₂, map_smul, form_apply, smul_smul, smul_eq_mul, two_mul, ← pow_add]
  rw [scalar, norm]
  push_cast
  exact (long_bound_le _).trans (le_mul_of_one_le_right (by positivity) one_le)

end QL.LS

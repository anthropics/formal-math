/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Lattice.Power
public import QL.Cited.LS19.Lattice.IdealsPoly
public import QL.Cited.LS19.Main.Fast
public import QL.Cited.LS19.Main.Coords
import QL.Cited.LS19.Lattice.Cyclic
import QL.Poly.Tactic.Reuse.Keep
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Algo.Lattice.Rat.Sizes
import QL.Num.Logs.Basic

/-! # Short vectors in cosets, products and powers of lattices: polynomial time (LS19, 5.5, 6.3 and 13.1) -/

public section

namespace QL.LS

open Routines IdealLattice Submodule
open scoped ComplexOrder Matrix.Norms.Operator

section One

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {L M : IdealLattice K}

/-! ## The size of an element of bounded length -/

theorem abs_trace_le_pow {x : K} {m : ℕ} (h : ∀ ψ : K →+* ℂ, ‖ψ x‖ ≤ 2 ^ m) :
    |Algebra.trace ℚ K x| ≤ 2 ^ (rank K + m) := by
  have sum : ‖(Algebra.trace ℚ K x : ℂ)‖ ≤ rank K * 2 ^ m := trace_eq_sum_hom x ▸ (norm_sum_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun ψ _ => h ψ).trans_eq (by simp [card_hom]))
  grw [Complex.norm_ratCast, Nat.cast_le_two_pow (rank K), ← pow_add] at sum
  exact_mod_cast sum

theorem rank_pow_three_le : rank K * (rank K * rank K) ≤ leafCount (1 : K) :=
  (TableAlg.dim_pow_le 1 le_rfl).trans_eq' (by ring)

theorem rank_mul_rank_le : rank K * rank K ≤ rank K ^ 3 := by nlinarith [Nat.le_mul_self (rank K)]

variable (K) in
/-- The unit in which the heights that depend on the order are measured. -/
@[expose] noncomputable def gauge : ℕ := rank K * leafCount (1 : K)

private theorem abs_trace_basis_le {y : K} (i j) (h : ∀ ψ : K →+* ℂ, ‖ψ y‖ = ‖ψ (basisQ K j)‖) :
    |Algebra.trace ℚ K (basisQ K i * y)| ≤ 2 ^ (19 * leafCount (1 : K)) := by
  have rank := TableAlg.dim_le_leafCount (1 : K)
  have basis (ψ : K →+* ℂ) (k) : ‖ψ (basisQ K k)‖ ≤ 2 ^ (9 * leafCount (1 : K)) :=
    (norm_map_le ..).trans (pow_le_pow_right₀ one_le_two (TableAlg.leafCount_basis_le k))
  refine (abs_trace_le_pow (m := 9 * leafCount (1 : K) + 9 * leafCount (1 : K)) fun ψ => ?_).trans
    (pow_le_pow_right₀ one_le_two (by omega))
  grw [map_mul, norm_mul, h, basis, basis, pow_add]

private theorem ht_of_trace {y : Fin (rank K) → K} (mem : ∀ j, y j ∈ order K)
    (h : ∀ j (ψ : K →+* ℂ), ‖ψ (y j)‖ = ‖ψ (basisQ K j)‖) :
    Ht (19 * leafCount (1 : K)) (Matrix.of fun i j => Algebra.trace ℚ K (basisQ K i * y j)) :=
  ht_rat.2 ⟨1, one_pos, Nat.one_le_two_pow, fun i j => ⟨by
    simpa using trace_mem_int (mul_mem (basisQ_apply (K := K) i ▸ (basisZ K i).2) (mem j)),
    abs_trace_basis_le i j (h j)⟩⟩

/-- `x` has a denominator and a length of at most `m` bits. -/
structure Tight (m : ℕ) (x : K) : Prop where
  den : ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ m ∧ d * x ∈ order K
  length : Algebra.trace ℚ K (x * star x) ≤ 2 ^ m

/-- The coordinates are bounded through the inverse of the Gram matrix of the basis. -/
private theorem Tight.abs_le {m : ℕ} {x : K} (h : Tight m x) (j) : |coordQ x j| ≤ 2 ^ (39 * gauge K + m) := by
  let G := gramOn (1 : IdealLattice K).form (basisQ K)
  have definite : G.PosDef := Invertible.one.isInner.posDef (basisQ K).linearIndependent
  have gram : Ht (19 * leafCount (1 : K)) G := by
    convert ht_of_trace (y := fun j => star (basisQ K j)) (fun j => CMOrder.star_mem _
      (basisQ_apply (K := K) j ▸ (basisZ K j).2)) fun j ψ => by rw [map_star_eq, Complex.norm_conj]
    ext
    simp [G, gramOn_apply, IdealLattice.inner]
  have inverse : Ht (39 * gauge K) G⁻¹ := gram.inv.mono (by
    rw [Fintype.card_fin, gauge]
    nlinarith [TableAlg.dim_le_leafCount (1 : K)])
  refine inverse.abs_le_of_quad_le definite ?_ j
  rw [quad_gramOn, (basisQ K).sum_equivFun, form_apply, IdealLattice.inner, weight_one, Ring.inverse_one, mul_one]
  exact h.length

private theorem Tight.leafCount_le {m : ℕ} {x : K} (h : Tight m x) :
    leafCount x ≤ leafCount (1 : K) + rank K * (4 * m + 2 * (39 * gauge K + m) + 8) := by
  obtain ⟨d, pos, le, mem⟩ := h.den
  refine TableAlg.leafCount_le_of_coord (fun j => leafCount_rat_le_of_le ?_ (h.abs_le j)) 1
  obtain ⟨z, hz⟩ := TableAlg.natCast_mul_mem_order.1 mem j
  exact (Rat.den_le_of_mul_eq pos hz).trans le

theorem Tight.coHt {m : ℕ} {x : K} (h : Tight m x) : CoHt (39 * gauge K + m) x := by
  obtain ⟨d, pos, le, mem⟩ := h.den
  refine ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos le_add_self), ?_⟩
  rintro _ ⟨j, rfl⟩
  exact tame_rat.2 ⟨TableAlg.natCast_mul_mem_order.1 mem j, mod_cast h.abs_le j⟩

theorem tight_of_mem {m : ℕ} {x : K} (mem : x ∈ order K) (le : Algebra.trace ℚ K (x * star x) ≤ 2 ^ m) : Tight m x :=
  ⟨⟨1, one_pos, Nat.one_le_two_pow, by simpa using mem⟩, le⟩

/-- The vectors of `L` have a common denominator of at most `m` bits, and `Tr(w) ≤ 2 ^ m`. -/
structure Bounded (m : ℕ) (L : IdealLattice K) : Prop where
  den : ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ m ∧ ∀ x ∈ L.ideal, d * x ∈ order K
  weight : Algebra.trace ℚ K L.weight ≤ 2 ^ m

theorem Bounded.mono {m m' : ℕ} (h : Bounded m L) (le : m ≤ m') : Bounded m' L :=
  ⟨h.den.imp fun _ hd => ⟨hd.1, hd.2.1.trans (Nat.pow_le_pow_right two_pos le), hd.2.2⟩,
    h.weight.trans (pow_le_pow_right₀ one_le_two le)⟩

theorem IdealLattice.Invertible.bounded (hL : L.Invertible) : Bounded (2 * leafCount L) L := by
  have size : leafCount L = leafCount (grp L.ideal) + (leafCount L.weight + leafCount (Ring.inverse L.weight)) := rfl
  obtain ⟨pos, integral⟩ := zDen_spec (fg_grp hL.fg)
  refine ⟨⟨_, pos, (zDen_le_leafCount (V := fun _ : Unit => K) (i := ()) (fg_grp hL.fg)).trans
    (Nat.pow_le_pow_right two_pos (by omega)), fun x mem => TableAlg.natCast_mul_mem_order.2 (integral x mem)⟩, ?_⟩
  have := TableAlg.dim_le_leafCount L.weight
  exact (le_abs_self _).trans ((abs_trace_le_pow (norm_map_le · _)).trans (pow_le_pow_right₀ one_le_two (by omega)))

/-- `Tr(x x̄) ≤ ⟨x, x⟩ Tr(w)` -/
private theorem Bounded.length {m b : ℕ} (h : Bounded m L) (hL : L.Invertible) {x : K} (le : L.inner x x ≤ 2 ^ b) :
    Algebra.trace ℚ K (x * star x) ≤ 2 ^ (b + m) := by
  have weight_nonneg (ψ : K →+* ℂ) : 0 ≤ ψ L.weight := (totallyPositive_iff.1 hL.pos ψ).le
  rw [← hL.herm_mul_weight, pow_add]
  exact (trace_mul_le_mul (hL.map_herm_self_nonneg x) weight_nonneg).trans
    (mul_le_mul le h.weight (trace_nonneg_of_map weight_nonneg) (by positivity))

theorem Bounded.tight {m b : ℕ} (h : Bounded m L) (hL : L.Invertible) {x : K} (mem : x ∈ L.ideal)
    (le : L.inner x x ≤ 2 ^ b) : Tight (b + m) x :=
  ⟨h.den.imp fun _ hd => ⟨hd.1, hd.2.1.trans (Nat.pow_le_pow_right two_pos le_add_self), hd.2.2 x mem⟩, h.length hL le⟩

private theorem Bounded.tight_of_sub {m b : ℕ} (h : Bounded m L) (hL : L.Invertible) {x c : K}
    (mem : x - c ∈ L.ideal) (le : L.inner x x ≤ 2 ^ b) : Tight (b + m + leafCount c) x := by
  obtain ⟨d, pos, bound, integral⟩ := h.den
  obtain ⟨d', pos', bound', integral'⟩ := Height.exists_den c
  refine ⟨⟨d * d', mul_pos pos pos', ?_, ?_⟩, (h.length hL le).trans (pow_le_pow_right₀ one_le_two le_self_add)⟩
  · logs
  · convert add_mem (mul_mem (natCast_mem _ d') (integral _ mem)) (mul_mem (natCast_mem _ d) integral') using 1
    push_cast
    ring

/-- The digits of an inner product. -/
private theorem inner_digits (L : IdealLattice K) (x y : K) :
    (L.inner x y).den ≤ 2 ^ (leafCount x + leafCount y + leafCount (Ring.inverse L.weight)) ∧
      |L.inner x y| ≤ 2 ^ (rank K + (leafCount x + leafCount y + leafCount (Ring.inverse L.weight))) := by
  obtain ⟨d₁, pos₁, le₁, mem₁⟩ := Height.exists_den x
  obtain ⟨d₂, pos₂, le₂, mem₂⟩ := Height.exists_den y
  obtain ⟨d₃, pos₃, le₃, mem₃⟩ := Height.exists_den (Ring.inverse L.weight)
  obtain ⟨z, hz⟩ := trace_mem_int (mul_mem (mul_mem mem₁ (CMOrder.star_mem _ mem₂)) mem₃)
  refine ⟨(Rat.den_le_of_mul_eq (d := d₁ * d₂ * d₃) (by positivity) (.trans ?_ hz)).trans
    (by grw [le₁, le₂, le₃, pow_add, pow_add]), abs_trace_le_pow fun ψ => ?_⟩
  · rw [IdealLattice.inner, ← smul_eq_mul, ← map_smul, Algebra.smul_def, map_natCast, star_mul', star_natCast]
    push_cast
    ring_nf
  · rw [map_mul, map_mul, norm_mul, norm_mul, map_star_eq, Complex.norm_conj, pow_add, pow_add]
    gcongr <;> exact norm_map_le ..

/-! ## Lattices that contain `1` -/

/-- An invertible lattice in which `1` is a vector of squared length at most `B`. -/
structure Normalized (B : ℕ) (L : IdealLattice K) : Prop where
  invertible : L.Invertible
  one_mem : 1 ∈ L.ideal
  inner_le : L.inner 1 1 ≤ B

private theorem herm_one (L : IdealLattice K) : L.herm 1 1 = Ring.inverse L.weight := by simp [IdealLattice.herm]

theorem Normalized.mul {B C : ℕ} (hL : Normalized B L) (hM : Normalized C M) : Normalized (B * C) (L * M) := by
  refine ⟨hL.invertible.mul hM.invertible, by simpa using mul_mem_mul hL.one_mem hM.one_mem, ?_⟩
  have split : (L * M).herm 1 1 = L.herm 1 1 * M.herm 1 1 := by
    simp only [herm_one, weight_mul, Ring.mul_inverse_rev, mul_comm]
  rw [inner_eq, split, Nat.cast_mul]
  exact (trace_mul_le_mul (hL.invertible.map_herm_self_nonneg 1) (hM.invertible.map_herm_self_nonneg 1)).trans
    (mul_le_mul hL.inner_le hM.inner_le (hM.invertible.inner_self_nonneg 1) B.cast_nonneg)

/-- A totally positive element of `A` divides a positive integer that is at most the `n`-th power of its trace. -/
private theorem exists_dvd_natCast {z : order K} (pos : TotallyPositive (z : K)) {B : ℕ}
    (le : Algebra.trace ℚ K z ≤ B) : ∃ q ∈ Set.Ioc 0 (B ^ rank K), z ∣ (q : order K) := by
  have pos' := totallyPositive_iff.1 pos
  have each_le (ψ : K →+* ℂ) : ψ z ≤ B := (map_le_trace (fun φ => (pos' φ).le) ψ).trans (by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_natCast]
    exact_mod_cast le)
  have norm_eq : ((Algebra.norm ℤ z : ℤ) : ℂ) = ∏ ψ : K →+* ℂ, ψ z := by
    rw [← norm_eq_prod_hom, norm_coe, Rat.cast_intCast]
  have norm_pos : 0 < Algebra.norm ℤ z := by
    exact_mod_cast show (0 : ℂ) < (Algebra.norm ℤ z : ℤ) from norm_eq ▸ Finset.prod_pos fun ψ _ => pos' ψ
  have norm_le : Algebra.norm ℤ z ≤ B ^ rank K := by
    have : ((Algebra.norm ℤ z : ℤ) : ℂ) ≤ B ^ rank K := by
      rw [norm_eq, ← card_hom, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun ψ _ => (pos' ψ).le) fun ψ _ => each_le ψ
    exact_mod_cast this
  lift Algebra.norm ℤ z to ℕ using norm_pos.le with q hq
  refine ⟨q, ⟨mod_cast norm_pos, mod_cast norm_le⟩, ?_⟩
  rw [← Int.cast_natCast, hq, Algebra.norm_eq_matrix_det (basisZ K)]
  exact dvd_det_of_mul (el_leftMulMatrix_mulVec z)

/-- With `z = 1 / w ∈ A` one has `A ⊆ I ⊆ z⁻¹ A`. -/
theorem Normalized.near {b : ℕ} (h : Normalized (2 ^ b) L) :
    ZNear (b * rank K) (grp L.ideal) (TableAlg.orderGrp K) := by
  obtain ⟨q, hq, c, hc⟩ := exists_dvd_natCast (z := ⟨_, h.invertible.herm_mem h.one_mem h.one_mem⟩)
    (h.invertible.totallyPositive_herm isUnit_one) h.inner_le
  refine ⟨q, hq.1, pow_mul 2 .. ▸ hq.2, fun x hx => ?_, fun a ha =>
    nsmul_mem (by simpa [Subring.smul_def] using L.ideal.smul_mem ⟨a, ha⟩ h.one_mem) q⟩
  have cast : (q : K) = L.herm 1 1 * c := by simpa using congrArg Subtype.val hc
  change _ ∈ order K
  convert (order K).mul_mem c.2 (h.invertible.herm_mem hx h.one_mem) using 1
  simp only [nsmul_eq_mul, cast, IdealLattice.herm, star_one]
  ring

/-- The values of `z` are at most its trace, and their product is at least `1`. -/
private theorem norm_map_inverse_le {z : order K} (pos : TotallyPositive (z : K)) {b : ℕ}
    (le : Algebra.trace ℚ K z ≤ 2 ^ b) (ψ : K →+* ℂ) : ‖ψ (Ring.inverse (z : K))‖ ≤ 2 ^ (rank K * b) := by
  classical
  have pos' := totallyPositive_iff.1 pos
  have each (φ : K →+* ℂ) : ‖φ z‖ ≤ 2 ^ b := by
    have := map_le_trace (fun φ => (pos' φ).le) φ
    rw [← Complex.norm_of_nonneg' (pos' φ).le, ← Complex.ofReal_ratCast, Complex.real_le_real] at this
    exact this.trans (mod_cast le)
  have product := one_le_prod_norm z
  rw [Finset.filter_true_of_mem fun φ _ => (pos' φ).ne', ← Finset.mul_prod_erase _ _ (Finset.mem_univ ψ)] at product
  have inverse : ‖ψ (Ring.inverse (z : K))‖ * ‖ψ z‖ = 1 := by
    rw [← norm_mul, ← map_mul, Ring.inverse_mul_cancel _ pos.isUnit, map_one, norm_one]
  calc ‖ψ (Ring.inverse (z : K))‖ ≤ ‖ψ (Ring.inverse (z : K))‖ * (‖ψ z‖ * ∏ φ ∈ Finset.univ.erase ψ, ‖φ z‖) :=
        le_mul_of_one_le_right (norm_nonneg _) product
    _ ≤ (2 ^ b) ^ (Finset.univ.erase ψ).card := by
        rw [← mul_assoc, inverse, one_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => each φ).trans_eq (Finset.prod_const _)
    _ ≤ _ := by
        rw [← pow_mul, mul_comm, ← card_hom]
        gcongr
        exacts [one_le_two, Finset.card_le_univ _]

private theorem Normalized.norm_weight_le {b : ℕ} (h : Normalized (2 ^ b) L) (ψ : K →+* ℂ) :
    ‖ψ L.weight‖ ≤ 2 ^ (rank K * b) := by
  simpa only [herm_one, Ring.inverse_inverse h.invertible.pos.isUnit] using norm_map_inverse_le
    (z := ⟨_, h.invertible.herm_mem h.one_mem h.one_mem⟩) (h.invertible.totallyPositive_herm isUnit_one)
    (h.inner_le.trans_eq (by simp)) ψ

/-- With a denominator `d` of `I`, the element `d² w` of `d I · d Ī` lies in `A`. -/
private theorem Bounded.norm_inverse_weight_le {m : ℕ} (h : Bounded m L) (hL : L.Invertible) (ψ : K →+* ℂ) :
    ‖ψ (Ring.inverse L.weight)‖ ≤ 2 ^ (m + m + rank K * (m + m + m)) := by
  obtain ⟨d, pos, le, den⟩ := h.den
  have unit : IsUnit (d : K) := isUnit_natCast pos
  have mem : d * star (d : K) * L.weight ∈ order K := by
    refine Submodule.mul_induction_on (hL.mul_conjugate.ge (mem_span_singleton_self _)) (fun x hx y hy => ?_)
      fun x y hx hy => mul_add (_ : K) x y ▸ add_mem hx hy
    convert mul_mem (den x hx) (CMOrder.star_mem _ (den _ (mem_conjugate.1 hy))) using 1
    rw [star_mul', star_star]
    ring
  have scaled := norm_map_inverse_le (z := ⟨_, mem⟩) ((totallyPositive_mul_star unit).mul hL.pos) (b := m + m + m) (by
    have : (d : K) * star (d : K) * L.weight = (d * d : ℚ) • L.weight := by simp [Algebra.smul_def]
    refine (congrArg _ this).trans_le ?_
    grw [map_smul, smul_eq_mul, h.weight, pow_add, pow_add]
    gcongr <;> exact_mod_cast le) ψ
  have split : Ring.inverse L.weight = d * d * Ring.inverse (d * star (d : K) * L.weight) := by
    rw [star_natCast, Ring.mul_inverse_rev, mul_left_comm, Ring.mul_inverse_cancel _ (unit.mul unit), mul_one]
  rw [split, map_mul, map_mul, norm_mul, norm_mul, map_natCast, Complex.norm_natCast, pow_add, pow_add]
  gcongr <;> exact_mod_cast le

theorem Normalized.bounded {b : ℕ} (h : Normalized (2 ^ b) L) : Bounded (rank K + rank K * b) L := by
  obtain ⟨q, pos, le, up, -⟩ := h.near
  exact ⟨⟨q, pos, le.trans (Nat.pow_le_pow_right two_pos (by nlinarith)), fun x hx => nsmul_eq_mul q x ▸ up x hx⟩,
    (le_abs_self _).trans (abs_trace_le_pow h.norm_weight_le)⟩

/-- The element `w` lies in `I Ī`. -/
theorem Normalized.tight_weight {b : ℕ} (h : Normalized (2 ^ b) L) : Tight (2 * (rank K + rank K * b)) L.weight := by
  obtain ⟨q, hq, c, hc⟩ := exists_dvd_natCast (z := ⟨_, h.invertible.herm_mem h.one_mem h.one_mem⟩)
    (h.invertible.totallyPositive_herm isUnit_one) h.inner_le
  refine ⟨⟨q, hq.1, hq.2.trans ?_, ?_⟩, (le_abs_self _).trans ((abs_trace_le_pow (m := rank K * b + rank K * b)
    fun ψ => ?_).trans (pow_le_pow_right₀ one_le_two (by omega)))⟩
  · logs
  · have cast : (q : K) = L.herm 1 1 * c := by simpa using congrArg Subtype.val hc
    rw [cast, mul_right_comm, h.invertible.herm_mul_weight, star_one, mul_one, one_mul]
    exact c.2
  · rw [map_mul, norm_mul, map_star_eq, Complex.norm_conj, pow_add]
    gcongr <;> exact h.norm_weight_le ψ

theorem Normalized.pow {b : ℕ} (h : Normalized (2 ^ b) L) (k : ℕ) : Normalized (2 ^ (rank K + k * b)) (L ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simpa using Invertible.one, by simp, ?_⟩
    simpa [IdealLattice.inner, trace_one_eq_rank] using
      (mod_cast (rank K).lt_two_pow_self.le : (rank K : ℚ) ≤ 2 ^ rank K)
  | succ k ih => simpa only [pow_succ L, add_one_mul, ← add_assoc, pow_add 2 _ b] using ih.mul h

/-- `1 / w = φ(1 ⊗ 1)` lies in `A`. -/
theorem Normalized.tight_inverse_weight {b : ℕ} (h : Normalized (2 ^ b) L) : Tight (b + b) (Ring.inverse L.weight) := by
  have nonneg := h.invertible.map_herm_self_nonneg 1
  refine herm_one L ▸ tight_of_mem (h.invertible.herm_mem h.one_mem h.one_mem) ?_
  rw [h.invertible.star_herm, pow_add]
  exact (trace_mul_le_mul nonneg nonneg).trans
    (mul_le_mul (h.inner_le.trans_eq (by simp)) (h.inner_le.trans_eq (by simp))
    (h.invertible.inner_self_nonneg 1) (by positivity))

/-- `1 / ν = φ(1 ⊗ ν̄)` lies in `A` for a short vector `ν`. -/
theorem Normalized.tight_inverse {b : ℕ} (h : Normalized (2 ^ b) L) {ν : K} (short : L.Short ν) :
    Tight b (Ring.inverse ν) := by
  have same : Ring.inverse ν = L.herm 1 ν := by
    rw [IdealLattice.herm, one_mul, ← short.mul_star, Ring.mul_inverse_rev, ← mul_assoc,
      Ring.mul_inverse_cancel _ (short.isUnit h.invertible).star, one_mul]
  refine tight_of_mem (same ▸ h.invertible.herm_mem h.one_mem short.mem) (le_trans (le_of_eq ?_) (mod_cast h.inner_le))
  rw [inner_eq, herm_one, ← short.mul_star, Ring.mul_inverse_rev, Ring.inverse_star, mul_comm]

theorem normalized_scale (hL : L.Invertible) {e : K} (unit : IsUnit e) (mem : e ∈ L.ideal) {B : ℕ}
    (le : L.inner e e ≤ B) : Normalized B (L.scale (Ring.inverse e)) := by
  have one_eq : (1 : K) = Ring.inverse e * e := (Ring.inverse_mul_cancel _ unit).symm
  refine ⟨hL.scale unit.ringInverse, mem_smul_iff.2 ⟨_, mem, one_eq.symm⟩, ?_⟩
  rwa [one_eq, inner_scale unit.ringInverse]

theorem Normalized.mono {B C : ℕ} (h : Normalized B L) (le : B ≤ C) : Normalized C L :=
  ⟨h.invertible, h.one_mem, h.inner_le.trans (mod_cast le)⟩

variable (K) in
/-- A bound for the squared length of a combination of the vectors of a reduced basis with coefficients at most `N`. -/
@[expose] noncomputable def lengthBound (N : ℕ) : ℕ := (rank K * N) ^ 2 * (2 ^ rank K * (disc (table K)).natAbs ^ 2)

theorem lengthBound_le {N ν : ℕ} (h : N ≤ 2 ^ ν) : lengthBound K N ≤ 2 ^ (43 * gauge K + 2 * ν) := by
  have traces : Ht (19 * leafCount (1 : K)) (ratM (traceMat (table K))) :=
    traceMatrix_eq (K := K) ▸ ht_of_trace (fun j => basisQ_apply (K := K) j ▸ (basisZ K j).2) fun _ _ => rfl
  have rank := TableAlg.dim_le_leafCount (1 : K)
  have one : 0 < leafCount (1 : K) := BinaryTree.size_pos _
  have disc : (disc (table K)).natAbs ≤ 2 ^ (20 * gauge K) := by
    have := (traces.det.mono (m' := 20 * gauge K) (by rw [Fintype.card_fin, gauge]; nlinarith)).abs_le () ()
    rw [Matrix.of_apply, ratM, Matrix.det_map_ringHom, eq_intCast] at this
    zify
    exact_mod_cast this
  logs [lengthBound, gauge, LS.rank K ≤ 2 ^ LS.rank K]

/-- Vectors that are as short as those of a reduced basis, up to the factor `N`. -/
private theorem Bounded.tight_of_short {m N ν : ℕ} (h : Bounded m L) (hL : L.Invertible) (hN : N ≤ 2 ^ ν) {x : K}
    (short : x ∈ L.ideal ∧ L.inner x x ≤ lengthBound K N) : Tight (43 * gauge K + 2 * ν + m) x :=
  h.tight hL short.1 (short.2.trans (mod_cast lengthBound_le hN))

theorem reducedBasis_mem (hL : L.Invertible) (i) :
    reducedBasis L i ∈ L.ideal ∧ L.inner (reducedBasis L i) (reducedBasis L i) ≤ lengthBound K 1 := by
  have basis := hL.reducedBasis_spec
  refine ⟨basis.spannedLattice_eq.le (subset_span ⟨i, rfl⟩), ?_⟩
  have length := hL.inner_sum_le basis (z := Pi.single i 1) (N := 1) fun j => by
    rw [Pi.single_apply]
    split <;> simp
  simpa [lengthBound, table_eq, Pi.single_apply] using length

/-- If `N ∈ 𝔞`, then `N² disc(A)` times the dual lattice of `𝔞 L` lies in `𝔞 L`. -/
private theorem reducedBasis_sub_mem (hL : L.Invertible) {𝔞 : Ideal (order K)} (finite : 𝔞.cardQuot ≠ 0) (i) :
    reducedBasis (L.sub 𝔞) i ∈ L.ideal ∧
      L.inner (reducedBasis (L.sub 𝔞) i) (reducedBasis (L.sub 𝔞) i) ≤ lengthBound K (𝔞.cardQuot * 𝔞.cardQuot) := by
  have basis := hL.reducedBasis_sub finite
  have multiple {x} (hx : x ∈ L.ideal) : (𝔞.cardQuot : ℤ) • x ∈ 𝔞 • L.ideal := by
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (order K)]
    exact smul_mem_smul (natCast_cardQuot_mem _) hx
  refine ⟨smul_le_right (basis.spannedLattice_eq.le (subset_span ⟨i, rfl⟩)), ?_⟩
  have length := basis.basis_le hL.isInner (D := 𝔞.cardQuot * (disc (tab (basisZ K)) * 𝔞.cardQuot))
    (by simp [finite, disc_ne_zero]) (fun x hx => hL.one_le_inner_self (smul_le_right hx)) (fun y hy => by
      rw [mul_smul, mul_smul]
      refine multiple (hL.disc_smul_mem fun x hx => (hy _ (multiple hx)).imp fun z hz => ?_)
      rwa [map_zsmul, LinearMap.smul_apply, ← map_zsmul] at hz) i
  have one : (1 : ℚ) ≤ rank K := mod_cast i.pos
  refine length.trans ?_
  rw [lengthBound, table_eq]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_pow (rank K : ℚ)]
  exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one (n := 2))).trans_eq (by ring)

variable [Routines] [Routines.Fast]

omit [Fast] in
/-- A stored representative modulo `𝔞 ∋ N` has coordinates between `0` and `N` in the reduced basis, so that LS19,
Proposition 5.5, bounds its length. -/
theorem inner_represent_le (hL : L.Invertible) {𝔞 : Ideal (order K)} {N : ℕ} (pos : 0 < N) (mem : (N : order K) ∈ 𝔞)
    {x y : K} (hx : x ∈ L.ideal) (hy : y = represent (reducedBasis L) (𝔞 • L.ideal) x) :
    L.inner y y ≤ lengthBound K N := by
  have basis := hL.reducedBasis_spec
  have mem_iff {y} : y ∈ span ℤ (Set.range (reducedBasis L)) ↔ y ∈ L.ideal := by
    rw [← spannedLattice, basis.spannedLattice_eq, restrictScalars_mem]
  have multiple (i) : N • reducedBasis L i ∈ 𝔞 • L.ideal := by
    rw [← Nat.cast_smul_eq_nsmul (order K)]
    exact smul_mem_smul mem (reducedBasis_mem hL i).1
  obtain ⟨c, hc, sum⟩ := represent_eq (X := 𝔞 • L.ideal) pos multiple (mem_iff.2 hx)
  rw [hy, sum]
  simpa [lengthBound, table_eq] using
    hL.inner_sum_le basis (N := N) fun i => (abs_of_nonneg (hc i).1).trans_le (hc i).2.le

omit [Fast] in
theorem inner_realizerOf_le (hL : L.Invertible) : L.inner (realizerOf L) (realizerOf L) ≤ lengthBound K 2 :=
  inner_represent_le hL two_pos (Ideal.mem_span_singleton_self 2)
    (generates_generator hL cardQuot_span_two_ne_zero).mem rfl

theorem normalized_realized (hL : L.Invertible) : Normalized (lengthBound K 2) (realized L) :=
  normalized_scale hL (isUnit_realizerOf hL) (generates_realizerOf hL).mem (inner_realizerOf_le hL)

/-- A generator has small coordinates in the Hermite basis. -/
theorem norm_map_generator_le (hL : L.Invertible) {𝔞 : Ideal (order K)} (finite : 𝔞.cardQuot ≠ 0) {ν : ℕ}
    (le : 𝔞.cardQuot ≤ 2 ^ ν) (ψ : K →+* ℂ) :
    ‖ψ ((generator 𝔞 L.ideal).getD 0)‖ ≤ 2 ^ (rank K + (ν + leafCount L)) := by
  obtain none | ⟨e, he⟩ := (generator 𝔞 L.ideal).eq_none_or_eq_some
  · simp [none]
  obtain ⟨c, hc, rfl⟩ := Fast.generator_eq finite hL.fg e he
  have term (j) : ‖ψ (c j • zgen (grp L.ideal) j)‖ ≤ 2 ^ (ν + leafCount L) := by
    rw [map_zsmul, norm_zsmul ℝ, Int.norm_cast_real, Int.norm_eq_abs, pow_add]
    gcongr
    · exact_mod_cast (hc j).trans (mod_cast le : _ ≤ (2 : ℤ) ^ ν)
    · exact (norm_map_le ..).trans (pow_le_pow_right₀ one_le_two ((leafCount_le_of_mem (List.mem_ofFn.2 ⟨j, rfl⟩)).trans
        ((Nat.le_add_left ..).trans (Nat.le_add_right ..))))
  rw [he, Option.getD_some, latticePoint_apply, map_sum, pow_add]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => term j).trans ?_)
  grw [Finset.card_fin, nsmul_eq_mul, finrank_le_qdim, Nat.cast_le_two_pow]
  rfl

private theorem tight_generator (hL : L.Invertible) {𝔞 : Ideal (order K)} (finite : 𝔞.cardQuot ≠ 0) {ν : ℕ}
    (le : 𝔞.cardQuot ≤ 2 ^ ν) : Tight (rank K + 2 * (rank K + (ν + leafCount L))) ((generator 𝔞 L.ideal).getD 0) := by
  obtain ⟨d, pos, bound, den⟩ := hL.bounded.den
  refine ⟨⟨d, pos, bound.trans (Nat.pow_le_pow_right two_pos (by omega)), den _ (generates_generator hL finite).mem⟩,
    (le_abs_self _).trans (abs_trace_le_pow fun ψ => ?_)⟩
  rw [map_mul, norm_mul, map_star_eq, Complex.norm_conj, two_mul, pow_add]
  gcongr <;> exact norm_map_generator_le hL finite le ψ

/-- With a short unit `e ∈ L` and a denominator `d`, the element `d e d ē` of `e A` divides a small integer. -/
theorem IdealLattice.Invertible.exists_natCast_mem (hL : L.Invertible) :
    ∃ q : ℕ, q ∈ Set.Ioc 0 (2 ^ (rank K * (3 * (43 * gauge K + 2 * 1 + 2 * leafCount L)))) ∧ (q : K) ∈ L.ideal := by
  have mem := (generates_realizerOf hL).mem
  obtain ⟨⟨d, pos, le, integral⟩, length⟩ :=
    hL.bounded.tight_of_short hL (N := 2) (ν := 1) le_rfl ⟨mem, inner_realizerOf_le hL⟩
  set e := realizerOf L
  have unit : IsUnit (d * e) := (isUnit_natCast pos).mul (isUnit_realizerOf hL)
  have conj := CMOrder.star_mem _ integral
  obtain ⟨q, hq, c, hc⟩ := exists_dvd_natCast (z := ⟨_, mul_mem integral conj⟩) (totallyPositive_mul_star unit)
    (B := 2 ^ (3 * (43 * gauge K + 2 * 1 + 2 * leafCount L))) (by
      have scaled : d * e * star (d * e) = (d ^ 2 : ℚ) • (e * star e) := by
        rw [star_mul', star_natCast, Algebra.smul_def, map_pow, map_natCast]
        ring
      refine (congrArg _ scaled).trans_le ?_
      grw [map_smul, smul_eq_mul, length, le]
      exact le_of_eq (by push_cast; ring))
  refine ⟨q, by rwa [mul_comm, pow_mul], ?_⟩
  convert L.ideal.smul_mem (⟨_, mul_mem (natCast_mem _ d) (mul_mem conj c.2)⟩ : order K) mem using 1
  rw [show (q : K) = d * e * star (d * e) * c by simpa using congrArg Subtype.val hc, Subring.smul_def, smul_eq_mul]
  ring

variable (K) in
/-- The lattices that `tensor` forms contain `1` as a vector of at most this many bits of squared length. -/
@[expose] noncomputable def normBits : ℕ := 2 * (43 * gauge K + 2 * 1)

private theorem normalized_realized' (hL : L.Invertible) : Normalized (2 ^ normBits K) (realized L) :=
  (normalized_realized hL).mono
    ((lengthBound_le (ν := 1) le_rfl).trans (Nat.pow_le_pow_right two_pos (by rw [normBits]; omega)))

private theorem normalized_mul (hL : L.Invertible) (hM : M.Invertible) :
    Normalized (2 ^ normBits K) (realized L * realized M) :=
  ((normalized_realized hL).mul (normalized_realized hM)).mono
    (by grw [lengthBound_le (N := 2) (ν := 1) le_rfl, ← pow_add, ← two_mul, normBits])

variable {t : ℕ} {𝔞 : Fin t → Ideal (order K)} {P Q : Pointed K t}

/-- What `power` returns: its input or a product. -/
@[expose] def Pointed.Arises (𝔞 : Fin t → Ideal (order K)) (P Q : Pointed K t) : Prop :=
  Q = P ∨ ∃ P' Q' : Pointed K t, P'.Valid ∧ Q'.Valid ∧ Q = P'.product 𝔞 Q'

theorem sure_power_arises {S : Interface} {ans : AllowedAnswers S} {d : Fin t → K} (hL : L.Invertible)
    (hd : ∀ i, d i ∈ L.ideal) (k : ℕ) :
    (power 𝔞 L (reducedBasis L) d k).Sure ans (Pointed.Arises 𝔞 ⟨L, reducedBasis L, d⟩) := by
  have start : Pointed.Valid ⟨L, reducedBasis L, d⟩ := ⟨hL, rfl, hd⟩
  refine .step_bind (start.sure_realize.bind ?_)
  rintro _ rfl
  refine .mono (.forEach (fun _ Q => Q.Valid ∧ Pointed.Arises 𝔞 ⟨L, reducedBasis L, d⟩ Q)
    ⟨start, .inl rfl⟩ fun _ bit _ Q _ ⟨hQ, _⟩ => (sure_power_round start hQ bit).mono ?_) fun _ h => h.2
  rintro _ rfl
  cases bit
  exacts [⟨hQ.product hQ, .inr ⟨_, _, hQ, hQ, rfl⟩⟩,
    ⟨(hQ.product hQ).product start, .inr ⟨_, _, hQ.product hQ, start, rfl⟩⟩]

/-- The length of a vector that `power` returns. -/
theorem Pointed.Arises.inner_le (h : P.Arises 𝔞 Q) (i) {ν a m : ℕ} (h𝔞 : Contains ν (𝔞 i))
    (point : ∀ ψ : K →+* ℂ, ‖ψ (P.point i)‖ ≤ 2 ^ a) (hL : P.lattice.Invertible) (bounded : Bounded m P.lattice) :
    Q.lattice.inner (Q.point i) (Q.point i) ≤
      (2 ^ (rank K + (a + a + (m + m + rank K * (m + m + m))) + (43 * gauge K + 2 * ν)) : ℕ) := by
  push_cast
  obtain rfl | ⟨P', Q', hP, hQ, rfl⟩ := h
  · refine (le_abs_self _).trans ((abs_trace_le_pow fun ψ => ?_).trans (pow_le_pow_right₀ one_le_two le_self_add))
    rw [map_mul, map_mul, norm_mul, norm_mul, map_star_eq, Complex.norm_conj, pow_add, pow_add _ a]
    gcongr
    exacts [point ψ, point ψ, bounded.norm_inverse_weight_le hL ψ]
  · obtain ⟨_, ⟨pos, le⟩, mem⟩ := h𝔞
    exact (inner_represent_le (normalized_mul hP.invertible hQ.invertible).invertible pos mem
      (mul_mem_mul (mul_inverse_mem_realized (hP.mem i)) (mul_inverse_mem_realized (hQ.mem i))) rfl).trans
      ((mod_cast lengthBound_le le : _ ≤ (2 : ℚ) ^ _).trans (pow_le_pow_right₀ one_le_two le_add_self))

private theorem Pointed.Valid.tight_point (hP : P.Valid) (hQ : Q.Valid) {ν : ℕ} {i} (h : Contains ν (𝔞 i)) :
    Tight (43 * gauge K + 2 * ν + (rank K + rank K * normBits K)) ((P.product 𝔞 Q).point i) :=
  have ⟨_, ⟨pos, le⟩, mem⟩ := h
  have normalized := normalized_mul hP.invertible hQ.invertible
  normalized.bounded.tight_of_short normalized.invertible le ⟨(hP.product hQ).mem i,
    inner_represent_le normalized.invertible pos mem
      (mul_mem_mul (mul_inverse_mem_realized (hP.mem i)) (mul_inverse_mem_realized (hQ.mem i))) rfl⟩

end One

/-! ## The routines -/

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)] {L : ∀ i, IdealLattice (K i)} {𝔞 : ∀ i, Ideal (order (K i))} {c d : ∀ i, K i}

private theorem poly_form (hL : Poly Γ L) : Poly (Γ.all fun i => K i × K i) fun p => (L p.1).form p.2.1.1 p.2.1.2 := by
  simp only [form_apply]
  poly

private theorem poly_gram {b : ∀ i, Fin (rank (K i)) → K i} (hL : Poly Γ L) (hb : Poly Γ b) :
    Poly Γ fun i => gramOn (L i).form (b i) := by
  have h1 := poly_one_of_idealLattice hL
  have digits := (hb.leafCount.add hb.leafCount).add (poly_inverse_weight hL).leafCount
  have small := Small.matrix (enum_rank h1) (enum_rank h1) (.rat digits ((enum_rank h1).un.bd.add digits))
  refine (poly_gramOn (B := fun i => (L i).form) (poly_form hL) hb).resize_small
    (small.mono (P' := fun i G => G = gramOn (L i).form (b i)) ?_) fun _ => rfl
  rintro i _ rfl j k
  have le := Nat.add_le_add_right (Nat.add_le_add (leafCount_apply_le (b i) j) (leafCount_apply_le (b i) k))
    (leafCount (Ring.inverse (L i).weight))
  obtain ⟨den, abs⟩ := inner_digits (L i) (b i j) (b i k)
  exact ⟨den.trans (Nat.pow_le_pow_right two_pos le),
    abs.trans (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left le _))⟩

/-! ## Sizes -/

theorem bd_rank_of_cube (hn : PBd Γ fun i => rank (K i) ^ 3) : PBd Γ fun i => rank (K i) :=
  hn.of_le fun _ => Nat.le_self_pow three_ne_zero _

theorem bd_smallBound (hn : PBd Γ fun i => rank (K i) ^ 3) : PBd Γ fun i => smallBound (rank (K i)) :=
  (hn.add (.const 2)).of_le fun _ =>
    (smallBound_le_sq _).trans (Nat.add_le_add_right ((sq _).trans_le rank_mul_rank_le) 2)

section Sizes

variable (h1 : Poly Γ fun i => (1 : K i)) {B m : Γ.ι → ℕ}
include h1

theorem bd_rank : PBd Γ fun i => rank (K i) := h1.leafCount.of_le fun _ => TableAlg.dim_le_leafCount 1

/-- `n³ ≤ |1|` -/
theorem bd_mul_gauge : PBd Γ fun i => rank (K i) * (rank (K i) * gauge (K i)) :=
  (h1.leafCount.mul h1.leafCount).of_le fun i => (Nat.mul_le_mul_right _ rank_pow_three_le).trans_eq'
      (by rw [gauge]; ring)

theorem bd_cube : PBd Γ fun i => rank (K i) ^ 3 := h1.leafCount.of_le fun _ => TableAlg.dim_pow_le 1 le_rfl

theorem bd_gauge_one : PBd Γ fun i => gauge (K i) := (bd_rank h1).mul h1.leafCount

private theorem bd_gauge : PBd Γ fun i => rank (K i) * gauge (K i) :=
  (bd_mul_gauge h1).of_le fun i => Nat.mul_le_mul_left _ (by rw [gauge]; nlinarith [Nat.le_mul_self (rank (K i))])

theorem bd_square : PBd Γ fun i => rank (K i) * rank (K i) := (bd_cube h1).of_le fun _ => rank_mul_rank_le

theorem small_tight (hm : PBd Γ fun i => rank (K i) * m i) : Small Γ K fun i => Tight (m i) :=
  .of_le ((h1.leafCount.add ((PBd.const 6).mul hm)).add (((PBd.const 78).mul (bd_gauge h1)).add
    ((PBd.const 8).mul (bd_rank h1)))) fun _ _ h => h.leafCount_le.trans_eq (by ring)

/-- The same with a bound for the rank that is smaller than `|1|`. -/
theorem small_tight_of_cube (hn : PBd Γ fun i => rank (K i) ^ 3) (hm : PBd Γ fun i => rank (K i) * m i) :
    Small Γ K fun i => Tight (m i) := by
  refine .of_le ((h1.leafCount.add ((PBd.const 6).mul hm)).add (((PBd.const 78).mul (hn.mul h1.leafCount)).add
    ((PBd.const 8).mul (bd_rank_of_cube hn)))) fun i _ h => h.leafCount_le.trans ?_
  rw [gauge]
  nlinarith [Nat.mul_le_mul_right (leafCount (1 : K i)) (rank_mul_rank_le (K := K i))]

/-- Elements of `A` of bounded length are small. -/
theorem small_of_trace_le (hB : Poly Γ B) :
    Small Γ K fun i x => x ∈ order (K i) ∧ Algebra.trace ℚ (K i) (x * star x) ≤ B i :=
  (small_tight h1 ((bd_rank h1).mul hB.leafCount)).mono fun _ _ h =>
    ⟨⟨1, one_pos, Nat.one_le_two_pow, by simpa using h.1⟩, h.2.trans (mod_cast le_of_leafCount le_rfl)⟩

private theorem small_family (hm : PBd Γ fun i => rank (K i) * (rank (K i) * m i)) :
    Small Γ (fun i => Fin (rank (K i)) → K i) fun i b => ∀ j, Tight (m i) (b j) := by
  refine .of_le ((((enum_rank h1).leafCount.add ((bd_rank h1).mul h1.leafCount)).add ((PBd.const 6).mul hm)).add
    (((PBd.const 78).mul (bd_mul_gauge h1)).add ((PBd.const 8).mul (bd_square h1)))) fun i b h => ?_
  exact (leafCount_fun_le b fun j => (h j).leafCount_le).trans_eq (by rw [Enumeration.card_fin]; ring)

private theorem small_short {ν : Γ.ι → ℕ} (hν : PBd Γ ν) (hm : PBd Γ fun i => rank (K i) * m i) :
    Small Γ K fun i => Tight (43 * gauge (K i) + 2 * ν i + m i) :=
  small_tight h1 (((((PBd.const 43).mul (bd_gauge h1)).add ((PBd.const 2).mul ((bd_rank h1).mul hν))).add hm).of_le
    fun _ => le_of_eq (by ring))

private theorem small_shorts {ν : Γ.ι → ℕ} (hν : PBd Γ ν) (hm : PBd Γ fun i => rank (K i) * (rank (K i) * m i)) :
    Small Γ (fun i => Fin (rank (K i)) → K i) fun i b => ∀ j, Tight (43 * gauge (K i) + 2 * ν i + m i) (b j) :=
  small_family h1 (((((PBd.const 43).mul (bd_mul_gauge h1)).add ((PBd.const 2).mul ((bd_square h1).mul hν))).add
    hm).of_le fun _ => le_of_eq (by ring))

private theorem bd_normBits : PBd Γ fun i => rank (K i) * (rank (K i) + rank (K i) * normBits (K i)) :=
  (((PBd.const 86).mul (bd_mul_gauge h1)).add ((PBd.const 5).mul (bd_square h1))).of_le fun i =>
    le_of_eq (by rw [normBits]; ring)

private theorem small_normalized : Small Γ (fun i => IdealLattice (K i)) fun i => Normalized (2 ^ normBits (K i)) := by
  have height : PBd Γ fun i => normBits (K i) * rank (K i) :=
    (((PBd.const 86).mul (bd_gauge h1)).add ((PBd.const 4).mul (bd_rank h1))).of_le fun i =>
      le_of_eq (by rw [normBits]; ring)
  have weight := small_tight h1 (((PBd.const 2).mul (bd_normBits h1)).of_le fun _ => (mul_left_comm ..).le)
  have inverse := small_tight h1 (m := fun i => normBits (K i) + normBits (K i))
    ((height.add height).of_le fun _ => le_of_eq (by ring))
  exact ((small_frac h1 (bd_rank h1) (TableAlg.bd_cells h1 height)).prod (weight.prod inverse)).of_leafCount_le
    fun i L hL => ⟨(_, _, _), ⟨hL.near, hL.tight_weight, hL.tight_inverse_weight⟩, le_rfl⟩

/-- Lattices in which `1` is short, by the rank and the length `2 ^ m` of `1`. -/
theorem small_normalized_of_cube (hn : PBd Γ fun i => rank (K i) ^ 3) (hm : PBd Γ m) :
    Small Γ (fun i => IdealLattice (K i)) fun i => Normalized (2 ^ m i) := by
  have square i : rank (K i) * rank (K i) ≤ rank (K i) ^ 3 := rank_mul_rank_le
  have cells := hn.mul (hm.add (.const 1))
  have ideal := small_frac h1 (m := fun i => m i * rank (K i)) (bd_rank_of_cube hn)
    (cells.of_le fun i => by nlinarith [square i])
  have weight := small_tight_of_cube h1 hn (m := fun i => 2 * (rank (K i) + rank (K i) * m i))
    (((PBd.const 2).mul cells).of_le fun i => by nlinarith [Nat.mul_le_mul_right (m i + 1) (square i)])
  have inverse := small_tight_of_cube h1 hn ((bd_rank_of_cube hn).mul (hm.add hm))
  exact (ideal.prod (weight.prod inverse)).of_leafCount_le fun i L hL =>
    ⟨(_, _, _), ⟨hL.near, hL.tight_weight, hL.tight_inverse_weight⟩, le_rfl⟩

private theorem bd_lattice (hL : Poly Γ L) : PBd Γ fun i => rank (K i) * (2 * leafCount (L i)) := by poly [bd_rank]

private theorem bd_basis (hL : Poly Γ L) : PBd Γ fun i => rank (K i) * (rank (K i) * (2 * leafCount (L i))) :=
  ((bd_square h1).mul ((PBd.const 2).mul hL.leafCount)).of_le fun _ => (mul_assoc ..).ge

end Sizes

/-- Vectors of bounded length are small. -/
theorem small_of_inner_le {B : Γ.ι → ℕ} (hB : Poly Γ B) (hL : Poly Γ L) (invertible : ∀ i, (L i).Invertible) :
    Small Γ K fun i x => x ∈ (L i).ideal ∧ (L i).inner x x ≤ B i :=
  have h1 := poly_one_of_idealLattice hL
  (small_tight h1 ((((bd_rank h1).mul hB.leafCount).add (bd_lattice h1 hL)).of_le fun _ => (mul_add ..).le)).mono
    fun i _ h => (invertible i).bounded.tight (invertible i) h.1 (h.2.trans (mod_cast le_of_leafCount le_rfl))

theorem small_shortVector (hL : Poly Γ L) (invertible : ∀ i, (L i).Invertible) : Small Γ K fun i => (L i).Short :=
  (small_of_inner_le (enum_rank (poly_weight hL)).un.toPoly hL invertible).mono fun i _ h =>
    ⟨h.mem, (h.inner_self (invertible i)).le⟩

/-! ## The texts -/

variable {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ℕ}
  {P Q : ∀ i, Pointed (K i) t} {ideals : ∀ i, Fin t → Ideal (order (K i))} {points : ∀ i, Fin t → K i}

@[poly] theorem poly_lattice (hP : Poly Γ P) : Poly Γ fun i => (P i).lattice := by poly

@[poly] theorem poly_basis (hP : Poly Γ P) : Poly Γ fun i => (P i).basis :=
  (Poly.snd (p := fun i => ((P i).lattice, (P i).basis, (P i).point)) hP).fst

@[poly] theorem poly_point (hP : Poly Γ P) : Poly Γ fun i => (P i).point :=
  (Poly.snd (p := fun i => ((P i).lattice, (P i).basis, (P i).point)) hP).snd

@[poly] theorem poly_pointed {b : ∀ i, Fin (rank (K i)) → K i} (hL : Poly Γ L) (hb : Poly Γ b) (hd : Poly Γ points) :
    Poly Γ fun i => (⟨L i, b i, points i⟩ : Pointed (K i) t) := hL.mk (hb.mk hd)

/-- The LLL algorithm for a sublattice `X` of full rank. -/
private theorem feas_sublattice {X : ∀ i, Submodule (order (K i)) (K i)} (hL : Poly Γ L) (hX : Poly Γ X)
    (invertible : ∀ i, (L i).Invertible) (full : ∀ i, Full (X i)) :
    Feas Γ ans fun i => reduced ((X i, (L i).weight) : IdealLattice (K i)) := by
  have order := (enum_rank (poly_weight hL)).un.bd
  have pos i := (invertible i).posDef_gram (full i)
  simp only [reduced, Alg.bind_eq]
  keep e := poly_rankBasis (poly_grp hX)
  keep G : Poly Γ fun i => gramOn (L i).form (fracBasis (X i)) := poly_gram hL e
  have cleared := G.matrix_num.resize_small
    (.finPi order (.finPi order (.int_abs_le_two_pow (G.leafCount.add G.leafCount))))
    fun _ => ht_int.1 (Ht.of_leafCount _).num
  refine .bind (.bind (.step _ cleared) (feas_lllTextInt .var fun p => Alg.out_step.1 p.2.2 ▸ posDef_map_num (pos _)))
    (.step _ (.lam e.enum_of_fun.weaken ?_))
  exact .latPoint_fin (poly_zero_of_module hX).weaken⁺ e.weaken⁺ (by poly)

/-- The nearest plane algorithm. -/
private theorem feas_nearShortest {b : ∀ i, Fin (rank (K i)) → K i} (hL : Poly Γ L) (hb : Poly Γ b) (hc : Poly Γ c)
    (invertible : ∀ i, (L i).Invertible) (indep : ∀ i, LinearIndependent ℚ (b i)) :
    Feas Γ ans fun i => nearShortest (L i) (b i) (c i) := by
  simp only [nearShortest, Alg.bind_eq]
  keep G : Poly Γ fun i => Matrix.of fun j k => (L i).inner (b i j) (b i k) := poly_gram hL hb
  keep t := by poly
  exact .bind (feas_planeText G (fun i k => (gsSq_pos ((invertible i).isInner.posDef (indep i)) k).ne') t)
    (.step _ (hc.weaken.z_sub (.latPoint_fin hc.weaken.z_zero_of hb.weaken .var)))

variable [Routines] [Routines.Fast] (h1 : Poly Γ fun i => (1 : K i))
include h1

omit [Routines] [Routines.Fast] in
/-- The reduced basis, with the size that LS19, Proposition 5.5, gives. -/
private theorem feas_reduced {m : Γ.ι → ℕ} (hL : Poly Γ L) (invertible : ∀ i, (L i).Invertible)
    (hm : PBd Γ fun i => rank (K i) * (rank (K i) * m i)) (bounded : ∀ i, Bounded (m i) (L i)) :
    Feas Γ ans fun i => reduced (L i) :=
  (feas_sublattice hL (poly_ideal hL) invertible (invertible · |>.full)).resize_sure (small_shorts h1 (.const 0) hm)
    fun i => (sure_reduced ((invertible i).posDef_gram (invertible i).full)).mono fun _ same j =>
      same ▸ (bounded i).tight_of_short (invertible i) le_rfl (reducedBasis_mem (invertible i) j)

omit [Routines] [Routines.Fast] in
/-- The reduced basis of a given lattice. -/
theorem feas_reduced_given (hL : Poly Γ L) (invertible : ∀ i, (L i).Invertible) : Feas Γ ans fun i => reduced (L i) :=
  feas_reduced h1 hL invertible (bd_basis h1 hL) (invertible · |>.bounded)

/-- The results of `tensor` are small, uniformly for all invertible lattices (LS17, after Algorithm 15.2). -/
private theorem small_product {ν : Γ.ι → ℕ} (hν : PBd Γ ν) (contains : ∀ i j, Contains (ν i) (ideals i j)) :
    Small Γ (fun i => Pointed (K i) t) fun i R =>
      ∃ P Q : Pointed (K i) t, P.Valid ∧ Q.Valid ∧ R = P.product (ideals i) Q := by
  refine ((small_normalized h1).prod ((small_shorts h1 (.const 0) ((bd_rank h1).mul (bd_normBits h1))).prod
    ((small_short h1 hν (bd_normBits h1)).finPi (.const t)))).of_leafCount_le ?_
  rintro i _ ⟨P, Q, hP, hQ, rfl⟩
  have normalized := normalized_mul hP.invertible hQ.invertible
  exact ⟨(_, _, _), ⟨normalized, fun j => normalized.bounded.tight_of_short normalized.invertible le_rfl
    (reducedBasis_mem normalized.invertible j), fun j => hP.tight_point hQ (contains i j)⟩, le_rfl⟩

/-- The generator of `L / 𝔞 L`, with the size that its coordinates give. -/
theorem poly_generator_getD (hn : PBd Γ fun i => rank (K i) ^ 3) (h𝔞 : Poly Γ 𝔞) (hL : Poly Γ L)
    (invertible : ∀ i, (L i).Invertible) (finite : ∀ i, (𝔞 i).cardQuot ≠ 0) {ν : Γ.ι → ℕ} (hν : PBd Γ ν)
    (le : ∀ i, (𝔞 i).cardQuot ≤ 2 ^ ν i) : Poly Γ fun i => (generator (𝔞 i) (L i).ideal).getD 0 :=
  have dim := bd_rank_of_cube hn
  have sub := poly_ideal_smul (V := K) (.self h1.weaken) h𝔞 (poly_ideal hL) (invertible · |>.fg)
  ((Fast.generator h𝔞 (poly_ideal hL) sub (invertible · |>.fg) finite).option_getD h1.ring_zero).resize_small
    (small_tight_of_cube h1 hn (by poly)) fun i => tight_generator (invertible i) (finite i) (le i)

/-- The lattice and the vector number `j` are shorter than the basis. -/
theorem poly_lattice_point {ν : Γ.ι → ℕ} (hν : PBd Γ ν) (j : Fin t) (contains : ∀ i, Contains (ν i) (ideals i j))
    (hL : Poly Γ L) (hd : Poly Γ fun i => points i j) (hP : Poly Γ P)
    (h : ∀ i, Pointed.Arises (ideals i) ⟨L i, reducedBasis (L i), points i⟩ (P i)) :
    (Poly Γ fun i => (P i).lattice) ∧ Poly Γ fun i => (P i).point j :=
  ⟨(poly_lattice hP).resize_small (hL.small.or (small_normalized h1)) fun i => (h i).imp (congrArg _)
      fun ⟨_, _, hP, hQ, e⟩ => e ▸ normalized_mul hP.invertible hQ.invertible,
    ((poly_point hP).app (.const j)).resize_small (hd.small.or (small_short h1 hν (bd_normBits h1))) fun i =>
      (h i).imp (congrArg (Pointed.point · j)) fun ⟨_, _, hP, hQ, e⟩ => e ▸ hP.tight_point hQ (contains i)⟩

private theorem poly_realizer {m : Γ.ι → ℕ} (two : Poly Γ fun i => Ideal.span {(2 : order (K i))}) (hP : Poly Γ P)
    (valid : ∀ i, (P i).Valid) (hm : PBd Γ fun i => rank (K i) * m i)
    (bounded : ∀ i, Bounded (m i) (P i).lattice) : Poly Γ fun i => (P i).realizer := by
  have fg i : (P i).lattice.ideal.FG := (valid i).invertible.fg
  have sub := poly_ideal_smul_frac two (poly_ideal (poly_lattice hP)) fg
  have generator := (Fast.generator two (poly_ideal (poly_lattice hP)) sub fg
    fun _ => cardQuot_span_two_ne_zero).option_getD h1.ring_zero
  refine (Fast.represent (poly_basis hP) sub generator fun i => fg_smul _ (fg i)).resize_small
    (small_short h1 (.const 1) hm) fun i => (bounded i).tight_of_short (valid i).invertible (N := 2) le_rfl ?_
  change (P i).realizer ∈ _ ∧ (P i).lattice.inner (P i).realizer (P i).realizer ≤ _
  rw [(valid i).realizer_eq]
  exact ⟨(generates_realizerOf (valid i).invertible).mem, inner_realizerOf_le (valid i).invertible⟩

omit [Routines] [Routines.Fast] in
/-- LS19, Proposition 6.3: the time. The hypothesis `h1` follows from `hL`; it is handed down to keep the degree of the
time bound low. -/
@[poly] theorem feas_shortIn (hL : Poly Γ L) (h𝔞 : Poly Γ 𝔞) (hc : Poly Γ c) (invertible : ∀ i, (L i).Invertible)
    (finite : ∀ i, (𝔞 i).cardQuot ≠ 0) : Feas Γ ans fun i => shortIn (L i) (𝔞 i) (c i) := by
  have index := poly_cardQuot h𝔞
  have full i := (invertible i).full.smul (finite i)
  have value i : (reduced ((L i).sub (𝔞 i))).Sure (ans i) (· = reducedBasis ((L i).sub (𝔞 i))) :=
    sure_reduced ((invertible i).posDef_gram (full i))
  have basis : Feas Γ (pace := pace) ans fun i => reduced ((L i).sub (𝔞 i)) :=
    (feas_sublattice hL (poly_ideal_smul (V := K) (.self h1.weaken) h𝔞 (poly_ideal hL) (invertible · |>.fg)) invertible
      full).resize_sure (small_shorts h1 (index.nat_mul index).leafCount (bd_basis h1 hL)) fun i =>
      (value i).mono fun _ same j => same ▸ (invertible i).bounded.tight_of_short (invertible i)
          (le_of_leafCount le_rfl)
        (reducedBasis_sub_mem (invertible i) (finite i) j)
  have short := small_tight h1 ((bd_rank h1).mul (((bd_rank h1).add ((PBd.const 2).mul hL.leafCount)).add hc.leafCount))
  have indep i : (reduced ((L i).sub (𝔞 i))).Sure (ans i) (LinearIndependent ℚ ·) := (value i).mono fun _ same =>
    same ▸ ((invertible i).reducedBasis_sub (finite i)).indep
  refine .resize_sure (Feas.bind_sure (fun _ b => LinearIndependent ℚ b) basis indep ?_) short.option fun i =>
    (sure_shortIn (invertible i) (finite i) _).mono fun _ h y hy => (invertible i).bounded.tight_of_sub (invertible i)
      (smul_le_right (h.1 y hy).1) ((h.1 y hy).2.trans_le (mod_cast Nat.lt_two_pow_self.le))
  refine .bind (by poly [feas_nearShortest]) ?_
  poly

variable {ν : Γ.ι → ℕ} (two : Poly Γ fun i => Ideal.span {(2 : order (K i))}) (h𝔞 : Poly Γ ideals) (hν : PBd Γ ν)
  (contains : ∀ i j, Contains (ν i) (ideals i j))

include two in
private theorem feas_realize {m : Γ.ι → ℕ} (hm : PBd Γ fun i => rank (K i) * m i) (hP : Poly Γ P)
    (ok : ∀ i, (P i).Valid ∧ Bounded (m i) (P i).lattice) : Feas Γ (pace := pace) ans fun i => (P i).realize := by
  have valid i := (ok i).1
  have unit i : IsUnit (P i).realizer := (valid i).realizer_eq ▸ isUnit_realizerOf (valid i).invertible
  have normal i : Normalized (2 ^ normBits (K i)) ((P i).lattice.scale (Ring.inverse (P i).realizer)) :=
    (valid i).realizer_eq ▸ normalized_realized' (valid i).invertible
  simp only [Pointed.realize, Alg.bind_eq]
  keep e := poly_realizer h1 two hP valid hm (ok · |>.2)
  keep inverse := TableAlg.poly_inverse e
  have scaled := (poly_scale_inverse (poly_lattice hP) e inverse unit (valid · |>.invertible.fg)).resize_small
    (small_normalized h1) normal
  exact .step _ (scaled.mk (by poly))

include h𝔞 hν contains

private theorem feas_tensor (hP : Poly Γ fun i => (P i).realization) (hQ : Poly Γ fun i => (Q i).realization)
    (validP : ∀ i, (P i).Valid) (validQ : ∀ i, (Q i).Valid) :
    Feas Γ (pace := pace) ans fun i => tensor (ideals i) (P i).realization (Q i).realization := by
  have normal i := normalized_mul (validP i).invertible (validQ i).invertible
  have left := hP.snd
  have right := hQ.snd
  refine .resize_sure ?_ (small_product h1 hν contains) fun i =>
    (sure_tensor (validP i) (validQ i)).mono fun _ e => ⟨_, _, validP i, validQ i, e⟩
  refine Feas.step_sure (fun i => Normalized (2 ^ normBits (K i))) ((poly_lattice_mul hP.fst hQ.fst
    (fun i => (invertible_realized (validP i).invertible).fg) fun i =>
      (invertible_realized (validQ i).invertible).fg).resize_small (small_normalized h1) normal) normal ?_
  refine Feas.bind_sure (fun _ _ => True) (feas_reduced h1.weaken⁺ .var (fun p => p.2.2.invertible)
    ((bd_rank h1).mul (bd_normBits h1)).weaken⁺ fun p => p.2.2.bounded) (fun _ _ _ => trivial) ?_
  refine Feas.step_sure (fun _ _ => True) (.lam .const (Fast.represent Poly.var.weaken (poly_ideal_smul (.self
      (by poly))
    (by poly) (by poly) fun p => p.1.1.2.2.invertible.fg) (by poly) fun p => fg_smul _ p.1.1.2.2.invertible.fg))
    (fun _ => trivial) ?_
  poly

include two in
/-- One round of `power`. -/
private theorem feas_round {m : Γ.ι → ℕ} {bit : Γ.ι → Bool} (hm : PBd Γ fun i => rank (K i) * m i)
    (hP : Poly Γ fun i => (P i).realization) (hQ : Poly Γ Q) (hbit : Poly Γ bit) (validP : ∀ i, (P i).Valid)
    (ok : ∀ i, (Q i).Valid ∧ Bounded (m i) (Q i).lattice) : Feas Γ (pace := pace) ans fun i => do
      let q ← (Q i).realize
      let square ← tensor (ideals i) q q
      if bit i then square.realize >>= (tensor (ideals i) · (P i).realization) else return square := by
  have valid i := (ok i).1
  have squareValid i : ((Q i).product (ideals i) (Q i)).Valid := (valid i).product (valid i)
  simp only [Alg.bind_eq]
  keep q := feas_realize h1 two hm hQ ok, fun i => (valid i).sure_realize
  keep square := feas_tensor h1 h𝔞 hν contains q q valid valid, fun i => sure_tensor (valid i) (valid i)
  refine .ite (by poly) ?_ (.pure (by poly))
  enter set
  keep s := feas_realize h1 two (bd_normBits h1) square
    (fun i => ⟨squareValid i, (normalized_mul (valid i).invertible (valid i).invertible).bounded⟩),
    fun i => (squareValid i).sure_realize
  exact feas_tensor h1 h𝔞 hν contains s hP squareValid validP

include two in
/-- LS19, Theorem 13.1 (iii): the time is polynomial in the number of digits of `k`. `h1` follows from `hL`, and an
ideal of finite index `N` contains `N`; the two are handed down to keep the degree of the time bound low. -/
theorem feas_power {k : Γ.ι → ℕ} (hL : Poly Γ L) (hb : Poly Γ fun i => reducedBasis (L i)) (hd : Poly Γ points)
    (hk : Poly Γ k) (invertible : ∀ i, (L i).Invertible) (mem : ∀ i j, points i j ∈ (L i).ideal) :
    Feas Γ ans fun i => power (ideals i) (L i) (reducedBasis (L i)) (points i) (k i) := by
  let Ok i (Q : Pointed (K i) t) :=
    Q.Valid ∧ Bounded (2 * leafCount (L i) + (rank (K i) + rank (K i) * normBits (K i))) Q.lattice
  have product {i} {P Q : Pointed (K i) t} (hP : P.Valid) (hQ : Q.Valid) : Ok i (P.product (ideals i) Q) :=
    ⟨hP.product hQ, (normalized_mul hP.invertible hQ.invertible).bounded.mono le_add_self⟩
  have hm := ((bd_lattice h1 hL).add (bd_normBits h1)).of_le fun _ => (mul_add ..).le
  have start i : Ok i ⟨L i, reducedBasis (L i), points i⟩ :=
    ⟨⟨invertible i, rfl, mem i⟩, (invertible i).bounded.mono le_self_add⟩
  simp only [power, Alg.bind_eq]
  keep P := poly_pointed hL hb hd
  keep p := feas_realize h1 two hm P start, fun i => (start i).1.sure_realize
  refine Feas.forEach (fun i _ Q => Ok i Q ∧ Pointed.Arises (ideals i) ⟨L i, reducedBasis (L i), points i⟩ Q)
    (fun i => ⟨start i, .inl rfl⟩) (fun i _ bit _ Q _ ⟨⟨hQ, _⟩, _⟩ => ?_) ?_ (by poly) P ?_
  · refine (sure_power_round (start i).1 hQ bit).mono ?_
    rintro _ rfl
    cases bit
    exacts [⟨product hQ hQ, .inr ⟨_, _, hQ, hQ, rfl⟩⟩,
      ⟨product (hQ.product hQ) (start i).1, .inr ⟨_, _, hQ.product hQ, (start i).1, rfl⟩⟩]
  · exact (P.small.or (small_product h1 hν contains)).mono fun _ _ ⟨_, _, _, h⟩ => h.2
  · refine Feas.step_sure (Γ := Γ.ext _ _) (fun x => Ok x.1) (by poly) (fun x => let ⟨_, _, _, h⟩ := x.2.2; h.1) ?_
    exact feas_round h1.weaken⁺ two.weaken⁺ h𝔞.weaken⁺ hν.weaken⁺ (fun _ => contains _) hm.weaken⁺ p.weaken⁺ .var
      (by poly) (fun x => (start _).1) fun x => x.2.2

end QL.LS

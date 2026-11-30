/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.LS19
public import QL.LinAlg.Form.Integer
import QL.NumberField.Order.Embeddings
public import QL.Data.ZModule.Subgroup
public import QL.Data.Matrix.Definite
import QL.Algebra.Basis.Eigenvalue
import QL.LinAlg.Matrix.Inverse

/-! # Orders given by tables (LS19, Sections 1 and 3)

LS19 is Lenstra, Silverberg, Testing isomorphism of lattices over CM-orders. An order `A` with a basis `b` is given by
the matrices `tab b k` of multiplication by `b k`; the vector `x` stands for the element `el b x`. -/

public section

namespace QL.LS

open Matrix Module
open scoped ComplexOrder

/-- Integer vectors. -/
abbrev Vec (n : ℕ) := Fin n → ℤ

/-- Integer matrices. -/
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

/-- The matrices by which the `n` elements of a basis of `A` act on `ℤ^m`. -/
abbrev Tab (n m : ℕ) := Fin n → Mat m m

section Table

variable {n m : ℕ}

/-- The matrix by which `x` acts. -/
@[expose] def comb (t : Tab n m) (x : Vec n) : Mat m m := ∑ k, x k • t k

/-- The product `x y`. -/
@[expose] def mulV (t : Tab n m) (x : Vec n) (y : Vec m) : Vec m := comb t x *ᵥ y

/-- The discriminant. -/
@[expose] def disc (t : Tab n n) : ℤ := (traceMat t).det

/-- Numerators: a rational vector with integer entries as an integer vector. -/
@[expose] def numV {ι : Type} (v : ι → ℚ) : ι → ℤ := fun i => (v i).num

/-- The element `x` with `Tr (b k * x) = τ k`. -/
@[expose] noncomputable def ofTraces (t : Tab n n) (τ : Vec n) : Vec n := numV ((ratM (traceMat t))⁻¹ *ᵥ ratV τ)

/-- The unit element. -/
@[expose] noncomputable def oneV (t : Tab n n) : Vec n := ofTraces t fun k => (t k).trace

/-- Reduction modulo `M`. -/
@[expose] def modV (M : ℕ) (x : Vec n) : Vec n := fun i => x i % M

/-- A bound for the entries. -/
@[expose] def height (t : Tab n m) : ℕ := ∑ k, ∑ i, ∑ j, (t k i j).natAbs + 1

/-- Powers by repeated squaring. -/
@[expose] def binPow {σ : Type} (mul : σ → σ → σ) (one x : σ) (k : ℕ) : σ :=
  k.bits.foldr (fun bit s => if bit then mul (mul s s) x else mul s s) one

/-- `x ^ k` modulo `M`. -/
@[expose] noncomputable def powV (t : Tab n n) (M : ℕ) (x : Vec n) (k : ℕ) : Vec n :=
  binPow (fun y z => modV M (mulV t y z)) (oneV t) x k

/-- The lattice spanned by the columns. -/
@[expose] def colSpan (Y : Mat m n) : Submodule ℤ (Vec m) := LinearMap.range Y.mulVecLin

theorem binPow_spec {σ : Type} {mul : σ → σ → σ} {one x : σ} {R : σ → ℕ → Prop} (h₀ : R one 0) (h₁ : R x 1)
    (hm : ∀ y i z j, R y i → R z j → R (mul y z) (i + j)) (k : ℕ) : R (binPow mul one x k) k := by
  induction k using Nat.binaryRec' with
  | zero => simpa [binPow] using h₀
  | bit c k hk ih =>
    rw [binPow, Nat.bits_append_bit _ _ hk, List.foldr_cons, Nat.bit_val, two_mul]
    cases c
    · exact hm _ k _ k ih ih
    · exact hm _ _ _ _ (hm _ _ _ _ ih ih) h₁

variable {A : Type} [CommRing A]

/-- The table of `A` in the basis `b`. -/
@[expose] noncomputable def tab (b : Basis (Fin n) ℤ A) : Tab n n := fun k => Algebra.leftMulMatrix b (b k)

/-- The element with the coordinates `x`. -/
@[expose] noncomputable def el (b : Basis (Fin n) ℤ A) : Vec n ≃ₗ[ℤ] A := b.equivFun.symm

/-- The matrix of `bar`. -/
@[expose]
noncomputable def conjM (bar : A ≃+* A) (b : Basis (Fin n) ℤ A) : Mat n n := of fun l k => b.repr (bar (b k)) l

variable {b : Basis (Fin n) ℤ A} {bar : A ≃+* A} {x y : Vec n}

theorem repr_el : ⇑(b.repr (el b x)) = x := b.equivFun.apply_symm_apply x

theorem el_repr {a : A} : el b (b.repr a) = a := b.equivFun.symm_apply_apply a

theorem comb_tab : comb (tab b) x = Algebra.leftMulMatrix b (el b x) := by
  simp [comb, tab, el]

theorem el_mulV : el b (mulV (tab b) x y) = el b x * el b y := by
  rw [mulV, comb_tab, ← repr_el (b := b) (x := y), Algebra.leftMulMatrix_mulVec_repr, el_repr, repr_el]

theorem el_leftMulMatrix_mulVec (a : A) (x : Vec n) : el b (Algebra.leftMulMatrix b a *ᵥ x) = a * el b x := by
  obtain ⟨y, rfl⟩ := (el b).surjective a
  rw [← comb_tab, ← el_mulV, mulV]

theorem eq_zero_of_intCast_mul (b : Basis (Fin n) ℤ A) {N : ℤ} (hN : N ≠ 0) {a : A} (h : N * a = 0) : a = 0 := by
  obtain ⟨x, rfl⟩ := (el b).surjective a
  rw [← zsmul_eq_mul, ← map_zsmul, map_eq_zero_iff _ (el b).injective, smul_eq_zero] at h
  rw [h.resolve_left hN, map_zero]

section Det

variable {U V : Vec n ≃ₗ[ℤ] A} {X : Mat n n} {a : A} (h : ∀ v, U (X *ᵥ v) = a * V v)
include h

/-- An element divides the determinant of a matrix of the multiplication by it. -/
theorem dvd_det_of_mul : a ∣ X.det := by
  have := h (X.adjugate *ᵥ U.symm 1)
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_smul, U.apply_symm_apply, zsmul_one] at this
  exact ⟨_, this⟩

theorem det_ne_zero_of_mul (regular : ∀ w, a * w = 0 → w = 0) : X.det ≠ 0 := fun det_eq => by
  obtain ⟨v, hv, in_ker⟩ := exists_mulVec_eq_zero_iff.2 det_eq
  exact hv (V.map_eq_zero_iff.1 (regular _ (by rw [← h, in_ker, map_zero])))

end Det

theorem dot_traceMat : x ⬝ᵥ traceMat (tab b) *ᵥ y = Algebra.trace ℤ A (el b x * el b y) := by
  rw [Algebra.trace_eq_matrix_trace b, map_mul, ← comb_tab, ← comb_tab]
  simp [comb, traceMat, dotProduct, mulVec, Finset.sum_mul, -zsmul_eq_mul]
  simp [Finset.mul_sum, mul_comm, -zsmul_eq_mul]

theorem traceMat_mulVec (k) : (traceMat (tab b) *ᵥ x) k = Algebra.trace ℤ A (b k * el b x) := by
  rw [← single_one_dotProduct k (_ *ᵥ _), dot_traceMat]
  simp [el, Pi.single_apply]

/-- If `N` divides all traces `Tr (b k * a)`, then it divides `disc(A) a`. -/
theorem dvd_disc_mul {N : ℤ} {a : A} (h : ∀ k, N ∣ Algebra.trace ℤ A (b k * a)) : (N : A) ∣ disc (tab b) * a := by
  choose τ hτ using h
  obtain ⟨x, rfl⟩ := (el b).surjective a
  have traces : traceMat (tab b) *ᵥ x = N • τ := funext fun k => (traceMat_mulVec k).trans (hτ k)
  refine ⟨el b ((traceMat (tab b)).adjugate *ᵥ τ), ?_⟩
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, ← map_zsmul, ← map_zsmul, ← mulVec_smul, ← traces, mulVec_mulVec, adjugate_mul,
    smul_mulVec, one_mulVec, disc]

/-- In a reduced order, a multiple of `z` is a multiple `N e` of an idempotent with `z e = z`. -/
theorem exists_quasi [IsReduced A] (b : Basis (Fin n) ℤ A) (z : A) :
    ∃ (N : ℤ) (h : A), N ≠ 0 ∧ z * (z * h) = N * z := by
  have := Module.Finite.of_basis b
  obtain ⟨p, hp, hz⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) z
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [← Polynomial.aeval_def, hq] at hz
  simp only [map_zero, sub_zero, map_mul, map_pow, Polynomial.aeval_X, Polynomial.X_dvd_iff] at hz hd
  set k := p.rootMultiplicity 0
  have h0 : z * Polynomial.aeval z q = 0 := IsNilpotent.eq_zero ⟨k + 1, by
    linear_combination (z * Polynomial.aeval z q ^ k) * hz⟩
  refine ⟨q.coeff 0, -Polynomial.aeval z q.divX, hd, ?_⟩
  rw [← q.X_mul_divX_add] at h0
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast] at h0
  linear_combination -h0

/-- If `a * a = N * a`, then `ψ a` is `0` or `N`. -/
theorem map_eq_of_sq {N : ℤ} {a : A} (h : a * a = N * a) (ψ : A →+* ℂ) : ψ a = 0 ∨ ψ a = N := by
  simpa [or_comm] using congrArg ψ h

/-- A reduced order has a nonzero discriminant. -/
theorem disc_ne_zero [IsReduced A] : disc (tab b) ≠ 0 := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans_ne (discr_ne_zero_of_isReduced b)
  simp [traceMat, tab, Algebra.trace_eq_matrix_trace b]

theorem el_ofTraces [IsReduced A] {a : A} {τ : Vec n} (h : ∀ k, τ k = Algebra.trace ℤ A (b k * a)) :
    el b (ofTraces (tab b) τ) = a := by
  obtain ⟨x, rfl⟩ := (el b).surjective a
  obtain rfl : τ = traceMat (tab b) *ᵥ x := funext fun k => (h k).trans (traceMat_mulVec k).symm
  have : IsUnit (ratM (traceMat (tab b))).det := ((det_map_ne_zero Int.cast_injective).2 disc_ne_zero).isUnit
  rw [ofTraces, castVec_mulVec, inv_mulVec_cancel _ this]
  congr 1

theorem el_oneV [IsReduced A] : el b (oneV (tab b)) = 1 := by
  exact el_ofTraces fun k => by rw [mul_one, Algebra.trace_eq_matrix_trace b, tab]

theorem dvd_el_iff {D : ℤ} : (D : A) ∣ el b x ↔ ∀ i, D ∣ x i := by
  refine ⟨fun ⟨a, e⟩ i => ?_, fun h => ?_⟩
  · obtain ⟨y, rfl⟩ := (el b).surjective a
    rw [← zsmul_eq_mul, ← map_zsmul, (el b).injective.eq_iff] at e
    exact ⟨y i, congrFun e i⟩
  · choose y hy using h
    exact ⟨el b y, by rw [← zsmul_eq_mul, ← map_zsmul]; exact congrArg _ (funext hy)⟩

theorem dvd_el_modV (M : ℕ) : (M : A) ∣ el b (modV M x) - el b x := by
  rw [← map_sub, ← Int.cast_natCast, dvd_el_iff]
  exact fun i => Int.dvd_emod_sub_self

theorem abs_modV_le {M : ℕ} (hM : M ≠ 0) (x : Vec n) (i) : |modV M x i| ≤ M := by
  have pos : (0 : ℤ) < M := by omega
  exact (abs_of_nonneg (Int.emod_nonneg _ pos.ne')).trans_le (Int.emod_lt_of_pos _ pos).le

theorem dvd_el_powV [IsReduced A] (M k : ℕ) : (M : A) ∣ el b (powV (tab b) M x k) - el b x ^ k := by
  refine binPow_spec (R := fun y i => (M : A) ∣ el b y - el b x ^ i) (by simp [el_oneV]) (by simp)
    (fun y i z j hy hz => ?_) k
  have := ((dvd_el_modV (b := b) (x := mulV (tab b) y z) M).add (hy.mul_right (el b z))).add (hz.mul_left (el b x ^ i))
  rw [el_mulV] at this
  convert this using 1
  ring

theorem sum_lt_height (t : Tab n m) (k) : ∑ i, ∑ j, (t k i j).natAbs < height t :=
  Nat.lt_succ_of_le (Finset.single_le_sum (f := fun k => ∑ i, ∑ j, (t k i j).natAbs) (by simp) (Finset.mem_univ k))

private theorem row_lt_height (t : Tab n m) (k i) : ∑ j, (t k i j).natAbs < height t :=
  (Finset.single_le_sum (f := fun i => ∑ j, (t k i j).natAbs) (by simp) (Finset.mem_univ i)).trans_lt
    (sum_lt_height t k)

theorem abs_le_height (t : Tab n m) (k i j) : |t k i j| < height t := by
  rw [← Int.natCast_natAbs, Nat.cast_lt]
  exact (Finset.single_le_sum (f := fun j => (t k i j).natAbs) (by simp) (Finset.mem_univ j)).trans_lt
    (row_lt_height t k i)

end Table

/-! ## Traces of multiples of idempotents -/

variable {A : Type} [CommRing A] {n : ℕ} {b : Basis (Fin n) ℤ A} {N : ℤ} {a : A}

/-- The quotient `Tr (c * a) / N` is a sum of numbers `ψ c`. -/
theorem dvd_trace_of_sq [IsReduced A] (b : Basis (Fin n) ℤ A) (hN : N ≠ 0) (h : a * a = N * a) (c : A) :
    N ∣ Algebra.trace ℤ A (c * a) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have := Fintype.ofFinite (A →+* ℂ)
  have integral : IsIntegral ℤ (algebraMap ℚ ℂ ((Algebra.trace ℤ A (c * a) : ℚ) / N)) := by
    rw [map_div₀, map_intCast, map_intCast, trace_int_eq_sum_hom, Finset.sum_div]
    refine .sum _ fun ψ _ => ?_
    obtain value | value := map_eq_of_sq h ψ <;> rw [map_mul, value]
    · simpa using isIntegral_zero
    · rw [mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hN)]
      exact (Algebra.IsIntegral.isIntegral c).map ψ.toIntAlgHom
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 integral)
  rw [eq_div_iff (Int.cast_ne_zero.2 hN), eq_intCast, mul_comm] at hy
  exact ⟨y, mod_cast hy.symm⟩

theorem norm_le_height (ψ : A →+* ℂ) (k) : ‖ψ (b k)‖ ≤ height (tab b) := by
  refine norm_map_le_of_rows b ψ.toIntAlgHom fun l => ?_
  simpa [tab] using (Nat.cast_le (α := ℝ)).2 (row_lt_height (tab b) k l).le

theorem abs_trace_mul_le [IsReduced A] {c : ℤ} (h : ∀ ψ : A →+* ℂ, ‖ψ a‖ ≤ c) (k) :
    |Algebra.trace ℤ A (b k * a)| ≤ c * (n * height (tab b)) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have := Fintype.ofFinite (A →+* ℂ)
  have each (ψ : A →+* ℂ) : ‖ψ (b k * a)‖ ≤ height (tab b) * c := by grw [map_mul, norm_mul, norm_le_height, h]
  have sum := (norm_sum_le ..).trans (Finset.sum_le_card_nsmul .univ _ _ fun ψ _ => each ψ)
  rw [← trace_int_eq_sum_hom, Complex.norm_intCast, Finset.card_univ, card_ringHom_int, finrank_eq_card_basis b,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm _ (c : ℝ)] at sum
  exact_mod_cast sum

theorem norm_map_le_of_sq (h : a * a = N * a) (ψ : A →+* ℂ) : ‖ψ a‖ ≤ (|N| : ℤ) := by
  obtain value | value := map_eq_of_sq h ψ <;> simp [value]

end QL.LS
